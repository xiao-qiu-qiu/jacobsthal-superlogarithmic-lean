param(
    [Parameter(Mandatory)][string]$Output,
    [Parameter(Mandatory)][string]$Compiler
)

$ErrorActionPreference = 'Stop'
$project = Join-Path $PSScriptRoot 'goldbach-work\lean'
$sourceRoot = Join-Path $project 'Migrated\lixiang90\AnalyticNumberTheory-Lean'
$generated = Join-Path $Output 'generated'
$modules = [ordered]@{}
$visiting = [Collections.Generic.HashSet[string]]::new()
function Get-JacobsthalZeroDefinitions {
    $primeRoot = Join-Path $sourceRoot 'AnalyticNumberTheory\PrimeDistribution'
    $density = [IO.File]::ReadAllLines((Join-Path $primeRoot 'DirichletZeroCountDensity.lean'))
    $family = [IO.File]::ReadAllLines((Join-Path $primeRoot 'PrimitiveFamilyZeroWeights.lean'))
    $blocks = [IO.File]::ReadAllLines((Join-Path $primeRoot 'PrimitiveConductorBlockSums.lean'))
    if ($density[20] -notmatch '^def nonprincipalDensityFinset ' -or
        $density[37] -notmatch '^def characterZeroMultiplicity ' -or
        $family[10] -notmatch '^def characterStripZeros ' -or
        $family[25] -notmatch '^theorem mem_characterStripZeros ' -or
        $blocks[16] -notmatch '^def characterZeroWeight ' -or
        $blocks[83] -notmatch '^def PrimitivePsiExplicitBound ') {
        throw 'Unexpected upstream version of the single-character zero definitions'
    }
    return (@(
        'import AnalyticNumberTheory.DirichletLFunctions.ZeroExpansion'
        'import AnalyticNumberTheory.PrimeDistribution.ArithmeticProgressions'
        $blocks[9..13]
        $density[20..41]
        $family[10..14]
        $family[25..27]
        $blocks[16..17]
        $blocks[83..87]
        'end AnalyticNumberTheory.PrimeDistribution'
        ''
    ) -join "`n")
}
function Add-JacobsthalDependency([string]$Name) {
    if ($modules.Contains($Name)) { return }
    if (-not $visiting.Add($Name)) { throw "Circular import at $Name" }
    $relative = $Name.Replace('.', [IO.Path]::DirectorySeparatorChar)
    $root = $sourceRoot
    $source = Get-Item -LiteralPath (Join-Path $sourceRoot ($relative.Replace('H2ANT','AnalyticNumberTheory') + '.lean'))
    if ($Name.StartsWith('H2ANT.')) {
        $root = $generated
        $path = Join-Path $generated "$relative.lean"
        $upstream = if ($Name -eq 'H2ANT.PrimeDistribution.PrimitiveConductorBlockSums') {
            Get-JacobsthalZeroDefinitions
        } else {
            [IO.File]::ReadAllText($source.FullName)
        }
        $isolated = $upstream.Replace('AnalyticNumberTheory','H2ANT')
        if (!(Test-Path -LiteralPath $path) -or [IO.File]::ReadAllText($path) -cne $isolated) {
            New-Item -ItemType Directory -Path (Split-Path -Parent $path) -Force | Out-Null
            [IO.File]::WriteAllText($path, $isolated)
        }
        $source = Get-Item -LiteralPath $path
    }
    $dependencies = [Collections.Generic.List[string]]::new()
    foreach ($line in Get-Content -LiteralPath $source.FullName -Encoding utf8) {
        if ($line -match '^(?:public )?import ((?:AnalyticNumberTheory|H2ANT)\.[A-Za-z0-9_.]+)\s*$') {
            $dependencies.Add($Matches[1])
            Add-JacobsthalDependency $Matches[1]
        }
    }
    $modules[$Name] = [pscustomobject]@{
        Source = $source
        Root = $root
        Object = Join-Path $Output "$relative.olean"
        Dependencies = $dependencies
    }
    [void]$visiting.Remove($Name)
}
Add-JacobsthalDependency 'AnalyticNumberTheory.SieveMethods.LinearSieveTransition'
Add-JacobsthalDependency 'H2ANT.PrimeDistribution.PrimeNumberTheorem'
Add-JacobsthalDependency 'H2ANT.PrimeDistribution.PageRegion'
Add-JacobsthalDependency 'H2ANT.PrimeDistribution.PrincipalCharacterMainTerm'
Add-JacobsthalDependency 'H2ANT.PrimeDistribution.CharacterSqrtLogRectangle'
$originalPath = $env:LEAN_PATH
try {
    $env:LEAN_PATH = "$Output;$originalPath"
    foreach ($name in $modules.Keys) {
        $source = $modules[$name].Source
        $object = $modules[$name].Object
        $latest = $source.LastWriteTimeUtc
        foreach ($dependency in $modules[$name].Dependencies) {
            $time = (Get-Item -LiteralPath $modules[$dependency].Object).LastWriteTimeUtc
            if ($time -gt $latest) { $latest = $time }
        }
        if ((Test-Path -LiteralPath $object) -and (Get-Item -LiteralPath $object).LastWriteTimeUtc -ge $latest) {
            continue
        }
        New-Item -ItemType Directory -Path (Split-Path -Parent $object) -Force | Out-Null
        Write-Host "Building $name"
        & $Compiler -j1 -M8192 -R $modules[$name].Root -DautoImplicit=false -DrelaxedAutoImplicit=false `
            --tstack=65536 -o $object $source.FullName |
            Tee-Object -FilePath "$object.log" | Where-Object { $_ -match 'error' }
        if ($LASTEXITCODE -ne 0) { throw "$name failed. See $object.log" }
    }
} finally {
    $env:LEAN_PATH = $originalPath
}
