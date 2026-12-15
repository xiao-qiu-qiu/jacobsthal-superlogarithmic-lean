param([string]$EnvRoot = "$PSScriptRoot/../../env", [switch]$OrderOnly)
$ErrorActionPreference = 'Stop'
$project = (Resolve-Path "$EnvRoot/h2-4.36/lean").Path
$ant = "$project/Migrated/lixiang90/AnalyticNumberTheory-Lean"
$vendor = "$PSScriptRoot/vendor"
$proof = "$PSScriptRoot/../jacobsthal-h2/proof"
$order = [regex]::Match([IO.File]::ReadAllText("$proof/Check-Jacobsthal.ps1"), '(?s)\$units = @\((.*?)\)').Groups[1].Value
$names = @([regex]::Matches($order, "'([A-Za-z0-9]+)'") | ForEach-Object { "Jacobsthal" + $_.Groups[1].Value })
if (Compare-Object $names (Get-ChildItem "$PSScriptRoot/src/Jacobsthal*.lean").BaseName -CaseSensitive) { throw 'Source list mismatch' }
$units = foreach ($name in $names) {
    if ($name -eq 'JacobsthalPageChoice') {
        'EffectiveKernelDefs', 'EffectiveKernel', 'EffectiveAbel', 'EffectiveConvolution',
        'EffectiveSeries', 'EffectiveRealGap', 'EffectiveGap'
    }
    if ($name -eq 'JacobsthalUnconditional') {
        'EffectiveWindow', 'EffectiveInitial', 'EffectiveRoutes', 'EffectiveCenter',
        'EffectiveLayer', 'EffectiveEnd', 'EffectiveUniform', 'EffectiveRecipe', 'EffectiveFixed'
    }
    if ($name -eq 'JacobsthalAudit') { 'EffectiveFinite', 'EffectiveAll', 'EffectiveNumeral' }
    $name
}
$units | Set-Content "$PSScriptRoot/order.txt" -Encoding ascii
if ($OrderOnly) { return }
$sourceHash = [ordered]@{}
$done = [ordered]@{}
function Read-Original([string]$file) {
    $sourceHash[[IO.Path]::GetRelativePath($project, $file).Replace('\','/')] = (Get-FileHash -LiteralPath $file).Hash
    [IO.File]::ReadAllText($file).Replace("`r`n","`n")
}
function Select-Block([string]$text, [string]$first, [string]$after) {
    $start = $text.IndexOf($first, [StringComparison]::Ordinal)
    $stop = $text.IndexOf($after, [StringComparison]::Ordinal)
    if ($start -lt 0 -or $stop -le $start) { throw "Cannot delimit $first / $after" }
    return $text.Substring($start, $stop - $start)
}
function Add-Dependency([string]$name) {
    if ($done.Contains($name)) { return }
    if ($name -match 'Siegel|Walfisz') { throw "Excluded module: $name" }
    $relative = $name.Replace('.', '/') + '.lean'
    $source = if ($name.StartsWith('Conjectures.')) { "$project/$relative" } else {
        "$ant/" + $relative.Replace('H2ANT/', 'AnalyticNumberTheory/')
    }
    $text = Read-Original $source
    switch ($name) {
        'H2ANT.DirichletLFunctions.ZeroFreeRegion' {
            $text = $text.Replace((Select-Block $text 'section SiegelTheorem' 'end SiegelTheorem') + 'end SiegelTheorem', '')
        }
        'H2ANT.PrimeDistribution.ArithmeticProgressions' {
            $text = $text.Replace((Select-Block $text '/-- Uniform Siegel' 'private lemma summable_rpow_tail_inv'), '')
        }
        'H2ANT.PrimeDistribution.BombieriVinogradovSmallConductors' {
            $text = "import Mathlib`n`n" + (Select-Block $text 'noncomputable section' '/-- Small-conductor part') + "end AnalyticNumberTheory.PrimeDistribution`n"
        }
        'H2ANT.PrimeDistribution.PrimitiveConductorBlockSums' {
            $pd = Split-Path -Parent $source
            $density = (Read-Original "$pd/DirichletZeroCountDensity.lean").Split("`n")
            $family = (Read-Original "$pd/PrimitiveFamilyZeroWeights.lean").Split("`n")
            $blocks = $text.Split("`n")
            $text = @(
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
            ) -join "`n"
            if ($text -notmatch 'def PrimitivePsiExplicitBound ' -or $text -notmatch 'theorem mem_characterStripZeros ') {
                throw 'Unexpected single-character source'
            }
        }
    }
    if ($name.StartsWith('H2ANT.')) { $text = $text.Replace('AnalyticNumberTheory','H2ANT') }
    if ($text -cmatch 'siegel_zero_bound|siegel_theorem|siegelWalfisz|norm_psiChar_siegelWalfisz') { throw "Excluded input: $name" }
    foreach ($dep in [regex]::Matches($text, '(?m)^(?:public )?import ((?:AnalyticNumberTheory|H2ANT|Conjectures)\.[\w.]+)')) {
        Add-Dependency $dep.Groups[1].Value
    }
    $file = "$vendor/$relative"
    $null = New-Item -ItemType Directory -Path (Split-Path -Parent $file) -Force
    if ((Test-Path -LiteralPath $file) -and [IO.File]::ReadAllText($file) -cne $text) { throw "Existing source differs: $file" }
    [IO.File]::WriteAllText($file, $text)
    $done[$name] = (Get-FileHash -LiteralPath $file).Hash
}
foreach ($module in $names) {
    foreach ($line in [IO.File]::ReadLines("$PSScriptRoot/src/$module.lean")) {
        if ($line -match '^import ((?:AnalyticNumberTheory|H2ANT|Conjectures)\.[\w.]+)') { Add-Dependency $Matches[1] }
    }
}
$done.Keys | ForEach-Object { "$($done[$_])  $_" } | Set-Content "$vendor/modules.sha256" -Encoding ascii
$sourceHash.Keys | Sort-Object | ForEach-Object { "$($sourceHash[$_])  $_" } | Set-Content "$vendor/origins.sha256" -Encoding ascii
Copy-Item -LiteralPath "$ant/LICENSE" -Destination "$vendor/AnalyticNumberTheory.LICENSE"
Copy-Item -LiteralPath "$project/lean-toolchain","$project/lake-manifest.json" -Destination $vendor
Write-Host "$($done.Count) independent dependencies, $($names.Count) base modules"
