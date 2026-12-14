param(
    [Parameter(Mandatory, ParameterSetName='Draft')][string[]]$Units,
    [Parameter(Mandatory, ParameterSetName='All')][switch]$All,
    [string]$SourceRoot = $PSScriptRoot,
    [string]$BuildRoot = $PSScriptRoot,
    [string]$DependencyRoot
)

$ErrorActionPreference = 'Stop'
$project = Join-Path $BuildRoot 'goldbach-work\lean'
$version = ((Get-Content -Raw -LiteralPath (Join-Path $project 'lean-toolchain')).Trim() -split ':v')[-1]
$compiler = Join-Path $BuildRoot ".lean-tools\lean-$version-windows\bin\lean.exe"
$cache = if ($DependencyRoot) { (Resolve-Path -LiteralPath $DependencyRoot).Path } else { Join-Path $BuildRoot 'checked' }
$originalPath = $env:LEAN_PATH
$originalEncoding = $OutputEncoding
$imports = [Collections.Generic.HashSet[string]]::new()
$contents = [Collections.Generic.List[string]]::new()
$sections = [ordered]@{}
if ($All) {
    $script = Get-Content -Raw -LiteralPath (Join-Path $SourceRoot 'Check-Jacobsthal.ps1')
    $list = [regex]::Match($script, '(?s)\$units = @\((.*?)\)').Groups[1].Value
    $Units = [regex]::Matches($list, "'([A-Za-z0-9]+)'") |
        ForEach-Object { $_.Groups[1].Value } | Where-Object { $_ -ne 'Audit' }
}
$modules = @($Units | ForEach-Object { "Jacobsthal$_" })
if ($All) {
    $sources = Get-ChildItem -LiteralPath $SourceRoot -File -Filter 'Jacobsthal*.lean' |
        Where-Object BaseName -ne 'JacobsthalAudit'
    if (Compare-Object $modules $sources.BaseName -CaseSensitive) { throw 'Incomplete proof source list' }
}
foreach ($module in $modules) {
    if ($module -cnotmatch '^Jacobsthal[A-Za-z0-9]+$') { throw 'Invalid module name' }
    $sections[$module] = $contents.Count
    $lines = Get-Content -LiteralPath (Join-Path $SourceRoot "$module.lean") -Encoding utf8
    $contents.Add('section')
    foreach ($line in $lines) {
        if ($line -match '^import (.+)$') {
            if ($Matches[1] -notin $modules) { [void]$imports.Add($line) }
            $contents.Add('')
        } else {
            $contents.Add($line)
        }
    }
    $depth = ($lines -cmatch '^(?:(?:noncomputable )?section(?:$| )|namespace )').Count -
        ($lines -cmatch '^end(?: |$)').Count
    if ($depth -lt 0 -or $depth -gt 1) { throw "Unexpected scope depth in $module" }
    if ($depth -eq 1) { $contents.Add('end') }
    $contents.Add('end')
    if ($All -and $sections.Count % 25 -eq 0) {
        $contents.Add("run_cmd Lean.logInfo `"Checked through $module`"")
    }
}
if ($All) {
    if ($imports | Where-Object { $_ -cmatch '^import Jacobsthal' }) { throw 'Residual local import' }
    $contents.Add('run_cmd do')
    $contents.Add('  let environment ← Lean.getEnv')
    $contents.Add('  if environment.header.moduleNames.any (fun name => name.toString.startsWith "Jacobsthal") then')
    $contents.Add('    throwError "Unexpected local import"')
    $contents.Add('  for name in [``Jacobsthal.h2, ``Jacobsthal.superlog, ``Jacobsthal.interval_saving, ``Jacobsthal.jacobsthal_eq_sup] do')
    $contents.Add('    for dependency in ← Lean.collectAxioms name do')
    $contents.Add('      unless [``propext, ``Classical.choice, ``Quot.sound].contains dependency do')
    $contents.Add('        throwError "Unexpected axiom {dependency} in {name}"')
    $contents.Add('#check Jacobsthal.interval_saving')
    $contents.Add('#print axioms Jacobsthal.h2')
    $contents.Add('#print axioms Jacobsthal.superlog')
    $contents.Add('#print axioms Jacobsthal.interval_saving')
    $contents.Add('#print axioms Jacobsthal.jacobsthal_eq_sup')
}
$markers = foreach ($section in $sections.GetEnumerator()) {
    [pscustomobject]@{ Name = $section.Key; Offset = $section.Value + $imports.Count + 1 }
}
Push-Location $BuildRoot
try {
    $packages = Get-ChildItem "$project\.lake\packages" -Directory
    $env:LEAN_PATH = (@($cache, "$project\.lake\build\lib\lean") +
        @($packages | ForEach-Object { "$($_.FullName)\.lake\build\lib\lean" })) -join ';'
    $OutputEncoding = [Text.UTF8Encoding]::new($false)
    ((@($imports) + @($contents)) -join "`n") |
        & $compiler -j1 -M8192 -DautoImplicit=false -DrelaxedAutoImplicit=false `
            -DwarningAsError=true --tstack=65536 --stdin |
        ForEach-Object {
            if ($_ -match '^<stdin>:(\d+)(:.*)$') {
                $position = [int]$Matches[1]
                $message = $Matches[2]
                $marker = $markers | Where-Object Offset -lt $position | Select-Object -Last 1
                if ($marker) { "$($marker.Name).lean:$($position - $marker.Offset)$message" } else { $_ }
            } else { $_ }
        } | Tee-Object -FilePath (Join-Path $cache $(if ($All) { 'joined.log' } else { 'draft.log' }))
    if ($LASTEXITCODE -ne 0) { throw 'Draft check failed' }
    if ($All) { Write-Output "Checked $($modules.Count) sources together with no local imports" }
} finally {
    $env:LEAN_PATH = $originalPath
    $OutputEncoding = $originalEncoding
    Pop-Location
}
