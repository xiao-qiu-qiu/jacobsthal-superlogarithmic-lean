param(
    [Parameter(Mandatory)][string]$OutputDir,
    [int]$Size = 40,
    [string]$Through = 'JacobsthalAudit',
    [switch]$Dev
)
$ErrorActionPreference = 'Stop'
$src = "$PSScriptRoot/src"
$pieces = @(Get-Content -LiteralPath "$PSScriptRoot/order.txt")
$last = [Array]::IndexOf($pieces, $Through)
if ($last -lt 0 -or $Size -lt 1) { throw "Invalid grouping request: $Through, $Size" }
if ($Through -eq 'JacobsthalAudit' -and (Compare-Object $pieces (Get-ChildItem "$src/*.lean").BaseName -CaseSensitive)) {
    throw 'Source list mismatch'
}
$null = New-Item -ItemType Directory -Path $OutputDir -Force
$gen = (Resolve-Path -LiteralPath $OutputDir).Path
$owners = @{}
$groups = [ordered]@{}
$active = ''
$count = 0
$manifest = [Collections.Generic.List[string]]::new()
$offsets = [Collections.Generic.List[string]]::new()
foreach ($piece in $pieces[0..$last]) {
    if ($Dev -and $piece.StartsWith('Effective') -and $piece -ne 'EffectiveAll') { continue }
    if ($piece -eq 'JacobsthalAudit') {
        $active = $piece
    } elseif (!$active -or $groups[$active].Count -ge $Size) {
        $count++
        $active = 'EffectivePart{0:D2}' -f $count
    }
    if (!$groups.Contains($active)) { $groups.Add($active, [Collections.Generic.List[string]]::new()) }
    $groups[$active].Add($piece)
    $owners.Add($piece, $active)
}
$seen = [Collections.Generic.HashSet[string]]::new()
foreach ($name in $groups.Keys) {
    $imports = [Collections.Generic.HashSet[string]]::new()
    $body = [Collections.Generic.List[string]]::new()
    $starts = [ordered]@{}
    foreach ($piece in $groups[$name]) {
        $file = "$src/$piece.lean"
        $hash = (Get-FileHash -LiteralPath $file).Hash
        $manifest.Add("$hash  $piece")
        $lines = [IO.File]::ReadAllLines($file)
        if ($lines -cmatch '\b(sorry|admit|axiom|native_decide|implemented_by|extern|siegel_zero_bound|siegel_theorem)\b') {
            throw "Forbidden token: $piece"
        }
        $body.Add('section')
        $starts.Add($piece, $body.Count)
        foreach ($line in $lines) {
            if ($line -match '^import ([A-Za-z0-9_.]+)\s*$') {
                $dep = $Matches[1]
                if ($owners.ContainsKey($dep)) {
                    if (!$seen.Contains($dep)) { throw "$dep must precede $piece" }
                    $dep = $owners[$dep]
                } elseif ($dep.StartsWith('Jacobsthal') -or (!$Dev -and $dep.StartsWith('Effective'))) {
                    throw "Unknown dependency $dep"
                }
                if ($dep -ne $name) { [void]$imports.Add("import $dep") }
                $body.Add('')
            } else {
                $body.Add($line)
            }
        }
        $depth = ($lines -cmatch '^(?:(?:noncomputable )?section(?:$| )|namespace )').Count -
            ($lines -cmatch '^end(?: |$)').Count
        if ($depth -lt 0 -or $depth -gt 1) { throw "Unexpected scope depth: $piece" }
        if ($depth -eq 1) { $body.Add('end') }
        $body.Add('end')
        if (!$seen.Add($piece)) { throw "Repeated source $piece" }
    }
    $text = (@($imports) + @($body)) -join "`n"
    [IO.File]::WriteAllText("$gen/$name.lean", $text + "`n")
    foreach ($piece in $starts.Keys) { $offsets.Add("$name $($imports.Count + $starts[$piece]) $piece") }
}
$offsets | Set-Content "$gen/map.txt" -Encoding ascii
$manifest | Set-Content "$gen/sources.sha256" -Encoding ascii
$groups.Keys | Set-Content "$gen/units.txt" -Encoding ascii
Write-Host "$($seen.Count) sources in $($groups.Count) groups"
