param(
    [Parameter(Mandatory)][string]$BuildDir,
    [string]$EnvRoot = "$PSScriptRoot/../../env"
)
$ErrorActionPreference = 'Stop'
$out = (Resolve-Path -LiteralPath $BuildDir).Path
$bin = (Resolve-Path "$EnvRoot/tools/lean-4.36.0-windows/bin").Path
$project = (Resolve-Path "$EnvRoot/h2-4.36/lean").Path
$libs = Get-ChildItem "$project/.lake/packages" -Directory | ForEach-Object { "$($_.FullName)/.lake/build/lib/lean" }
$vendor = "$PSScriptRoot/vendor"
foreach ($pin in 'lean-toolchain','lake-manifest.json') {
    if ((Get-FileHash "$project/$pin").Hash -ne (Get-FileHash "$vendor/$pin").Hash) { throw "Version mismatch: $pin" }
}
$expected = [ordered]@{}
foreach ($row in Get-Content -LiteralPath "$vendor/modules.sha256") {
    $hash, $name = $row -split '  '
    $file = "$vendor/" + $name.Replace('.', '/') + '.lean'
    if ((Get-FileHash -LiteralPath $file).Hash -cne $hash) { throw "Vendor change: $name" }
    $expected.Add($name, $hash)
}
$sources = Get-Content -LiteralPath "$PSScriptRoot/order.txt"
if (Compare-Object $sources (Get-ChildItem "$PSScriptRoot/src/*.lean").BaseName -CaseSensitive) { throw 'Local source list mismatch' }
$localManifest = foreach ($name in $sources) {
    "$((Get-FileHash -LiteralPath "$PSScriptRoot/src/$name.lean").Hash)  $name"
}
if (Test-Path -LiteralPath "$out/joined/units.txt") {
    $previous = Get-Content -LiteralPath "$out/joined/sources.sha256"
    if (($localManifest -join "`n") -cne ($previous -join "`n")) { throw 'Local source group has changed' }
    foreach ($name in Get-Content -LiteralPath "$out/joined/units.txt") {
        $expected.Add($name, (Get-FileHash -LiteralPath "$out/joined/$name.lean").Hash)
    }
} else {
    foreach ($row in $localManifest) {
        $hash, $name = $row -split '  '
        $expected.Add($name, $hash)
    }
}
$records = @(Get-Content -LiteralPath "$out/compiled.sha256")
if ($records.Count -ne $expected.Count) { throw 'Incomplete build' }
$number = 0
foreach ($name in $expected.Keys) {
    $object = "$out/" + $name.Replace('.', '/') + '.olean'
    if ($records[$number] -cne "$name $($expected[$name]) $((Get-FileHash -LiteralPath $object).Hash)") {
        throw "Build record mismatch: $name"
    }
    $number++
}
$audit = [IO.File]::ReadAllText("$out/JacobsthalAudit.olean.log")
foreach ($marker in 'H2 closure passed:', 'Numeric closure passed:', 'Audit passed:', "'Jacobsthal.h2' depends on axioms: [propext, Classical.choice, Quot.sound]",
    "'Jacobsthal.all_intervals' depends on axioms: [propext, Classical.choice, Quot.sound]",
    "'Jacobsthal.numeric_intervals' depends on axioms: [propext, Classical.choice, Quot.sound]") {
    if (!$audit.Contains($marker)) { throw "Missing audit result: $marker" }
}
$localManifest | Set-Content -LiteralPath "$out/local.sha256" -Encoding ascii
$old = $env:LEAN_PATH
$oldThreads = $env:LEAN_NUM_THREADS
$mutex = [Threading.Mutex]::new($false, 'Local\JacobsthalEffectiveLean')
try {
    $env:LEAN_PATH = (@($out) + $libs) -join ';'
    $env:LEAN_NUM_THREADS = '1'
    try { $locked = $mutex.WaitOne() } catch [Threading.AbandonedMutexException] { $locked = $true }
    $options = @()
    if (!(Test-Path -LiteralPath "$out/proof.jsonl")) {
        $options = @('--export', "$bin/leanexport.exe")
    } elseif (!(Test-Path -LiteralPath "$out/proof.sha256")) {
        throw 'Unverified export already present. Use a new output directory.'
    }
    & python -B "$PSScriptRoot/Replay.py" "$out/proof.jsonl" @options --checker "$bin/leanchecker.exe" --inventory "$out/closure.tsv" 2>&1 |
        Tee-Object -FilePath "$out/replay.log"
    if ($LASTEXITCODE) { throw "Export/replay failed: $LASTEXITCODE" }
} finally {
    if ($locked) { $mutex.ReleaseMutex() }
    $mutex.Dispose()
    $env:LEAN_PATH = $old
    $env:LEAN_NUM_THREADS = $oldThreads
}
