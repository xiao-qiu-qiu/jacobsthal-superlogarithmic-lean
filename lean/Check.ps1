param(
    [Parameter(Mandatory)][string]$BuildDir,
    [string]$EnvRoot = "$PSScriptRoot/../../env",
    [switch]$DependenciesOnly,
    [switch]$Resume,
    [switch]$Join,
    [int]$Size = 40
)
$ErrorActionPreference = 'Stop'
$src = "$PSScriptRoot/src"
$vendor = "$PSScriptRoot/vendor"
$bin = (Resolve-Path "$EnvRoot/tools/lean-4.36.0-windows/bin").Path
$project = (Resolve-Path "$EnvRoot/h2-4.36/lean").Path
foreach ($pin in 'lean-toolchain','lake-manifest.json') {
    if ((Get-FileHash "$project/$pin").Hash -ne (Get-FileHash "$vendor/$pin").Hash) { throw "Version mismatch: $pin" }
}
$libs = Get-ChildItem "$project/.lake/packages" -Directory | ForEach-Object { "$($_.FullName)/.lake/build/lib/lean" }
$null = New-Item -ItemType Directory -Path $BuildDir -Force
$out = (Resolve-Path -LiteralPath $BuildDir).Path
if (!$Resume -and (Get-ChildItem -LiteralPath $out -Force)) { throw 'Please give an empty build directory' }
$plan = [ordered]@{}
foreach ($row in Get-Content -LiteralPath "$vendor/modules.sha256") {
    $hash, $name = $row -split '  '
    $plan.Add($name, $hash)
}
$external = $plan.Count
if (!$DependenciesOnly) {
    if ($Join) {
        $src = "$out/joined"
        & "$PSScriptRoot/Join.ps1" -OutputDir $src -Size $Size
        $units = @(Get-Content -LiteralPath "$src/units.txt")
    } else {
        $units = @(Get-Content -LiteralPath "$PSScriptRoot/order.txt")
    }
    if (Compare-Object $units (Get-ChildItem "$src/*.lean").BaseName -CaseSensitive) { throw 'Local source list mismatch' }
    foreach ($name in $units) {
        $file = "$src/$name.lean"
        if (Select-String -LiteralPath $file -Pattern '\b(sorry|admit|axiom|native_decide|implemented_by|extern|siegel_zero_bound|siegel_theorem)\b' -CaseSensitive -Quiet) {
            throw "Forbidden declaration or tactic: $name"
        }
        $plan.Add($name, (Get-FileHash $file).Hash)
    }
}
$old = $env:LEAN_PATH
$oldThreads = $env:LEAN_NUM_THREADS
$done = [Collections.Generic.List[string]]::new()
$prior = @()
if ($Resume) { $prior = @(Get-Content -LiteralPath "$out/compiled.sha256") }
$mutex = [Threading.Mutex]::new($false, 'Local\JacobsthalEffectiveLean')
try {
    $env:LEAN_PATH = (@($out) + $libs) -join ';'
    $env:LEAN_NUM_THREADS = '1'
    $version = & "$bin/lean.exe" --version
    if ($LASTEXITCODE -or $version -notmatch 'version 4\.36\.0,') { throw "Unsupported Lean: $version" }
    $version | Tee-Object -FilePath "$out/version.log"
    foreach ($name in $plan.Keys) {
        $prefix = $name.Replace('.', '/')
        $localUnit = $done.Count -ge $external
        $root = if ($localUnit) { $src } else { $vendor }
        $file = "$root/$prefix.lean"
        $object = "$out/$prefix.olean"
        $hash = (Get-FileHash -LiteralPath $file).Hash
        if ($hash -cne $plan[$name]) { throw "Source changed: $name" }
        if ($done.Count -lt $prior.Count) {
            $record = "$name $hash $((Get-FileHash -LiteralPath $object).Hash)"
            if ($record -cne $prior[$done.Count]) { throw "Build prefix changed at $name" }
            $done.Add($record)
            continue
        }
        $null = New-Item -ItemType Directory -Path (Split-Path -Parent $object) -Force
        $limits = if ($name.EndsWith('.SelbergDenominatorFinite')) {
            '-M12288', '--tstack=262144'
        } else {
            '-M8192', '--tstack=65536'
        }
        $strict = if ($localUnit) { '-DwarningAsError=true' } else { '-DwarningAsError=false' }
        try { $locked = $mutex.WaitOne() } catch [Threading.AbandonedMutexException] { $locked = $true }
        try {
            Write-Host "[$($done.Count + 1)/$($plan.Count)] $name"
            [IO.File]::WriteAllText("$object.log", '')
            & "$bin/lean.exe" -j1 @limits -R $root -DautoImplicit=false -DrelaxedAutoImplicit=false $strict -o $object $file |
                Tee-Object -FilePath "$object.log" | Select-String 'error:|error\('
            if ($LASTEXITCODE) { throw "Failed $name" }
        } finally {
            if ($locked) { $mutex.ReleaseMutex() }
        }
        if ((Get-FileHash -LiteralPath $file).Hash -cne $hash) { throw "Source changed during build: $name" }
        $record = "$name $hash $((Get-FileHash -LiteralPath $object).Hash)"
        $done.Add($record)
        Add-Content -LiteralPath "$out/compiled.sha256" -Value $record -Encoding ascii
    }
    Write-Host "Verified $($done.Count) modules"
} finally {
    $env:LEAN_PATH = $old
    $env:LEAN_NUM_THREADS = $oldThreads
    $mutex.Dispose()
}
