param(
    [Parameter(Mandatory)][string]$BuildDir,
    [Parameter(Mandatory)][string]$Destination,
    [string]$EnvRoot = "$PSScriptRoot/../../env"
)
$ErrorActionPreference = 'Stop'
$out = (Resolve-Path -LiteralPath $BuildDir).Path
$envBase = (Resolve-Path -LiteralPath $EnvRoot).Path
$tools = "$envBase/tools/lean-4.36.0-windows"
$proofHash = ((Get-Content -LiteralPath "$out/proof.sha256" -Raw) -split '\s+')[0]
if ((Get-FileHash "$out/proof.jsonl").Hash -ne $proofHash) { throw 'Export digest changed' }
$replay = [IO.File]::ReadAllText("$out/replay.log")
foreach ($text in 'Independent replay passed.', 'Excluded declarations: 0.', $proofHash) {
    if (!$replay.Contains($text)) { throw "Replay result missing: $text" }
}
$null = New-Item -ItemType Directory -Path $Destination -Force
$dest = (Resolve-Path -LiteralPath $Destination).Path
if (Get-ChildItem -LiteralPath $dest -Force) { throw 'Use an empty release directory' }
$source = [ordered]@{}
$offline = [ordered]@{}
foreach ($name in 'README.md', 'Provenance.md', 'Replay.py', 'Verify-Offline.ps1') {
    $source.Add($name, "$PSScriptRoot/$name")
    $offline.Add($name, "$PSScriptRoot/$name")
}
foreach ($name in 'Check.ps1','Export.ps1','Join.ps1','Prepare.ps1','Pack.ps1','order.txt') {
    $source.Add($name, "$PSScriptRoot/$name")
}
foreach ($name in 'modules.sha256','origins.sha256','lean-toolchain','lake-manifest.json','AnalyticNumberTheory.LICENSE') {
    $source.Add("vendor/$name", "$PSScriptRoot/vendor/$name")
}
foreach ($row in Get-Content -LiteralPath "$PSScriptRoot/vendor/modules.sha256") {
    $hash, $module = $row -split '  '
    $name = "vendor/$($module.Replace('.', '/')).lean"
    if ((Get-FileHash -LiteralPath "$PSScriptRoot/$name").Hash -cne $hash) { throw "Changed dependency: $name" }
    $source.Add($name, "$PSScriptRoot/$name")
}
foreach ($row in Get-Content -LiteralPath "$out/local.sha256") {
    $hash, $module = $row -split '  '
    $name = "src/$module.lean"
    if ((Get-FileHash -LiteralPath "$PSScriptRoot/$name").Hash -cne $hash) { throw "Changed source: $name" }
    $source.Add($name, "$PSScriptRoot/$name")
    if ($module -in 'JacobsthalBase','JacobsthalIntervals','JacobsthalScales','JacobsthalUnconditional',
        'EffectiveAll','EffectiveFixed','EffectiveWindow','EffectiveGap','EffectiveRealGap','EffectiveRecipe',
        'EffectiveRoutes','EffectiveFinite','EffectiveNumeral','EffectiveUniform',
        'EffectiveConvolution','EffectiveKernel','EffectiveKernelDefs','EffectiveAbel','EffectiveSeries',
        'JacobsthalAudit') {
        $offline.Add($name, "$PSScriptRoot/$name")
    }
}
foreach ($name in 'version.log','local.sha256','compiled.sha256','replay.log','closure.tsv','JacobsthalAudit.olean.log') {
    if (Select-String -LiteralPath "$out/$name" -Pattern '[A-Z]:[/\\]|/Users/|/home/' -Quiet) {
        throw "Local path in $name"
    }
    $source.Add("verification/$name", "$out/$name")
    $offline.Add("verification/$name", "$out/$name")
}
if (Test-Path -LiteralPath "$out/joined/map.txt") {
    $source.Add('verification/map.txt', "$out/joined/map.txt")
}
foreach ($name in 'proof.jsonl','proof.sha256') { $offline.Add($name, "$out/$name") }
foreach ($name in 'leanchecker.exe','libLake_shared.dll','libc++.dll','libInit_shared.dll',
    'libleanshared_1.dll','libleanshared_2.dll','libleanshared.dll','zlib1.dll') {
    $offline.Add("bin/$name", "$tools/bin/$name")
}
foreach ($name in 'LICENSE','LICENSES') { $offline.Add("bin/$name", "$tools/$name") }
$offline.Add('vendor/AnalyticNumberTheory.LICENSE', "$PSScriptRoot/vendor/AnalyticNumberTheory.LICENSE")
foreach ($files in @($source, $offline)) {
    $files.Add('vendor/Mathlib.LICENSE', "$envBase/h2-4.36/lean/.lake/packages/mathlib/LICENSE")
}
function Write-Package([string]$label, $files) {
    $file = "$dest/$label.zip"
    $digests = [ordered]@{}
    $zip = [IO.Compression.ZipFile]::Open($file, [IO.Compression.ZipArchiveMode]::Create)
    try {
        foreach ($name in $files.Keys) {
            $path = $files[$name]
            $digests[$name] = (Get-FileHash -LiteralPath $path -Algorithm SHA256).Hash.ToLowerInvariant()
            $null = [IO.Compression.ZipFileExtensions]::CreateEntryFromFile($zip, $path, $name,
                [IO.Compression.CompressionLevel]::Fastest)
        }
        $index = $zip.CreateEntry('SHA256SUMS.txt')
        $writer = [IO.StreamWriter]::new($index.Open(), [Text.UTF8Encoding]::new($false))
        try {
            foreach ($name in $digests.Keys) { $writer.WriteLine("$($digests[$name])  $name") }
        } finally { $writer.Dispose() }
    } finally { $zip.Dispose() }
    $reader = [IO.Compression.ZipFile]::OpenRead($file)
    try {
        if ($reader.Entries.Count -ne ($digests.Count + 1)) { throw 'Unexpected ZIP entry count' }
        foreach ($name in $digests.Keys) {
            $stream = $reader.GetEntry($name).Open()
            try {
                if ((Get-FileHash -InputStream $stream).Hash -ne $digests[$name]) { throw "Damaged entry: $name" }
            } finally { $stream.Dispose() }
        }
    } finally { $reader.Dispose() }
    $outer = (Get-FileHash -LiteralPath $file).Hash.ToLowerInvariant()
    Add-Content "$dest/SHA256SUMS.txt" -Encoding ascii -Value "$outer  $label.zip"
    Write-Host "$label.zip verified: $($digests.Count) files + manifest, SHA256 $outer"
}
Write-Package 'Jacobsthal-H2-effective-source' $source
Write-Package 'Jacobsthal-H2-effective-offline' $offline
