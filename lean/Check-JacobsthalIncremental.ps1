param([Parameter(Mandatory)][string[]]$Units)

$ErrorActionPreference = 'Stop'
$project = Join-Path $PSScriptRoot 'goldbach-work\lean'
$version = ((Get-Content -Raw -LiteralPath (Join-Path $project 'lean-toolchain')).Trim() -split ':v')[-1]
$compiler = Join-Path $PSScriptRoot ".lean-tools\lean-$version-windows\bin\lean.exe"
$output = Join-Path $PSScriptRoot 'checked'
$oldLeanPath = $env:LEAN_PATH
Push-Location $PSScriptRoot
try {
    $packages = Get-ChildItem "$project\.lake\packages" -Directory
    $env:LEAN_PATH = (@($output, "$project\.lake\build\lib\lean") +
        @($packages | ForEach-Object { "$($_.FullName)\.lake\build\lib\lean" })) -join ';'
    & (Join-Path $PSScriptRoot 'Build-JacobsthalSieve.ps1') -Output $output -Compiler $compiler
    foreach ($unit in $Units) {
        if ($unit -cnotmatch '^[A-Za-z0-9]+$') { throw 'Invalid module name' }
        $name = "Jacobsthal$unit"
        $source = "$name.lean"
        if (Select-String -LiteralPath $source -Pattern '\b(sorry|admit|axiom|native_decide|implemented_by|extern)\b' -CaseSensitive -Quiet) {
            throw "Review forbidden token in $source"
        }
        Write-Host "Checking $name"
        & $compiler -j1 -M8192 -R . -DautoImplicit=false -DrelaxedAutoImplicit=false `
            -DwarningAsError=true --tstack=65536 -o "$output\$name.olean" $source |
            Tee-Object -FilePath "$output\$name.log" |
            Where-Object { $unit -ne 'Audit' -or $_ -match 'error[:(]|Audit passed' }
        if ($LASTEXITCODE -ne 0) { throw "$name failed" }
    }
} finally {
    $env:LEAN_PATH = $oldLeanPath
    Pop-Location
}
