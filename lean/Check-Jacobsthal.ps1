param([int]$Jobs = 1)

$ErrorActionPreference = 'Stop'
$project = Join-Path $PSScriptRoot 'goldbach-work\lean'
$version = ((Get-Content -Raw -LiteralPath (Join-Path $project 'lean-toolchain')).Trim() -split ':v')[-1]
$tools = Join-Path $PSScriptRoot ".lean-tools\lean-$version-windows\bin"
$output = Join-Path $PSScriptRoot ("Jacobsthal-H2-" + [guid]::NewGuid().ToString('N'))
$units = @(
    'Base', 'Intervals', 'Scales', 'Costs', 'Savings', 'End', 'Sieve', 'Fibers', 'Root', 'Buchstab',
    'Character', 'Mass', 'Layer', 'Scarcity', 'Analytic', 'Paths', 'Bridge', 'Collision',
    'Return', 'List', 'Interpolation', 'Kloosterman', 'Completion', 'Fourier', 'Rectangle', 'H2',
    'ScaleStep', 'Signed', 'Excursion', 'Word', 'Terminal', 'PointCost', 'Flow', 'Envelope',
    'Kernel', 'Drift', 'Tilt', 'Decay', 'StopCharge', 'Live', 'Endpoint', 'Scheduled',
    'Mertens', 'Resolution', 'Prefix', 'Abel', 'Quadrature', 'Moment', 'BoundaryKernel',
    'BoundaryRow', 'SmallBand', 'Near', 'Range', 'Local', 'Boundary', 'Difference',
    'Flatness', 'Regularity', 'Balance', 'Bonferroni', 'Intersection', 'ProductTail',
    'FrameError', 'FirstBand', 'EnergyFloor', 'BandMass', 'RootMean', 'FirstLaw',
    'ReturnLaw', 'ChildScale', 'LeafFloor', 'Schedule', 'Iterate', 'StopRow', 'StopPath', 'StopMean',
    'StopTail', 'Decode', 'Affine', 'Samples', 'Slice', 'Panel', 'SlabMass', 'Dyadic',
    'PanelChoice', 'PathLaw', 'Trim', 'Radical', 'HarmonicShell', 'DivisorMoment', 'Denominator',
    'PrimeSupply', 'FloorBands', 'Extension', 'PanelScale', 'Gain', 'PanelGain',
    'Orthogonal', 'FiberCount', 'Discrepancy', 'Pairing', 'Square', 'PairCount', 'EulerWeight',
    'OmegaMoment', 'Grouped', 'CoeffMoment', 'MissingPrime', 'Support', 'TailSplit', 'Truncate',
    'Slots', 'Signal', 'SignalPaths', 'Alloc', 'Recolor', 'Marginal', 'Sampling',
    'BinSupply', 'BinScale', 'Packing', 'TupleCost', 'Catalog', 'CatalogBound', 'GroupChoice',
    'Harvest', 'Candidate', 'HitRate', 'Score', 'SampleList', 'Record', 'SamplePaths',
    'Farey', 'Phase', 'ClassEnergy', 'BandCount', 'SampleRow', 'CopyScale', 'Progression',
    'Parseval', 'BandSieve', 'CoreLength', 'RowCost', 'Replace', 'Centered', 'Density',
    'SparsePaths', 'Pullback', 'LineFamily', 'LocusCost', 'Locus', 'StampBounds', 'Stamp',
    'BookCost', 'Curve', 'CurvePaths',
    'GridChange', 'GridMark', 'GridCell', 'GridPairs', 'GridCover', 'Translate',
    'SylvesterDegree', 'SylvesterNonzero', 'GridFactors', 'GridLine', 'GridSplit', 'GridLift',
    'Component', 'Decompose', 'GridScale', 'GridCost', 'GridLoss', 'Spaced', 'LinePaths',
    'Reduced', 'GapScale', 'ShortVector', 'Dominant', 'Intercept', 'CenterPaths',
    'TwoLeaf', 'BridgeScale', 'BridgeMass', 'BridgePair', 'BridgeLaw', 'CenterCollision',
    'Ambiguous', 'BridgeCover', 'History', 'Played', 'Joint', 'UniversalCover', 'Synchronized',
    'Routes', 'LeastCenter', 'FirstMismatch', 'CommonPaths',
    'VisitPotential', 'VisitSum', 'Skip', 'AccessScale', 'Suffix', 'TouchSupply', 'TouchRow',
    'Exposure', 'RootAccess', 'ThinBand', 'Interior', 'SplitBand', 'EndShape', 'Rho',
    'Moduli', 'Far', 'FactorialDecay', 'Linear', 'LinearFTC', 'LinearSmooth', 'EulerBelow',
    'ThetaInterval', 'LogInterval', 'StrongProduct', 'Transition', 'LinearMain', 'Concrete',
    'AtomMoment', 'Hinge', 'CutoffMass', 'LayerSplit', 'Expansion', 'PrimeBlocks',
    'PositiveBlocks', 'AdaptiveFibers', 'LocalPrime', 'Page', 'PageChoice', 'Plate', 'PageProfile',
    'PageTarget', 'Trigger', 'Active', 'ActiveDensity', 'Argument', 'ZeroMass', 'Coefficient',
    'Inactive', 'PlatePoints', 'Congruence', 'BlockCount', 'Retained', 'Induced', 'PsiAverage',
    'Explicit', 'PsiAP', 'Slope', 'PrimeWindow', 'Weighted', 'Edges', 'BonferroniError',
    'IntersectionSize', 'Unweight', 'Span', 'LocalTail', 'BlockModel', 'PageBound', 'PageDecay',
    'SlopeError', 'BlockError', 'Middle', 'Allowance', 'Absorb', 'Buffer', 'Normalize', 'Scaled',
    'MassFormulas', 'FiberTarget', 'FiberCRT', 'FiberDecay', 'FiberUnweight', 'FiberSum',
    'JoinClass', 'FiberWeight', 'FiberLocal', 'FiberError', 'FiberBound', 'FiberBlock',
    'SmallFiber', 'WeightTarget', 'DivisorWeight', 'ParitySign', 'DoubleSign', 'TailSign',
    'RoughWeight', 'RoughPoint', 'RoughTarget', 'Axis', 'ShortAxis', 'AxisBox',
    'Strip', 'StripBudget', 'HyperSplit', 'StripStep', 'StripTotal', 'DivisorSwap', 'AxisClass',
    'HyperClass', 'HyperRange', 'BoxBudget', 'HyperBudget', 'HyperWindow', 'HyperInterval',
    'GcdClass', 'GcdHarmonic', 'DivisorClass', 'TwoClasses', 'DenseTail', 'SieveCompare',
    'DenseMass', 'DenseSize', 'RoughEdges', 'Periodic', 'RoughCongruence', 'RoughZone',
    'DenseFee', 'RoughBijection', 'DenseWindow', 'DenseBoundary', 'RoughSum', 'RoughFiber',
    'TotalTarget', 'Resize', 'SquareCost', 'SplitWeight', 'Separation', 'PositiveClasses',
    'PositiveBands', 'PositiveEstimate', 'SubsetCost', 'LargeCost', 'Twist', 'BigRegion',
    'LargeInterval', 'TwistSieve', 'TwistModel', 'LargeInjection', 'RoughCost', 'TwistBound',
    'LargeUnweight', 'TotalBudget', 'LargeBound', 'BlockTotal', 'Complete', 'Unconditional', 'Audit'
)
$sources = Get-ChildItem -LiteralPath $PSScriptRoot -Filter 'Jacobsthal*.lean' -File
$missing = Compare-Object ($units | ForEach-Object { "Jacobsthal$_" }) $sources.BaseName -CaseSensitive
if ($missing) { throw "Mismatch in Jacobsthal source list: $($missing.InputObject)" }
$seen = [Collections.Generic.HashSet[string]]::new()
foreach ($unit in $units) {
    $name = "Jacobsthal$unit"
    $source = Join-Path $PSScriptRoot "$name.lean"
    foreach ($line in Get-Content -LiteralPath $source -Encoding utf8) {
        if ($line -cmatch '^import (Jacobsthal\w+)' -and -not $seen.Contains($Matches[1])) {
            throw "$($Matches[1]) must precede $name"
        }
    }
    if (-not $seen.Add($name)) { throw "Duplicate $name" }
}
$oldPath = $env:Path
$oldLeanPath = $env:LEAN_PATH
Push-Location -LiteralPath $project
try {
    if (Test-Path -LiteralPath $tools) { $env:Path = "$tools;$oldPath" }
    $packages = Get-ChildItem "$project\.lake\packages" -Directory
    $env:LEAN_PATH = (@($output, "$project\.lake\build\lib\lean") +
        @($packages | ForEach-Object { "$($_.FullName)\.lake\build\lib\lean" })) -join ';'
    New-Item -ItemType Directory -Path $output | Out-Null
    Write-Host "Building in $output"
    & lean --version
    if ($LASTEXITCODE -ne 0) { throw 'Lean not found' }
    & (Join-Path $PSScriptRoot 'Build-JacobsthalSieve.ps1') -Output $output -Compiler 'lean'
    foreach ($unit in $units) {
        $name = "Jacobsthal$unit"
        $source = Join-Path $PSScriptRoot "$name.lean"
        $object = Join-Path $output "$name.olean"
        if (Select-String -LiteralPath $source -Pattern '\b(sorry|admit|axiom|native_decide|implemented_by|extern)\b' -CaseSensitive -Quiet) {
            throw "Review forbidden token in $source"
        }
        Write-Host "Checking $name"
        & lean "-j$Jobs" -M8192 -R $PSScriptRoot -DautoImplicit=false -DrelaxedAutoImplicit=false `
            -DwarningAsError=true --tstack=65536 -o $object $source
        if ($LASTEXITCODE -ne 0) { throw "$name failed with exit code $LASTEXITCODE" }
    }
    Write-Host 'Checked Jacobsthal.h2, Jacobsthal.superlog and Jacobsthal.interval_saving.'
} finally {
    $env:LEAN_PATH = $oldLeanPath
    $env:Path = $oldPath
    Pop-Location
}
