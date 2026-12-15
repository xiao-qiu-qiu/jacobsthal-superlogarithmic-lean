import JacobsthalH2
import JacobsthalBuchstab
import JacobsthalCompletion
import JacobsthalInterpolation
import JacobsthalList
import JacobsthalReturn
import JacobsthalBoundary
import JacobsthalRectangle
import JacobsthalScheduled
import JacobsthalBalance
import JacobsthalFar
import JacobsthalPathLaw
import JacobsthalPanelChoice
import JacobsthalDenominator
import JacobsthalPanelGain
import JacobsthalSignalPaths
import JacobsthalSamplePaths
import JacobsthalCurvePaths
import JacobsthalLinePaths
import JacobsthalSpaced
import JacobsthalCenterPaths
import JacobsthalCommonPaths
import JacobsthalRho
import JacobsthalConcrete
import JacobsthalLocalPrime
import JacobsthalPageTarget
import JacobsthalZeroMass
import JacobsthalCoefficient
import JacobsthalBlockCount
import JacobsthalPsiAP
import JacobsthalSlope
import JacobsthalWeighted
import JacobsthalEdges
import JacobsthalBonferroniError
import JacobsthalIntersectionSize
import JacobsthalFiberTarget
import JacobsthalRoughTarget
import JacobsthalHyperInterval
import JacobsthalTotalTarget
import JacobsthalUnconditional
import EffectiveAll
import EffectiveNumeral

open Lean

run_cmd do
  let environment ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut expected : Std.HashSet String := {}
  let path ← IO.FS.realPath (← getFileName)
  let some root := path.parent | throwError "Cannot locate the proof directory"
  for entry in ← root.readDir do
    let file := entry.fileName
    if (file.startsWith "Jacobsthal" || file.startsWith "Effective") &&
        file.endsWith ".lean" && file != "JacobsthalAudit.lean" then
      expected := expected.insert (file.dropEnd 5).toString
  if expected.isEmpty then throwError "No local proof sources found"
  let mut modules : Nat := 0
  let mut total : Nat := 0
  for mod in environment.header.moduleNames, contents in environment.header.moduleData do
    if mod.toString != "Mathlib.NumberTheory.SiegelsLemma" &&
        (mod.toString.toLower.contains "siegel" || mod.toString.toLower.contains "walfisz") then
      throwError "Excluded module in environment: {mod}"
    unless mod.toString.startsWith "Jacobsthal" || mod.toString.startsWith "Effective" do continue
    unless expected.contains mod.toString do throwError "Missing source for {mod}"
    expected := expected.erase mod.toString
    modules := modules + 1
    let mut count : Nat := 0
    for info in contents.constants do
      if let .axiomInfo _ := info then throwError "New postulate: {info.name}"
      unless info.isTheorem do continue
      for dependency in ← collectAxioms info.name do
        unless allowed.contains dependency do
          throwError "{info.name} uses an unexpected postulate: {dependency}"
      count := count + 1
    logInfo m!"{mod}: {count} theorem declarations"
    total := total + count
  unless expected.isEmpty do throwError "Unaudited modules: {expected.toList}"
  logInfo m!"Audit passed: {modules} modules, {total} theorem declarations (including generated lemmas)"

private def auditProof (root : Name) (label : String) (extra : Array Name) : Elab.Command.CommandElabM Unit := do
  let environment ← getEnv
  let kernel := environment.checked.get
  let mut parent : Std.HashMap Name Name := {}
  parent := parent.insert root root
  let mut pending := #[root]
  let mut cursor := 0
  let mut sources : Std.HashSet Name := {}
  let mut usedAxioms : Std.HashSet Name := {}
  while cursor < pending.size do
    let name := pending[cursor]!
    cursor := cursor + 1
    let some info := kernel.find? name | throwError "Missing declaration: {name}"
    let text := name.toString.toLower
    if text.contains "siegel" || text.contains "walfisz" || text.contains "sorryax" ||
        text.contains ".page_theorem" || text.contains ".page_zerofree_region_primitivecharacter" ||
        text.contains ".page_lower_bound_of_no_zero" || text.contains ".estermann_" then
      throwError "Forbidden dependency: {name}"
    if name == ``Jacobsthal.Obstruction || name == ``Jacobsthal.Exceptional then
      throwError "Sequence-only input in fixed-parameter proof: {name}"
    if let .axiomInfo _ := info then
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains name do
        throwError "Unexpected postulate: {name}"
      usedAxioms := usedAxioms.insert name
    if let some idx := environment.getModuleIdxFor? name then
      let source := environment.header.moduleNames[idx.toNat]!
      if source.toString.toLower.contains "siegel" || source.toString.toLower.contains "walfisz" then
        throwError "Excluded source in proof: {source}, {name}"
      sources := sources.insert source
    for dep in info.getUsedConstantsAsSet do
      unless parent.contains dep do
        parent := parent.insert dep name
        pending := pending.push dep
  let common := #[``Jacobsthal.Page.Selection.explicit_gap, ``Jacobsthal.Effective.zero_gap,
      ``Jacobsthal.Effective.zero_gap_log, ``Jacobsthal.Effective.square_weight,
      ``Jacobsthal.Effective.window_of_start,
      ``Jacobsthal.Effective.cutoffs_exist, ``Jacobsthal.Effective.Cutoffs.controlled,
      ``Jacobsthal.Effective.Window.fixed_scale, ``Jacobsthal.Effective.Window.fixed_root,
      ``Jacobsthal.Page.Family.separation_at, ``Jacobsthal.fiber_sieve_at,
      ``Jacobsthal.Return.Schedule.ceiling_bound,
      ``Jacobsthal.Signed.Boundary.Inputs.stopped_three,
      ``Jacobsthal.Signed.Boundary.Data.natural_inputs,
      ``Jacobsthal.Signed.Boundary.slab_rate,
      ``Jacobsthal.Signed.Boundary.Inputs.panel_additive,
      ``Jacobsthal.Signed.Boundary.Inputs.route_absolute,
      ``Jacobsthal.Signed.Boundary.synchronize_explicit,
      ``Jacobsthal.Signed.Boundary.interior_explicit,
      ``Jacobsthal.Effective.Recipe.depth_eq,
      ``Jacobsthal.Page.rational_families, ``Jacobsthal.Page.Selection.narrow,
      ``Jacobsthal.Page.Family.profile_unique, ``Jacobsthal.Page.Family.uniform_estimates,
      ``Jacobsthal.Signed.Boundary.fixed_center, ``Jacobsthal.Page.Family.fixed_layer,
      ``Jacobsthal.Page.Family.fixed_end, ``Jacobsthal.Page.Family.separation,
      ``Jacobsthal.Effective.compact_lower, ``Jacobsthal.Effective.series_at_one,
      ``Jacobsthal.Effective.kernel_remainder, ``Jacobsthal.Effective.kernelError_mono,
      ``Jacobsthal.Effective.kernelError_bounds,
      ``Jacobsthal.Effective.convolution_lower, ``Jacobsthal.Effective.gap_of_lower,
      ``H2ANT.DirichletLFunctions.norm_deriv_LFunction_near_one_explicit,
      ``H2ANT.DirichletLFunctions.zeroFreeRegion,
      ``H2ANT.DirichletLFunctions.landau_two_characters,
      ``H2ANT.PrimeDistribution.nonprincipal_psi_sqrtLog_explicit,
      ``H2ANT.PrimeDistribution.principal_psi_sub_linear_uniform_exp,
      ``H2ANT.PrimeDistribution.abs_theta_sub_id_le_exp]
  for name in common ++ extra do
    unless parent.contains name do throwError "Missing proof dependency: {name}"
    let mut chain := [name.toString]
    let mut step := name
    while step != root do
      step := parent[step]!
      chain := step.toString :: chain
    logInfo m!"Required {label} dependency: {name}\n{String.intercalate " -> " chain}"
  unless usedAxioms.size == 3 do throwError "Unexpected postulate count"
  logInfo m!"{label} closure passed: {parent.size} declarations in {sources.size} modules; no excluded inputs"

set_option maxHeartbeats 0 in
run_cmd do
  auditProof ``Jacobsthal.h2 "H2" #[``Jacobsthal.Effective.fixed_parameters]
  auditProof ``Jacobsthal.numeric_intervals "Numeric" #[``Jacobsthal.numeric_bound,
    ``Jacobsthal.Effective.Recipe.denominator_bound, ``Jacobsthal.explicit_rate,
    ``Jacobsthal.effective_from_cutoffs, ``Jacobsthal.finite_upper]

#check Jacobsthal.target_of_inputs
#check Jacobsthal.supremum_of_inputs
#print axioms Jacobsthal.jacobsthal_eq_sup
#print axioms Jacobsthal.target_of_inputs
#print axioms Jacobsthal.Kloosterman.fourth_bound_of_ne_zero
#print axioms Jacobsthal.Completion.deviation_bound
#print axioms Jacobsthal.square_root_sieve
#print axioms Jacobsthal.Obstruction.root_limit
#print axioms Jacobsthal.Buchstab.first_hit
#print axioms Jacobsthal.Obstruction.scarce
#check Jacobsthal.Signed.Node.discrete_moment
#check Jacobsthal.Signed.Node.Estimates.first_return
#check Jacobsthal.Signed.Boundary.Inputs.lower
#print axioms Jacobsthal.Signed.Node.discrete_moment
#print axioms Jacobsthal.Signed.Node.Estimates.first_return
#print axioms Jacobsthal.Signed.Node.Envelope.scheduled
#print axioms Jacobsthal.Signed.Boundary.Inputs.lower
#print axioms Jacobsthal.Rectangle.integer_rectangle
#check Jacobsthal.Signed.Boundary.Inputs.uniform_first_return
#print axioms Jacobsthal.Signed.diff_transfer
#print axioms Jacobsthal.Signed.Boundary.Inputs.uniform_first_return
#check Jacobsthal.Signed.Boundary.Data.first_return
#print axioms Jacobsthal.Signed.Boundary.Data.first_return
#check Jacobsthal.Signed.Boundary.far_normalized
#check Jacobsthal.Signed.Boundary.Inputs.first_band
#print axioms Jacobsthal.Signed.Boundary.far_normalized
#print axioms Jacobsthal.Signed.Boundary.data_of_product
#print axioms Jacobsthal.Signed.Boundary.Inputs.first_band
#check Jacobsthal.Signed.Boundary.Inputs.obstruction_mean
#check Jacobsthal.Signed.Boundary.Inputs.obstruction_tail
#print axioms Jacobsthal.Signed.bandMass_limit
#print axioms Jacobsthal.Signed.Boundary.first_atoms
#print axioms Jacobsthal.Signed.Boundary.Inputs.obstruction_mean
#print axioms Jacobsthal.Signed.Boundary.Inputs.obstruction_tail
#check Jacobsthal.Signed.Boundary.Data.fixed_rounds
#print axioms Jacobsthal.Signed.Boundary.Data.fixed_rounds
#check Jacobsthal.Signed.Boundary.Inputs.stopped_three
#print axioms Jacobsthal.Return.Schedule.ceiling_bound
#print axioms Jacobsthal.Signed.Boundary.Inputs.stopped_three
#check Jacobsthal.Signed.Boundary.Data.growing_rounds
#print axioms Jacobsthal.Signed.Boundary.Data.growing_rounds
#check Jacobsthal.Signed.Boundary.Data.terminal_mean
#print axioms Jacobsthal.Signed.Boundary.Data.terminal_mean
#check Jacobsthal.Signed.Boundary.Data.terminal_tail
#print axioms Jacobsthal.Signed.Boundary.Data.terminal_tail
#check Jacobsthal.Signed.Boundary.Data.path_law
#print axioms Jacobsthal.Signed.Boundary.Data.path_law
#check Jacobsthal.Signed.Boundary.Inputs.panel_choice
#print axioms Jacobsthal.Signed.Boundary.Inputs.panel_choice
#check Jacobsthal.Denominator.choose_denominators
#print axioms Jacobsthal.Denominator.choose_denominators
#check Jacobsthal.Signed.Boundary.Data.profitable_paths
#print axioms Jacobsthal.Signed.Boundary.Data.profitable_paths
#check Jacobsthal.Square.grouped
#print axioms Jacobsthal.Square.square_reference
#print axioms Jacobsthal.Square.square_gain
#print axioms Jacobsthal.Square.grouped
#print axioms Jacobsthal.Square.coefficient_moment
#print axioms Jacobsthal.Square.truncate
#check Jacobsthal.Square.slots
#print axioms Jacobsthal.Square.slots
#check Jacobsthal.Square.truncated_gain
#print axioms Jacobsthal.Square.truncated_gain
#check Jacobsthal.Signed.Boundary.Data.signal_paths
#print axioms Jacobsthal.Signed.Boundary.Data.signal_paths
#print axioms Jacobsthal.Signed.Boundary.denominators_valid
#print axioms Jacobsthal.Cartesian.marginal
#print axioms Jacobsthal.Cartesian.sample_draw
#print axioms Jacobsthal.Cartesian.bin_capacity
#print axioms Jacobsthal.Cartesian.catalog_bound
#print axioms Jacobsthal.Cartesian.successful
#print axioms Jacobsthal.Cartesian.score_blind
#print axioms Jacobsthal.Cartesian.same_record
#check Jacobsthal.Signed.Boundary.Data.sample_paths
#print axioms Jacobsthal.Signed.Boundary.Data.sample_paths
#print axioms Jacobsthal.Spectrum.frequencies
#print axioms Jacobsthal.Spectrum.prime_parseval
#print axioms Jacobsthal.Spectrum.affine_large_sieve
#print axioms Jacobsthal.Signed.Boundary.block_many
#print axioms Jacobsthal.Cartesian.replace_average
#print axioms Jacobsthal.Cartesian.Successful.weighted_length
#check Jacobsthal.Cartesian.Successful.density
#print axioms Jacobsthal.Cartesian.Successful.density
#check Jacobsthal.Signed.Boundary.Data.sparse_paths
#print axioms Jacobsthal.Signed.Boundary.Data.sparse_paths
#print axioms Jacobsthal.Cartesian.pulled_hit
#print axioms Jacobsthal.Interpolation.common_locus
#print axioms Jacobsthal.Cartesian.Packet.reconstruct
#print axioms Jacobsthal.Cartesian.book_cost
#print axioms Jacobsthal.Cartesian.Packet.curve
#print axioms Jacobsthal.Cartesian.collection
#check Jacobsthal.Signed.Boundary.Data.curve_paths
#print axioms Jacobsthal.Signed.Boundary.Data.curve_paths
#print axioms Jacobsthal.Grid.grid_cover
#print axioms Jacobsthal.Grid.grid_pairs
#print axioms Jacobsthal.Grid.resultant_degree
#print axioms Jacobsthal.Grid.resultant_nonzero
#print axioms Jacobsthal.Grid.invariant_line
#print axioms Jacobsthal.Grid.shift_pairs
#print axioms Jacobsthal.Grid.component
#print axioms Jacobsthal.Grid.curve_cover
#print axioms Jacobsthal.Grid.loss_limit
#print axioms Jacobsthal.Grid.spaced_sum
#check Jacobsthal.Signed.Boundary.Data.line_paths
#print axioms Jacobsthal.Signed.Boundary.Data.line_paths
#print axioms Jacobsthal.Grid.reduce_intercept
#print axioms Jacobsthal.Grid.short_vector
#print axioms Jacobsthal.Grid.major_close
#print axioms Jacobsthal.Grid.intercept
#print axioms Jacobsthal.Grid.centers
#print axioms Jacobsthal.Grid.gap_limit
#print axioms Jacobsthal.Grid.span_scale
#check Jacobsthal.Signed.Boundary.Data.center_paths
#print axioms Jacobsthal.Signed.Boundary.Data.center_paths
#print axioms Jacobsthal.Signed.Node.two_slot
#print axioms Jacobsthal.Signed.Boundary.mass_ceiling
#print axioms Jacobsthal.Signed.Boundary.bridge_rate
#print axioms Jacobsthal.Grid.short_collision
#print axioms Jacobsthal.Grid.ambiguous_mass
#print axioms Jacobsthal.Paths.synchronize_flags
#print axioms Jacobsthal.Signed.Boundary.joint_rate
#print axioms Jacobsthal.Signed.Boundary.cover_profitable
#print axioms Jacobsthal.Signed.Boundary.synchronize_rooted
#print axioms Jacobsthal.Signed.Boundary.Data.fixed_routes
#print axioms Jacobsthal.Signed.Boundary.choose_common
#print axioms Jacobsthal.Signed.Boundary.first_mismatch
#check Jacobsthal.Signed.Boundary.Data.common_paths
#print axioms Jacobsthal.Signed.Boundary.Data.common_paths
#print axioms Jacobsthal.Signed.Boundary.visit_step
#print axioms Jacobsthal.Signed.Boundary.skip_bound
#print axioms Jacobsthal.Signed.Boundary.suffix_supply
#print axioms Jacobsthal.Signed.Boundary.touch_supply
#print axioms Jacobsthal.Signed.Boundary.access_rows
#print axioms Jacobsthal.Signed.Boundary.Played.charge
#print axioms Jacobsthal.Signed.Boundary.interior_control
#print axioms Jacobsthal.Signed.Boundary.endpoint_shape
#print axioms Jacobsthal.Signed.Boundary.rho_limit
#check Jacobsthal.Signed.Boundary.Data.endpoint
#print axioms Jacobsthal.Signed.Boundary.Data.endpoint
#check Jacobsthal.Signed.Boundary.Data.target
#print axioms Jacobsthal.Signed.Boundary.Data.target
#print axioms H2ANT.PrimeDistribution.abs_theta_sub_id_le_exp
#print axioms AnalyticNumberTheory.SieveMethods.linearSieve_factorial_error
#print axioms AnalyticNumberTheory.SieveMethods.linearSieve_prime_transition
#print axioms Jacobsthal.Signed.Boundary.Linear.smooth
#print axioms Jacobsthal.Signed.Boundary.Linear.theta_interval
#print axioms Jacobsthal.Signed.Boundary.Linear.strong_product
#print axioms Jacobsthal.Signed.Boundary.Linear.main_estimate
#check Jacobsthal.Signed.Boundary.Linear.concrete
#print axioms Jacobsthal.Signed.Boundary.Linear.concrete
#check Jacobsthal.Signed.Boundary.Linear.endpoint
#print axioms Jacobsthal.Signed.Boundary.Linear.endpoint
#check Jacobsthal.target_of_analytic
#print axioms Jacobsthal.target_of_analytic
#print axioms Jacobsthal.Character.atom_hinge
#print axioms Jacobsthal.Character.Law.credit_pairs
#print axioms Jacobsthal.Character.Law.sample_limit
#print axioms Jacobsthal.EndData.LayerParams.layer_card
#print axioms Jacobsthal.EndData.expansion_of_blocks
#print axioms Jacobsthal.EndData.positive_of_blocks
#print axioms Jacobsthal.EndData.SplitFibers.estimates
#print axioms Jacobsthal.LocalPrimeEstimates.combine
#check Jacobsthal.target_of_local_primes
#print axioms Jacobsthal.target_of_local_primes
#print axioms H2ANT.DirichletLFunctions.landau_two_characters
#print axioms H2ANT.DirichletLFunctions.zeroFreeRegion
#check Jacobsthal.Effective.compact_lower
#check Jacobsthal.Effective.zero_gap_log
#check Jacobsthal.Effective.zero_gap
#print axioms Jacobsthal.Effective.compact_lower
#print axioms Jacobsthal.Effective.zero_gap_log
#print axioms Jacobsthal.Effective.zero_gap
#print axioms Jacobsthal.Page.Selection.explicit_gap
#print axioms Jacobsthal.Page.Family.separation
#check Jacobsthal.Effective.fixed_parameters
#check Jacobsthal.Effective.Recipe.depth_eq
#check Jacobsthal.Effective.cutoffs_exist
#print axioms Jacobsthal.Effective.Recipe.depth_eq
#print axioms Jacobsthal.Effective.fixed_parameters
#check Jacobsthal.Page.Selection.zero_iff
#print axioms Jacobsthal.Page.Selection.zero_iff
#print axioms Jacobsthal.Page.exists_family
#print axioms Jacobsthal.Page.Family.gap
#print axioms Jacobsthal.EndData.plate_error
#print axioms Jacobsthal.Character.Profile.trigger
#print axioms Jacobsthal.Page.Family.intersection_density
#print axioms Jacobsthal.Page.Family.intersection_sign
#check Jacobsthal.Page.Family.character_sum
#print axioms Jacobsthal.Page.Family.character_sum
#print axioms Jacobsthal.Page.zero_mass_block
#print axioms Jacobsthal.Page.intersection_card
#check Jacobsthal.Page.block_truncation
#print axioms Jacobsthal.Page.block_truncation
#check Jacobsthal.target_of_page
#print axioms Jacobsthal.target_of_page
#print axioms H2ANT.PrimeDistribution.nonprincipal_psi_sqrtLog_explicit
#print axioms H2ANT.PrimeDistribution.principal_psi_sub_linear_uniform_exp
#print axioms Jacobsthal.Page.Family.retained
#print axioms Jacobsthal.Page.Family.induced_sum
#print axioms Jacobsthal.Page.Family.psi_estimate
#check Jacobsthal.Page.Family.theta_estimate
#print axioms Jacobsthal.Page.Family.theta_estimate
#print axioms Jacobsthal.Page.exceptional_slope
#print axioms Jacobsthal.Page.window_region
#print axioms Jacobsthal.Page.weighted_block
#print axioms Jacobsthal.Page.prime_weight
#print axioms Jacobsthal.Page.truncated_error
#print axioms Jacobsthal.Page.size_bounds
#print axioms Jacobsthal.Page.Family.weighted_error
#print axioms Jacobsthal.Page.Family.typical
#print axioms Jacobsthal.Page.Family.blocks
#print axioms Jacobsthal.Page.Family.positive_blocks
#check Jacobsthal.Page.Family.expansion
#print axioms Jacobsthal.Page.Family.expansion
#check Jacobsthal.Page.Family.positive_limit
#print axioms Jacobsthal.Page.Family.positive_limit
#check Jacobsthal.target_of_fibers
#print axioms Jacobsthal.target_of_fibers
#print axioms Jacobsthal.Page.FiberPrime.lift_main
#print axioms Jacobsthal.Page.Family.fiber_error
#check Jacobsthal.Page.Family.small_fiber
#print axioms Jacobsthal.Page.Family.small_fiber
#print axioms Jacobsthal.target_of_weights
#print axioms Jacobsthal.Page.parity_sign
#print axioms Jacobsthal.Page.Family.tail_sign
#print axioms Jacobsthal.Page.RoughAt.unique
#print axioms Jacobsthal.Page.Family.rough_nonneg
#check Jacobsthal.Page.Family.rough_two
#print axioms Jacobsthal.Page.Family.rough_two
#check Jacobsthal.target_of_rough
#print axioms Jacobsthal.target_of_rough
#print axioms Jacobsthal.Rectangle.axis_box
#print axioms Jacobsthal.Rectangle.row_sandwich
#print axioms Jacobsthal.Rectangle.hyper_bound
#print axioms Jacobsthal.Rectangle.gap_expansion
#print axioms Jacobsthal.Rectangle.gap_bound
#print axioms Jacobsthal.Rectangle.reach
#check Jacobsthal.Rectangle.Reach.interval
#print axioms Jacobsthal.Rectangle.Reach.interval
#check Jacobsthal.Rectangle.divisor_class
#check Jacobsthal.Rectangle.dense_mass
#check Jacobsthal.Bonferroni.compare_weights
#check Jacobsthal.Page.DenseWindow.sifted_gap
#check Jacobsthal.Page.Family.rough_fiber
#print axioms Jacobsthal.Page.Family.rough_fiber
#check Jacobsthal.Page.Family.rough_of_total
#check Jacobsthal.target_of_total
#print axioms Jacobsthal.target_of_total
#check Jacobsthal.Page.Family.positive_harmonic
#check Jacobsthal.Page.Family.large_bound
#check Jacobsthal.Page.Family.block_total
#check Jacobsthal.Page.Family.total_weight
#check Jacobsthal.Page.Family.total_input
#print axioms Jacobsthal.Page.Family.total_weight
#check Jacobsthal.h2
#check Jacobsthal.superlog
#check Jacobsthal.interval_saving
#print axioms Jacobsthal.h2
#print axioms Jacobsthal.superlog
#print axioms Jacobsthal.interval_saving
#check Jacobsthal.all_k
#check Jacobsthal.all_intervals
#check Jacobsthal.fixed_rate_all
#print axioms Jacobsthal.finite_upper
#check Jacobsthal.explicit_rate
#print axioms Jacobsthal.explicit_rate
#print axioms Jacobsthal.fixed_rate_all
#print axioms Jacobsthal.all_k
#print axioms Jacobsthal.all_intervals
#check Jacobsthal.numeric_bound
#check Jacobsthal.numeric_intervals
#print axioms Jacobsthal.Effective.Recipe.denominator_bound
#print axioms Jacobsthal.numeric_bound
#print axioms Jacobsthal.numeric_intervals
