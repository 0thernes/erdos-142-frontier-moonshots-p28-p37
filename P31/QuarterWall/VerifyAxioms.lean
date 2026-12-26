import QuarterWall

/-!
# Complete Axiom Audit (`QuarterWall.VerifyAxioms`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA
Contact: 0_0@0thernes.art · https://github.com/0thernes

Audits EVERY headline theorem across `QuarterWall.Core`, `QuarterWall.ObstructionA`,
`QuarterWall.ObstructionB`, `QuarterWall.ATGBridge`, and `QuarterWall.NonVacuity`.
Every theorem MUST depend strictly on Lean's standard kernel axioms
`[propext, Classical.choice, Quot.sound]` (or a subset thereof), with ZERO `sorryAx`,
ZERO custom axioms, and ZERO `Lean.ofReduceBool` / `Lean.trustCompiler`.
-/

-- QuarterWall.Core
#print axioms QuarterWall.allSubquarter_of_superSubquarter
#print axioms QuarterWall.superSubquarter_of_constantQuarter
#print axioms QuarterWall.superSubquarter_of_logLogPower
#print axioms QuarterWall.allSubquarter_of_logLogPower
#print axioms QuarterWall.profileAllSubNotSuper_satisfies_allSubquarter
#print axioms QuarterWall.profileAllSubNotSuper_fails_superSubquarter
#print axioms QuarterWall.profileSuperHalfNotLogLog_satisfies_superHalf
#print axioms QuarterWall.profileSuperHalfNotLogLog_fails_logLogPower
#print axioms QuarterWall.profileLogLogNotQuarter_satisfies_logLogPower
#print axioms QuarterWall.profileLogLogNotQuarter_fails_constantQuarter
#print axioms QuarterWall.profileLogLogNotQuarter_eventually_strictMono
#print axioms QuarterWall.strict_hierarchy_subquarter_superSubquarter_quarter

-- QuarterWall.ObstructionA
#print axioms QuarterWall.ObstructionA.slope_pos_of_mem
#print axioms QuarterWall.ObstructionA.slope_le_linear_over_log
#print axioms QuarterWall.ObstructionA.slope_ge_lower
#print axioms QuarterWall.ObstructionA.slope_tendsto_zero
#print axioms QuarterWall.ObstructionA.epoch_walk_bound
#print axioms QuarterWall.ObstructionA.epoch_walk_tight
#print axioms QuarterWall.ObstructionA.fixed_c_epoch_exact_exponent
#print axioms QuarterWall.ObstructionA.fixed_c_epoch_ratio_tendsto_atTop
#print axioms QuarterWall.ObstructionA.fixed_c_epoch_strictly_superquadratic
#print axioms QuarterWall.ObstructionA.dynamic_slope_asymptotic
#print axioms QuarterWall.ObstructionA.dynamic_compression_beats_every_polynomial
#print axioms QuarterWall.ObstructionA.prefactor_times_slope_unbounded

-- QuarterWall.ObstructionB
#print axioms QuarterWall.ObstructionB.exists_unique_log_sq_solution
#print axioms QuarterWall.ObstructionB.log_sq_implied_lower_bound
#print axioms QuarterWall.ObstructionB.log_sq_terminal_implies_logLog_inv_sqrt
#print axioms QuarterWall.ObstructionB.log_sq_implied_ratio_tendsto_zero
#print axioms QuarterWall.ObstructionB.log_sq_bohr_obstruction_blocks_quarter_constant
#print axioms QuarterWall.ObstructionB.constantQuarterBound_of_sharpQuarticTerminal
#print axioms QuarterWall.ObstructionB.constantQuarterBound_of_sharpQuarticRuns
#print axioms QuarterWall.ObstructionB.quartic_of_sharpStepBounds
#print axioms QuarterWall.ObstructionB.quartic_of_subcubicRankBounds
#print axioms QuarterWall.ObstructionB.constantQuarterBound_of_sharpStepRuns
#print axioms QuarterWall.ObstructionB.constantQuarterBound_of_subcubicRankRuns
#print axioms QuarterWall.ObstructionB.constantQuarterBound_of_routeB1_or_routeB2

-- QuarterWall.ATGBridge
#print axioms QuarterWall.ATGBridge.matrix_rank_add_le
#print axioms QuarterWall.ATGBridge.matrix_rank_mod_prime_le_rat_rank
#print axioms QuarterWall.ATGBridge.matrix_rank_mod_prime_le_rat_rank_perturbed
#print axioms QuarterWall.ATGBridge.atg_2adic_rank_stability
#print axioms QuarterWall.ATGBridge.atg_composite_decomposition_rank_bound
#print axioms QuarterWall.ATGBridge.mm_flattening_rank_eq_sq
#print axioms QuarterWall.ATGBridge.behrend_coordinate_restriction_diagonal
#print axioms QuarterWall.ATGBridge.exists_atg_lemma43_diagonal_restriction
#print axioms QuarterWall.ATGBridge.atg_behrend_scaling_barrier
#print axioms QuarterWall.ATGBridge.atg_flattening_dominating_invariant_blocked
#print axioms QuarterWall.ATGBridge.atg_subquadratic_invariant_implies_quarter_bound

-- QuarterWall.NonVacuity
#print axioms QuarterWall.NonVacuity.witness_sharpStepBounds
#print axioms QuarterWall.NonVacuity.witness_subcubicRankBounds
#print axioms QuarterWall.NonVacuity.witness_atg_2adic_rank_stability
#print axioms QuarterWall.NonVacuity.adversarial_noneven_perturbation_drops_rank
#print axioms QuarterWall.NonVacuity.adversarial_threeAP_breaks_diagonal_restriction
#print axioms QuarterWall.NonVacuity.witness_flatteningRankInvariant_barrier
