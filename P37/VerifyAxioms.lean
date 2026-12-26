module

public import MORQ71Mathlib

/-!
# Axiom Audit for `MORQ71Mathlib` (`VerifyAxioms.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA

Audits all 46 headline, bridging, census, non-vacuity, and adversarial negative-control
declarations in `MORQ71Mathlib`. Every declaration must depend strictly on a subset of
`[propext, Classical.choice, Quot.sound]`, with ZERO `sorryAx`, ZERO `Lean.ofReduceBool`,
and ZERO custom axioms.
-/

-- Section 1: Basic Combinatorial & Logarithmic Bridges
#print axioms MORQ71.hereditary_I3_lower
#print axioms MORQ71.rothNumberNat_le_logb_I3
#print axioms MORQ71.one_le_logb_I3_div_rothNumberNat
#print axioms MORQ71.two_extremizers_I3_lower
#print axioms MORQ71.two_extremizers_three_halves_I3_lower
#print axioms MORQ71.two_distinct_extremizers_I3_lower
#print axioms MORQ71.rothNumberNat_subadditive
#print axioms MORQ71.rothNumberNat_mul_le
#print axioms MORQ71.rothNumberNat_dyadic_subadditive
#print axioms MORQ71.container_cover_I3_upper
#print axioms MORQ71.container_cover_I3_upper_real
#print axioms MORQ71.container_cover_logb_I3_upper

-- Section 2: Unconditional Quantitative Log-Density-1 Scale Regularity
#print axioms MORQ71.badScale_real_product_bound
#print axioms MORQ71.rothNumberNat_badScale_sqrt_bound
#print axioms MORQ71.rothNumberNat_badScale_density_le
#print axioms MORQ71.rothNumberNat_badScale_density_zero
#print axioms MORQ71.general_rankin_badScale_bound
#print axioms MORQ71.general_rankin_badScale_rate
#print axioms MORQ71.general_rankin_badScale_density_zero
#print axioms MORQ71.badWindowCount_le_mul_badScaleCount
#print axioms MORQ71.rothNumberNat_badWindow_density_zero
#print axioms MORQ71.exists_good_dyadic_window
#print axioms MORQ71.good_window_scale_ratio_le
#print axioms MORQ71.rothNumberNat_tendsto_atTop

-- Section 3: Sharp Every-n MOR Q7.1 Reductions & Container Bridges
#print axioms MORQ71.mor_q71_of_same_scale_containers
#print axioms MORQ71.same_scale_containers_of_coarse_and_regularity
#print axioms MORQ71.mor_q71_of_coarse_containers_and_regularity
#print axioms MORQ71.mor_q71_coarse_container_limit_on_good_scales
#print axioms MORQ71.mor_q71_exists_good_dyadic_subseq_of_coarse_containers
#print axioms MORQ71.uniform_doubling_iterated
#print axioms MORQ71.uniform_doubling_scale_ratio_bound
#print axioms MORQ71.uniform_doubling_worst_case_overhead
#print axioms MORQ71.donahue_160_137_overhead

-- Section 4: Pure-Kernel Exact Finite Census (n = 1..8)
#print axioms MORQ71.I3_eq_countMasks3
#print axioms MORQ71.rothNumberNat_eq_maxMaskCard3
#print axioms MORQ71.M3_eq_countMaxMasks3
#print axioms MORQ71.exact_census_n1_to_8

-- Section 5: Non-Vacuity Witnesses & Adversarial Negative Controls
#print axioms MORQ71.nonvacuity_container_n1
#print axioms MORQ71.nonvacuity_container_n5
#print axioms MORQ71.rigid_dip_n5
#print axioms MORQ71.nonvacuity_two_extremizers_n4
#print axioms MORQ71.nonvacuity_rankin_on_rothNumberNat
#print axioms MORQ71.nonvacuity_uniform_doubling_trivial
#print axioms MORQ71.neg_control_two_extremizers_same_set_fails
#print axioms MORQ71.neg_control_geom_decay_badScale_density_one
#print axioms MORQ71.neg_control_incomplete_cover_fails
