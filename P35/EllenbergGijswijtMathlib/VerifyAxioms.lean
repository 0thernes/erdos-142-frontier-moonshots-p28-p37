import EllenbergGijswijtMathlib.SliceRank
import EllenbergGijswijtMathlib.PolynomialMethod
import EllenbergGijswijtMathlib.AsymptoticBounds
import EllenbergGijswijtMathlib.ATGBridge
import EllenbergGijswijtMathlib.NonVacuity
import EllenbergGijswijtMathlib.AdversarialTests

/-!
# Comprehensive Axiom Audit (`VerifyAxioms.lean`)

Prints `#print axioms` for every headline theorem across `SliceRank`, `PolynomialMethod`,
`AsymptoticBounds`, `ATGBridge`, `NonVacuity`, and `AdversarialTests`.
All audited declarations must depend strictly on Lean's standard foundations
`[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`,
zero custom axioms).
-/

-- 1. SliceRank & Tao's Diagonal Slice-Rank Lemma
#print axioms EllenbergGijswijt.hasSliceRankLe_iff_exists_hasSliceDecomp
#print axioms EllenbergGijswijt.sliceRank_add_le
#print axioms EllenbergGijswijt.sliceRank_perturb_bounds
#print axioms EllenbergGijswijt.sliceRank_restrict_le
#print axioms EllenbergGijswijt.sliceRank_diag_eq_card

-- 2. Ellenberg–Gijswijt / Tao Polynomial Method
#print axioms EllenbergGijswijt.isThreeAPFree_iff_threeAPFree
#print axioms EllenbergGijswijt.isCapSet_iff_isThreeAPFree
#print axioms EllenbergGijswijt.isCapSet_iff_threeAPFree
#print axioms EllenbergGijswijt.capSetMvPolynomial_eq_egMvPolynomial
#print axioms EllenbergGijswijt.eval_egMvPolynomial
#print axioms EllenbergGijswijt.egTensor_eq_indicator
#print axioms EllenbergGijswijt.sliceRank_egTensor_le
#print axioms EllenbergGijswijt.card_le_three_mul_monomialCount
#print axioms EllenbergGijswijt.addRothNumber_univ_le_three_mul_monomialCount
#print axioms EllenbergGijswijt.capset_card_le_three_mul_monomialCount

-- 3. Asymptotic Chernoff & Cap-Set Bounds (Theorems A, B, C, D)
#print axioms EllenbergGijswijt.monomialCount_le_real
#print axioms EllenbergGijswijt.capset_upper_275510462
#print axioms EllenbergGijswijt.capset_upper_2755105
#print axioms EllenbergGijswijt.capset_upper_three_mul_2756
#print axioms EllenbergGijswijt.capset_le_2756_of_ge
#print axioms EllenbergGijswijt.capset_eventually_le_2756
#print axioms EllenbergGijswijt.capset_eventually_le_2756_atTop
#print axioms EllenbergGijswijt.addRothNumber_capset_isLittleO_2756
#print axioms EllenbergGijswijt.threeAPFree_general_prime_exp_saving
#print axioms EllenbergGijswijt.addRothNumber_general_prime_exp_saving

-- 4. OpenAI ATG Lemma 4.3 & Perturbation Bridge
#print axioms EllenbergGijswijt.triangleTensor_eq_kron_prod
#print axioms EllenbergGijswijt.atg_behrend_3ap_indicator_restriction
#print axioms EllenbergGijswijt.atg_lemma_4_3_collapsed_diag_restriction
#print axioms EllenbergGijswijt.atg_lemma_4_3_card_le_sliceRank
#print axioms EllenbergGijswijt.atg_lemma_4_3_product_diag_restriction
#print axioms EllenbergGijswijt.atg_behrend_prod_lower_bound
#print axioms EllenbergGijswijt.atg_rothNumberNat_lower_bound
#print axioms EllenbergGijswijt.atg_rank_perturbation_stability
#print axioms EllenbergGijswijt.atg_behrend_perturbed_lower_bound
#print axioms EllenbergGijswijt.atg_rothNumberNat_perturbed_lower_bound

-- 5. Non-Vacuity & Adversarial Controls
#print axioms EllenbergGijswijt.capSet_small_nonvacuity
#print axioms EllenbergGijswijt.atg_nonvacuity_M5
#print axioms EllenbergGijswijt.addRothNumber_capset_one_eq_two
#print axioms EllenbergGijswijt.atg_collapsed_not_diagonal_on_3ap
#print axioms EllenbergGijswijt.sliceRank_diag_strictly_lt_when_zero_weight
#print axioms EllenbergGijswijt.sliceRank_perturbation_tight
#print axioms EllenbergGijswijt.generating_func_strictly_above_2755
