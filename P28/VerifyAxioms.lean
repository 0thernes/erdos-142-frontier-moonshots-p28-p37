import LasserreMaskInstantiation

/-!
# Strict Kernel Axiom Audit (`VerifyAxioms.lean`)

Verifies that every headline theorem in `LasserreMaskInstantiation` (as well as the verbatim
upstream theorems `LasserreMask.feasible_of_expansion` and `LasserreMask.order_three`)
depends strictly on `[propext, Classical.choice, Quot.sound]`, with zero `sorryAx`,
zero `Lean.ofReduceBool` (`native_decide`), and zero custom axioms.
-/

#print axioms LasserreMaskInstantiation.expectAll_prod_fProfile_rat
#print axioms LasserreMaskInstantiation.panelTerm_rat
#print axioms LasserreMaskInstantiation.parsevalEnergy_rat
#print axioms LasserreMaskInstantiation.panel_genuine_energies
#print axioms LasserreMaskInstantiation.buildGenuineExpansion
#print axioms LasserreMaskInstantiation.lasserreMask_expansion_all_orders
#print axioms LasserreMaskInstantiation.lasserreMask_order_three_instantiated
#print axioms LasserreMaskInstantiation.expansion_nontrivial_errors
#print axioms LasserreMask.feasible_of_expansion
#print axioms LasserreMask.order_three
