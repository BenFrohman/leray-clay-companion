/-
Author: Benjamin Stanley Frohman
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Benjamin Stanley Frohman.
(AI assistance: Grok AI assisted with drafting and review; it is not a co-author.)

`LerayClay.Audit`: `#print axioms` for every theorem of `LerayClay.Symbol`.
`scripts/check_axioms.sh` parses this output; only `propext`, `Classical.choice`, `Quot.sound`
(or none) are accepted.
-/
import LerayClay.Symbol

#print axioms LerayClay.sq_nonneg'
#print axioms LerayClay.mul_self_eq_zero'
#print axioms LerayClay.normSq_eq_zero_iff
#print axioms LerayClay.normSq_ne_zero
#print axioms LerayClay.invNormSq_spec
#print axioms LerayClay.leray_symbol_formula
#print axioms LerayClay.leray_symbol_zero_mode
#print axioms LerayClay.leray_symbol_idem
#print axioms LerayClay.leray_symbol_idem_all
#print axioms LerayClay.leray_symbol_symm
#print axioms LerayClay.leray_symbol_kills_gradient
#print axioms LerayClay.leray_symbol_fixes_divfree
#print axioms LerayClay.leray_symbol_range_divfree
#print axioms LerayClay.leray_symbol_ker
#print axioms LerayClay.mulVec_smul
#print axioms LerayClay.mulVec_mul
#print axioms LerayClay.leray_symbol_eigenvalues
#print axioms LerayClay.leray_symbol_has_eigenvalue_zero
#print axioms LerayClay.leray_symbol_has_eigenvalue_one
#print axioms LerayClay.leray_symbol_spectrum
#print axioms LerayClay.pressure_symbol_eq_one_sub_leray
#print axioms LerayClay.leray_symbol_eq_one_add_neg_pressure
#print axioms LerayClay.leray_symbol_integral_scaling
#print axioms LerayClay.pressure_symbol_zero_mode
#print axioms LerayClay.pressure_symbol_idem
#print axioms LerayClay.leray_pressure_symbol_orthogonal
#print axioms LerayClay.leray_symbol_commutes_scalar
#print axioms LerayClay.leray_symbol_commutes_laplacian
#print axioms LerayClay.cross_self_eq_zero
#print axioms LerayClay.dot_cross_self_eq_zero
#print axioms LerayClay.crossMat_mulVec
#print axioms LerayClay.cross_leray_symbol
#print axioms LerayClay.leray_symbol_cross
#print axioms LerayClay.cross_leray_symbol_vec
#print axioms LerayClay.nonzeroMode_of_int
#print axioms LerayClay.leray_symbol_idem_int
#print axioms LerayClay.leray_symbol_integral_scaling_int
