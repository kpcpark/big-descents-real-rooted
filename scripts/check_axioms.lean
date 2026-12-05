import Lean
import BigDescents

/-!
Fail-closed axiom and specification-lock audit script for `BigDescents`.

1. Compile-time definitional-equality locks (`StatementLocks`) confirm that
   `BigDescents.bigDescentsMaster_proved` proves the exact `Prop` specifications
   isolated in the proof-free module `BigDescents/BigDescentStatement.lean`.
2. Dependency-free `Lean.collectAxioms` audit inspects all 89 principal theorems
   across all 14 proof modules and master entrypoint against the strict allowlist
   `{propext, Classical.choice, Quot.sound}`, throwing a fatal non-zero error if
   any theorem is missing or depends on any disallowed axiom (including `sorryAx`,
   `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axioms).
-/

section StatementLocks

example : BigDescents.BigDescentsMasterStatement :=
  BigDescents.bigDescentsMaster_proved

example : BigDescents.RevCompInvarianceStatement :=
  BigDescents.bigDescentsMaster_proved.1

example : BigDescents.MainTheorem1AStatement :=
  BigDescents.bigDescentsMaster_proved.2.1

example : BigDescents.MainTheorem1BStatement :=
  BigDescents.bigDescentsMaster_proved.2.2.1

example : BigDescents.MainTheorem2Statement :=
  BigDescents.bigDescentsMaster_proved.2.2.2.1

example : BigDescents.MainTheorem3Statement :=
  BigDescents.bigDescentsMaster_proved.2.2.2.2.1

example : BigDescents.NonVacuityStatement :=
  BigDescents.bigDescentsMaster_proved.2.2.2.2.2

-- Explicit ∀ unfolding check confirming definitional equivalence to `MainTheorem1AStatement`:
example :
    (∀ n : ℕ, BigDescents.HasSimpleNegativeRoots (BigDescents.bigDescentPoly n {BigDescents.pat132})) ∧
    (∀ n : ℕ, BigDescents.IsRealRooted (BigDescents.bigDescentPoly n {BigDescents.pat132})) ∧
    (∀ n : ℕ, BigDescents.HasSimpleNegativeRoots (BigDescents.bigDescentPoly n {BigDescents.pat213})) ∧
    (∀ n : ℕ, BigDescents.IsRealRooted (BigDescents.bigDescentPoly n {BigDescents.pat213})) ∧
    (∀ n : ℕ, 1 ≤ n → (BigDescents.bigDescentPoly n {BigDescents.pat132}).natDegree = BigDescents.deg132 n) ∧
    (∀ n : ℕ, 1 ≤ n → (BigDescents.bigDescentPoly n {BigDescents.pat132}).eval 0 = (n : ℝ)) :=
  BigDescents.bigDescentsMaster_proved.2.1

-- Explicit ∀ unfolding check confirming definitional equivalence to `MainTheorem1BStatement`:
example :
    (∀ n : ℕ, 2 ≤ n →
      BigDescents.StrictInterlaces
        (BigDescents.bigDescentPoly n {BigDescents.pat132})
        (BigDescents.bigDescentPoly (n + 1) {BigDescents.pat132})) ∧
    (∀ n : ℕ, 2 ≤ n →
      BigDescents.StrictInterlaces
        (BigDescents.bigDescentPoly n {BigDescents.pat213})
        (BigDescents.bigDescentPoly (n + 1) {BigDescents.pat213})) :=
  BigDescents.bigDescentsMaster_proved.2.2.1

-- Explicit ∀ unfolding check confirming definitional equivalence to `MainTheorem2Statement`:
example :
    (∀ n : ℕ, BigDescents.HasSimpleNegativeRoots (BigDescents.bigDescentPoly n {BigDescents.pat231, BigDescents.pat321})) ∧
    (∀ n : ℕ, BigDescents.IsRealRooted (BigDescents.bigDescentPoly n {BigDescents.pat231, BigDescents.pat321})) ∧
    (∀ n : ℕ, BigDescents.HasSimpleNegativeRoots (BigDescents.bigDescentPoly n {BigDescents.pat312, BigDescents.pat321})) ∧
    (∀ n : ℕ, BigDescents.IsRealRooted (BigDescents.bigDescentPoly n {BigDescents.pat312, BigDescents.pat321})) ∧
    (∀ n : ℕ, (BigDescents.bigDescentPoly n {BigDescents.pat231, BigDescents.pat321}).natDegree = n / 3) ∧
    (∀ n : ℕ, ∀ r : ℝ, (BigDescents.bigDescentPoly n {BigDescents.pat231, BigDescents.pat321}).eval r = 0 → r < -(5 / 27 : ℝ)) ∧
    (∀ n : ℕ, 3 ≤ n →
      BigDescents.StrictInterlaces
        (BigDescents.bigDescentPoly n {BigDescents.pat231, BigDescents.pat321})
        (BigDescents.bigDescentPoly (n + 1) {BigDescents.pat231, BigDescents.pat321})) ∧
    (∀ n : ℕ, 3 ≤ n →
      BigDescents.StrictInterlaces
        (BigDescents.bigDescentPoly n {BigDescents.pat312, BigDescents.pat321})
        (BigDescents.bigDescentPoly (n + 1) {BigDescents.pat312, BigDescents.pat321})) :=
  BigDescents.bigDescentsMaster_proved.2.2.2.1

end StatementLocks

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let audited : List Name := [
    ``BigDescents.bigDescentsMaster_proved,
    ``BigDescents.revCompInvariance_master,
    ``BigDescents.mainTheorem1A_proved,
    ``BigDescents.mainTheorem1B_proved,
    ``BigDescents.mainTheorem2_master,
    ``BigDescents.mainTheorem3_master,
    ``BigDescents.nonVacuity_proved,
    ``BigDescents.bdes_revComp,
    ``BigDescents.revCompInvariance_proved,
    ``BigDescents.hasSimpleNegativeRoots_implies_isRealRooted,
    ``BigDescents.strictInterlaces_and_simpleNeg_of_root_signs,
    ``BigDescents.B132_succ_succ,
    ``BigDescents.dp132Table_spec,
    ``BigDescents.B132_eval_zero,
    ``BigDescents.B132_coeff_one,
    ``BigDescents.B132_natDegree,
    ``BigDescents.Delta_sub_Plin_sq,
    ``BigDescents.B132GF_quadratic,
    ``BigDescents.fsu_mul_conj,
    ``BigDescents.Delta_eq_prod_inv,
    ``BigDescents.fth_strictMono,
    ``BigDescents.fg_zc_sq,
    ``BigDescents.dr_free_factor_norm_sq,
    ``BigDescents.fg_zc_norm_sq,
    ``BigDescents.ferrariZBox_sound,
    ``BigDescents.case1_boxes_neg,
    ``BigDescents.case1_boxes_pos,
    ``BigDescents.arg_fg_ray_mem,
    ``BigDescents.fpsi_mem_Ioo,
    ``BigDescents.fpsi_gt_neg_two_pi_div_three,
    ``BigDescents.Jbeta_succ_lt,
    ``BigDescents.integral_Ioi_beta_eq_wallisW,
    ``BigDescents.exists_Brect_eq_B132GF,
    ``BigDescents.inner_circle_integral,
    ``BigDescents.B132_eval_neg_eq_two_cut,
    ``BigDescents.Icpx_sub_Mmain,
    ``BigDescents.fkap_wedge,
    ``BigDescents.regimeR_tail_bounds,
    ``BigDescents.regimeL_tail_bounds,
    ``BigDescents.negBoxCheckZ_sound,
    ``BigDescents.posBoxCheckZ_sound,
    ``BigDescents.regimeL_bounds,
    ``BigDescents.regimeML_bounds,
    ``BigDescents.boxM1_bounds,
    ``BigDescents.boxM2_bounds,
    ``BigDescents.boxM3_bounds,
    ``BigDescents.boxM4_bounds,
    ``BigDescents.regimeR_bounds,
    ``BigDescents.sqrt_sub_one_bound,
    ``BigDescents.Icpx_rem_bound,
    ``BigDescents.Ireal_bound_neg,
    ``BigDescents.Ireal_bound_pos,
    ``BigDescents.B132_sub_Mmain_bound,
    ``BigDescents.B132_roots_phase_trap_of_ge_60,
    ``BigDescents.B132_hasSimpleNegativeRoots_of_ge_60,
    ``BigDescents.decomp_312_321,
    ``BigDescents.B231_rec_3,
    ``BigDescents.B231_deg_lc_eval0,
    ``BigDescents.eB_sq_add_eD_sq_lt_one,
    ``BigDescents.B231_roots_and_interlacing,
    ``BigDescents.mainTheorem2_proved,
    ``BigDescents.Dcpx_rem_bound,
    ``BigDescents.Dreal_bound_neg,
    ``BigDescents.Dreal_bound_pos,
    ``BigDescents.B132_root_u_ge_vieta,
    ``BigDescents.B132_root_fPhi_pos_of_ge_60,
    ``BigDescents.c_cancel_L_bound,
    ``BigDescents.B132_strictInterlaces_of_ge_60,
    ``BigDescents.checkPairCert_sound,
    ``BigDescents.checkBatchTbl_sound,
    ``BigDescents.B132_base_0_1_2,
    ``BigDescents.B132_finite_certs_3_59,
    ``BigDescents.B132_hasSimpleNegativeRoots_of_le_59,
    ``BigDescents.B132_strictInterlaces_of_le_59,
    ``BigDescents.decomp_213_231,
    ``BigDescents.B213_eq_formula,
    ``BigDescents.B213_exact_roots,
    ``BigDescents.B213Formula_hasSimpleNegativeRoots,
    ``BigDescents.B213Formula_strictInterlaces,
    ``BigDescents.B123Formula_hasSimpleNegativeRoots,
    ``BigDescents.B123Formula_strictInterlaces,
    ``BigDescents.hasSimpleNegativeRoots_of_bdes_le_one,
    ``BigDescents.B231_312_hasSimpleNegativeRoots,
    ``BigDescents.B123_231_hasSimpleNegativeRoots,
    ``BigDescents.B132_321_hasSimpleNegativeRoots,
    ``BigDescents.B123_321_eq_zero_of_ge_five,
    ``BigDescents.B123_132_seven,
    ``BigDescents.B123_132_seven_not_isRealRooted,
    ``BigDescents.mainTheorem3_proved
  ]
  let env ← getEnv
  let mut violations : Array String := #[]
  for declName in audited do
    if !env.contains declName then
      violations := violations.push s!"missing declaration: {declName}"
    else
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      let disallowed := axioms.filter fun ax => !allowed.contains ax
      if !disallowed.isEmpty then
        violations := violations.push s!"{declName} uses disallowed axiom(s): {disallowed.toList}"
      else
        IO.println s!"  [OK] {declName} : {axioms.toList}"
  if !violations.isEmpty then
    throwError m!"FAIL-CLOSED AXIOM AUDIT FAILED:\n{String.intercalate "\n" violations.toList}"
  IO.println s!"AXIOM_AUDIT_PASS: {audited.length} principal theorems depend strictly on {allowed}."
