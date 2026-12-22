module

public import PaperLib.KnotTheory.PuncturedTorusSkein.ChebyshevCurves

import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Reflection, Opposition, and Reverse Symmetries of $K_A(\Sigma_{1,1})$

This module constructs the three involutive symmetries of `KnotTheory.PuncturedTorusSkein R A`
used in skein multiplication algorithms:
* the vertical $\sigma$-semilinear reflection `reflHom` sending $(x, y, z) \mapsto (x, y, z'')$ and
  $\binom{p}{q}_T \mapsto \binom{p}{-q}_T$;
* the $\sigma$-semilinear opposition `oppHom := tauMinus ∘ reflHom` sending
  $(x, y, z) \mapsto (z, y, x)$ and $\binom{p}{q}_T \mapsto \binom{p}{p - q}_T$;
* the $R$-linear order-reversing anti-involution `revEquiv` (built via `revAlgEquiv : K ≃ₐ[R] Kᵐᵒᵖ`)
  sending $(x, y, z) \mapsto (y, x, z)$ and $\binom{p}{q}_T \mapsto \binom{q}{p}_T$.

## Main declarations

* `KnotTheory.PuncturedTorusSkein.reflHom`, `KnotTheory.PuncturedTorusSkein.reflHom_invol`,
  `KnotTheory.PuncturedTorusSkein.reflHom_torusCurve`,
  `KnotTheory.PuncturedTorusSkein.reflHom_torusCurvePrime`:
  semilinear vertical reflection fixing $w, \partial, \eta$.
* `KnotTheory.PuncturedTorusSkein.oppHom`, `KnotTheory.PuncturedTorusSkein.oppHom_invol`,
  `KnotTheory.PuncturedTorusSkein.oppHom_torusCurve`,
  `KnotTheory.PuncturedTorusSkein.oppHom_torusCurvePrime`:
  semilinear opposition involution fixing $w, \partial, \eta$.
* `KnotTheory.PuncturedTorusSkein.revAlgEquiv`, `KnotTheory.PuncturedTorusSkein.revEquiv`,
  `KnotTheory.PuncturedTorusSkein.revEquiv_mul`, `KnotTheory.PuncturedTorusSkein.revEquiv_invol`,
  `KnotTheory.PuncturedTorusSkein.revEquiv_torusCurve`,
  `KnotTheory.PuncturedTorusSkein.revEquiv_torusCurvePrime`:
  $R$-linear algebra anti-involution fixing $w, \partial, \eta$.

## References

* Siki Wang, Helen Wong, *Fast Algorithm for Multiplication on the Skein Algebra of One-hole
  Torus*, arXiv:2405.20159 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace KnotTheory

namespace PuncturedTorusSkein

section Symmetries

open Polynomial Matrix
open scoped MatrixGroups

variable {R : Type*} [CommRing R]

private lemma a_mul_a_sym (A : Rˣ) : A.val * A.val = (A ^ 2 : Rˣ).val := by
  rw [← Units.val_mul, ← sq]

private lemma val_zpow_neg_two_sym (A : Rˣ) : (A ^ (-2 : ℤ) : Rˣ).val = (↑A⁻¹ : R) ^ 2 := by
  rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, _root_.zpow_neg, zpow_natCast, ← inv_pow,
    Units.val_pow_eq_pow_val]

private lemma a_inv_mul_sq_sym (A : Rˣ) : (↑A⁻¹ : R) * (A ^ 2 : Rˣ).val = A.val := by
  rw [← Units.val_mul]; exact congr_arg Units.val (by group)

private lemma a_inv_qCommutator_iff {A : Rˣ} {u v c : PuncturedTorusSkein R A} :
    qCommutator A⁻¹ u v = qDiffSq A⁻¹ • c ↔ qCommutator A v u = qDiffSq A • c := by
  rw [qCommutator_def, qCommutator_def, qDiffSq_def, qDiffSq_def]
  have h1 : (A⁻¹ : Rˣ).val = (↑A⁻¹ : R) := rfl
  have h2 : (↑(A⁻¹)⁻¹ : R) = A.val := by rw [inv_inv]
  have h3 : ((A⁻¹) ^ 2 : Rˣ).val = (A ^ (-2 : ℤ) : Rˣ).val :=
    congr_arg Units.val (by group)
  have h4 : ((A⁻¹) ^ (-2 : ℤ) : Rˣ).val = (A ^ 2 : Rˣ).val :=
    congr_arg Units.val (by group)
  rw [h1, h2, h3, h4, sub_smul, sub_smul]
  constructor <;> intro h
  · rw [← neg_inj]; simp only [neg_sub] at h ⊢; exact h
  · rw [← neg_inj]; simp only [neg_sub] at h ⊢; exact h

private lemma sTwist_qCommutator {A : Rˣ} {u v c : PuncturedTorusSkein R A}
    (h : qCommutator A u v = qDiffSq A • c) :
    qCommutator A (sTwist A u) (sTwist A v) = qDiffSq A • sTwist A c := by
  rw [← AlgEquiv.coe_toAlgHom, ← map_qCommutator, h, map_smul]

private lemma qCommutator_y_x_sym (A : Rˣ) :
    qCommutator A (y (R := R) A) (x A) = qDiffSq A • zAlt A := by
  simpa using sTwist_qCommutator (qCommutator_x_y (R := R) A)

private lemma qCommutator_x_zAlt_sym (A : Rˣ) :
    qCommutator A (x (R := R) A) (zAlt A) = qDiffSq A • y A := by
  simpa using sTwist_qCommutator (qCommutator_y_z (R := R) A)

private lemma qCommutator_zAlt_y_sym (A : Rˣ) :
    qCommutator A (zAlt (R := R) A) (y A) = qDiffSq A • x A := by
  simpa using sTwist_qCommutator (qCommutator_z_x (R := R) A)

/-- The vertical reflection $\sigma$-semilinear ring homomorphism
$\mathrm{refl} \colon K_A(\Sigma_{1,1}) \to+* K_A(\Sigma_{1,1})$ along a scalar ring
homomorphism $\sigma \colon R \to+* R$ satisfying $\sigma(A) = A^{-1}$, sending
$(x, y, z) \mapsto (x, y, z'')$ and $\binom{p}{q}_T \mapsto \binom{p}{-q}_T$. -/
noncomputable def reflHom (σ : R →+* R) {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R)) :
    PuncturedTorusSkein R A →+* PuncturedTorusSkein R A :=
  liftSemilinear σ A A⁻¹ hσA (x A) (y A) (zAlt A)
    (a_inv_qCommutator_iff.mpr (qCommutator_y_x_sym A))
    (a_inv_qCommutator_iff.mpr (qCommutator_x_zAlt_sym A))
    (a_inv_qCommutator_iff.mpr (qCommutator_zAlt_y_sym A))

@[simp]
theorem reflHom_x {σ : R →+* R} {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R)) :
    reflHom σ hσA (x A) = x A := by simp [reflHom]

@[simp]
theorem reflHom_y {σ : R →+* R} {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R)) :
    reflHom σ hσA (y A) = y A := by simp [reflHom]

@[simp]
theorem reflHom_z {σ : R →+* R} {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R)) :
    reflHom σ hσA (z A) = zAlt A := by simp [reflHom]

@[simp]
theorem reflHom_smul {σ : R →+* R} {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R))
    (r : R) (u : PuncturedTorusSkein R A) :
    reflHom σ hσA (r • u) = σ r • reflHom σ hσA u := by
  simp [reflHom]

@[simp]
theorem reflHom_zAlt {σ : R →+* R} {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R)) :
    reflHom σ hσA (zAlt A) = z A := by
  have hσA2 : σ (A ^ 2 : Rˣ).val = (A ^ (-2 : ℤ) : Rˣ).val := by
    rw [Units.val_pow_eq_pow_val, map_pow, hσA, val_zpow_neg_two_sym]
  rw [zAlt_eq, map_sub, reflHom_smul, reflHom_smul, map_mul, reflHom_x, reflHom_y, reflHom_z,
    hσA, hσA2, x_mul_y, smul_add, smul_smul, smul_smul, Units.inv_mul, one_smul, ← sq,
    ← val_zpow_neg_two_sym]
  abel

@[simp]
theorem reflHom_w {σ : R →+* R} {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R)) :
    reflHom σ hσA (w A) = w A := by
  have hσA2 : σ (A ^ 2 : Rˣ).val = (A ^ (-2 : ℤ) : Rˣ).val := by
    rw [Units.val_pow_eq_pow_val, map_pow, hσA, val_zpow_neg_two_sym]
  have hunit : Units.map σ.toMonoidHom A = A⁻¹ := Units.ext hσA
  have hinv : σ (↑A⁻¹ : R) = A.val := by
    have hi := congr_arg Units.val (congr_arg Inv.inv hunit)
    simpa using hi
  have hσAneg2 : σ (A ^ (-2 : ℤ) : Rˣ).val = (A ^ 2 : Rˣ).val := by
    rw [val_zpow_neg_two_sym, map_pow, hinv, ← a_mul_a_sym, ← sq]
  have hxy_zAlt : (↑A⁻¹ : R) • (x (R := R) A * y A) =
      z A + (A ^ (-2 : ℤ) : Rˣ).val • zAlt A := by
    rw [x_mul_y, smul_add, smul_smul, smul_smul, Units.inv_mul, one_smul, ← sq,
      ← val_zpow_neg_two_sym]
  have hzAlt_sq : (A ^ (-2 : ℤ) : Rˣ).val • zAlt (R := R) A ^ 2 -
      (↑A⁻¹ : R) • (x A * y A * zAlt A) = -(z A * zAlt A) := by
    have hsm : (↑A⁻¹ : R) • (x A * y A * zAlt A) = ((↑A⁻¹ : R) • (x A * y A)) * zAlt A :=
      (smul_mul_assoc _ _ _).symm
    rw [sq (zAlt A), hsm, hxy_zAlt, add_mul, smul_mul_assoc]
    abel
  have hzzAlt : z (R := R) A * zAlt A =
      A.val • (z A * x A * y A) - (A ^ 2 : Rˣ).val • z A ^ 2 := by
    rw [zAlt_eq, mul_sub, mul_smul_comm, mul_smul_comm, ← mul_assoc, ← sq]
  have hw_cy : casimirExpr A (z (R := R) A) (x A) (y A) = w A := by
    have h1 := congr_arg (· * z A) (qCommutator_x_y (R := R) A)
    have h2 := congr_arg (y A * ·) (qCommutator_z_x (R := R) A)
    simp only [qCommutator_def, qDiffSq_def, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      sub_smul, ← sq, mul_assoc] at h1 h2
    rw [sub_eq_iff_eq_add] at h1 h2
    have hc1 : casimirExpr A (x A) (y A) (z A) = casimirExpr A (y A) (z A) (x A) := by
      simp only [casimirExpr_def, mul_assoc, h1, h2]; abel
    have h3 := congr_arg (· * x A) (qCommutator_y_z (R := R) A)
    have h4 := congr_arg (z A * ·) (qCommutator_x_y (R := R) A)
    simp only [qCommutator_def, qDiffSq_def, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      sub_smul, ← sq, mul_assoc] at h3 h4
    rw [sub_eq_iff_eq_add] at h3 h4
    have hc2 : casimirExpr A (y A) (z A) (x A) = casimirExpr A (z A) (x A) (y A) := by
      simp only [casimirExpr_def, mul_assoc, h3, h4]; abel
    rw [← hc2, ← hc1, w_def]
  conv_lhs => rw [w_def, casimirExpr_def]
  rw [map_sub, map_add, map_add, reflHom_smul, reflHom_smul, reflHom_smul, reflHom_smul,
    map_pow, map_pow, map_pow, map_mul, map_mul, reflHom_x, reflHom_y, reflHom_z, hσA2,
    hσAneg2, hσA, ← hw_cy, casimirExpr_def]
  have hassoc :
      (A ^ (-2 : ℤ) : Rˣ).val • x A ^ 2 + (A ^ 2 : Rˣ).val • y A ^ 2 +
          (A ^ (-2 : ℤ) : Rˣ).val • zAlt A ^ 2 - (↑A⁻¹ : R) • (x A * y A * zAlt A) =
        (A ^ (-2 : ℤ) : Rˣ).val • x A ^ 2 + (A ^ 2 : Rˣ).val • y A ^ 2 +
          ((A ^ (-2 : ℤ) : Rˣ).val • zAlt A ^ 2 - (↑A⁻¹ : R) • (x A * y A * zAlt A)) := by
    abel
  rw [hassoc, hzAlt_sq, hzzAlt]
  abel

@[simp]
theorem reflHom_boundaryLoop {σ : R →+* R} {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R)) :
    reflHom σ hσA (boundaryLoop A) = boundaryLoop A := by
  have hunit : Units.map σ.toMonoidHom A = A⁻¹ := Units.ext hσA
  have hinv : σ (↑A⁻¹ : R) = A.val := by
    have hi := congr_arg Units.val (congr_arg Inv.inv hunit)
    simpa using hi
  have hsum : σ ((A ^ 2 : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val) =
      (A ^ 2 : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val := by
    rw [map_add, Units.val_pow_eq_pow_val, val_zpow_neg_two_sym, map_pow, map_pow, hσA, hinv,
      ← val_zpow_neg_two_sym, ← Units.val_pow_eq_pow_val, add_comm]
  rw [boundaryLoop_eq, map_sub, reflHom_smul, map_one, hsum, reflHom_w]

@[simp]
theorem reflHom_eta {σ : R →+* R} {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R)) :
    reflHom σ hσA (eta A) = eta A := by
  have hunit : Units.map σ.toMonoidHom A = A⁻¹ := Units.ext hσA
  have hinv : σ (↑A⁻¹ : R) = A.val := by
    have hi := congr_arg Units.val (congr_arg Inv.inv hunit)
    simpa using hi
  have hsum : σ ((A ^ 2 : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val) =
      (A ^ 2 : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val := by
    rw [map_add, Units.val_pow_eq_pow_val, val_zpow_neg_two_sym, map_pow, map_pow, hσA, hinv,
      ← val_zpow_neg_two_sym, ← Units.val_pow_eq_pow_val, add_comm]
  rw [eta_def, map_add, reflHom_smul, map_one, hsum, reflHom_boundaryLoop]

/-- Composition of `reflHom` with itself equals the identity when `σ` is an involution. -/
theorem reflHom_comp_reflHom {σ : R →+* R} (hσ : σ.comp σ = RingHom.id R)
    {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R)) :
    (reflHom σ hσA).comp (reflHom σ hσA) = RingHom.id (PuncturedTorusSkein R A) := by
  refine ringHom_ext (RingHom.id R)
    (fun r u ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, reflHom_smul, reflHom_smul,
        ← RingHom.comp_apply, hσ, RingHom.id_apply])
    (fun _ _ ↦ rfl) (by simp) (by simp) (by simp)

/-- Involutional cancellation `reflHom σ hσA (reflHom σ hσA u) = u` when `σ` is an involution. -/
@[simp]
theorem reflHom_invol {σ : R →+* R} (hσ : σ.comp σ = RingHom.id R)
    {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R)) (u : PuncturedTorusSkein R A) :
    reflHom σ hσA (reflHom σ hσA u) = u :=
  DFunLike.congr_fun (reflHom_comp_reflHom hσ hσA) u

private def reflConjSL2 (γ : SL(2, ℤ)) : SL(2, ℤ) :=
  ⟨!![(γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1;
      -(γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      neg_mul, mul_neg, sub_neg_eq_add]
    have h := γ.prop
    rw [Matrix.det_fin_two] at h
    linear_combination h⟩

private lemma reflConjSL2_mul (γ₁ γ₂ : SL(2, ℤ)) :
    reflConjSL2 (γ₁ * γ₂) = reflConjSL2 γ₁ * reflConjSL2 γ₂ := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflConjSL2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma reflConjSL2_one : reflConjSL2 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma reflConjSL2_S : reflConjSL2 ModularGroup.S = -ModularGroup.S := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [reflConjSL2, ModularGroup.coe_S]

private lemma reflConjSL2_T : reflConjSL2 ModularGroup.T = ModularGroup.T⁻¹ := by
  have hm_det : (!![1, -1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
    rw [Matrix.det_fin_two]
    simp [Matrix.of_apply]
  let tInv : SL(2, ℤ) := ⟨!![1, -1; 0, 1], hm_det⟩
  have hTinv : (ModularGroup.T⁻¹ : SL(2, ℤ)) = tInv := by
    apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T, Matrix.SpecialLinearGroup.coe_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [tInv, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hTinv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [reflConjSL2, tInv, ModularGroup.coe_T]

private lemma reflHom_sl2Act_aux {σ : R →+* R} {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R))
    (γ : SL(2, ℤ)) (u : PuncturedTorusSkein R A) :
    reflHom σ hσA (sl2Act A γ u) = sl2Act A (reflConjSL2 γ) (reflHom σ hσA u) := by
  have hγ : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [_root_.SpecialLinearGroup.SL2Z_generators]; trivial
  induction hγ using Subgroup.closure_induction generalizing u with
  | one => simp [reflConjSL2_one]
  | mem g hg =>
    have heq : (reflHom σ hσA).comp (sl2Act A g).toRingHom =
        (sl2Act A (reflConjSL2 g)).toRingHom.comp (reflHom σ hσA) := by
      refine ringHom_ext σ
        (fun r a ↦ by
          change reflHom σ hσA (sl2Act A g (r • a)) = σ r • reflHom σ hσA (sl2Act A g a)
          rw [map_smul, reflHom_smul])
        (fun r a ↦ by
          rw [RingHom.comp_apply, RingHom.comp_apply, reflHom_smul]
          change sl2Act A (reflConjSL2 g) (σ r • reflHom σ hσA a) =
            σ r • sl2Act A (reflConjSL2 g) (reflHom σ hσA a)
          rw [map_smul]) ?_ ?_ ?_
      · rcases hg with rfl | rfl
        · simp [reflConjSL2_S]
        · simp [reflConjSL2_T]
      · rcases hg with rfl | rfl
        · simp [reflConjSL2_S]
        · simp [reflConjSL2_T, sl2Act_T]
      · rcases hg with rfl | rfl
        · simp [reflConjSL2_S]
        · change reflHom σ hσA (sl2Act A ModularGroup.T (z A)) =
            sl2Act A (reflConjSL2 ModularGroup.T) (reflHom σ hσA (z A))
          rw [← tauPlus_def, tauPlus_z, reflHom_z, reflConjSL2_T, map_inv]
          have hσA2 : σ (A ^ 2 : Rˣ).val = (A ^ (-2 : ℤ) : Rˣ).val := by
            rw [Units.val_pow_eq_pow_val, map_pow, hσA, val_zpow_neg_two_sym]
          have hlhs : reflHom σ hσA (yAlt A) = A.val • (x A * zAlt A) - (A ^ 2 : Rˣ).val • y A := by
            rw [yAlt_eq, map_sub, reflHom_smul, reflHom_smul, map_mul, reflHom_z, reflHom_x,
              reflHom_y, hσA, hσA2]
            have hq := qCommutator_x_zAlt_sym (R := R) A
            rw [qCommutator_def, qDiffSq_def, sub_smul] at hq
            have hid : (↑A⁻¹ : R) • (zAlt A * x A) - (A ^ (-2 : ℤ) : Rˣ).val • y A =
                (A.val • (x A * zAlt A) - (A ^ 2 : Rˣ).val • y A) -
                  (A.val • (x A * zAlt A) - (↑A⁻¹ : R) • (zAlt A * x A) -
                    ((A ^ 2 : Rˣ).val • y A - (A ^ (-2 : ℤ) : Rˣ).val • y A)) := by
              abel
            rw [hid, hq]
            abel
          rw [hlhs, ← tauPlus_def]
          change _ = (tauPlus A).symm (zAlt A)
          symm
          rw [AlgEquiv.symm_apply_eq, tauPlus_def, sl2Act_T, AlgEquiv.mul_apply]
          symm
          rw [map_sub, map_smul, map_smul, map_mul, sTwist_x, sTwist_zAlt, sTwist_y,
            map_sub, map_smul, map_smul, map_mul, uTwist_y, uTwist_z, uTwist_x, zAlt_eq]
    exact DFunLike.congr_fun heq u
  | mul g₁ g₂ _ _ hg₁ hg₂ =>
    rw [map_mul, AlgEquiv.mul_apply, hg₁, hg₂, reflConjSL2_mul, map_mul, AlgEquiv.mul_apply]
  | inv g _ hg =>
    have hinv_u := hg (sl2Act A g⁻¹ u)
    rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply] at hinv_u
    apply_fun (sl2Act A (reflConjSL2 g⁻¹)) at hinv_u
    have hm : reflConjSL2 g⁻¹ * reflConjSL2 g = 1 := by
      rw [← reflConjSL2_mul, inv_mul_cancel, reflConjSL2_one]
    rw [← AlgEquiv.mul_apply, ← map_mul, hm, map_one, AlgEquiv.one_apply] at hinv_u
    exact hinv_u.symm

/-- Action of `reflHom` on Chebyshev curves:
`reflHom σ hσA (torusCurve A p q) = torusCurve A p (-q)`. -/
@[simp]
theorem reflHom_torusCurve {σ : R →+* R} {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R)) (p q : ℤ) :
    reflHom σ hσA (torusCurve A p q) = torusCurve A p (-q) := by
  by_cases h0 : p = 0 ∧ q = 0
  · rcases h0 with ⟨rfl, rfl⟩
    simp [two_smul]
  · have haeval : ∀ P : Polynomial R, ∀ b : PuncturedTorusSkein R A,
        reflHom σ hσA (Polynomial.aeval b P) =
          Polynomial.aeval (reflHom σ hσA b) (Polynomial.map σ P) := by
      intro P b
      induction P using Polynomial.induction_on' with
      | add f₁ f₂ hf₁ hf₂ => simp only [map_add, Polynomial.map_add, hf₁, hf₂]
      | monomial n c =>
        simp only [Polynomial.aeval_monomial, Polynomial.map_monomial,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, reflHom_smul, map_pow]
    set g : ℕ := Int.gcd p q
    set p₀ : ℤ := p / (g : ℤ)
    set q₀ : ℤ := q / (g : ℤ)
    have hcop : Int.gcd p₀ q₀ = 1 :=
      Int.gcd_ediv_gcd_ediv_gcd (Nat.pos_of_ne_zero (mt Int.gcd_eq_zero_iff.mp h0))
    set γ₀ : SL(2, ℤ) := TorusSkein.coprimeSL2 p₀ q₀ hcop
    have hp : (g : ℤ) * p₀ = p := Int.mul_ediv_cancel' (Int.gcd_dvd_left p q)
    have hq : (g : ℤ) * (-q₀) = -q := by
      rw [mul_neg, Int.mul_ediv_cancel' (Int.gcd_dvd_right p q)]
    have hcol0 : ((γ₀ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = p₀ ∧
        ((γ₀ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = q₀ := ⟨rfl, rfl⟩
    have htc := torusCurve_eq_of_coprime_sl2 (R := R) (A := A) (p := p₀) (q := q₀) (d := (g : ℤ))
      (γ := γ₀) (Or.inl hcol0)
    rw [hp, Int.mul_ediv_cancel' (Int.gcd_dvd_right p q)] at htc
    rw [htc, haeval, Polynomial.Chebyshev.map_C σ (g : ℤ), reflHom_sl2Act_aux, reflHom_y]
    have hcol : ((reflConjSL2 γ₀ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = -p₀ ∧
        ((reflConjSL2 γ₀ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = -(-q₀) := by
      simp [reflConjSL2, hcol0.1, hcol0.2]
    rw [← torusCurve_eq_of_coprime_sl2 (A := A) (p := p₀) (q := -q₀) (d := (g : ℤ))
      (Or.inr hcol), hp, hq]

/-- Action of `reflHom` on modified Chebyshev curves:
`reflHom σ hσA (torusCurvePrime A p q) = torusCurvePrime A p (-q)`. -/
@[simp]
theorem reflHom_torusCurvePrime {σ : R →+* R} {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R))
    (p q : ℤ) :
    reflHom σ hσA (torusCurvePrime A p q) = torusCurvePrime A p (-q) := by
  by_cases h : p = 0 ∧ q = 0
  · rcases h with ⟨rfl, rfl⟩; simp
  · rw [torusCurvePrime_of_ne (by omega), torusCurvePrime_of_ne (by omega), reflHom_torusCurve]

/-- The opposition $\sigma$-semilinear ring homomorphism
$\mathrm{opp} \coloneqq \mathrm{tw} \circ \mathrm{refl} \colon K_A(\Sigma_{1,1}) \to+*
K_A(\Sigma_{1,1})$ along $\sigma \colon R \to+* R$ satisfying $\sigma(A) = A^{-1}$, sending
$(x, y, z) \mapsto (z, y, x)$ and $\binom{p}{q}_T \mapsto \binom{p}{p - q}_T$. -/
noncomputable def oppHom (σ : R →+* R) {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R)) :
    PuncturedTorusSkein R A →+* PuncturedTorusSkein R A :=
  (tauMinus A).toRingHom.comp (reflHom σ hσA)

/-- Factorization `oppHom σ hσA u = tauMinus A (reflHom σ hσA u)`. -/
theorem oppHom_def (σ : R →+* R) {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R))
    (u : PuncturedTorusSkein R A) :
    oppHom σ hσA u = tauMinus A (reflHom σ hσA u) := by
  rw [oppHom]; rfl

@[simp]
theorem oppHom_x {σ : R →+* R} {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R)) :
    oppHom σ hσA (x A) = z A := by simp [oppHom_def]

@[simp]
theorem oppHom_y {σ : R →+* R} {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R)) :
    oppHom σ hσA (y A) = y A := by simp [oppHom_def]

@[simp]
theorem oppHom_z {σ : R →+* R} {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R)) :
    oppHom σ hσA (z A) = x A := by simp [oppHom_def]

@[simp]
theorem oppHom_smul {σ : R →+* R} {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R))
    (r : R) (u : PuncturedTorusSkein R A) :
    oppHom σ hσA (r • u) = σ r • oppHom σ hσA u := by
  simp [oppHom_def, map_smul]

@[simp]
theorem oppHom_w {σ : R →+* R} {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R)) :
    oppHom σ hσA (w A) = w A := by
  simp [oppHom_def, tauMinus_def]

@[simp]
theorem oppHom_boundaryLoop {σ : R →+* R} {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R)) :
    oppHom σ hσA (boundaryLoop A) = boundaryLoop A := by
  simp [oppHom_def, tauMinus_def]

@[simp]
theorem oppHom_eta {σ : R →+* R} {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R)) :
    oppHom σ hσA (eta A) = eta A := by
  simp [oppHom_def]

/-- Action of `oppHom` on Chebyshev curves:
`oppHom σ hσA (torusCurve A p q) = torusCurve A p (p - q)`. -/
@[simp]
theorem oppHom_torusCurve {σ : R →+* R} {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R)) (p q : ℤ) :
    oppHom σ hσA (torusCurve A p q) = torusCurve A p (p - q) := by
  rw [oppHom_def, reflHom_torusCurve, tauMinus_def, sl2Act_torusCurve]
  simp [TauCeti.ModularGroup.coe_tPrime, sub_eq_add_neg]

/-- Action of `oppHom` on modified Chebyshev curves:
`oppHom σ hσA (torusCurvePrime A p q) = torusCurvePrime A p (p - q)`. -/
@[simp]
theorem oppHom_torusCurvePrime {σ : R →+* R} {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R))
    (p q : ℤ) :
    oppHom σ hσA (torusCurvePrime A p q) = torusCurvePrime A p (p - q) := by
  rw [oppHom_def, reflHom_torusCurvePrime, tauMinus_def, sl2Act_torusCurvePrime]
  simp [TauCeti.ModularGroup.coe_tPrime, sub_eq_add_neg]

/-- Composition of `oppHom` with itself equals the identity when `σ` is an involution. -/
theorem oppHom_comp_oppHom {σ : R →+* R} (hσ : σ.comp σ = RingHom.id R)
    {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R)) :
    (oppHom σ hσA).comp (oppHom σ hσA) = RingHom.id (PuncturedTorusSkein R A) := by
  refine ringHom_ext (RingHom.id R)
    (fun r u ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, oppHom_smul, oppHom_smul,
        ← RingHom.comp_apply, hσ, RingHom.id_apply])
    (fun _ _ ↦ rfl) (by simp) (by simp) (by simp)

/-- Involutional cancellation `oppHom σ hσA (oppHom σ hσA u) = u` when `σ` is an involution. -/
@[simp]
theorem oppHom_invol {σ : R →+* R} (hσ : σ.comp σ = RingHom.id R)
    {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R)) (u : PuncturedTorusSkein R A) :
    oppHom σ hσA (oppHom σ hσA u) = u :=
  DFunLike.congr_fun (oppHom_comp_oppHom hσ hσA) u

private lemma op_qCommutator {A : Rˣ} {u v c : PuncturedTorusSkein R A}
    (h : qCommutator A v u = qDiffSq A • c) :
    qCommutator A (MulOpposite.op u) (MulOpposite.op v) = qDiffSq A • MulOpposite.op c := by
  rw [qCommutator_def] at h ⊢
  rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_smul, ← MulOpposite.op_smul,
    ← MulOpposite.op_sub, ← MulOpposite.op_smul, h]

/-- The reverse $R$-algebra isomorphism onto the opposite algebra
$K_A(\Sigma_{1,1}) \simeqₐ[R] K_A(\Sigma_{1,1})^{\mathrm{op}}$, swapping $x \leftrightarrow y$
and fixing $z$. -/
noncomputable def revAlgEquiv (A : Rˣ) :
    PuncturedTorusSkein R A ≃ₐ[R] (PuncturedTorusSkein R A)ᵐᵒᵖ :=
  let f : PuncturedTorusSkein R A →ₐ[R] (PuncturedTorusSkein R A)ᵐᵒᵖ :=
    liftOfTriple A (MulOpposite.op (y A)) (MulOpposite.op (x A)) (MulOpposite.op (z A))
      (op_qCommutator (qCommutator_x_y A)) (op_qCommutator (qCommutator_y_z A))
      (op_qCommutator (qCommutator_z_x A))
  let g : (PuncturedTorusSkein R A)ᵐᵒᵖ →ₐ[R] PuncturedTorusSkein R A :=
    { toFun := fun u ↦ MulOpposite.unop (f (MulOpposite.unop u))
      map_one' := by simp [f]
      map_mul' := fun a b ↦ by
        obtain ⟨a, rfl⟩ := MulOpposite.op_surjective a
        obtain ⟨b, rfl⟩ := MulOpposite.op_surjective b
        simp
      map_zero' := by simp [f]
      map_add' := fun a b ↦ by simp [f]
      commutes' := fun r ↦ by simp [Algebra.algebraMap_eq_smul_one] }
  have hgf : g.comp f = AlgHom.id R (PuncturedTorusSkein R A) := by
    apply hom_ext <;> simp [f, g]
  AlgEquiv.ofAlgHom f g
    (by
      ext a
      obtain ⟨a, rfl⟩ := MulOpposite.op_surjective a
      have ha : g (f a) = a := DFunLike.congr_fun hgf a
      change f (MulOpposite.unop (f a)) = MulOpposite.op a
      rw [← MulOpposite.unop_inj]
      simpa [g] using ha)
    hgf

/-- The reverse $R$-linear involution $\mathrm{rev} \colon K_A(\Sigma_{1,1}) \simeqₗ[R]
K_A(\Sigma_{1,1})$, swapping $x \leftrightarrow y$, fixing $z$, reversing multiplication order,
and sending $\binom{p}{q}_T \mapsto \binom{q}{p}_T$. -/
noncomputable def revEquiv (A : Rˣ) :
    PuncturedTorusSkein R A ≃ₗ[R] PuncturedTorusSkein R A :=
  (revAlgEquiv A).toLinearEquiv.trans (MulOpposite.opLinearEquiv R).symm

/-- Definitional formula relating `revEquiv` and `revAlgEquiv`. -/
theorem revEquiv_def (A : Rˣ) (u : PuncturedTorusSkein R A) :
    revEquiv (R := R) A u = MulOpposite.unop (revAlgEquiv A u) := by
  rw [revEquiv]; rfl

@[simp] theorem revEquiv_x (A : Rˣ) : revEquiv (R := R) A (x A) = y A := by
  simp [revEquiv_def, revAlgEquiv]

@[simp] theorem revEquiv_y (A : Rˣ) : revEquiv (R := R) A (y A) = x A := by
  simp [revEquiv_def, revAlgEquiv]

@[simp] theorem revEquiv_z (A : Rˣ) : revEquiv (R := R) A (z A) = z A := by
  simp [revEquiv_def, revAlgEquiv]

@[simp] theorem revEquiv_one (A : Rˣ) : revEquiv (R := R) A 1 = 1 := by
  simp [revEquiv_def]

/-- `revEquiv` reverses multiplication order:
`revEquiv A (u * v) = revEquiv A v * revEquiv A u`. -/
@[simp]
theorem revEquiv_mul (A : Rˣ) (u v : PuncturedTorusSkein R A) :
    revEquiv (R := R) A (u * v) = revEquiv A v * revEquiv A u := by
  simp [revEquiv_def, map_mul]

@[simp]
theorem revEquiv_invol (A : Rˣ) (u : PuncturedTorusSkein R A) :
    revEquiv (R := R) A (revEquiv A u) = u := by
  induction u using induction with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one]
  | hx => simp
  | hy => simp
  | hz => simp
  | add _ _ ha hb => simp [map_add, ha, hb]
  | mul _ _ ha hb => simp [ha, hb]

@[simp]
theorem revEquiv_w (A : Rˣ) : revEquiv (R := R) A (w A) = w A := by
  have hc1 : casimirExpr A (x A) (y A) (z A) = casimirExpr A (y A) (z A) (x A) := by
    have h := sTwist_w (R := R) A
    rw [w_def] at h
    have h1 := congr_arg (· * z A) (qCommutator_x_y (R := R) A)
    have h2 := congr_arg (y A * ·) (qCommutator_z_x (R := R) A)
    simp only [qCommutator_def, qDiffSq_def, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      sub_smul, ← sq, mul_assoc] at h1 h2
    rw [sub_eq_iff_eq_add] at h1 h2
    simp only [casimirExpr_def, mul_assoc, h1, h2]; abel
  have hc2 : casimirExpr A (y A) (z A) (x A) = casimirExpr A (z A) (x A) (y A) := by
    have h1 := congr_arg (· * x A) (qCommutator_y_z (R := R) A)
    have h2 := congr_arg (z A * ·) (qCommutator_x_y (R := R) A)
    simp only [qCommutator_def, qDiffSq_def, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      sub_smul, ← sq, mul_assoc] at h1 h2
    rw [sub_eq_iff_eq_add] at h1 h2
    simp only [casimirExpr_def, mul_assoc, h1, h2]; abel
  conv_lhs =>
    rw [w_def, casimirExpr_def, map_sub, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      sq (x A), sq (y A), sq (z A), revEquiv_mul, revEquiv_mul, revEquiv_mul, revEquiv_mul,
      revEquiv_mul, revEquiv_x, revEquiv_y, revEquiv_z, ← sq, ← sq, ← sq, ← mul_assoc]
  conv_rhs => rw [w_def, hc1, hc2, casimirExpr_def]
  abel

@[simp]
theorem revEquiv_boundaryLoop (A : Rˣ) :
    revEquiv (R := R) A (boundaryLoop A) = boundaryLoop A := by
  rw [boundaryLoop_eq, map_sub, map_smul, revEquiv_one, revEquiv_w]

@[simp]
theorem revEquiv_eta (A : Rˣ) : revEquiv (R := R) A (eta A) = eta A := by
  rw [eta_def, map_add, map_smul, revEquiv_one, revEquiv_boundaryLoop]

private def swapConjSL2 (γ : SL(2, ℤ)) : SL(2, ℤ) :=
  ⟨!![(γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1, (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0;
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1, (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h := γ.prop
    rw [Matrix.det_fin_two] at h
    linear_combination h⟩

private lemma swapConjSL2_mul (γ₁ γ₂ : SL(2, ℤ)) :
    swapConjSL2 (γ₁ * γ₂) = swapConjSL2 γ₁ * swapConjSL2 γ₂ := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapConjSL2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma swapConjSL2_one : swapConjSL2 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma swapConjSL2_S : swapConjSL2 ModularGroup.S = -ModularGroup.S := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [swapConjSL2, ModularGroup.coe_S]

private lemma swapConjSL2_T : swapConjSL2 ModularGroup.T = TauCeti.ModularGroup.tPrime := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [swapConjSL2, ModularGroup.coe_T, TauCeti.ModularGroup.coe_tPrime]

private lemma revEquiv_sl2Act_aux (A : Rˣ) (γ : SL(2, ℤ)) (u : PuncturedTorusSkein R A) :
    revEquiv (R := R) A (sl2Act A γ u) = sl2Act A (swapConjSL2 γ) (revEquiv A u) := by
  have hγ : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [_root_.SpecialLinearGroup.SL2Z_generators]; trivial
  induction hγ using Subgroup.closure_induction generalizing u with
  | one => simp [swapConjSL2_one]
  | mem g hg =>
    let F : PuncturedTorusSkein R A →ₐ[R] PuncturedTorusSkein R A :=
      { toFun := fun a ↦ revEquiv A (sl2Act A g (revEquiv A a))
        map_one' := by simp
        map_mul' := fun a b ↦ by simp
        map_zero' := by simp
        map_add' := fun a b ↦ by simp
        commutes' := fun r ↦ by simp [Algebra.algebraMap_eq_smul_one] }
    have hF : F = (sl2Act A (swapConjSL2 g) : _ →ₐ[R] _) := by
      refine hom_ext ?_ ?_ ?_
      · rcases hg with rfl | rfl
        · simp [F, swapConjSL2_S]
        · simp [F, swapConjSL2_T]
      · rcases hg with rfl | rfl
        · simp [F, swapConjSL2_S]
        · simp [F, swapConjSL2_T]
      · rcases hg with rfl | rfl
        · have hzAlt_rev : revEquiv (R := R) A (zAlt A) = zAlt A := by
            rw [zAlt_eq, map_sub, map_smul, map_smul, revEquiv_mul, revEquiv_x, revEquiv_y,
              revEquiv_z, x_mul_y, smul_add, smul_smul, smul_smul, Units.mul_inv, one_smul,
              a_mul_a_sym]
          simp [F, swapConjSL2_S, hzAlt_rev]
        · have hyAlt_rev : revEquiv (R := R) A (yAlt A) = xAlt A := by
            rw [yAlt_eq, map_sub, map_smul, map_smul, revEquiv_mul, revEquiv_z, revEquiv_x,
              revEquiv_y, xAlt_eq]
          change revEquiv (R := R) A (sl2Act A ModularGroup.T (revEquiv A (z A))) =
            sl2Act A (swapConjSL2 ModularGroup.T) (z A)
          rw [revEquiv_z, ← tauPlus_def, tauPlus_z, hyAlt_rev, swapConjSL2_T, ← tauMinus_def,
            tauMinus_z]
    have happ := DFunLike.congr_fun hF (revEquiv A u)
    simpa [F] using happ
  | mul g₁ g₂ _ _ hg₁ hg₂ =>
    rw [map_mul, AlgEquiv.mul_apply, hg₁, hg₂, swapConjSL2_mul, map_mul, AlgEquiv.mul_apply]
  | inv g _ hg =>
    have hinv_u := hg (sl2Act A g⁻¹ u)
    rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply] at hinv_u
    apply_fun (sl2Act A (swapConjSL2 g⁻¹)) at hinv_u
    have hm : swapConjSL2 g⁻¹ * swapConjSL2 g = 1 := by
      rw [← swapConjSL2_mul, inv_mul_cancel, swapConjSL2_one]
    rw [← AlgEquiv.mul_apply, ← map_mul, hm, map_one, AlgEquiv.one_apply] at hinv_u
    exact hinv_u.symm

/-- Action of `revEquiv` on Chebyshev curves:
`revEquiv A (torusCurve A p q) = torusCurve A q p`. -/
@[simp]
theorem revEquiv_torusCurve (A : Rˣ) (p q : ℤ) :
    revEquiv (R := R) A (torusCurve A p q) = torusCurve A q p := by
  by_cases h0 : p = 0 ∧ q = 0
  · rcases h0 with ⟨rfl, rfl⟩; simp
  · have haeval : ∀ P : Polynomial R, ∀ b : PuncturedTorusSkein R A,
        revEquiv (R := R) A (Polynomial.aeval b P) = Polynomial.aeval (revEquiv A b) P := by
      intro P b
      induction P using Polynomial.induction_on' with
      | add f₁ f₂ hf₁ hf₂ => simp only [map_add, hf₁, hf₂]
      | monomial n c =>
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
          one_mul, map_smul, revEquiv_def, map_pow, MulOpposite.unop_pow]
    set g : ℕ := Int.gcd p q
    set p₀ : ℤ := p / (g : ℤ)
    set q₀ : ℤ := q / (g : ℤ)
    have hcop : Int.gcd p₀ q₀ = 1 :=
      Int.gcd_ediv_gcd_ediv_gcd (Nat.pos_of_ne_zero (mt Int.gcd_eq_zero_iff.mp h0))
    set γ₀ : SL(2, ℤ) := TorusSkein.coprimeSL2 p₀ q₀ hcop
    have hp : (g : ℤ) * p₀ = p := Int.mul_ediv_cancel' (Int.gcd_dvd_left p q)
    have hq : (g : ℤ) * q₀ = q := Int.mul_ediv_cancel' (Int.gcd_dvd_right p q)
    have hcol0 : ((γ₀ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = p₀ ∧
        ((γ₀ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = q₀ := ⟨rfl, rfl⟩
    have htc := torusCurve_eq_of_coprime_sl2 (R := R) (A := A) (p := p₀) (q := q₀) (d := (g : ℤ))
      (γ := γ₀) (Or.inl hcol0)
    rw [hp, hq] at htc
    rw [htc, haeval, revEquiv_sl2Act_aux, revEquiv_y]
    have hx : (x (R := R) A) = sl2Act A (ModularGroup.S⁻¹) (y A) := by
      have h := sl2Act_S (R := R) A
      have hSinv : (ModularGroup.S⁻¹ : SL(2, ℤ)) = -ModularGroup.S := by
        apply inv_eq_of_mul_eq_one_right
        apply Subtype.ext
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
          ModularGroup.coe_S]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hSinv, sl2Act_neg, h, sTwist_y]
    rw [hx, ← AlgEquiv.mul_apply, ← map_mul]
    have hcol : ((swapConjSL2 γ₀ * ModularGroup.S⁻¹ : SL(2, ℤ)) :
          Matrix (Fin 2) (Fin 2) ℤ) 0 1 = q₀ ∧
        ((swapConjSL2 γ₀ * ModularGroup.S⁻¹ : SL(2, ℤ)) :
          Matrix (Fin 2) (Fin 2) ℤ) 1 1 = p₀ := by
      have hSinv : (ModularGroup.S⁻¹ : SL(2, ℤ)) = -ModularGroup.S := by
        apply inv_eq_of_mul_eq_one_right
        apply Subtype.ext
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
          ModularGroup.coe_S]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hSinv, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
        Matrix.mul_apply, Fin.sum_univ_two]
      simp [swapConjSL2, hcol0.1, hcol0.2, ModularGroup.coe_S]
    rw [← torusCurve_eq_of_coprime_sl2 (A := A) (d := (g : ℤ)) (Or.inl hcol), hq, hp]

/-- Action of `revEquiv` on modified Chebyshev curves:
`revEquiv A (torusCurvePrime A p q) = torusCurvePrime A q p`. -/
@[simp]
theorem revEquiv_torusCurvePrime (A : Rˣ) (p q : ℤ) :
    revEquiv (R := R) A (torusCurvePrime A p q) = torusCurvePrime A q p := by
  by_cases h : p = 0 ∧ q = 0
  · rcases h with ⟨rfl, rfl⟩; simp
  · rw [torusCurvePrime_of_ne (by omega), torusCurvePrime_of_ne (by omega), revEquiv_torusCurve]

end Symmetries

end PuncturedTorusSkein

end KnotTheory
