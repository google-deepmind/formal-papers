module

public import PaperLib.KnotTheory.PuncturedTorusSkein.Algebra
public import TauCeti.NumberTheory.Modular.Relations

import PaperLib.NumberTheory.Modular.FreeProduct
import Mathlib.Tactic.Abel
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

/-!
# Mapping Class Group Action on $K_A(\Sigma_{1,1})$

This module constructs the elementary mapping class automorphisms `sTwist` ($S$), `uTwist` ($T S$),
`tauPlus` ($T$), and `tauMinus` ($T'$) on `KnotTheory.PuncturedTorusSkein R A`, assembles them
into group homomorphisms from $\mathrm{PSL}(2, \mathbb{Z})$ and $\mathrm{SL}(2, \mathbb{Z})$ into
$R$-algebra automorphisms of $K_A(\Sigma_{1,1})$, proves invariance of the central elements
$w, \partial, \eta$, and establishes equivariance of the puncture-filling homomorphism
`fillPunctureAlgHom`.

## Main declarations

* `KnotTheory.PuncturedTorusSkein.sTwist`, `KnotTheory.PuncturedTorusSkein.uTwist`:
  elementary order-2 and order-3 $R$-algebra automorphisms of $K_A(\Sigma_{1,1})$.
* `KnotTheory.PuncturedTorusSkein.psl2zAct`, `KnotTheory.PuncturedTorusSkein.sl2Act`,
  `KnotTheory.PuncturedTorusSkein.tauPlus`, `KnotTheory.PuncturedTorusSkein.tauMinus`:
  $\mathrm{PSL}(2, \mathbb{Z})$ and $\mathrm{SL}(2, \mathbb{Z})$ mapping class actions on
  $K_A(\Sigma_{1,1})$ fixing $w, \partial, \eta$.
* `KnotTheory.PuncturedTorusSkein.fillPunctureAlgHom_sl2Act`:
  $\mathrm{SL}(2, \mathbb{Z})$-equivariance of puncture filling $\iota \colon K_A(\Sigma_{1,1}) \to
  K_A(T^2)$.

## References

* Siki Wang, Helen Wong, *Fast Algorithm for Multiplication on the Skein Algebra of One-hole
  Torus*, arXiv:2405.20159 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace KnotTheory

namespace PuncturedTorusSkein

section ElementaryTwists

open Matrix
open scoped MatrixGroups

variable {R : Type*} [CommRing R]

private lemma a_mul_a_mcg (A : Rˣ) : A.val * A.val = (A ^ 2 : Rˣ).val := by
  rw [← Units.val_mul, ← sq]

private lemma a_mul_a_sq_mcg (A : Rˣ) : A.val * (A ^ 2 : Rˣ).val = (A ^ 3 : Rˣ).val := by
  rw [← Units.val_mul, ← pow_succ']

private lemma a_inv_mul_sq_mcg (A : Rˣ) : (↑A⁻¹ : R) * (A ^ 2 : Rˣ).val = A.val := by
  rw [← Units.val_mul]; exact congr_arg Units.val (by group)

private lemma a_mul_inv_sq_mcg (A : Rˣ) : A.val * (A ^ (-2 : ℤ) : Rˣ).val = (↑A⁻¹ : R) := by
  rw [← Units.val_mul]; exact congr_arg Units.val (by group)

private lemma a_mul_a_inv_mcg (A : Rˣ) : A.val * (↑A⁻¹ : R) = 1 := Units.mul_inv A

private lemma val_zpow_neg_two_mcg (A : Rˣ) : (A ^ (-2 : ℤ) : Rˣ).val = (↑A⁻¹ : R) ^ 2 := by
  rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, _root_.zpow_neg, zpow_natCast, ← inv_pow,
    Units.val_pow_eq_pow_val]

private lemma val_zpow_neg_three_mcg (A : Rˣ) :
    (↑A⁻¹ : R) * (A ^ (-2 : ℤ) : Rˣ).val = (A ^ (-3 : ℤ) : Rˣ).val := by
  rw [← Units.val_mul]; exact congr_arg Units.val (by group)

private lemma val_zpow_neg_two_mul_a_sq_mcg (A : Rˣ) :
    (A ^ (-2 : ℤ) : Rˣ).val * (A ^ 2 : Rˣ).val = 1 := by
  rw [← Units.val_mul, ← Units.val_one]; exact congr_arg Units.val (by group)

private lemma val_zpow_neg_two_mul_a_cube_mcg (A : Rˣ) :
    (A ^ (-2 : ℤ) : Rˣ).val * (A ^ 3 : Rˣ).val = A.val := by
  rw [← Units.val_mul]; exact congr_arg Units.val (by group)

private lemma y_mul_x_norm_mcg (A : Rˣ) :
    y (R := R) A * x A =
      (A ^ 2 : Rˣ).val • (x A * y A) - ((A ^ 3 : Rˣ).val - (↑A⁻¹ : R)) • z A := by
  have h := qCommutator_x_y (R := R) A
  rw [qCommutator_def, qDiffSq_def, sub_smul] at h
  have h1 := congr_arg (A.val • ·) h
  simp only [smul_sub, smul_smul, a_mul_a_mcg, a_mul_a_inv_mcg, one_smul, a_mul_a_sq_mcg,
    a_mul_inv_sq_mcg] at h1
  rw [sub_eq_iff_eq_add] at h1
  rw [h1, sub_smul]
  abel

private lemma a_mul_y_mul_x (A : Rˣ) :
    A.val • (y (R := R) A * x A) = (A ^ 2 : Rˣ).val • zAlt A + z A := by
  rw [y_mul_x, smul_add, smul_smul, smul_smul, a_mul_a_mcg, a_mul_a_inv_mcg, one_smul]

private lemma qCommutator_y_x (A : Rˣ) :
    qCommutator A (y (R := R) A) (x A) = qDiffSq A • zAlt A := by
  rw [qCommutator_def, qDiffSq_def, y_mul_x, x_mul_y, sub_smul]
  simp only [smul_add, smul_smul, Units.mul_inv, Units.inv_mul, one_smul, ← sq,
    ← Units.val_pow_eq_pow_val, val_zpow_neg_two_mcg]
  abel

private lemma qCommutator_zAlt_y (A : Rˣ) :
    qCommutator A (zAlt (R := R) A) (y A) = qDiffSq A • x A := by
  have hq : qCommutator A (y (R := R) A) (z A) = qDiffSq A • x A := qCommutator_y_z A
  have hyxy : y (R := R) A * x A * y A =
      (A ^ 2 : Rˣ).val • (x A * y A ^ 2) - ((A ^ 3 : Rˣ).val - (↑A⁻¹ : R)) • (z A * y A) := by
    rw [y_mul_x_norm_mcg, sub_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc (x A), ← sq]
  have hzAlt_l : A.val • (zAlt (R := R) A * y A) =
      (A ^ 2 : Rˣ).val • (x A * y A ^ 2) - (A ^ 3 : Rˣ).val • (z A * y A) := by
    rw [zAlt_eq, sub_mul, smul_mul_assoc, smul_mul_assoc, smul_sub, smul_smul, smul_smul,
      a_mul_a_mcg, a_mul_a_sq_mcg, mul_assoc (x A), ← sq]
  have hzAlt_r : (↑A⁻¹ : R) • (y (R := R) A * zAlt A) =
      (A ^ 2 : Rˣ).val • (x A * y A ^ 2) - ((A ^ 3 : Rˣ).val - (↑A⁻¹ : R)) • (z A * y A) -
        A.val • (y A * z A) := by
    rw [zAlt_eq, mul_sub, mul_smul_comm, mul_smul_comm, smul_sub, smul_smul, smul_smul,
      Units.inv_mul, one_smul, a_inv_mul_sq_mcg, ← mul_assoc, hyxy]
  rw [qCommutator_def, hzAlt_l, hzAlt_r, ← hq, qCommutator_def, sub_smul]
  abel

private lemma qCommutator_x_zAlt (A : Rˣ) :
    qCommutator A (x (R := R) A) (zAlt A) = qDiffSq A • y A := by
  have hq : qCommutator A (z (R := R) A) (x A) = qDiffSq A • y A := qCommutator_z_x A
  have hyx_x : (A ^ (-2 : ℤ) : Rˣ).val • (y (R := R) A * x A ^ 2) =
      x A * y A * x A - (A.val - (A ^ (-3 : ℤ) : Rˣ).val) • (z A * x A) := by
    have h := congr_arg (fun t ↦ (A ^ (-2 : ℤ) : Rˣ).val • (t * x A))
      (y_mul_x_norm_mcg (R := R) A)
    have hcoef : (A ^ (-2 : ℤ) : Rˣ).val * ((A ^ 3 : Rˣ).val - (↑A⁻¹ : R)) =
        A.val - (A ^ (-3 : ℤ) : Rˣ).val := by
      rw [mul_sub, val_zpow_neg_two_mul_a_cube_mcg, mul_comm, val_zpow_neg_three_mcg]
    simp only [sub_mul, smul_sub, smul_mul_assoc, smul_smul, val_zpow_neg_two_mul_a_sq_mcg,
      one_smul, hcoef, mul_assoc] at h
    rw [← sq] at h
    rw [h, ← mul_assoc]
  have h_zAlt_1 :
      zAlt (R := R) A = (↑A⁻¹ : R) • (y A * x A) - (A ^ (-2 : ℤ) : Rˣ).val • z A := by
    have h := congr_arg ((↑A⁻¹ : R) • ·) (y_mul_x (R := R) A)
    simp only [smul_add, smul_smul, Units.inv_mul, one_smul, ← sq, ← val_zpow_neg_two_mcg] at h
    exact eq_sub_of_add_eq h.symm
  have hzAlt_l : A.val • (x (R := R) A * zAlt A) =
      x A * y A * x A - (↑A⁻¹ : R) • (x A * z A) := by
    rw [h_zAlt_1, mul_sub, mul_smul_comm, mul_smul_comm, smul_sub, smul_smul, smul_smul,
      Units.mul_inv, one_smul, a_mul_inv_sq_mcg, ← mul_assoc]
  have hzAlt_r : (↑A⁻¹ : R) • (zAlt (R := R) A * x A) =
      x A * y A * x A - (A.val - (A ^ (-3 : ℤ) : Rˣ).val) • (z A * x A) -
        (A ^ (-3 : ℤ) : Rˣ).val • (z A * x A) := by
    rw [h_zAlt_1, sub_mul, smul_mul_assoc, smul_mul_assoc, smul_sub, smul_smul, smul_smul,
      val_zpow_neg_three_mcg, ← sq, ← val_zpow_neg_two_mcg, mul_assoc (y A), ← sq, hyx_x]
  rw [qCommutator_def, hzAlt_l, hzAlt_r, ← hq, qCommutator_def, sub_smul]
  abel

private lemma casimirExpr_cyclic_triple (A : Rˣ) :
    casimirExpr A (x A) (y A) (z A) = casimirExpr A (y A) (z A) (x A) ∧
    casimirExpr A (y A) (z A) (x A) = casimirExpr A (z A) (x A) (y A) := by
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
  exact ⟨hc1, hc2⟩

private lemma casimirExpr_y_x_zAlt (A : Rˣ) :
    casimirExpr A (y (R := R) A) (x A) (zAlt A) = w A := by
  have hzAlt_sq : (A ^ 2 : Rˣ).val • zAlt (R := R) A ^ 2 - A.val • (y A * x A * zAlt A) =
      -(z A * zAlt A) := by
    have hsm : A.val • (y A * x A * zAlt A) = (A.val • (y A * x A)) * zAlt A :=
      (smul_mul_assoc _ _ _).symm
    rw [sq (zAlt A), hsm, a_mul_y_mul_x, add_mul, smul_mul_assoc]
    abel
  have hzzAlt : z (R := R) A * zAlt A =
      A.val • (z A * x A * y A) - (A ^ 2 : Rˣ).val • z A ^ 2 := by
    rw [zAlt_eq, mul_sub, mul_smul_comm, mul_smul_comm, ← mul_assoc, ← sq]
  have hw_cy : casimirExpr A (z (R := R) A) (x A) (y A) = w A := by
    obtain ⟨h1, h2⟩ := casimirExpr_cyclic_triple (R := R) A
    rw [← h2, ← h1, w_def]
  rw [← hw_cy, casimirExpr_def, casimirExpr_def]
  have hassoc :
      (A ^ 2 : Rˣ).val • y A ^ 2 + (A ^ (-2 : ℤ) : Rˣ).val • x A ^ 2 +
          (A ^ 2 : Rˣ).val • zAlt A ^ 2 - A.val • (y A * x A * zAlt A) =
        (A ^ 2 : Rˣ).val • y A ^ 2 + (A ^ (-2 : ℤ) : Rˣ).val • x A ^ 2 +
          ((A ^ 2 : Rˣ).val • zAlt A ^ 2 - A.val • (y A * x A * zAlt A)) := by
    abel
  rw [hassoc, hzAlt_sq, hzzAlt]
  abel

/-- The $S$-matrix mapping class automorphism on $K_A(\Sigma_{1,1})$ induced by
$\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} \in \mathrm{SL}(2, \mathbb{Z})$, sending
$(x, y, z) \mapsto (y, x, z'')$. -/
noncomputable def sTwist (A : Rˣ) : PuncturedTorusSkein R A ≃ₐ[R] PuncturedTorusSkein R A :=
  let f : PuncturedTorusSkein R A →ₐ[R] PuncturedTorusSkein R A :=
    liftOfTriple A (y A) (x A) (zAlt A) (qCommutator_y_x A) (qCommutator_zAlt_y A)
      (qCommutator_x_zAlt A)
  have hf_zAlt : f (zAlt A) = z A := by
    rw [zAlt_eq, map_sub, map_smul, map_smul, map_mul]
    simp only [f, liftOfTriple_x, liftOfTriple_y, liftOfTriple_z]
    rw [y_mul_x, smul_add, smul_smul, smul_smul, a_mul_a_mcg, a_mul_a_inv_mcg, one_smul]
    abel
  have hf_sq : f.comp f = AlgHom.id R (PuncturedTorusSkein R A) := by
    refine hom_ext ?_ ?_ ?_
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, f, liftOfTriple_x, liftOfTriple_y]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, f, liftOfTriple_x, liftOfTriple_y]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply]
      rw [show f (z A) = zAlt A from liftOfTriple_z, hf_zAlt]
  AlgEquiv.ofAlgHom f f hf_sq hf_sq

@[simp] theorem sTwist_x (A : Rˣ) : sTwist (R := R) A (x A) = y A := by simp [sTwist]

@[simp] theorem sTwist_y (A : Rˣ) : sTwist (R := R) A (y A) = x A := by simp [sTwist]

@[simp] theorem sTwist_z (A : Rˣ) : sTwist (R := R) A (z A) = zAlt A := by simp [sTwist]

@[simp]
theorem sTwist_zAlt (A : Rˣ) : sTwist (R := R) A (zAlt A) = z A := by
  rw [zAlt_eq, map_sub, map_smul, map_mul, map_smul, sTwist_x, sTwist_y, sTwist_z, y_mul_x,
    smul_add, smul_smul, smul_smul, a_mul_a_mcg, a_mul_a_inv_mcg, one_smul]
  abel

@[simp]
theorem sTwist_symm (A : Rˣ) : (sTwist (R := R) A).symm = sTwist A := by
  apply algEquiv_ext <;> rw [AlgEquiv.symm_apply_eq] <;> simp

@[simp]
theorem sTwist_sq (A : Rˣ) : sTwist (R := R) A ^ 2 = 1 := by
  apply algEquiv_ext <;> simp [pow_two]

@[simp]
theorem sTwist_w (A : Rˣ) : sTwist (R := R) A (w A) = w A := by
  conv_lhs =>
    rw [w_def, casimirExpr_def, map_sub, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      map_pow, map_pow, map_pow, map_mul, map_mul, sTwist_x, sTwist_y, sTwist_z, ← casimirExpr_def]
  exact casimirExpr_y_x_zAlt A

@[simp]
theorem sTwist_boundaryLoop (A : Rˣ) :
    sTwist (R := R) A (boundaryLoop A) = boundaryLoop A := by
  rw [boundaryLoop_eq, map_sub, map_smul, map_one, sTwist_w]

@[simp]
theorem sTwist_eta (A : Rˣ) : sTwist (R := R) A (eta A) = eta A := by
  rw [eta_def, map_add, map_smul, map_one, sTwist_boundaryLoop]

/-- The order-three cyclic mapping class automorphism on $K_A(\Sigma_{1,1})$ induced by
$T S = \begin{pmatrix} 1 & -1 \\ 1 & 0 \end{pmatrix} \in \mathrm{SL}(2, \mathbb{Z})$, sending
$(x, y, z) \mapsto (z, x, y)$. -/
noncomputable def uTwist (A : Rˣ) : PuncturedTorusSkein R A ≃ₐ[R] PuncturedTorusSkein R A :=
  let f : PuncturedTorusSkein R A →ₐ[R] PuncturedTorusSkein R A :=
    liftOfTriple A (z A) (x A) (y A) (qCommutator_z_x A) (qCommutator_y_z A) (qCommutator_x_y A)
  let g : PuncturedTorusSkein R A →ₐ[R] PuncturedTorusSkein R A :=
    liftOfTriple A (y A) (z A) (x A) (qCommutator_y_z A) (qCommutator_x_y A) (qCommutator_z_x A)
  AlgEquiv.ofAlgHom f g (by apply hom_ext <;> simp [f, g]) (by apply hom_ext <;> simp [f, g])

@[simp] theorem uTwist_x (A : Rˣ) : uTwist (R := R) A (x A) = z A := by simp [uTwist]

@[simp] theorem uTwist_y (A : Rˣ) : uTwist (R := R) A (y A) = x A := by simp [uTwist]

@[simp] theorem uTwist_z (A : Rˣ) : uTwist (R := R) A (z A) = y A := by simp [uTwist]

@[simp] theorem uTwist_symm_x (A : Rˣ) : (uTwist (R := R) A).symm (x A) = y A := by
  simp [uTwist]

@[simp] theorem uTwist_symm_y (A : Rˣ) : (uTwist (R := R) A).symm (y A) = z A := by
  simp [uTwist]

@[simp] theorem uTwist_symm_z (A : Rˣ) : (uTwist (R := R) A).symm (z A) = x A := by
  simp [uTwist]

@[simp]
theorem uTwist_cube (A : Rˣ) : uTwist (R := R) A ^ 3 = 1 := by
  apply algEquiv_ext <;> simp [pow_three]

@[simp]
theorem uTwist_w (A : Rˣ) : uTwist (R := R) A (w A) = w A := by
  obtain ⟨hcy1, hcy2⟩ := casimirExpr_cyclic_triple (R := R) A
  conv_lhs =>
    rw [w_def, casimirExpr_def, map_sub, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      map_pow, map_pow, map_pow, map_mul, map_mul, uTwist_x, uTwist_y, uTwist_z, ← casimirExpr_def,
      ← hcy2, ← hcy1]
  exact (w_def A).symm

@[simp]
theorem uTwist_boundaryLoop (A : Rˣ) :
    uTwist (R := R) A (boundaryLoop A) = boundaryLoop A := by
  rw [boundaryLoop_eq, map_sub, map_smul, map_one, uTwist_w]

@[simp]
theorem uTwist_eta (A : Rˣ) : uTwist (R := R) A (eta A) = eta A := by
  rw [eta_def, map_add, map_smul, map_one, uTwist_boundaryLoop]

end ElementaryTwists

section ModularAction

open Matrix
open scoped MatrixGroups

variable {R : Type*} [CommRing R]

/-- The $\mathrm{PSL}(2, \mathbb{Z})$ mapping class group action on $K_A(\Sigma_{1,1})$
constructed via `(ℤ/2ℤ) * (ℤ/3ℤ) ≃* PSL(2, ℤ)` sending `[S] ↦ sTwist A` and
`[T S] ↦ uTwist A`. -/
noncomputable def psl2zAct (A : Rˣ) :
    PSL(2, ℤ) →* (PuncturedTorusSkein R A ≃ₐ[R] PuncturedTorusSkein R A) :=
  ModularGroup.psl2zLift (sTwist A) (uTwist A) (sTwist_sq A) (uTwist_cube A)

@[simp]
theorem psl2zAct_coe_S (A : Rˣ) :
    psl2zAct (R := R) A (ModularGroup.S : PSL(2, ℤ)) = sTwist A := by
  rw [psl2zAct, ModularGroup.psl2zLift_coe_S]

@[simp]
theorem psl2zAct_coe_T_mul_coe_S (A : Rˣ) :
    psl2zAct (R := R) A ((ModularGroup.T : PSL(2, ℤ)) * ModularGroup.S) = uTwist A := by
  rw [psl2zAct, ModularGroup.psl2zLift_coe_T_mul_coe_S]

@[simp]
theorem psl2zAct_coe_T (A : Rˣ) :
    psl2zAct (R := R) A (ModularGroup.T : PSL(2, ℤ)) = uTwist A * sTwist A := by
  have hT : (ModularGroup.T : PSL(2, ℤ)) =
      ((ModularGroup.T : PSL(2, ℤ)) * ModularGroup.S) * ModularGroup.S := by
    rw [mul_assoc, ← sq, TauCeti.ModularGroup.coe_S_sq, mul_one]
  conv_lhs => rw [hT]
  rw [map_mul, psl2zAct_coe_T_mul_coe_S, psl2zAct_coe_S]

@[simp]
theorem psl2zAct_coe_tPrime (A : Rˣ) :
    psl2zAct (R := R) A (TauCeti.ModularGroup.tPrime : PSL(2, ℤ)) =
      uTwist A ^ 2 * sTwist A := by
  rw [← TauCeti.ModularGroup.coe_T_mul_coe_S_sq_mul_coe_S, map_mul, map_pow,
    psl2zAct_coe_T_mul_coe_S, psl2zAct_coe_S]

/-- Every element of $\mathrm{PSL}(2, \mathbb{Z})$ fixes the Casimir element $w$. -/
@[simp]
theorem psl2zAct_w (A : Rˣ) (γ : PSL(2, ℤ)) : psl2zAct (R := R) A γ (w A) = w A := by
  have hγ : γ ∈ Subgroup.closure {(ModularGroup.S : PSL(2, ℤ)),
      (ModularGroup.T : PSL(2, ℤ)) * ModularGroup.S} := by
    rw [TauCeti.ModularGroup.closure_coe_S_coe_T_mul_coe_S]; trivial
  induction hγ using Subgroup.closure_induction with
  | one => simp
  | mem g hg => rcases hg with rfl | rfl <;> simp
  | mul g₁ g₂ _ _ hg₁ hg₂ => rw [map_mul, AlgEquiv.mul_apply, hg₂, hg₁]
  | inv g _ hg =>
    calc psl2zAct A g⁻¹ (w A) = psl2zAct A g⁻¹ (psl2zAct A g (w A)) := by rw [hg]
      _ = (psl2zAct A (g⁻¹ * g)) (w A) := by rw [map_mul, AlgEquiv.mul_apply]
      _ = w A := by simp

/-- Every element of $\mathrm{PSL}(2, \mathbb{Z})$ fixes the boundary loop $\partial$. -/
@[simp]
theorem psl2zAct_boundaryLoop (A : Rˣ) (γ : PSL(2, ℤ)) :
    psl2zAct (R := R) A γ (boundaryLoop A) = boundaryLoop A := by
  rw [boundaryLoop_eq, map_sub, map_smul, map_one, psl2zAct_w]

/-- Every element of $\mathrm{PSL}(2, \mathbb{Z})$ fixes $\eta = \partial + A^2 + A^{-2}$. -/
@[simp]
theorem psl2zAct_eta (A : Rˣ) (γ : PSL(2, ℤ)) :
    psl2zAct (R := R) A γ (eta A) = eta A := by
  rw [eta_def, map_add, map_smul, map_one, psl2zAct_boundaryLoop]

/-- The $\mathrm{SL}(2, \mathbb{Z})$ mapping class group action on $K_A(\Sigma_{1,1})$ factoring
through `psl2zAct`. -/
noncomputable def sl2Act (A : Rˣ) :
    Matrix.SpecialLinearGroup (Fin 2) ℤ →*
      (PuncturedTorusSkein R A ≃ₐ[R] PuncturedTorusSkein R A) :=
  (psl2zAct A).comp (QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℤ)))

/-- Definitional factorization of `sl2Act` through `psl2zAct`. -/
theorem sl2Act_def (A : Rˣ) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    sl2Act (R := R) A γ = psl2zAct A (γ : PSL(2, ℤ)) := by
  rw [sl2Act]; rfl

@[simp]
theorem sl2Act_neg (A : Rˣ) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    sl2Act (R := R) A (-γ) = sl2Act A γ := by
  rw [sl2Act_def, sl2Act_def]
  have hneg : ((-γ : SL(2, ℤ)) : PSL(2, ℤ)) = (γ : PSL(2, ℤ)) := by
    apply QuotientGroup.eq.mpr
    rw [Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
    right
    rw [inv_neg, neg_mul, inv_mul_cancel]
  rw [hneg]

@[simp]
theorem sl2Act_S (A : Rˣ) : sl2Act (R := R) A ModularGroup.S = sTwist A := by
  rw [sl2Act_def]; exact psl2zAct_coe_S A

@[simp]
theorem sl2Act_T_mul_S (A : Rˣ) :
    sl2Act (R := R) A (ModularGroup.T * ModularGroup.S) = uTwist A := by
  rw [sl2Act_def, QuotientGroup.mk_mul, psl2zAct_coe_T_mul_coe_S]

@[simp]
theorem sl2Act_T (A : Rˣ) :
    sl2Act (R := R) A ModularGroup.T = uTwist A * sTwist A := by
  rw [sl2Act_def]; exact psl2zAct_coe_T A

@[simp]
theorem sl2Act_tPrime (A : Rˣ) :
    sl2Act (R := R) A TauCeti.ModularGroup.tPrime = uTwist A ^ 2 * sTwist A := by
  rw [sl2Act_def]; exact psl2zAct_coe_tPrime A

@[simp]
theorem sl2Act_w (A : Rˣ) (γ : SL(2, ℤ)) : sl2Act (R := R) A γ (w A) = w A := by
  rw [sl2Act_def]; exact psl2zAct_w A γ

@[simp]
theorem sl2Act_boundaryLoop (A : Rˣ) (γ : SL(2, ℤ)) :
    sl2Act (R := R) A γ (boundaryLoop A) = boundaryLoop A := by
  rw [sl2Act_def]; exact psl2zAct_boundaryLoop A γ

@[simp]
theorem sl2Act_eta (A : Rˣ) (γ : SL(2, ℤ)) :
    sl2Act (R := R) A γ (eta A) = eta A := by
  rw [sl2Act_def]; exact psl2zAct_eta A γ

/-- The upper-triangular Dehn twist $T = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ acting on
$K_A(\Sigma_{1,1})$. -/
noncomputable def tauPlus (A : Rˣ) : PuncturedTorusSkein R A ≃ₐ[R] PuncturedTorusSkein R A :=
  sl2Act A ModularGroup.T

/-- Definitional formula for `tauPlus`. -/
theorem tauPlus_def (A : Rˣ) : tauPlus (R := R) A = sl2Act A ModularGroup.T := by
  rw [tauPlus]

@[simp] theorem tauPlus_x (A : Rˣ) : tauPlus (R := R) A (x A) = x A := by
  rw [tauPlus_def, sl2Act_T, AlgEquiv.mul_apply, sTwist_x, uTwist_y]

@[simp] theorem tauPlus_y (A : Rˣ) : tauPlus (R := R) A (y A) = z A := by
  rw [tauPlus_def, sl2Act_T, AlgEquiv.mul_apply, sTwist_y, uTwist_x]

@[simp] theorem tauPlus_z (A : Rˣ) : tauPlus (R := R) A (z A) = yAlt A := by
  rw [tauPlus_def, sl2Act_T, AlgEquiv.mul_apply, sTwist_z, zAlt_eq, map_sub, map_smul, map_mul,
    map_smul, uTwist_x, uTwist_y, uTwist_z, yAlt_eq]

@[simp] theorem tauPlus_eta (A : Rˣ) : tauPlus (R := R) A (eta A) = eta A := by
  rw [tauPlus_def, sl2Act_eta]

/-- The lower-triangular Dehn twist $T' = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$ acting on
$K_A(\Sigma_{1,1})$ (`\tw` in skein coordinates $(i, j) \mapsto (i, i + j)$). -/
noncomputable def tauMinus (A : Rˣ) : PuncturedTorusSkein R A ≃ₐ[R] PuncturedTorusSkein R A :=
  sl2Act A TauCeti.ModularGroup.tPrime

/-- Definitional formula for `tauMinus`. -/
theorem tauMinus_def (A : Rˣ) :
    tauMinus (R := R) A = sl2Act A TauCeti.ModularGroup.tPrime := by
  rw [tauMinus]

@[simp] theorem tauMinus_x (A : Rˣ) : tauMinus (R := R) A (x A) = z A := by
  rw [tauMinus_def, sl2Act_tPrime, sq, mul_assoc, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
    sTwist_x, uTwist_y, uTwist_x]

@[simp] theorem tauMinus_y (A : Rˣ) : tauMinus (R := R) A (y A) = y A := by
  rw [tauMinus_def, sl2Act_tPrime, sq, mul_assoc, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
    sTwist_y, uTwist_x, uTwist_z]

@[simp] theorem tauMinus_z (A : Rˣ) : tauMinus (R := R) A (z A) = xAlt A := by
  rw [tauMinus_def, sl2Act_tPrime, sq, mul_assoc, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
    sTwist_z, zAlt_eq, map_sub, map_smul, map_mul, map_smul, uTwist_x, uTwist_y, uTwist_z,
    map_sub, map_smul, map_mul, map_smul, uTwist_z, uTwist_x, uTwist_y, xAlt_eq]

@[simp] theorem tauMinus_zAlt (A : Rˣ) : tauMinus (R := R) A (zAlt A) = x A := by
  rw [zAlt_eq, map_sub, map_smul, map_mul, map_smul, tauMinus_x, tauMinus_y, tauMinus_z, z_mul_y,
    smul_add, smul_smul, smul_smul, a_mul_a_mcg, a_mul_a_inv_mcg, one_smul]
  abel

@[simp] theorem tauMinus_eta (A : Rˣ) : tauMinus (R := R) A (eta A) = eta A := by
  rw [tauMinus_def, sl2Act_eta]

/-- Puncture filling intertwines the $\mathrm{SL}(2, \mathbb{Z})$ mapping class group actions on
$K_A(\Sigma_{1,1})$ and $K_A(T^2)$. -/
theorem fillPunctureAlgHom_sl2Act (A : Rˣ) (γ : SL(2, ℤ)) (u : PuncturedTorusSkein R A) :
    fillPunctureAlgHom A (sl2Act A γ u) =
      TorusSkein.sl2Act R A γ (fillPunctureAlgHom A u) := by
  suffices h : (fillPunctureAlgHom A).comp (sl2Act A γ : _ →ₐ[R] _) =
      (TorusSkein.sl2Act R A γ : _ →ₐ[R] _).comp (fillPunctureAlgHom A) from
    DFunLike.congr_fun h u
  have hγ : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T * ModularGroup.S} := by
    rw [TauCeti.Matrix.SpecialLinearGroup.closure_S_T_mul_S]; trivial
  induction hγ using Subgroup.closure_induction with
  | one =>
    apply hom_ext <;> simp
  | mem g hg =>
    rcases hg with rfl | rfl
    · apply hom_ext
      · simp [ModularGroup.coe_S]
      · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, sl2Act_S, sTwist_y,
          fillPunctureAlgHom_x, fillPunctureAlgHom_y, TorusSkein.sl2Act_curve,
          ModularGroup.coe_S, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, mul_zero, mul_one, zero_add]
        exact (TorusSkein.curve_neg R A 1 0).symm.trans (by ring_nf)
      · simp [ModularGroup.coe_S, ← TorusSkein.curve_neg R A 1 (-1)]
    · apply hom_ext
      · simp [ModularGroup.coe_T, ModularGroup.coe_S]
      · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, sl2Act_T_mul_S, uTwist_y,
          fillPunctureAlgHom_x, fillPunctureAlgHom_y, TorusSkein.sl2Act_curve,
          Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
          ModularGroup.coe_T, ModularGroup.coe_S, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, mul_one, zero_add, add_zero]
        exact (TorusSkein.curve_neg R A 1 0).symm.trans (by ring_nf)
      · simp [ModularGroup.coe_T, ModularGroup.coe_S]
  | mul g₁ g₂ _ _ hg₁ hg₂ =>
    apply DFunLike.ext
    intro a
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, map_mul, AlgEquiv.mul_apply]
    have h2 := DFunLike.congr_fun hg₂ a
    have h1 := DFunLike.congr_fun hg₁ (sl2Act A g₂ a)
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h1 h2
    rw [h1, h2]
  | inv g _ hg =>
    apply DFunLike.ext
    intro a
    have hg_app := DFunLike.congr_fun hg (sl2Act A g⁻¹ a)
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hg_app
    have h1 : sl2Act A g (sl2Act A g⁻¹ a) = a := by
      rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]
    rw [h1] at hg_app
    apply_fun TorusSkein.sl2Act R A g⁻¹ at hg_app
    rw [← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, AlgEquiv.one_apply] at hg_app
    exact hg_app.symm

end ModularAction

end PuncturedTorusSkein

end KnotTheory
