/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.NonlinearProgramming.DerivativeFree.MinimumFrobenius
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.CStarAlgebra.Basic

/-!
# Poisedness Preservation and Underdetermined Fully Linear Error Bounds

Minimum Frobenius norm Lagrange polynomial bases, `Λ`-poisedness on Euclidean closed balls,
Kronecker interpolation and exact affine reproduction, spectral conditioning and orthogonal
(including Householder coordinate-reflection) invariance of `Λ`-poisedness, exact `1`-poisedness of
the `(2n + 1)`-point orthogonal cross-stencil, and underdetermined `C¹` fully linear gradient and
value error bounds.

## Main declarations

- **Lagrange basis and `Λ`-poisedness**: `PaperLib.Optimization.mfnLagrangeSol`,
  `PaperLib.Optimization.mfnLagrangeMult`, `PaperLib.Optimization.mfnLagrangeConst`,
  `PaperLib.Optimization.mfnLagrangeGrad`, `PaperLib.Optimization.mfnLagrangeHess`,
  `PaperLib.Optimization.mfnLagrangePoly`, `PaperLib.Optimization.mfnLagrangePoly_shift`,
  `PaperLib.Optimization.mfnLagrangeSol_kkt_of_isUnit`,
  `PaperLib.Optimization.isMinOn_mfnLagrangian_mfnLagrangeSol`,
  `PaperLib.Optimization.IsLambdaPoised`,
  `PaperLib.Optimization.bddAbove_abs_mfnLagrangePoly_closedBall`,
  `PaperLib.Optimization.isLambdaPoised_iff_sSup`.
- **Kronecker property, minimum-norm interpolant, and affine reproduction**:
  `PaperLib.Optimization.mfnLagrangePoly_apply_node`,
  `PaperLib.Optimization.mfnLagrangePoly_apply_self`,
  `PaperLib.Optimization.mfnLagrangePoly_apply_of_ne`,
  `PaperLib.Optimization.mfnInterpQuadratic`,
  `PaperLib.Optimization.sum_smul_mfnLagrangePoly_eq`,
  `PaperLib.Optimization.sum_mfnLagrangePoly_mul_affine`,
  `PaperLib.Optimization.sum_mfnLagrangePoly_eq_one`,
  `PaperLib.Optimization.sum_mfnLagrangePoly_smul_shift_eq`.
- **Orthogonal and reflection invariance**:
  `PaperLib.Optimization.mfnCongruenceMatrix_mem_unitaryGroup`,
  `PaperLib.Optimization.norm_mfnKKTMatrix_orth`,
  `PaperLib.Optimization.norm_inv_mfnKKTMatrix_orth`,
  `PaperLib.Optimization.cond_mfnKKTMatrix_orth`,
  `PaperLib.Optimization.mfnLagrangePoly_orth_apply`,
  `PaperLib.Optimization.sSup_abs_mfnLagrangePoly_orth_closedBall`,
  `PaperLib.Optimization.isLambdaPoised_orth_iff`,
  `PaperLib.Optimization.isLambdaPoised_coordReflect_iff`.
- **Orthogonal cross-stencil `1`-poisedness**:
  `PaperLib.Optimization.mfnLagrangePoly_crossStencil_inl`,
  `PaperLib.Optimization.mfnLagrangePoly_crossStencil_inr_inl`,
  `PaperLib.Optimization.mfnLagrangePoly_crossStencil_inr_inr`,
  `PaperLib.Optimization.sSup_abs_mfnLagrangePoly_crossStencil_inl`,
  `PaperLib.Optimization.sSup_abs_mfnLagrangePoly_crossStencil_inr_inl`,
  `PaperLib.Optimization.sSup_abs_mfnLagrangePoly_crossStencil_inr_inr`,
  `PaperLib.Optimization.isLambdaPoised_crossStencil`,
  `PaperLib.Optimization.isLambdaPoised_crossStencil_orth`.
- **Underdetermined `C¹` fully linear error bounds**:
  `PaperLib.Optimization.abs_sub_sub_inner_le_half_mul_norm_sq`,
  `PaperLib.Optimization.norm_grad_sub_grad_model_le_kappaEg`,
  `PaperLib.Optimization.abs_sub_quadraticModel_le_kappaEf`,
  `PaperLib.Optimization.abs_sub_quadraticModel_le_kappaEf_of_mem_center`.

## References

* Donghan Wu, Pengcheng Xie, *Parallel Model-Based Derivative-Free Optimization via Rank-Two KKT
  Updates*, arXiv:2607.24813 (2026) (source licensed under CC0 1.0).
-/

public section

open Matrix Set
open scoped Gradient InnerProductSpace Matrix.Norms.L2Operator
open Optimization

namespace PaperLib.Optimization

/-! ### Section 1: Minimum Frobenius Norm Lagrange Basis and `Λ`-Poisedness -/

section LagrangeDefs
variable {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq ι] [DecidableEq m]

/-- KKT solution vector `(mfnKKTMatrix y)⁻¹ *ᵥ Sum.elim (Pi.single i 1) 0` for the `i`-th minimum
Frobenius norm Lagrange polynomial. -/
noncomputable def mfnLagrangeSol (y : m → EuclideanSpace ℝ ι) (i : m) :
    m ⊕ (Unit ⊕ ι) → ℝ :=
  (mfnKKTMatrix y)⁻¹ *ᵥ Sum.elim (Pi.single i 1) 0

lemma mfnLagrangeSol_def (y : m → EuclideanSpace ℝ ι) (i : m) :
    mfnLagrangeSol y i = (mfnKKTMatrix y)⁻¹ *ᵥ Sum.elim (Pi.single i 1) 0 := by rfl

/-- Multiplier block `λ^{(i)} : m → ℝ` of `mfnLagrangeSol y i`. -/
noncomputable def mfnLagrangeMult (y : m → EuclideanSpace ℝ ι) (i : m) : m → ℝ :=
  mfnLagrangeSol y i ∘ Sum.inl

lemma mfnLagrangeMult_def (y : m → EuclideanSpace ℝ ι) (i : m) :
    mfnLagrangeMult y i = mfnLagrangeSol y i ∘ Sum.inl := by rfl

@[simp] lemma mfnLagrangeMult_apply (y : m → EuclideanSpace ℝ ι) (i j : m) :
    mfnLagrangeMult y i j = mfnLagrangeSol y i (Sum.inl j) := by rfl

/-- Constant term `c^{(i)} : ℝ` of `mfnLagrangeSol y i`. -/
noncomputable def mfnLagrangeConst (y : m → EuclideanSpace ℝ ι) (i : m) : ℝ :=
  mfnLagrangeSol y i (Sum.inr (Sum.inl ()))

lemma mfnLagrangeConst_def (y : m → EuclideanSpace ℝ ι) (i : m) :
    mfnLagrangeConst y i = mfnLagrangeSol y i (Sum.inr (Sum.inl ())) := by rfl

/-- Linear gradient term `g^{(i)} : EuclideanSpace ℝ ι` of `mfnLagrangeSol y i`. -/
noncomputable def mfnLagrangeGrad (y : m → EuclideanSpace ℝ ι) (i : m) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun k ↦ mfnLagrangeSol y i (Sum.inr (Sum.inr k)))

lemma mfnLagrangeGrad_def (y : m → EuclideanSpace ℝ ι) (i : m) :
    mfnLagrangeGrad y i =
      WithLp.toLp 2 (fun k ↦ mfnLagrangeSol y i (Sum.inr (Sum.inr k))) := by rfl

@[simp] lemma ofLp_mfnLagrangeGrad (y : m → EuclideanSpace ℝ ι) (i : m) (k : ι) :
    (mfnLagrangeGrad y i).ofLp k = mfnLagrangeSol y i (Sum.inr (Sum.inr k)) := by rfl

/-- Hessian `H^{(i)} = mfnHessianFromMult y (mfnLagrangeMult y i)` in `Matrix.SymmFrobenius ι`. -/
noncomputable def mfnLagrangeHess (y : m → EuclideanSpace ℝ ι) (i : m) :
    Matrix.SymmFrobenius ι :=
  mfnHessianFromMult y (mfnLagrangeMult y i)

lemma mfnLagrangeHess_def (y : m → EuclideanSpace ℝ ι) (i : m) :
    mfnLagrangeHess y i = mfnHessianFromMult y (mfnLagrangeMult y i) := by rfl

/-- Minimum Frobenius norm Lagrange polynomial `ℓ_i(x)` of `(nodes, x₀)` evaluated at `x`. -/
noncomputable def mfnLagrangePoly (x₀ : EuclideanSpace ℝ ι) (nodes : m → EuclideanSpace ℝ ι)
    (i : m) (x : EuclideanSpace ℝ ι) : ℝ :=
  let y := mfnShift x₀ nodes
  quadraticModel (mfnLagrangeConst y i) (mfnLagrangeGrad y i)
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (mfnLagrangeHess y i).toMatrix) x₀ x

lemma mfnLagrangePoly_def (x₀ : EuclideanSpace ℝ ι) (nodes : m → EuclideanSpace ℝ ι)
    (i : m) (x : EuclideanSpace ℝ ι) :
    mfnLagrangePoly x₀ nodes i x =
      quadraticModel (mfnLagrangeConst (mfnShift x₀ nodes) i)
        (mfnLagrangeGrad (mfnShift x₀ nodes) i)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (mfnLagrangeHess (mfnShift x₀ nodes) i).toMatrix) x₀ x := by
  rfl

/-- Centered-shift evaluation formula for `mfnLagrangePoly x₀ nodes i (x₀ + v)`. -/
theorem mfnLagrangePoly_shift (x₀ : EuclideanSpace ℝ ι) (nodes : m → EuclideanSpace ℝ ι)
    (i : m) (v : EuclideanSpace ℝ ι) :
    mfnLagrangePoly x₀ nodes i (x₀ + v) =
      mfnLagrangeConst (mfnShift x₀ nodes) i + ⟪mfnLagrangeGrad (mfnShift x₀ nodes) i, v⟫_ℝ +
        (1 / 2 : ℝ) * ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ)
          (mfnLagrangeHess (mfnShift x₀ nodes) i).toMatrix v⟫_ℝ := by
  rw [mfnLagrangePoly_def, quadraticModel_add]

private lemma sum_elim_mfnLagrange (y : m → EuclideanSpace ℝ ι) (i : m) :
    Sum.elim (mfnLagrangeMult y i)
        (Sum.elim (fun _ : Unit ↦ mfnLagrangeConst y i) (mfnLagrangeGrad y i).ofLp) =
      mfnLagrangeSol y i := by
  funext u; rcases u with j | (⟨⟩ | k) <;> rfl

/-- When `mfnKKTMatrix y` is nonsingular, `mfnLagrangeSol y i` solves the `i`-th basis KKT system
`mfnKKTMatrix y *ᵥ mfnLagrangeSol y i = Sum.elim (Pi.single i 1) 0`. -/
theorem mfnLagrangeSol_kkt_of_isUnit {y : m → EuclideanSpace ℝ ι}
    (hW : IsUnit (mfnKKTMatrix y)) (i : m) :
    mfnKKTMatrix y *ᵥ mfnLagrangeSol y i = Sum.elim (Pi.single i 1) 0 := by
  rw [mfnLagrangeSol_def, mulVec_mulVec,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hW), one_mulVec]

/-- When `mfnKKTMatrix (mfnShift x₀ nodes)` is nonsingular, `(mfnLagrangeHess, mfnLagrangeGrad,
mfnLagrangeConst)` minimizes `mfnLagrangian` globally for residual `Pi.single i 1`. -/
theorem isMinOn_mfnLagrangian_mfnLagrangeSol {x₀ : EuclideanSpace ℝ ι}
    {nodes : m → EuclideanSpace ℝ ι} (hW : IsUnit (mfnKKTMatrix (mfnShift x₀ nodes))) (i : m) :
    let y := mfnShift x₀ nodes
    IsMinOn (fun p : Matrix.SymmFrobenius ι × EuclideanSpace ℝ ι × ℝ ↦
        mfnLagrangian y (Pi.single i 1) p.1 p.2.1 p.2.2 (mfnLagrangeMult y i))
      Set.univ (mfnLagrangeHess y i, mfnLagrangeGrad y i, mfnLagrangeConst y i) := by
  dsimp only; set y := mfnShift x₀ nodes
  have hKKT : mfnKKTMatrix y *ᵥ
      Sum.elim (mfnLagrangeMult y i)
        (Sum.elim (fun _ : Unit ↦ mfnLagrangeConst y i) (mfnLagrangeGrad y i).ofLp) =
      Sum.elim (Pi.single i 1) 0 := by
    rw [sum_elim_mfnLagrange]; exact mfnLagrangeSol_kkt_of_isUnit hW i
  obtain ⟨hsum, hy, _⟩ := (mfnKKTMatrix_mulVec_shift_iff x₀ nodes (Pi.single i 1)
    (mfnLagrangeMult y i) (mfnLagrangeConst y i) (mfnLagrangeGrad y i)).mp hKKT
  exact (isMinOn_mfnLagrangian_univ_iff y (Pi.single i 1) (mfnLagrangeHess y i)
    (mfnLagrangeGrad y i) (mfnLagrangeConst y i) (mfnLagrangeMult y i)).mpr
    ⟨hsum, hy, mfnLagrangeHess_def y i⟩

/-- Minimum Frobenius norm `Λ`-poisedness on `Metric.closedBall x₀ Δ`: nonsingularity of
`mfnKKTMatrix (mfnShift x₀ nodes)` together with `|mfnLagrangePoly x₀ nodes i x| ≤ Λ` for all
`i : m` and `x ∈ Metric.closedBall x₀ Δ`. -/
def IsLambdaPoised (x₀ : EuclideanSpace ℝ ι) (nodes : m → EuclideanSpace ℝ ι)
    (Δ Λ : ℝ) : Prop :=
  IsUnit (mfnKKTMatrix (mfnShift x₀ nodes)) ∧
    ∀ i : m, ∀ x ∈ Metric.closedBall x₀ Δ, |mfnLagrangePoly x₀ nodes i x| ≤ Λ

lemma isLambdaPoised_def (x₀ : EuclideanSpace ℝ ι) (nodes : m → EuclideanSpace ℝ ι) (Δ Λ : ℝ) :
    IsLambdaPoised x₀ nodes Δ Λ =
      (IsUnit (mfnKKTMatrix (mfnShift x₀ nodes)) ∧
        ∀ i : m, ∀ x ∈ Metric.closedBall x₀ Δ, |mfnLagrangePoly x₀ nodes i x| ≤ Λ) := by rfl

lemma isLambdaPoised_iff (x₀ : EuclideanSpace ℝ ι) (nodes : m → EuclideanSpace ℝ ι)
    (Δ Λ : ℝ) :
    IsLambdaPoised x₀ nodes Δ Λ ↔
      IsUnit (mfnKKTMatrix (mfnShift x₀ nodes)) ∧
        ∀ i : m, ∀ x ∈ Metric.closedBall x₀ Δ, |mfnLagrangePoly x₀ nodes i x| ≤ Λ := by rfl

/-- Every Lagrange polynomial is bounded in absolute value on any closed ball
`Metric.closedBall x₀ Δ`. -/
theorem bddAbove_abs_mfnLagrangePoly_closedBall (x₀ : EuclideanSpace ℝ ι)
    (nodes : m → EuclideanSpace ℝ ι) (i : m) (Δ : ℝ) :
    BddAbove ((fun x ↦ |mfnLagrangePoly x₀ nodes i x|) '' Metric.closedBall x₀ Δ) := by
  set y := mfnShift x₀ nodes; set c := mfnLagrangeConst y i; set g := mfnLagrangeGrad y i
  set B := Matrix.toEuclideanCLM (𝕜 := ℝ) (mfnLagrangeHess y i).toMatrix
  let R := max Δ 0
  refine ⟨|c| + ‖g‖ * R + (1 / 2 : ℝ) * ‖B‖ * R ^ 2, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hnorm : ‖x - x₀‖ ≤ R := (Metric.mem_closedBall.mp hx).trans (le_max_left Δ 0)
  dsimp only; rw [mfnLagrangePoly_def, quadraticModel_def]
  have h1 : |c + ⟪g, x - x₀⟫_ℝ + (1 / 2 : ℝ) * ⟪x - x₀, B (x - x₀)⟫_ℝ| ≤
      |c| + |⟪g, x - x₀⟫_ℝ| + (1 / 2 : ℝ) * |⟪x - x₀, B (x - x₀)⟫_ℝ| := by
    have ha := abs_add_le (c + ⟪g, x - x₀⟫_ℝ) ((1 / 2 : ℝ) * ⟪x - x₀, B (x - x₀)⟫_ℝ)
    have hb := abs_add_le c ⟪g, x - x₀⟫_ℝ
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ha; linarith
  have h2 : |⟪g, x - x₀⟫_ℝ| ≤ ‖g‖ * R :=
    (abs_real_inner_le_norm g (x - x₀)).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg g))
  have h3 : |⟪x - x₀, B (x - x₀)⟫_ℝ| ≤ ‖B‖ * R ^ 2 := by
    calc |⟪x - x₀, B (x - x₀)⟫_ℝ| ≤ ‖x - x₀‖ * ‖B (x - x₀)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x - x₀‖ * (‖B‖ * ‖x - x₀‖) :=
          mul_le_mul_of_nonneg_left (B.le_opNorm (x - x₀)) (norm_nonneg _)
      _ = ‖B‖ * ‖x - x₀‖ ^ 2 := by ring
      _ ≤ ‖B‖ * R ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (norm_nonneg B)
  linarith

/-- Equivalence between `IsLambdaPoised x₀ nodes Δ Λ` and the `sSup` formulation on
`Metric.closedBall x₀ Δ` when `0 ≤ Δ`. -/
theorem isLambdaPoised_iff_sSup {x₀ : EuclideanSpace ℝ ι} {nodes : m → EuclideanSpace ℝ ι}
    {Δ Λ : ℝ} (hΔ : 0 ≤ Δ) :
    IsLambdaPoised x₀ nodes Δ Λ ↔
      IsUnit (mfnKKTMatrix (mfnShift x₀ nodes)) ∧
        ∀ i : m, sSup ((fun x ↦ |mfnLagrangePoly x₀ nodes i x|) '' Metric.closedBall x₀ Δ) ≤ Λ := by
  have hne : ∀ i : m,
      ((fun x ↦ |mfnLagrangePoly x₀ nodes i x|) '' Metric.closedBall x₀ Δ).Nonempty :=
    fun i ↦ ⟨|mfnLagrangePoly x₀ nodes i x₀|, x₀, Metric.mem_closedBall_self hΔ, rfl⟩
  rw [isLambdaPoised_iff]
  refine and_congr_right' (forall_congr' fun i ↦ ⟨fun h ↦ csSup_le (hne i) ?_, fun h x hx ↦ ?_⟩)
  · rintro _ ⟨x, hx, rfl⟩; exact h x hx
  · exact (le_csSup (bddAbove_abs_mfnLagrangePoly_closedBall x₀ nodes i Δ) ⟨x, hx, rfl⟩).trans h

/-! ### Section 2: Kronecker Property, Minimum-Norm Representation, and Affine Reproduction -/

/-- Kronecker interpolation property `mfnLagrangePoly x₀ nodes i (nodes j) = if j = i then 1 else 0`
whenever `mfnKKTMatrix (mfnShift x₀ nodes)` is nonsingular. -/
theorem mfnLagrangePoly_apply_node {x₀ : EuclideanSpace ℝ ι} {nodes : m → EuclideanSpace ℝ ι}
    (hW : IsUnit (mfnKKTMatrix (mfnShift x₀ nodes))) (i j : m) :
    mfnLagrangePoly x₀ nodes i (nodes j) = if j = i then 1 else 0 := by
  set y := mfnShift x₀ nodes
  have hKKT : mfnKKTMatrix y *ᵥ
      Sum.elim (mfnLagrangeMult y i)
        (Sum.elim (fun _ : Unit ↦ mfnLagrangeConst y i) (mfnLagrangeGrad y i).ofLp) =
      Sum.elim (Pi.single i 1) 0 := by
    rw [sum_elim_mfnLagrange]; exact mfnLagrangeSol_kkt_of_isUnit hW i
  have hfeas := ((mfnKKTMatrix_mulVec_shift_iff x₀ nodes (Pi.single i 1)
    (mfnLagrangeMult y i) (mfnLagrangeConst y i) (mfnLagrangeGrad y i)).mp hKKT).2.2 j
  rw [mfnLagrangePoly_def, mfnLagrangeHess_def, hfeas, Pi.single_apply]

@[simp] lemma mfnLagrangePoly_apply_self {x₀ : EuclideanSpace ℝ ι}
    {nodes : m → EuclideanSpace ℝ ι} (hW : IsUnit (mfnKKTMatrix (mfnShift x₀ nodes))) (i : m) :
    mfnLagrangePoly x₀ nodes i (nodes i) = 1 := by simp [mfnLagrangePoly_apply_node hW]

/-- Off-diagonal vanishing `mfnLagrangePoly x₀ nodes i (nodes j) = 0` when `j ≠ i`. -/
lemma mfnLagrangePoly_apply_of_ne {x₀ : EuclideanSpace ℝ ι}
    {nodes : m → EuclideanSpace ℝ ι} (hW : IsUnit (mfnKKTMatrix (mfnShift x₀ nodes)))
    {i j : m} (hne : j ≠ i) :
    mfnLagrangePoly x₀ nodes i (nodes j) = 0 := by simp [mfnLagrangePoly_apply_node hW, hne]

/-- Minimum Frobenius norm quadratic interpolant of residual vector `r : m → ℝ` on `(nodes, x₀)`
obtained by solving `mfnKKTMatrix (mfnShift x₀ nodes) *ᵥ z = Sum.elim r 0`. -/
noncomputable def mfnInterpQuadratic (x₀ : EuclideanSpace ℝ ι) (nodes : m → EuclideanSpace ℝ ι)
    (r : m → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  let y := mfnShift x₀ nodes
  let sol := (mfnKKTMatrix y)⁻¹ *ᵥ Sum.elim r 0
  quadraticModel (sol (Sum.inr (Sum.inl ())))
    (WithLp.toLp 2 (fun k ↦ sol (Sum.inr (Sum.inr k))))
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (mfnHessianFromMult y (sol ∘ Sum.inl)).toMatrix) x₀ x

lemma mfnInterpQuadratic_def (x₀ : EuclideanSpace ℝ ι) (nodes : m → EuclideanSpace ℝ ι)
    (r : m → ℝ) (x : EuclideanSpace ℝ ι) :
    mfnInterpQuadratic x₀ nodes r x =
      let y := mfnShift x₀ nodes
      let sol := (mfnKKTMatrix y)⁻¹ *ᵥ Sum.elim r 0
      quadraticModel (sol (Sum.inr (Sum.inl ())))
        (WithLp.toLp 2 (fun k ↦ sol (Sum.inr (Sum.inr k))))
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (mfnHessianFromMult y (sol ∘ Sum.inl)).toMatrix) x₀ x := by
  rfl

/-- Unconditional Lagrange-basis expansion of the KKT quadratic interpolant:
`∑ i, r i * mfnLagrangePoly x₀ nodes i x = mfnInterpQuadratic x₀ nodes r x`. -/
theorem sum_smul_mfnLagrangePoly_eq (x₀ : EuclideanSpace ℝ ι) (nodes : m → EuclideanSpace ℝ ι)
    (r : m → ℝ) (x : EuclideanSpace ℝ ι) :
    ∑ i : m, r i * mfnLagrangePoly x₀ nodes i x = mfnInterpQuadratic x₀ nodes r x := by
  rw [mfnInterpQuadratic_def]; dsimp only
  set y := mfnShift x₀ nodes; set sol := (mfnKKTMatrix y)⁻¹ *ᵥ Sum.elim r 0
  have hr_decomp : (Sum.elim r 0 : m ⊕ (Unit ⊕ ι) → ℝ) =
      ∑ i : m, r i • Sum.elim (Pi.single i (1 : ℝ)) 0 := by
    funext u; rcases u with j | v <;> simp [Finset.sum_apply, Pi.single_apply]
  have hsol_decomp : sol = ∑ i : m, r i • mfnLagrangeSol y i := by
    change (mfnKKTMatrix y)⁻¹.mulVecLin (Sum.elim r 0) = _
    rw [hr_decomp, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  have hc : sol (Sum.inr (Sum.inl ())) = ∑ i : m, r i * mfnLagrangeConst y i := by
    simp only [hsol_decomp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mfnLagrangeConst_def]
  have hg : (WithLp.toLp 2 (fun k ↦ sol (Sum.inr (Sum.inr k))) : EuclideanSpace ℝ ι) =
      ∑ i : m, r i • mfnLagrangeGrad y i := by ext k; simp [hsol_decomp, Finset.sum_apply]
  have hlam : (sol ∘ Sum.inl : m → ℝ) = ∑ i : m, r i • mfnLagrangeMult y i := by
    funext j; simp [hsol_decomp, Finset.sum_apply]
  have hH : mfnHessianFromMult y (sol ∘ Sum.inl) = ∑ i : m, r i • mfnLagrangeHess y i := by
    rw [hlam, mfnHessianFromMult_def]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, mfnLagrangeHess_def,
      mfnHessianFromMult_def, Finset.smul_sum, mul_smul]
    exact Finset.sum_comm
  rw [hc, hg, hH, quadraticModel_def, sum_inner, map_sum, map_sum, sum_apply, inner_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mfnLagrangePoly_def, quadraticModel_def, real_inner_smul_left, map_smul, map_smul,
    smul_apply, real_inner_smul_right]; ring

/-- **Exact Affine Reproduction**: when `mfnKKTMatrix (mfnShift x₀ nodes)` is nonsingular, every
affine function `x ↦ α₀ + ⟪α, x - x₀⟫_ℝ` is reproduced identically on all of
`EuclideanSpace ℝ ι` by `{mfnLagrangePoly x₀ nodes i}`. -/
theorem sum_mfnLagrangePoly_mul_affine {x₀ : EuclideanSpace ℝ ι}
    {nodes : m → EuclideanSpace ℝ ι} (hW : IsUnit (mfnKKTMatrix (mfnShift x₀ nodes)))
    (α₀ : ℝ) (α : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    ∑ i : m, (α₀ + ⟪α, nodes i - x₀⟫_ℝ) * mfnLagrangePoly x₀ nodes i x =
      α₀ + ⟪α, x - x₀⟫_ℝ := by
  set y := mfnShift x₀ nodes; let r : m → ℝ := fun i ↦ α₀ + ⟪α, nodes i - x₀⟫_ℝ
  rw [sum_smul_mfnLagrangePoly_eq x₀ nodes r x, mfnInterpQuadratic_def]; dsimp only
  have hKKT_aff : mfnKKTMatrix y *ᵥ
      Sum.elim (0 : m → ℝ) (Sum.elim (fun _ : Unit ↦ α₀) α.ofLp) = Sum.elim r 0 := by
    rw [mfnKKTMatrix_mulVec_shift_iff]
    refine ⟨by simp, by simp, fun i ↦ ?_⟩
    rw [mfnHessianFromMult_zero, map_zero, map_zero, quadraticModel_zero_operator]
  have hsol_eq : (mfnKKTMatrix y)⁻¹ *ᵥ Sum.elim r 0 =
      Sum.elim (0 : m → ℝ) (Sum.elim (fun _ : Unit ↦ α₀) α.ofLp) := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr hW
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hW), one_mulVec, hKKT_aff]
  have hlam0 : (((mfnKKTMatrix y)⁻¹ *ᵥ Sum.elim r 0) ∘ Sum.inl : m → ℝ) = 0 := by
    rw [hsol_eq]; rfl
  have hc_eq : ((mfnKKTMatrix y)⁻¹ *ᵥ Sum.elim r 0) (Sum.inr (Sum.inl ())) = α₀ := by
    rw [hsol_eq]; rfl
  have hg_eq : (WithLp.toLp 2 (fun k ↦
      ((mfnKKTMatrix y)⁻¹ *ᵥ Sum.elim r 0) (Sum.inr (Sum.inr k))) : EuclideanSpace ℝ ι) = α := by
    ext k; rw [hsol_eq]; rfl
  rw [hlam0, hc_eq, hg_eq, mfnHessianFromMult_zero, map_zero, map_zero,
    quadraticModel_zero_operator]

/-- Partition-of-unity identity `∑ i, mfnLagrangePoly x₀ nodes i x = 1` for all `x`. -/
theorem sum_mfnLagrangePoly_eq_one {x₀ : EuclideanSpace ℝ ι}
    {nodes : m → EuclideanSpace ℝ ι} (hW : IsUnit (mfnKKTMatrix (mfnShift x₀ nodes)))
    (x : EuclideanSpace ℝ ι) :
    ∑ i : m, mfnLagrangePoly x₀ nodes i x = 1 := by
  simpa only [inner_zero_left, add_zero, one_mul] using sum_mfnLagrangePoly_mul_affine hW 1 0 x

/-- First-moment reproduction `∑ i, mfnLagrangePoly x₀ nodes i x • (nodes i - x₀) = x - x₀`. -/
theorem sum_mfnLagrangePoly_smul_shift_eq {x₀ : EuclideanSpace ℝ ι}
    {nodes : m → EuclideanSpace ℝ ι} (hW : IsUnit (mfnKKTMatrix (mfnShift x₀ nodes)))
    (x : EuclideanSpace ℝ ι) :
    ∑ i : m, mfnLagrangePoly x₀ nodes i x • (nodes i - x₀) = x - x₀ := by
  ext k
  have hk := sum_mfnLagrangePoly_mul_affine hW 0 (EuclideanSpace.single k 1) x
  have hinner : ∀ v : EuclideanSpace ℝ ι,
      ⟪(EuclideanSpace.single k 1 : EuclideanSpace ℝ ι), v⟫_ℝ = v.ofLp k := fun v ↦ by
    rw [real_inner_comm, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  simp only [zero_add, hinner] at hk
  simpa only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    mul_comm] using hk

end LagrangeDefs

/-! ### Section 3: Orthogonal and Reflection Invariance of `Λ`-Poisedness and Conditioning -/

section OrthogonalHelpers

private lemma mfnShift_orth_eq {ι m : Type*} (x₀ : EuclideanSpace ℝ ι)
    (nodes : m → EuclideanSpace ℝ ι) (P : Matrix ι ι ℝ) [Fintype ι] :
    mfnShift x₀ (fun i ↦ x₀ + WithLp.toLp 2 (P *ᵥ (nodes i - x₀).ofLp)) =
      fun i ↦ WithLp.toLp 2 (P *ᵥ (mfnShift x₀ nodes i).ofLp) := by funext i; simp

private lemma inner_outerSelf_outerSelf_eq {ι : Type*} [Fintype ι] (a b : EuclideanSpace ℝ ι) :
    ⟪Matrix.SymmFrobenius.outerSelf a, Matrix.SymmFrobenius.outerSelf b⟫_ℝ = ⟪a, b⟫_ℝ ^ 2 := by
  rw [Matrix.SymmFrobenius.inner_outerSelf_eq_inner_toLp]
  have hm : Matrix.SymmFrobenius.toMatrix (Matrix.SymmFrobenius.outerSelf b) *ᵥ a.ofLp =
      ⟪b, a⟫_ℝ • b.ofLp := by
    funext k
    simp only [Matrix.mulVec, dotProduct, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
      Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hm, WithLp.toLp_smul, real_inner_smul_right, real_inner_comm b a, sq]

private lemma inner_orth_toLp {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : Pᵀ * P = 1) (u v : EuclideanSpace ℝ ι) :
    ⟪(WithLp.toLp 2 (P *ᵥ u.ofLp) : EuclideanSpace ℝ ι), WithLp.toLp 2 (P *ᵥ v.ofLp)⟫_ℝ =
      ⟪u, v⟫_ℝ := by
  calc
    ⟪(WithLp.toLp 2 (P *ᵥ u.ofLp) : EuclideanSpace ℝ ι), WithLp.toLp 2 (P *ᵥ v.ofLp)⟫_ℝ
      = (P *ᵥ u.ofLp) ⬝ᵥ (P *ᵥ v.ofLp) := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]
    _ = u.ofLp ⬝ᵥ ((Pᵀ * P) *ᵥ v.ofLp) := by
          rw [dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec]
    _ = ⟪u, v⟫_ℝ := by
          rw [hP, one_mulVec]
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]

private lemma norm_orth_toLp {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : Pᵀ * P = 1) (v : EuclideanSpace ℝ ι) :
    ‖(WithLp.toLp 2 (P *ᵥ v.ofLp) : EuclideanSpace ℝ ι)‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_orth_toLp hP]

end OrthogonalHelpers

section OrthogonalInvariance
variable {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq ι] [DecidableEq m]

/-- When `Pᵀ * P = 1`, `mfnCongruenceMatrix P` belongs to
`Matrix.unitaryGroup (m ⊕ (Unit ⊕ ι)) ℝ`. -/
theorem mfnCongruenceMatrix_mem_unitaryGroup {P : Matrix ι ι ℝ} (hP : Pᵀ * P = 1) :
    mfnCongruenceMatrix (m := m) P ∈ Matrix.unitaryGroup (m ⊕ (Unit ⊕ ι)) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial]
  exact mul_transpose_mfnCongruenceMatrix hP

/-- Spectral operator-norm invariance of `mfnKKTMatrix` under orthogonal coordinate transforms. -/
theorem norm_mfnKKTMatrix_orth {P : Matrix ι ι ℝ} (hP : Pᵀ * P = 1)
    (y : m → EuclideanSpace ℝ ι) :
    ‖mfnKKTMatrix (fun i ↦ WithLp.toLp 2 (P *ᵥ (y i).ofLp))‖ = ‖mfnKKTMatrix y‖ := by
  have hU := mfnCongruenceMatrix_mem_unitaryGroup (m := m) hP
  have hUt : (mfnCongruenceMatrix (m := m) P)ᵀ ∈ Matrix.unitaryGroup (m ⊕ (Unit ⊕ ι)) ℝ :=
    Matrix.transpose_mem_unitaryGroup_iff.mpr hU
  rw [mfnKKTMatrix_orth hP, CStarRing.norm_mul_mem_unitary _ hUt,
    CStarRing.norm_mem_unitary_mul _ hU]

/-- Spectral operator-norm invariance of `(mfnKKTMatrix y)⁻¹` under orthogonal transforms when
`mfnKKTMatrix y` is nonsingular. -/
theorem norm_inv_mfnKKTMatrix_orth {P : Matrix ι ι ℝ} (hP : Pᵀ * P = 1)
    {y : m → EuclideanSpace ℝ ι} (hW : IsUnit (mfnKKTMatrix y)) :
    ‖(mfnKKTMatrix (fun i ↦ WithLp.toLp 2 (P *ᵥ (y i).ofLp)))⁻¹‖ = ‖(mfnKKTMatrix y)⁻¹‖ := by
  have hU := mfnCongruenceMatrix_mem_unitaryGroup (m := m) hP
  have hUt : (mfnCongruenceMatrix (m := m) P)ᵀ ∈ Matrix.unitaryGroup (m ⊕ (Unit ⊕ ι)) ℝ :=
    Matrix.transpose_mem_unitaryGroup_iff.mpr hU
  rw [inv_mfnKKTMatrix_orth hP hW, CStarRing.norm_mul_mem_unitary _ hUt,
    CStarRing.norm_mem_unitary_mul _ hU]

/-- Spectral condition-number invariance `‖W_orth‖ * ‖W_orth⁻¹‖ = ‖W‖ * ‖W⁻¹‖` under orthogonal
coordinate transforms when `mfnKKTMatrix y` is nonsingular. -/
theorem cond_mfnKKTMatrix_orth {P : Matrix ι ι ℝ} (hP : Pᵀ * P = 1)
    {y : m → EuclideanSpace ℝ ι} (hW : IsUnit (mfnKKTMatrix y)) :
    ‖mfnKKTMatrix (fun i ↦ WithLp.toLp 2 (P *ᵥ (y i).ofLp))‖ *
        ‖(mfnKKTMatrix (fun i ↦ WithLp.toLp 2 (P *ᵥ (y i).ofLp)))⁻¹‖ =
      ‖mfnKKTMatrix y‖ * ‖(mfnKKTMatrix y)⁻¹‖ := by
  rw [norm_mfnKKTMatrix_orth hP, norm_inv_mfnKKTMatrix_orth hP hW]

/-- Covariance identity `ℓ̂_i(x₀ + P v) = ℓ_i(x₀ + v)` for the minimum Frobenius norm Lagrange
polynomials under an orthogonal matrix `P` (`Pᵀ * P = 1`). -/
theorem mfnLagrangePoly_orth_apply {x₀ : EuclideanSpace ℝ ι}
    {nodes : m → EuclideanSpace ℝ ι} {P : Matrix ι ι ℝ} (hP : Pᵀ * P = 1)
    (hW : IsUnit (mfnKKTMatrix (mfnShift x₀ nodes))) (i : m) (v : EuclideanSpace ℝ ι) :
    mfnLagrangePoly x₀ (fun j ↦ x₀ + WithLp.toLp 2 (P *ᵥ (nodes j - x₀).ofLp)) i
        (x₀ + WithLp.toLp 2 (P *ᵥ v.ofLp)) =
      mfnLagrangePoly x₀ nodes i (x₀ + v) := by
  set y := mfnShift x₀ nodes
  set yP : m → EuclideanSpace ℝ ι := fun j ↦ WithLp.toLp 2 (P *ᵥ (y j).ofLp)
  have hQt_rhs : (mfnCongruenceMatrix (m := m) P)ᵀ *ᵥ Sum.elim (Pi.single i (1 : ℝ)) 0 =
      Sum.elim (Pi.single i (1 : ℝ)) 0 := by
    rw [mfnCongruenceMatrix_def, fromBlocks_transpose, fromBlocks_transpose, fromBlocks_mulVec]
    simp only [transpose_one, transpose_zero, Sum.elim_comp_inl, Sum.elim_comp_inr, one_mulVec,
      zero_mulVec, mulVec_zero, add_zero]
  have hsolP : mfnLagrangeSol yP i = mfnCongruenceMatrix P *ᵥ mfnLagrangeSol y i := by
    rw [mfnLagrangeSol_def, inv_mfnKKTMatrix_orth hP hW, ← mulVec_mulVec, ← mulVec_mulVec,
      hQt_rhs, ← mfnLagrangeSol_def]
  have hQ_mul : mfnCongruenceMatrix P *ᵥ mfnLagrangeSol y i =
      Sum.elim (mfnLagrangeMult y i)
        (Sum.elim (fun _ : Unit ↦ mfnLagrangeConst y i) (P *ᵥ (mfnLagrangeGrad y i).ofLp)) := by
    rw [← sum_elim_mfnLagrange y i, mfnCongruenceMatrix_def, fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, one_mulVec, zero_mulVec, add_zero, zero_add,
      fromBlocks_mulVec]
  have hlamP : mfnLagrangeMult yP i = mfnLagrangeMult y i := by
    funext j; simp [mfnLagrangeMult_def, hsolP, hQ_mul]
  have hcP : mfnLagrangeConst yP i = mfnLagrangeConst y i := by
    simp [mfnLagrangeConst_def, hsolP, hQ_mul]
  have hgP : mfnLagrangeGrad yP i = WithLp.toLp 2 (P *ᵥ (mfnLagrangeGrad y i).ofLp) := by
    ext k; simp [mfnLagrangeGrad_def, hsolP, hQ_mul]
  have hquadP : ⟪(WithLp.toLp 2 (P *ᵥ v.ofLp) : EuclideanSpace ℝ ι),
      Matrix.toEuclideanCLM (𝕜 := ℝ) (mfnLagrangeHess yP i).toMatrix
        (WithLp.toLp 2 (P *ᵥ v.ofLp))⟫_ℝ =
      ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (mfnLagrangeHess y i).toMatrix v⟫_ℝ := by
    rw [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply,
      ← Matrix.SymmFrobenius.inner_outerSelf_eq_toEuclideanLin,
      ← Matrix.SymmFrobenius.inner_outerSelf_eq_toEuclideanLin,
      mfnLagrangeHess_def, mfnLagrangeHess_def, hlamP, mfnHessianFromMult_def,
      mfnHessianFromMult_def, inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right, real_inner_smul_right, inner_outerSelf_outerSelf_eq,
      inner_outerSelf_outerSelf_eq, inner_orth_toLp hP]
  rw [mfnLagrangePoly_shift, mfnLagrangePoly_shift, mfnShift_orth_eq, hcP, hgP,
    inner_orth_toLp hP, hquadP]

/-- Orthogonal invariance of the closed-ball supremum of `|mfnLagrangePoly|`. -/
theorem sSup_abs_mfnLagrangePoly_orth_closedBall {x₀ : EuclideanSpace ℝ ι}
    {nodes : m → EuclideanSpace ℝ ι} {P : Matrix ι ι ℝ} (hP : Pᵀ * P = 1)
    (hW : IsUnit (mfnKKTMatrix (mfnShift x₀ nodes))) (i : m) (Δ : ℝ) :
    sSup ((fun x ↦ |mfnLagrangePoly x₀
        (fun j ↦ x₀ + WithLp.toLp 2 (P *ᵥ (nodes j - x₀).ofLp)) i x|) ''
        Metric.closedBall x₀ Δ) =
      sSup ((fun x ↦ |mfnLagrangePoly x₀ nodes i x|) '' Metric.closedBall x₀ Δ) := by
  have hPPt : P * Pᵀ = 1 := mul_eq_one_comm.mp hP
  have hPtP : (Pᵀ)ᵀ * Pᵀ = 1 := by rwa [transpose_transpose]
  congr 1; ext val; constructor
  · rintro ⟨x, hx, rfl⟩
    let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (Pᵀ *ᵥ (x - x₀).ofLp)
    have hPv : (WithLp.toLp 2 (P *ᵥ v.ofLp) : EuclideanSpace ℝ ι) = x - x₀ := by
      apply WithLp.ofLp_injective
      change P *ᵥ (Pᵀ *ᵥ (x - x₀).ofLp) = (x - x₀).ofLp
      rw [mulVec_mulVec, hPPt, one_mulVec]
    have hv_ball : x₀ + v ∈ Metric.closedBall x₀ Δ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_orth_toLp hPtP]
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    refine ⟨x₀ + v, hv_ball, ?_⟩
    dsimp only; rw [show x = x₀ + WithLp.toLp 2 (P *ᵥ v.ofLp) by rw [hPv, add_sub_cancel],
      mfnLagrangePoly_orth_apply hP hW i v]
  · rintro ⟨x, hx, rfl⟩
    let v : EuclideanSpace ℝ ι := x - x₀
    let x' : EuclideanSpace ℝ ι := x₀ + WithLp.toLp 2 (P *ᵥ v.ofLp)
    have hx'_ball : x' ∈ Metric.closedBall x₀ Δ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_orth_toLp hP]
      simpa only [Metric.mem_closedBall, dist_eq_norm, v] using hx
    refine ⟨x', hx'_ball, ?_⟩
    dsimp only [x']
    rw [mfnLagrangePoly_orth_apply hP hW i v, show x₀ + v = x from add_sub_cancel x₀ x]

/-- **Orthogonal Invariance of `Λ`-Poisedness**: `nodes` is `Λ`-poised on `Metric.closedBall x₀ Δ`
iff `fun j ↦ x₀ + WithLp.toLp 2 (P *ᵥ (nodes j - x₀).ofLp)` is `Λ`-poised on
`Metric.closedBall x₀ Δ`, for every orthogonal matrix `P` (`Pᵀ * P = 1`). -/
theorem isLambdaPoised_orth_iff {x₀ : EuclideanSpace ℝ ι}
    {nodes : m → EuclideanSpace ℝ ι} {P : Matrix ι ι ℝ} (hP : Pᵀ * P = 1) (Δ Λ : ℝ) :
    IsLambdaPoised x₀ (fun j ↦ x₀ + WithLp.toLp 2 (P *ᵥ (nodes j - x₀).ofLp)) Δ Λ ↔
      IsLambdaPoised x₀ nodes Δ Λ := by
  have hPPt : P * Pᵀ = 1 := mul_eq_one_comm.mp hP
  have hPtP : (Pᵀ)ᵀ * Pᵀ = 1 := by rwa [transpose_transpose]
  have hW_iff :
      IsUnit (mfnKKTMatrix (mfnShift x₀
        (fun j ↦ x₀ + WithLp.toLp 2 (P *ᵥ (nodes j - x₀).ofLp)))) ↔
        IsUnit (mfnKKTMatrix (mfnShift x₀ nodes)) := by
    rw [mfnShift_orth_eq, isUnit_mfnKKTMatrix_orth_iff hP]
  refine ⟨fun ⟨hWP, hboundP⟩ ↦ ?_, fun ⟨hW, hbound⟩ ↦ ?_⟩
  · have hW := hW_iff.mp hWP
    refine ⟨hW, fun i x hx ↦ ?_⟩
    let x' : EuclideanSpace ℝ ι := x₀ + WithLp.toLp 2 (P *ᵥ (x - x₀).ofLp)
    have hx' : x' ∈ Metric.closedBall x₀ Δ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_orth_toLp hP]
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    have hcov := mfnLagrangePoly_orth_apply hP hW i (x - x₀)
    rw [add_sub_cancel] at hcov; rw [← hcov]; exact hboundP i x' hx'
  · refine ⟨hW_iff.mpr hW, fun i x hx ↦ ?_⟩
    let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (Pᵀ *ᵥ (x - x₀).ofLp)
    have hPv : (WithLp.toLp 2 (P *ᵥ v.ofLp) : EuclideanSpace ℝ ι) = x - x₀ := by
      apply WithLp.ofLp_injective
      change P *ᵥ (Pᵀ *ᵥ (x - x₀).ofLp) = (x - x₀).ofLp
      rw [mulVec_mulVec, hPPt, one_mulVec]
    have hv : x₀ + v ∈ Metric.closedBall x₀ Δ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_orth_toLp hPtP]
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    rw [show x = x₀ + WithLp.toLp 2 (P *ᵥ v.ofLp) by rw [hPv, add_sub_cancel],
      mfnLagrangePoly_orth_apply hP hW i v]
    exact hbound i (x₀ + v) hv

/-- Coordinate-reflection invariance of `IsLambdaPoised` under `coordReflect t`. -/
theorem isLambdaPoised_coordReflect_iff (x₀ : EuclideanSpace ℝ ι)
    (nodes : m → EuclideanSpace ℝ ι) (t : ι) (Δ Λ : ℝ) :
    IsLambdaPoised x₀ (fun j ↦ x₀ + WithLp.toLp 2 (coordReflect t *ᵥ (nodes j - x₀).ofLp)) Δ Λ ↔
      IsLambdaPoised x₀ nodes Δ Λ :=
  isLambdaPoised_orth_iff (transpose_mul_coordReflect t) Δ Λ

end OrthogonalInvariance

/-! ### Section 4: Exact `Λ = 1` Poisedness of the Orthogonal Cross-Stencil -/

section CrossStencilHelpers

private lemma mfnShift_crossStencil_eq {ι : Type*} [DecidableEq ι] (x₀ : EuclideanSpace ℝ ι)
    (Δ : ℝ) :
    mfnShift x₀ (fun j ↦ x₀ + crossStencilShift (ι := ι) Δ j) = crossStencilShift (ι := ι) Δ := by
  funext j; simp

private lemma ofLp_single_eq {ι : Type*} [DecidableEq ι] (k l : ι) (a : ℝ) :
    (EuclideanSpace.single k a : EuclideanSpace ℝ ι).ofLp l = if l = k then a else 0 := by
  rw [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]

private lemma norm_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι) :
    ‖(EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ ι)‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, one_pow]
  have hsum : ∑ j : ι, ‖(EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ ι).ofLp j‖ ^ 2 =
      ∑ j : ι, if j = k then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [ofLp_single_eq]; by_cases hjk : j = k <;> simp [hjk]
  rw [hsum, Finset.sum_ite_eq']; simp

private lemma abs_coord_le_norm {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) (k : ι) :
    |v.ofLp k| ≤ ‖v‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg v)).mp ?_
  rw [sq_abs, EuclideanSpace.norm_sq_eq]
  simpa only [Real.norm_eq_abs, sq_abs] using
    Finset.single_le_sum (f := fun j : ι ↦ ‖v.ofLp j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ k)

private lemma inner_outerSelf_single_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι)
    (v : EuclideanSpace ℝ ι) :
    ⟪Matrix.SymmFrobenius.outerSelf v,
      Matrix.SymmFrobenius.outerSelf (EuclideanSpace.single k 1)⟫_ℝ = (v.ofLp k) ^ 2 := by
  rw [inner_outerSelf_outerSelf_eq, EuclideanSpace.inner_single_right, conj_trivial, one_mul]

private lemma inner_mfnLagrangeHess_crossStencil {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δ : ℝ} (hΔ : Δ ≠ 0) (idx : Unit ⊕ (ι ⊕ ι)) (v : EuclideanSpace ℝ ι) :
    ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ)
      (mfnLagrangeHess (crossStencilShift (ι := ι) Δ) idx).toMatrix v⟫_ℝ =
      ∑ l : ι,
        (crossStencilSolve Δ (Sum.elim (Pi.single idx 1) 0) (Sum.inl (Sum.inr (Sum.inl l))) +
          crossStencilSolve Δ (Sum.elim (Pi.single idx 1) 0) (Sum.inl (Sum.inr (Sum.inr l)))) *
          (Δ ^ 2 * (v.ofLp l) ^ 2) := by
  have hsol : mfnLagrangeSol (crossStencilShift (ι := ι) Δ) idx =
      crossStencilSolve Δ (Sum.elim (Pi.single idx 1) 0) := by
    rw [mfnLagrangeSol_def, (inv_mfnKKTMatrix_crossStencil (ι := ι) hΔ).2]
  rw [Matrix.toEuclideanCLM_apply, ← Matrix.SymmFrobenius.inner_outerSelf_eq_toEuclideanLin,
    mfnLagrangeHess_def, mfnHessianFromMult_def, inner_sum]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
    crossStencilShift_inl, crossStencilShift_inr_inl, crossStencilShift_inr_inr,
    Matrix.SymmFrobenius.outerSelf_zero, Matrix.SymmFrobenius.outerSelf_neg,
    Matrix.SymmFrobenius.outerSelf_smul, inner_zero_right, mul_zero, zero_add,
    real_inner_smul_right, mfnLagrangeMult_apply, hsol, inner_outerSelf_single_sq]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

end CrossStencilHelpers

section CrossStencilPoised
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Explicit formula for the center Lagrange polynomial (`Sum.inl ()`) of the `(2n + 1)`-point
orthogonal cross-stencil: `ℓ₀(x) = 1 - ‖x - x₀‖ ^ 2 / Δ ^ 2`. -/
theorem mfnLagrangePoly_crossStencil_inl {Δ : ℝ} (hΔ : Δ ≠ 0) (x₀ : EuclideanSpace ℝ ι)
    (u : Unit) (x : EuclideanSpace ℝ ι) :
    mfnLagrangePoly x₀ (fun j ↦ x₀ + crossStencilShift (ι := ι) Δ j) (Sum.inl u) x =
      1 - ‖x - x₀‖ ^ 2 / Δ ^ 2 := by
  have hΔ4 : Δ ^ 4 ≠ 0 := pow_ne_zero 4 hΔ
  have hΔ2 : Δ ^ 2 ≠ 0 := pow_ne_zero 2 hΔ
  rw [mfnLagrangePoly_def, mfnShift_crossStencil_eq]
  have hsol : mfnLagrangeSol (crossStencilShift (ι := ι) Δ) (Sum.inl u) =
      crossStencilSolve Δ (Sum.elim (Pi.single (Sum.inl u) 1) 0) := by
    rw [mfnLagrangeSol_def, (inv_mfnKKTMatrix_crossStencil (ι := ι) hΔ).2]
  have hc : mfnLagrangeConst (crossStencilShift (ι := ι) Δ) (Sum.inl u) = 1 := by
    cases u; simp [mfnLagrangeConst_def, hsol]
  have hg : mfnLagrangeGrad (crossStencilShift (ι := ι) Δ) (Sum.inl u) = 0 := by
    ext k; simp [mfnLagrangeGrad_def, hsol]
  have hquad : ⟪x - x₀, Matrix.toEuclideanCLM (𝕜 := ℝ)
      (mfnLagrangeHess (crossStencilShift (ι := ι) Δ) (Sum.inl u)).toMatrix (x - x₀)⟫_ℝ =
      -(2 / Δ ^ 2) * ‖x - x₀‖ ^ 2 := by
    cases u
    rw [inner_mfnLagrangeHess_crossStencil hΔ, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [crossStencilSolve_lam_pos, crossStencilSolve_lam_neg, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, Pi.single_apply, reduceCtorEq, ↓reduceIte, Real.norm_eq_abs, sq_abs]
    field_simp [hΔ, hΔ2, hΔ4]; ring
  rw [quadraticModel_def, hc, hg, inner_zero_left, add_zero, hquad]; field_simp [hΔ2]; ring

/-- Explicit formula for the `+Δ e_k` Lagrange polynomial (`Sum.inr (Sum.inl k)`) of the
orthogonal cross-stencil: `ℓ_{k⁺}(x) = (x - x₀)_k / (2 Δ) + (x - x₀)_k ^ 2 / (2 Δ ^ 2)`. -/
theorem mfnLagrangePoly_crossStencil_inr_inl {Δ : ℝ} (hΔ : Δ ≠ 0) (x₀ : EuclideanSpace ℝ ι)
    (k : ι) (x : EuclideanSpace ℝ ι) :
    mfnLagrangePoly x₀ (fun j ↦ x₀ + crossStencilShift (ι := ι) Δ j) (Sum.inr (Sum.inl k)) x =
      (x - x₀).ofLp k / (2 * Δ) + ((x - x₀).ofLp k) ^ 2 / (2 * Δ ^ 2) := by
  have hΔ4 : Δ ^ 4 ≠ 0 := pow_ne_zero 4 hΔ
  have hΔ2 : Δ ^ 2 ≠ 0 := pow_ne_zero 2 hΔ
  rw [mfnLagrangePoly_def, mfnShift_crossStencil_eq]
  have hsol : mfnLagrangeSol (crossStencilShift (ι := ι) Δ) (Sum.inr (Sum.inl k)) =
      crossStencilSolve Δ (Sum.elim (Pi.single (Sum.inr (Sum.inl k)) 1) 0) := by
    rw [mfnLagrangeSol_def, (inv_mfnKKTMatrix_crossStencil (ι := ι) hΔ).2]
  have hc : mfnLagrangeConst (crossStencilShift (ι := ι) Δ) (Sum.inr (Sum.inl k)) = 0 := by
    simp [mfnLagrangeConst_def, hsol]
  have hlin : ⟪mfnLagrangeGrad (crossStencilShift (ι := ι) Δ) (Sum.inr (Sum.inl k)), x - x₀⟫_ℝ =
      (x - x₀).ofLp k / (2 * Δ) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, ofLp_mfnLagrangeGrad, hsol,
      crossStencilSolve_grad, Sum.elim_inl, Pi.single_apply, Sum.inr.injEq, Sum.inl.injEq,
      reduceCtorEq, ↓reduceIte, sub_zero]
    have hsum : ∑ l : ι, (x - x₀).ofLp l * ((if l = k then (1 : ℝ) else 0) / (2 * Δ)) =
        ∑ l : ι, if l = k then (x - x₀).ofLp k / (2 * Δ) else 0 :=
      Finset.sum_congr rfl fun l _ ↦ by
        by_cases hlk : l = k; · { subst hlk; simp; ring }; · simp [hlk]
    rw [hsum, Finset.sum_ite_eq']; simp
  have hquad : ⟪x - x₀, Matrix.toEuclideanCLM (𝕜 := ℝ)
      (mfnLagrangeHess (crossStencilShift (ι := ι) Δ) (Sum.inr (Sum.inl k))).toMatrix (x - x₀)⟫_ℝ =
      ((x - x₀).ofLp k) ^ 2 / Δ ^ 2 := by
    rw [inner_mfnLagrangeHess_crossStencil hΔ]
    have hsum : ∑ l : ι,
        (crossStencilSolve Δ (Sum.elim (Pi.single (Sum.inr (Sum.inl k)) 1) 0)
            (Sum.inl (Sum.inr (Sum.inl l))) +
          crossStencilSolve Δ (Sum.elim (Pi.single (Sum.inr (Sum.inl k)) 1) 0)
            (Sum.inl (Sum.inr (Sum.inr l)))) * (Δ ^ 2 * ((x - x₀).ofLp l) ^ 2) =
        ∑ l : ι, if l = k then ((x - x₀).ofLp k) ^ 2 / Δ ^ 2 else 0 :=
      Finset.sum_congr rfl fun l _ ↦ by
        simp only [crossStencilSolve_lam_pos, crossStencilSolve_lam_neg, Sum.elim_inl,
          Sum.elim_inr, Pi.zero_apply, Pi.single_apply, Sum.inr.injEq, Sum.inl.injEq,
          reduceCtorEq, ↓reduceIte]
        by_cases hlk : l = k
        · subst hlk; simp; field_simp [hΔ, hΔ2, hΔ4]; ring
        · simp [hlk]
    rw [hsum, Finset.sum_ite_eq']; simp
  rw [quadraticModel_def, hc, zero_add, hlin, hquad]; ring

/-- Explicit formula for the `-Δ e_k` Lagrange polynomial (`Sum.inr (Sum.inr k)`) of the
orthogonal cross-stencil: `ℓ_{k⁻}(x) = -(x - x₀)_k / (2 Δ) + (x - x₀)_k ^ 2 / (2 Δ ^ 2)`. -/
theorem mfnLagrangePoly_crossStencil_inr_inr {Δ : ℝ} (hΔ : Δ ≠ 0) (x₀ : EuclideanSpace ℝ ι)
    (k : ι) (x : EuclideanSpace ℝ ι) :
    mfnLagrangePoly x₀ (fun j ↦ x₀ + crossStencilShift (ι := ι) Δ j) (Sum.inr (Sum.inr k)) x =
      -(x - x₀).ofLp k / (2 * Δ) + ((x - x₀).ofLp k) ^ 2 / (2 * Δ ^ 2) := by
  have hΔ4 : Δ ^ 4 ≠ 0 := pow_ne_zero 4 hΔ
  have hΔ2 : Δ ^ 2 ≠ 0 := pow_ne_zero 2 hΔ
  rw [mfnLagrangePoly_def, mfnShift_crossStencil_eq]
  have hsol : mfnLagrangeSol (crossStencilShift (ι := ι) Δ) (Sum.inr (Sum.inr k)) =
      crossStencilSolve Δ (Sum.elim (Pi.single (Sum.inr (Sum.inr k)) 1) 0) := by
    rw [mfnLagrangeSol_def, (inv_mfnKKTMatrix_crossStencil (ι := ι) hΔ).2]
  have hc : mfnLagrangeConst (crossStencilShift (ι := ι) Δ) (Sum.inr (Sum.inr k)) = 0 := by
    simp [mfnLagrangeConst_def, hsol]
  have hlin : ⟪mfnLagrangeGrad (crossStencilShift (ι := ι) Δ) (Sum.inr (Sum.inr k)), x - x₀⟫_ℝ =
      -(x - x₀).ofLp k / (2 * Δ) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, ofLp_mfnLagrangeGrad, hsol,
      crossStencilSolve_grad, Sum.elim_inl, Pi.single_apply, Sum.inr.injEq, reduceCtorEq,
      ↓reduceIte, zero_sub]
    have hsum : ∑ l : ι, (x - x₀).ofLp l * (-(if l = k then (1 : ℝ) else 0) / (2 * Δ)) =
        ∑ l : ι, if l = k then -(x - x₀).ofLp k / (2 * Δ) else 0 :=
      Finset.sum_congr rfl fun l _ ↦ by
        by_cases hlk : l = k; · { subst hlk; simp; ring }; · simp [hlk]
    rw [hsum, Finset.sum_ite_eq']; simp
  have hquad : ⟪x - x₀, Matrix.toEuclideanCLM (𝕜 := ℝ)
      (mfnLagrangeHess (crossStencilShift (ι := ι) Δ) (Sum.inr (Sum.inr k))).toMatrix (x - x₀)⟫_ℝ =
      ((x - x₀).ofLp k) ^ 2 / Δ ^ 2 := by
    rw [inner_mfnLagrangeHess_crossStencil hΔ]
    have hsum : ∑ l : ι,
        (crossStencilSolve Δ (Sum.elim (Pi.single (Sum.inr (Sum.inr k)) 1) 0)
            (Sum.inl (Sum.inr (Sum.inl l))) +
          crossStencilSolve Δ (Sum.elim (Pi.single (Sum.inr (Sum.inr k)) 1) 0)
            (Sum.inl (Sum.inr (Sum.inr l)))) * (Δ ^ 2 * ((x - x₀).ofLp l) ^ 2) =
        ∑ l : ι, if l = k then ((x - x₀).ofLp k) ^ 2 / Δ ^ 2 else 0 :=
      Finset.sum_congr rfl fun l _ ↦ by
        simp only [crossStencilSolve_lam_pos, crossStencilSolve_lam_neg, Sum.elim_inl,
          Sum.elim_inr, Pi.zero_apply, Pi.single_apply, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
        by_cases hlk : l = k
        · subst hlk; simp; field_simp [hΔ, hΔ2, hΔ4]; ring
        · simp [hlk]
    rw [hsum, Finset.sum_ite_eq']; simp
  rw [quadraticModel_def, hc, zero_add, hlin, hquad]; ring

/-- Exact closed-ball supremum `= 1` for the center cross-stencil Lagrange polynomial when
`0 < Δ`. -/
theorem sSup_abs_mfnLagrangePoly_crossStencil_inl {Δ : ℝ} (hΔ : 0 < Δ)
    (x₀ : EuclideanSpace ℝ ι) (u : Unit) :
    sSup ((fun x ↦ |mfnLagrangePoly x₀
      (fun j ↦ x₀ + crossStencilShift (ι := ι) Δ j) (Sum.inl u) x|) ''
      Metric.closedBall x₀ Δ) = 1 := by
  let nodes := fun j ↦ x₀ + crossStencilShift (ι := ι) Δ j
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨|mfnLagrangePoly x₀ nodes (Sum.inl u) x₀|, x₀,
      Metric.mem_closedBall_self hΔ.le, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩; dsimp only [nodes]
    rw [mfnLagrangePoly_crossStencil_inl hΔ.ne']
    have hq_le : ‖x - x₀‖ ^ 2 / Δ ^ 2 ≤ 1 :=
      (div_le_one (sq_pos_of_pos hΔ)).mpr
        (pow_le_pow_left₀ (norm_nonneg _) (Metric.mem_closedBall.mp hx) 2)
    have hq_nn : 0 ≤ ‖x - x₀‖ ^ 2 / Δ ^ 2 := by positivity
    rw [abs_le]; constructor <;> linarith
  · have hle := le_csSup (bddAbove_abs_mfnLagrangePoly_closedBall x₀ nodes (Sum.inl u) Δ)
      ⟨x₀, Metric.mem_closedBall_self hΔ.le, rfl⟩
    dsimp only [nodes] at hle
    rwa [mfnLagrangePoly_crossStencil_inl hΔ.ne', sub_self, norm_zero, zero_pow two_ne_zero,
      zero_div, sub_zero, abs_one] at hle

/-- Exact closed-ball supremum `= 1` for the `+Δ e_k` cross-stencil Lagrange polynomial when
`0 < Δ`. -/
theorem sSup_abs_mfnLagrangePoly_crossStencil_inr_inl {Δ : ℝ} (hΔ : 0 < Δ)
    (x₀ : EuclideanSpace ℝ ι) (k : ι) :
    sSup ((fun x ↦ |mfnLagrangePoly x₀
      (fun j ↦ x₀ + crossStencilShift (ι := ι) Δ j) (Sum.inr (Sum.inl k)) x|) ''
      Metric.closedBall x₀ Δ) = 1 := by
  let nodes := fun j ↦ x₀ + crossStencilShift (ι := ι) Δ j
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨|mfnLagrangePoly x₀ nodes (Sum.inr (Sum.inl k)) x₀|, x₀,
      Metric.mem_closedBall_self hΔ.le, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩; dsimp only [nodes]
    rw [mfnLagrangePoly_crossStencil_inr_inl hΔ.ne']
    set t := (x - x₀).ofLp k / Δ
    have ht_bds : -1 ≤ t ∧ t ≤ 1 := abs_le.mp <| by
      rw [abs_div, abs_of_pos hΔ, div_le_one hΔ]
      exact (abs_coord_le_norm (x - x₀) k).trans (Metric.mem_closedBall.mp hx)
    have hrew : (x - x₀).ofLp k / (2 * Δ) + ((x - x₀).ofLp k) ^ 2 / (2 * Δ ^ 2) =
        (t + t ^ 2) / 2 := by simp only [t]; field_simp [hΔ.ne']
    rw [hrew, abs_le]
    constructor <;> nlinarith [sq_nonneg (t + 1 / 2), sq_nonneg (t - 1)]
  · let xk := x₀ + Δ • EuclideanSpace.single k (1 : ℝ)
    have hxk_ball : xk ∈ Metric.closedBall x₀ Δ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hΔ.le, norm_single_one, mul_one]
    have hle := le_csSup (bddAbove_abs_mfnLagrangePoly_closedBall x₀ nodes (Sum.inr (Sum.inl k)) Δ)
      ⟨xk, hxk_ball, rfl⟩
    have hW := isUnit_mfnKKTMatrix_crossStencil (ι := ι) hΔ.ne'
    rw [← mfnShift_crossStencil_eq x₀ Δ] at hW
    have hval : mfnLagrangePoly x₀ nodes (Sum.inr (Sum.inl k)) xk = 1 := by
      simpa only [nodes, xk, crossStencilShift_inr_inl] using
        mfnLagrangePoly_apply_self hW (Sum.inr (Sum.inl k))
    dsimp only at hle; rwa [hval, abs_one] at hle

/-- Exact closed-ball supremum `= 1` for the `-Δ e_k` cross-stencil Lagrange polynomial when
`0 < Δ`. -/
theorem sSup_abs_mfnLagrangePoly_crossStencil_inr_inr {Δ : ℝ} (hΔ : 0 < Δ)
    (x₀ : EuclideanSpace ℝ ι) (k : ι) :
    sSup ((fun x ↦ |mfnLagrangePoly x₀
      (fun j ↦ x₀ + crossStencilShift (ι := ι) Δ j) (Sum.inr (Sum.inr k)) x|) ''
      Metric.closedBall x₀ Δ) = 1 := by
  let nodes := fun j ↦ x₀ + crossStencilShift (ι := ι) Δ j
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨|mfnLagrangePoly x₀ nodes (Sum.inr (Sum.inr k)) x₀|, x₀,
      Metric.mem_closedBall_self hΔ.le, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩; dsimp only [nodes]
    rw [mfnLagrangePoly_crossStencil_inr_inr hΔ.ne']
    set t := (x - x₀).ofLp k / Δ
    have ht_bds : -1 ≤ t ∧ t ≤ 1 := abs_le.mp <| by
      rw [abs_div, abs_of_pos hΔ, div_le_one hΔ]
      exact (abs_coord_le_norm (x - x₀) k).trans (Metric.mem_closedBall.mp hx)
    have hrew : -(x - x₀).ofLp k / (2 * Δ) + ((x - x₀).ofLp k) ^ 2 / (2 * Δ ^ 2) =
        (-t + t ^ 2) / 2 := by simp only [t]; field_simp [hΔ.ne']
    rw [hrew, abs_le]
    constructor <;> nlinarith [sq_nonneg (t - 1 / 2), sq_nonneg (t + 1)]
  · let xk := x₀ + -(Δ • EuclideanSpace.single k (1 : ℝ))
    have hxk_ball : xk ∈ Metric.closedBall x₀ Δ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hΔ.le, norm_single_one, mul_one]
    have hle := le_csSup (bddAbove_abs_mfnLagrangePoly_closedBall x₀ nodes (Sum.inr (Sum.inr k)) Δ)
      ⟨xk, hxk_ball, rfl⟩
    have hW := isUnit_mfnKKTMatrix_crossStencil (ι := ι) hΔ.ne'
    rw [← mfnShift_crossStencil_eq x₀ Δ] at hW
    have hval : mfnLagrangePoly x₀ nodes (Sum.inr (Sum.inr k)) xk = 1 := by
      simpa only [nodes, xk, crossStencilShift_inr_inr] using
        mfnLagrangePoly_apply_self hW (Sum.inr (Sum.inr k))
    dsimp only at hle; rwa [hval, abs_one] at hle

/-- **Exact `Λ = 1` Poisedness of the Orthogonal Cross-Stencil**: for `0 < Δ`, the `(2n + 1)`-point
orthogonal cross-stencil around `x₀` is `1`-poised on `Metric.closedBall x₀ Δ`. -/
theorem isLambdaPoised_crossStencil {Δ : ℝ} (hΔ : 0 < Δ) (x₀ : EuclideanSpace ℝ ι) :
    IsLambdaPoised x₀ (fun j ↦ x₀ + crossStencilShift (ι := ι) Δ j) Δ 1 := by
  rw [isLambdaPoised_iff_sSup hΔ.le, mfnShift_crossStencil_eq]
  refine ⟨isUnit_mfnKKTMatrix_crossStencil hΔ.ne', fun idx ↦ ?_⟩
  rcases idx with u | (k | k)
  · rw [sSup_abs_mfnLagrangePoly_crossStencil_inl hΔ]
  · rw [sSup_abs_mfnLagrangePoly_crossStencil_inr_inl hΔ]
  · rw [sSup_abs_mfnLagrangePoly_crossStencil_inr_inr hΔ]

/-- Every orthogonal image of the `(2n + 1)`-point cross-stencil around `x₀` is `1`-poised on
`Metric.closedBall x₀ Δ` for `0 < Δ`. -/
theorem isLambdaPoised_crossStencil_orth {Δ : ℝ} (hΔ : 0 < Δ) (x₀ : EuclideanSpace ℝ ι)
    {P : Matrix ι ι ℝ} (hP : Pᵀ * P = 1) :
    IsLambdaPoised x₀
      (fun j ↦ x₀ + WithLp.toLp 2 (P *ᵥ (crossStencilShift (ι := ι) Δ j).ofLp)) Δ 1 := by
  have heq : (fun j ↦ x₀ + WithLp.toLp 2 (P *ᵥ (crossStencilShift (ι := ι) Δ j).ofLp)) =
      fun j ↦ x₀ + WithLp.toLp 2
        (P *ᵥ ((x₀ + crossStencilShift (ι := ι) Δ j) - x₀).ofLp) := by funext j; simp
  rw [heq, isLambdaPoised_orth_iff hP]; exact isLambdaPoised_crossStencil hΔ x₀

end CrossStencilPoised

/-! ### Section 5: Underdetermined `C¹` Fully Linear Gradient and Value Error Bounds -/

section DescentLemma
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Standard `C¹` `L`-Lipschitz-gradient Taylor remainder bound on `Metric.closedBall x₀ Δ`:
`|f (x₀ + y) - f x₀ - ⟪∇ f x₀, y⟫_ℝ| ≤ (L / 2) * ‖y‖ ^ 2` whenever `0 ≤ Δ` and `‖y‖ ≤ Δ`. -/
theorem abs_sub_sub_inner_le_half_mul_norm_sq {f : E → ℝ} {x₀ y : E} {Δ L : ℝ}
    (hΔ : 0 ≤ Δ) (hy : ‖y‖ ≤ Δ)
    (hf : ∀ x ∈ Metric.closedBall x₀ Δ, DifferentiableAt ℝ f x)
    (hlip : ∀ u ∈ Metric.closedBall x₀ Δ, ∀ v ∈ Metric.closedBall x₀ Δ,
      ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖) :
    |f (x₀ + y) - f x₀ - ⟪∇ f x₀, y⟫_ℝ| ≤ (L / 2) * ‖y‖ ^ 2 := by
  have hx₀_mem : x₀ ∈ Metric.closedBall x₀ Δ := Metric.mem_closedBall_self hΔ
  have hseg_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, x₀ + t • y ∈ Metric.closedBall x₀ Δ := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.1]
    nlinarith [ht.2, norm_nonneg y]
  let g : ℝ → ℝ := fun t ↦ f (x₀ + t • y) - f x₀ - t * ⟪∇ f x₀, y⟫_ℝ
  let g' : ℝ → ℝ := fun t ↦ ⟪∇ f (x₀ + t • y) - ∇ f x₀, y⟫_ℝ
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hline : HasDerivAt (fun τ : ℝ ↦ x₀ + τ • y) y t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const y).const_add x₀
    have hf_d : HasDerivAt (fun τ : ℝ ↦ f (x₀ + τ • y)) ⟪∇ f (x₀ + t • y), y⟫_ℝ t := by
      have hfd := (hf (x₀ + t • y) (hseg_mem t ht)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t
        hline
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hfd
    have hlin_d : HasDerivAt (fun τ : ℝ ↦ τ * ⟪∇ f x₀, y⟫_ℝ) ⟪∇ f x₀, y⟫_ℝ t := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const ⟪∇ f x₀, y⟫_ℝ
    refine ((hf_d.sub_const (f x₀)).sub hlin_d).congr_deriv ?_
    simp only [g', inner_sub_left]
  let B : ℝ → ℝ := fun t ↦ (L / 2) * ‖y‖ ^ 2 * t ^ 2
  let B' : ℝ → ℝ := fun t ↦ L * ‖y‖ ^ 2 * t
  have hB : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t ↦ by
    have hsq : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    convert hsq.const_mul ((L / 2) * ‖y‖ ^ 2) using 1; simp only [B']; ring
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖g' t‖ ≤ B' t := fun t ht ↦ by
    have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self ht
    have hlip_t := hlip (x₀ + t • y) (hseg_mem t ht_cc) x₀ hx₀_mem
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_cc.1] at hlip_t
    calc ‖g' t‖ = |⟪∇ f (x₀ + t • y) - ∇ f x₀, y⟫_ℝ| := Real.norm_eq_abs _
      _ ≤ ‖∇ f (x₀ + t • y) - ∇ f x₀‖ * ‖y‖ := abs_real_inner_le_norm _ _
      _ ≤ (L * (t * ‖y‖)) * ‖y‖ := mul_le_mul_of_nonneg_right hlip_t (norm_nonneg y)
      _ = B' t := by simp only [B']; ring
  have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [g, B]) hB hbound (Set.right_mem_Icc.mpr zero_le_one)
  simpa only [g, B, one_smul, one_mul, one_pow, mul_one, Real.norm_eq_abs] using hres

end DescentLemma

section AffineDefectHelper

private lemma half_abs_inner_op_le {ι : Type*} [Fintype ι]
    {G : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} {κ_B : ℝ}
    (hG : ‖G‖ ≤ κ_B) (v : EuclideanSpace ℝ ι) :
    |(1 / 2 : ℝ) * ⟪v, G v⟫_ℝ| ≤ (κ_B / 2) * ‖v‖ ^ 2 := by
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h1 : |⟪v, G v⟫_ℝ| ≤ κ_B * ‖v‖ ^ 2 := by
    calc |⟪v, G v⟫_ℝ| ≤ ‖v‖ * ‖G v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖G‖ * ‖v‖) := mul_le_mul_of_nonneg_left (G.le_opNorm v) (norm_nonneg _)
      _ = ‖G‖ * ‖v‖ ^ 2 := by ring
      _ ≤ κ_B * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hG (sq_nonneg _)
  linarith

private lemma abs_affine_defect_at_node {ι m : Type*} [Fintype ι] {f : EuclideanSpace ℝ ι → ℝ}
    {x₀ : EuclideanSpace ℝ ι} {nodes : m → EuclideanSpace ℝ ι}
    {Δ L κ_B c : ℝ} {g : EuclideanSpace ℝ ι}
    {G : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hΔ : 0 ≤ Δ) (hL : 0 ≤ L) (hκ : 0 ≤ κ_B)
    (hf : ∀ x ∈ Metric.closedBall x₀ Δ, DifferentiableAt ℝ f x)
    (hlip : ∀ u ∈ Metric.closedBall x₀ Δ, ∀ v ∈ Metric.closedBall x₀ Δ,
      ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hnodes : ∀ i : m, nodes i ∈ Metric.closedBall x₀ Δ)
    (hinterp : ∀ i : m, quadraticModel c g G x₀ (nodes i) = f (nodes i))
    (hG : ‖G‖ ≤ κ_B) (i : m) :
    |(c - f x₀) + ⟪g - ∇ f x₀, nodes i - x₀⟫_ℝ| ≤ ((L + κ_B) / 2) * Δ ^ 2 := by
  set yi := nodes i - x₀
  have hyi_norm : ‖yi‖ ≤ Δ := Metric.mem_closedBall.mp (hnodes i)
  have hx_eq : nodes i = x₀ + yi := (add_sub_cancel x₀ (nodes i)).symm
  have hdesc := abs_sub_sub_inner_le_half_mul_norm_sq hΔ hyi_norm hf hlip
  rw [← hx_eq] at hdesc
  have hid : (c - f x₀) + ⟪g - ∇ f x₀, yi⟫_ℝ =
      (f (nodes i) - f x₀ - ⟪∇ f x₀, yi⟫_ℝ) - (1 / 2 : ℝ) * ⟪yi, G yi⟫_ℝ := by
    have hi := hinterp i; rw [quadraticModel_def] at hi; rw [inner_sub_left]; linarith
  have hyi_sq : ‖yi‖ ^ 2 ≤ Δ ^ 2 := pow_le_pow_left₀ (norm_nonneg yi) hyi_norm 2
  calc |(c - f x₀) + ⟪g - ∇ f x₀, yi⟫_ℝ|
      = |(f (nodes i) - f x₀ - ⟪∇ f x₀, yi⟫_ℝ) - (1 / 2 : ℝ) * ⟪yi, G yi⟫_ℝ| := by rw [hid]
    _ ≤ |f (nodes i) - f x₀ - ⟪∇ f x₀, yi⟫_ℝ| + |(1 / 2 : ℝ) * ⟪yi, G yi⟫_ℝ| := abs_sub _ _
    _ ≤ (L / 2) * ‖yi‖ ^ 2 + (κ_B / 2) * ‖yi‖ ^ 2 := add_le_add hdesc (half_abs_inner_op_le hG yi)
    _ = ((L + κ_B) / 2) * ‖yi‖ ^ 2 := by ring
    _ ≤ ((L + κ_B) / 2) * Δ ^ 2 := mul_le_mul_of_nonneg_left hyi_sq (by linarith)

end AffineDefectHelper

section FullyLinearError
variable {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq ι] [DecidableEq m]

/-- **Underdetermined Fully Linear Gradient Error Bound**: for any quadratic model
`quadraticModel c g G x₀` interpolating a `C¹` `L`-Lipschitz-gradient function `f` on a `Λ`-poised
stencil `nodes` inside `Metric.closedBall x₀ Δ` with `‖G‖ ≤ κ_B`,
`‖∇ f x₀ - g‖ ≤ ((Fintype.card m : ℝ) * Λ * (L + κ_B) / 2) * Δ`. -/
theorem norm_grad_sub_grad_model_le_kappaEg {f : EuclideanSpace ℝ ι → ℝ}
    {x₀ : EuclideanSpace ℝ ι} {nodes : m → EuclideanSpace ℝ ι}
    {Δ Λ L κ_B c : ℝ} {g : EuclideanSpace ℝ ι}
    {G : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) (hκ : 0 ≤ κ_B)
    (hf : ∀ x ∈ Metric.closedBall x₀ Δ, DifferentiableAt ℝ f x)
    (hlip : ∀ u ∈ Metric.closedBall x₀ Δ, ∀ v ∈ Metric.closedBall x₀ Δ,
      ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hnodes : ∀ i : m, nodes i ∈ Metric.closedBall x₀ Δ)
    (hpoised : IsLambdaPoised x₀ nodes Δ Λ)
    (hinterp : ∀ i : m, quadraticModel c g G x₀ (nodes i) = f (nodes i))
    (hG : ‖G‖ ≤ κ_B) :
    ‖∇ f x₀ - g‖ ≤ ((Fintype.card m : ℝ) * Λ * (L + κ_B) / 2) * Δ := by
  by_cases hdiff0 : g - ∇ f x₀ = 0
  · rw [show ∇ f x₀ - g = 0 by rw [← neg_sub, hdiff0, neg_zero], norm_zero]; positivity
  · have hnorm_pos : 0 < ‖g - ∇ f x₀‖ := norm_pos_iff.mpr hdiff0
    let u : EuclideanSpace ℝ ι := (‖g - ∇ f x₀‖⁻¹ : ℝ) • (g - ∇ f x₀)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnorm_pos, inv_mul_cancel₀ hnorm_pos.ne']
    have hpos_ball : x₀ + Δ • u ∈ Metric.closedBall x₀ Δ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hΔ.le, hu_norm, mul_one]
    have hneg_ball : x₀ + -(Δ • u) ∈ Metric.closedBall x₀ Δ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hΔ.le, hu_norm, mul_one]
    obtain ⟨hW, hLag_bound⟩ := hpoised
    let η : m → ℝ := fun i ↦ (c - f x₀) + ⟪g - ∇ f x₀, nodes i - x₀⟫_ℝ
    have haff_pos := sum_mfnLagrangePoly_mul_affine hW (c - f x₀) (g - ∇ f x₀) (x₀ + Δ • u)
    have haff_neg := sum_mfnLagrangePoly_mul_affine hW (c - f x₀) (g - ∇ f x₀) (x₀ + -(Δ • u))
    rw [add_sub_cancel_left, inner_smul_right] at haff_pos
    rw [add_sub_cancel_left, inner_neg_right, inner_smul_right] at haff_neg
    have hinner_u : ⟪g - ∇ f x₀, u⟫_ℝ = ‖g - ∇ f x₀‖ := by
      simp only [u, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hnorm_pos.ne']
    have hdiff_eq : Δ * ‖g - ∇ f x₀‖ =
        ∑ i : m, η i * ((mfnLagrangePoly x₀ nodes i (x₀ + Δ • u) -
          mfnLagrangePoly x₀ nodes i (x₀ + -(Δ • u))) / 2) := by
      have hsub : (∑ i : m, η i * mfnLagrangePoly x₀ nodes i (x₀ + Δ • u)) -
          (∑ i : m, η i * mfnLagrangePoly x₀ nodes i (x₀ + -(Δ • u))) =
          2 * (Δ * ‖g - ∇ f x₀‖) := by dsimp only [η]; rw [haff_pos, haff_neg, hinner_u]; ring
      rw [← Finset.sum_sub_distrib] at hsub
      have hsum_half :
          (∑ i : m, (η i * mfnLagrangePoly x₀ nodes i (x₀ + Δ • u) -
              η i * mfnLagrangePoly x₀ nodes i (x₀ + -(Δ • u)))) / 2 =
            ∑ i : m, η i * ((mfnLagrangePoly x₀ nodes i (x₀ + Δ • u) -
              mfnLagrangePoly x₀ nodes i (x₀ + -(Δ • u))) / 2) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    have hterm_bound : ∀ i : m,
        |η i * ((mfnLagrangePoly x₀ nodes i (x₀ + Δ • u) -
          mfnLagrangePoly x₀ nodes i (x₀ + -(Δ • u))) / 2)| ≤
          (((L + κ_B) / 2) * Δ ^ 2) * Λ := fun i ↦ by
      rw [abs_mul]
      have hη := abs_affine_defect_at_node hΔ.le hL hκ hf hlip hnodes hinterp hG i
      have hL_half : |(mfnLagrangePoly x₀ nodes i (x₀ + Δ • u) -
          mfnLagrangePoly x₀ nodes i (x₀ + -(Δ • u))) / 2| ≤ Λ := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [hLag_bound i (x₀ + Δ • u) hpos_ball, hLag_bound i (x₀ + -(Δ • u)) hneg_ball,
          abs_sub (mfnLagrangePoly x₀ nodes i (x₀ + Δ • u))
            (mfnLagrangePoly x₀ nodes i (x₀ + -(Δ • u)))]
      exact mul_le_mul hη hL_half (abs_nonneg _) (by positivity)
    have hprod_le : Δ * ‖g - ∇ f x₀‖ ≤
        (Fintype.card m : ℝ) * ((((L + κ_B) / 2) * Δ ^ 2) * Λ) := by
      rw [(abs_of_nonneg (by positivity : 0 ≤ Δ * ‖g - ∇ f x₀‖)).symm, hdiff_eq]
      calc |∑ i : m, η i * ((mfnLagrangePoly x₀ nodes i (x₀ + Δ • u) -
              mfnLagrangePoly x₀ nodes i (x₀ + -(Δ • u))) / 2)|
          ≤ ∑ i : m, |η i * ((mfnLagrangePoly x₀ nodes i (x₀ + Δ • u) -
              mfnLagrangePoly x₀ nodes i (x₀ + -(Δ • u))) / 2)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : m, (((L + κ_B) / 2) * Δ ^ 2) * Λ := Finset.sum_le_sum fun i _ ↦ hterm_bound i
        _ = (Fintype.card m : ℝ) * ((((L + κ_B) / 2) * Δ ^ 2) * Λ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [norm_sub_rev]; nlinarith

private lemma abs_sub_quadraticModel_le_of_center_err {f : EuclideanSpace ℝ ι → ℝ}
    {x₀ d : EuclideanSpace ℝ ι} {nodes : m → EuclideanSpace ℝ ι}
    {Δ Λ L κ_B c err₀ : ℝ} {g : EuclideanSpace ℝ ι}
    {G : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) (hκ : 0 ≤ κ_B)
    (hf : ∀ x ∈ Metric.closedBall x₀ Δ, DifferentiableAt ℝ f x)
    (hlip : ∀ u ∈ Metric.closedBall x₀ Δ, ∀ v ∈ Metric.closedBall x₀ Δ,
      ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hnodes : ∀ i : m, nodes i ∈ Metric.closedBall x₀ Δ)
    (hpoised : IsLambdaPoised x₀ nodes Δ Λ)
    (hinterp : ∀ i : m, quadraticModel c g G x₀ (nodes i) = f (nodes i))
    (hG : ‖G‖ ≤ κ_B) (herr₀ : |f x₀ - c| ≤ err₀) (hd : ‖d‖ ≤ Δ) :
    |f (x₀ + d) - quadraticModel c g G x₀ (x₀ + d)| ≤
      err₀ + (((Fintype.card m : ℝ) * Λ + 1) / 2 * (L + κ_B)) * Δ ^ 2 := by
  have hgrad_err :=
    norm_grad_sub_grad_model_le_kappaEg hΔ hΛ hL hκ hf hlip hnodes hpoised hinterp hG
  have hd_sq : ‖d‖ ^ 2 ≤ Δ ^ 2 := pow_le_pow_left₀ (norm_nonneg d) hd 2
  have hdesc_d : |f (x₀ + d) - f x₀ - ⟪∇ f x₀, d⟫_ℝ| ≤ (L / 2) * Δ ^ 2 :=
    (abs_sub_sub_inner_le_half_mul_norm_sq hΔ.le hd hf hlip).trans
      (mul_le_mul_of_nonneg_left hd_sq (by linarith))
  have hlin_d : |⟪∇ f x₀ - g, d⟫_ℝ| ≤ ((Fintype.card m : ℝ) * Λ * (L + κ_B) / 2) * Δ ^ 2 := by
    calc |⟪∇ f x₀ - g, d⟫_ℝ| ≤ ‖∇ f x₀ - g‖ * ‖d‖ := abs_real_inner_le_norm _ _
      _ ≤ (((Fintype.card m : ℝ) * Λ * (L + κ_B) / 2) * Δ) * Δ :=
          mul_le_mul hgrad_err hd (norm_nonneg d) (by positivity)
      _ = ((Fintype.card m : ℝ) * Λ * (L + κ_B) / 2) * Δ ^ 2 := by ring
  have hquad_d : |(1 / 2 : ℝ) * ⟪d, G d⟫_ℝ| ≤ (κ_B / 2) * Δ ^ 2 :=
    (half_abs_inner_op_le hG d).trans (mul_le_mul_of_nonneg_left hd_sq (by linarith))
  have hdecomp : f (x₀ + d) - quadraticModel c g G x₀ (x₀ + d) =
      ((f (x₀ + d) - f x₀ - ⟪∇ f x₀, d⟫_ℝ) + (f x₀ - c)) +
        (⟪∇ f x₀ - g, d⟫_ℝ - (1 / 2 : ℝ) * ⟪d, G d⟫_ℝ) := by
    rw [quadraticModel_add, inner_sub_left]; ring
  rw [hdecomp]
  linarith [abs_add_le ((f (x₀ + d) - f x₀ - ⟪∇ f x₀, d⟫_ℝ) + (f x₀ - c))
      (⟪∇ f x₀ - g, d⟫_ℝ - (1 / 2 : ℝ) * ⟪d, G d⟫_ℝ),
    abs_add_le (f (x₀ + d) - f x₀ - ⟪∇ f x₀, d⟫_ℝ) (f x₀ - c),
    abs_sub ⟪∇ f x₀ - g, d⟫_ℝ ((1 / 2 : ℝ) * ⟪d, G d⟫_ℝ)]

/-- **Underdetermined Fully Linear Value Error Bound**: for every `d` with `‖d‖ ≤ Δ`,
`|f (x₀ + d) - quadraticModel c g G x₀ (x₀ + d)|` is bounded by
`(((Fintype.card m : ℝ) * Λ + 1 / 2) * (L + κ_B)) * Δ ^ 2`. -/
theorem abs_sub_quadraticModel_le_kappaEf {f : EuclideanSpace ℝ ι → ℝ}
    {x₀ d : EuclideanSpace ℝ ι} {nodes : m → EuclideanSpace ℝ ι}
    {Δ Λ L κ_B c : ℝ} {g : EuclideanSpace ℝ ι}
    {G : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) (hκ : 0 ≤ κ_B)
    (hf : ∀ x ∈ Metric.closedBall x₀ Δ, DifferentiableAt ℝ f x)
    (hlip : ∀ u ∈ Metric.closedBall x₀ Δ, ∀ v ∈ Metric.closedBall x₀ Δ,
      ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hnodes : ∀ i : m, nodes i ∈ Metric.closedBall x₀ Δ)
    (hpoised : IsLambdaPoised x₀ nodes Δ Λ)
    (hinterp : ∀ i : m, quadraticModel c g G x₀ (nodes i) = f (nodes i))
    (hG : ‖G‖ ≤ κ_B) (hd : ‖d‖ ≤ Δ) :
    |f (x₀ + d) - quadraticModel c g G x₀ (x₀ + d)| ≤
      (((Fintype.card m : ℝ) * Λ + 1 / 2) * (L + κ_B)) * Δ ^ 2 := by
  obtain ⟨hW, hLag_bound⟩ := hpoised
  have hx₀_ball : x₀ ∈ Metric.closedBall x₀ Δ := Metric.mem_closedBall_self hΔ.le
  have hcenter_eq : c - f x₀ =
      ∑ i : m, ((c - f x₀) + ⟪g - ∇ f x₀, nodes i - x₀⟫_ℝ) *
        mfnLagrangePoly x₀ nodes i x₀ := by
    simpa only [sub_self, inner_zero_right, add_zero] using
      (sum_mfnLagrangePoly_mul_affine hW (c - f x₀) (g - ∇ f x₀) x₀).symm
  have hcenter_err : |f x₀ - c| ≤ ((Fintype.card m : ℝ) * Λ * (L + κ_B) / 2) * Δ ^ 2 := by
    rw [abs_sub_comm, hcenter_eq]
    calc |∑ i : m, ((c - f x₀) + ⟪g - ∇ f x₀, nodes i - x₀⟫_ℝ) *
            mfnLagrangePoly x₀ nodes i x₀|
        ≤ ∑ i : m, |((c - f x₀) + ⟪g - ∇ f x₀, nodes i - x₀⟫_ℝ) *
            mfnLagrangePoly x₀ nodes i x₀| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : m, (((L + κ_B) / 2) * Δ ^ 2) * Λ :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]
            exact mul_le_mul (abs_affine_defect_at_node hΔ.le hL hκ hf hlip hnodes hinterp hG i)
              (hLag_bound i x₀ hx₀_ball) (abs_nonneg _) (by positivity)
      _ = ((Fintype.card m : ℝ) * Λ * (L + κ_B) / 2) * Δ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hmain := abs_sub_quadraticModel_le_of_center_err hΔ hΛ hL hκ hf hlip hnodes
    ⟨hW, hLag_bound⟩ hinterp hG hcenter_err hd
  linarith

/-- Sharpened value error bound when the center `x₀` belongs to the interpolation stencil
(`∃ i₀, nodes i₀ = x₀`): `quadraticModel c g G x₀ x₀ = f x₀` and
`|f (x₀ + d) - quadraticModel c g G x₀ (x₀ + d)|` is bounded by
`(((Fintype.card m : ℝ) * Λ + 1) / 2 * (L + κ_B)) * Δ ^ 2`. -/
theorem abs_sub_quadraticModel_le_kappaEf_of_mem_center {f : EuclideanSpace ℝ ι → ℝ}
    {x₀ d : EuclideanSpace ℝ ι} {nodes : m → EuclideanSpace ℝ ι}
    {Δ Λ L κ_B c : ℝ} {g : EuclideanSpace ℝ ι}
    {G : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) (hκ : 0 ≤ κ_B)
    (hf : ∀ x ∈ Metric.closedBall x₀ Δ, DifferentiableAt ℝ f x)
    (hlip : ∀ u ∈ Metric.closedBall x₀ Δ, ∀ v ∈ Metric.closedBall x₀ Δ,
      ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hnodes : ∀ i : m, nodes i ∈ Metric.closedBall x₀ Δ)
    (hpoised : IsLambdaPoised x₀ nodes Δ Λ)
    (hinterp : ∀ i : m, quadraticModel c g G x₀ (nodes i) = f (nodes i))
    (hG : ‖G‖ ≤ κ_B) (hcenter : ∃ i₀ : m, nodes i₀ = x₀) (hd : ‖d‖ ≤ Δ) :
    quadraticModel c g G x₀ x₀ = f x₀ ∧
      |f (x₀ + d) - quadraticModel c g G x₀ (x₀ + d)| ≤
        (((Fintype.card m : ℝ) * Λ + 1) / 2 * (L + κ_B)) * Δ ^ 2 := by
  obtain ⟨i₀, hi₀⟩ := hcenter
  have hQ0 : quadraticModel c g G x₀ x₀ = f x₀ := by simpa only [hi₀] using hinterp i₀
  have hc_err : |f x₀ - c| ≤ 0 := by
    have hc_eq : c = f x₀ := by simpa only [quadraticModel_self] using hQ0
    simp [hc_eq]
  have hmain := abs_sub_quadraticModel_le_of_center_err hΔ hΛ hL hκ hf hlip hnodes hpoised hinterp
    hG hc_err hd
  exact ⟨hQ0, by linarith⟩

end FullyLinearError

/-! ### Section 6: Concrete `EuclideanSpace ℝ (Fin 2)` Witnesses -/

section Witnesses

/-- Concrete `Fin 2` cross-stencil witness at radius `Δ = 2`: both the 5-point cross-stencil and
its Householder coordinate reflection (`coordReflect 0`) are `1`-poised on
`Metric.closedBall 0 2`, have identical spectral KKT condition numbers, and satisfy exact affine
reproduction. -/
private theorem finTwo_crossStencil_poisedness_witness :
    let nodes : Unit ⊕ (Fin 2 ⊕ Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun j ↦ (0 : EuclideanSpace ℝ (Fin 2)) + crossStencilShift (ι := Fin 2) 2 j
    let nodesRefl : Unit ⊕ (Fin 2 ⊕ Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun j ↦ (0 : EuclideanSpace ℝ (Fin 2)) +
        WithLp.toLp 2 (coordReflect (0 : Fin 2) *ᵥ (nodes j - 0).ofLp)
    IsLambdaPoised 0 nodes 2 1 ∧ IsLambdaPoised 0 nodesRefl 2 1 ∧
      ‖mfnKKTMatrix (mfnShift 0 nodesRefl)‖ * ‖(mfnKKTMatrix (mfnShift 0 nodesRefl))⁻¹‖ =
        ‖mfnKKTMatrix (mfnShift 0 nodes)‖ * ‖(mfnKKTMatrix (mfnShift 0 nodes))⁻¹‖ ∧
      ∀ x : EuclideanSpace ℝ (Fin 2), ∑ j, mfnLagrangePoly 0 nodes j x = 1 := by
  dsimp only
  have h2 : (0 : ℝ) < 2 := by norm_num
  let nodes : Unit ⊕ (Fin 2 ⊕ Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun j ↦ (0 : EuclideanSpace ℝ (Fin 2)) + crossStencilShift (ι := Fin 2) 2 j
  have hpoised : IsLambdaPoised 0 nodes 2 1 := isLambdaPoised_crossStencil h2 0
  have hrefl : IsLambdaPoised 0
      (fun j ↦ (0 : EuclideanSpace ℝ (Fin 2)) +
        WithLp.toLp 2 (coordReflect (0 : Fin 2) *ᵥ (nodes j - 0).ofLp)) 2 1 :=
    (isLambdaPoised_coordReflect_iff 0 nodes 0 2 1).mpr hpoised
  have hcond :
      ‖mfnKKTMatrix (mfnShift 0 (fun j ↦ (0 : EuclideanSpace ℝ (Fin 2)) +
          WithLp.toLp 2 (coordReflect (0 : Fin 2) *ᵥ (nodes j - 0).ofLp)))‖ *
        ‖(mfnKKTMatrix (mfnShift 0 (fun j ↦ (0 : EuclideanSpace ℝ (Fin 2)) +
          WithLp.toLp 2 (coordReflect (0 : Fin 2) *ᵥ (nodes j - 0).ofLp))))⁻¹‖ =
      ‖mfnKKTMatrix (mfnShift 0 nodes)‖ * ‖(mfnKKTMatrix (mfnShift 0 nodes))⁻¹‖ := by
    rw [mfnShift_orth_eq]; exact cond_mfnKKTMatrix_orth (transpose_mul_coordReflect 0) hpoised.1
  exact ⟨hpoised, hrefl, hcond, sum_mfnLagrangePoly_eq_one hpoised.1⟩

/-- Concrete `C¹` fully linear error witness on `EuclideanSpace ℝ (Fin 2)` (`Δ = 1`): for the
objective `f x = (1 / 2) * ‖x‖ ^ 2` (`∇ f x = x`, `L = 1`) and the minimum Frobenius norm KKT
interpolant `(c, g, G)` on the 5-point cross-stencil around `x₀ = 0`, both the gradient error
bound and the sharpened center-interpolating value error bound hold on `Metric.closedBall 0 1`. -/
private theorem finTwo_fullyLinear_error_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let nodes : Unit ⊕ (Fin 2 ⊕ Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun j ↦ (0 : EuclideanSpace ℝ (Fin 2)) + crossStencilShift (ι := Fin 2) 1 j
    let y := mfnShift 0 nodes
    let sol := crossStencilSolve (ι := Fin 2) 1 (Sum.elim (fun j ↦ f (nodes j)) 0)
    let c : ℝ := sol (Sum.inr (Sum.inl ()))
    let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun k ↦ sol (Sum.inr (Sum.inr k)))
    let G := Matrix.toEuclideanCLM (𝕜 := ℝ) (mfnHessianFromMult y (sol ∘ Sum.inl)).toMatrix
    IsLambdaPoised 0 nodes 1 1 ∧
      (∀ j, quadraticModel c g G 0 (nodes j) = f (nodes j)) ∧
      ‖∇ f 0 - g‖ ≤ 5 * (1 + ‖G‖) / 2 ∧
      ∀ d : EuclideanSpace ℝ (Fin 2), ‖d‖ ≤ 1 →
        |f (0 + d) - quadraticModel c g G 0 (0 + d)| ≤ 3 * (1 + ‖G‖) := by
  dsimp only
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let nodes : Unit ⊕ (Fin 2 ⊕ Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun j ↦ (0 : EuclideanSpace ℝ (Fin 2)) + crossStencilShift (ι := Fin 2) 1 j
  set y := mfnShift 0 nodes
  set sol := crossStencilSolve (ι := Fin 2) 1 (Sum.elim (fun j ↦ f (nodes j)) 0)
  set c : ℝ := sol (Sum.inr (Sum.inl ()))
  set g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun k ↦ sol (Sum.inr (Sum.inr k)))
  set G := Matrix.toEuclideanCLM (𝕜 := ℝ) (mfnHessianFromMult y (sol ∘ Sum.inl)).toMatrix
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have hpoised : IsLambdaPoised 0 nodes 1 1 := isLambdaPoised_crossStencil h1 0
  have hKKT : mfnKKTMatrix y *ᵥ
      Sum.elim (sol ∘ Sum.inl) (Sum.elim (fun _ : Unit ↦ c) g.ofLp) =
      Sum.elim (fun j ↦ f (nodes j)) 0 := by
    have hsol_elim : Sum.elim (sol ∘ Sum.inl) (Sum.elim (fun _ : Unit ↦ c) g.ofLp) = sol := by
      funext u; rcases u with j | (⟨⟩ | k) <;> rfl
    have hy_eq : y = crossStencilShift (ι := Fin 2) 1 := mfnShift_crossStencil_eq 0 1
    rw [hsol_elim, hy_eq]
    exact mfnKKTMatrix_crossStencil_mulVec_solve one_ne_zero _
  have hinterp : ∀ j, quadraticModel c g G 0 (nodes j) = f (nodes j) :=
    ((mfnKKTMatrix_mulVec_shift_iff 0 nodes (fun j ↦ f (nodes j)) (sol ∘ Sum.inl) c g).mp
      hKKT).2.2
  have hf_diff : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      DifferentiableAt ℝ f x := fun x _ ↦
    (((hasFDerivAt_id x).norm_sq).const_mul (1 / 2 : ℝ)).differentiableAt
  have hlip : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖∇ f u - ∇ f v‖ ≤ 1 * ‖u - v‖ := fun u _ v _ ↦ by
    rw [(gradHessian_half_norm_sq u).1, (gradHessian_half_norm_sq v).1, one_mul]
  have hnodes_ball : ∀ j, nodes j ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun j ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
    rcases j with ⟨⟩ | (k | k)
    · simp [nodes]
    · simp only [nodes, zero_add, crossStencilShift_inr_inl, one_smul, norm_single_one, le_refl]
    · simp only [nodes, zero_add, crossStencilShift_inr_inr, one_smul, norm_neg, norm_single_one,
        le_refl]
  have hcard : (Fintype.card (Unit ⊕ (Fin 2 ⊕ Fin 2)) : ℝ) = 5 := by norm_num
  have hgrad_err := norm_grad_sub_grad_model_le_kappaEg h1 zero_le_one zero_le_one
    (norm_nonneg G) hf_diff hlip hnodes_ball hpoised hinterp (le_refl ‖G‖)
  rw [hcard] at hgrad_err
  refine ⟨hpoised, hinterp, by linarith, fun d hd ↦ ?_⟩
  have hval := (abs_sub_quadraticModel_le_kappaEf_of_mem_center h1 zero_le_one zero_le_one
    (norm_nonneg G) hf_diff hlip hnodes_ball hpoised hinterp (le_refl ‖G‖)
    ⟨Sum.inl (), by simp [nodes]⟩ hd).2
  rw [hcard] at hval; linarith

end Witnesses

end PaperLib.Optimization
