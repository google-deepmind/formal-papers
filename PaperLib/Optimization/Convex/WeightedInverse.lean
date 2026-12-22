/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Optimization.FirstOrder.ConvexGradient
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Weighted-Norm Local Inverse Localization and Strongly Convex Envelope Differentiation

Two reusable analytical pillars for second-order and bilevel/minimax optimization:

1. **Weighted ellipsoid geometry and local inverse localization (`Matrix`)**:
   On `EuclideanSpace ℝ d` (`[Fintype d] [DecidableEq d]`), positive-definite weighted-norm
   duality and Cauchy–Schwarz via `CFC.sqrt H`, Loewner comparison and two-sided inverse
   bounds, ellipsoid–ball inclusion, and the quantitative weighted-norm local inverse
   localization theorem for strongly convex potentials.
2. **Strongly convex envelope (Danskin) and elementary implicit differentiation (`TauCeti`)**:
   On real Hilbert spaces `E, F`, local/global Lipschitz stability of strongly convex minimizers,
   an elementary sandwich proof of Danskin's theorem with envelope smoothness, and elementary
   Fréchet differentiation of implicit minimizers with the bilevel hypergradient chain rule.

## Main declarations

* `Matrix.weightedNorm_inv_sq_eq_inner`, `Matrix.weightedNorm_eq_norm_sqrt`,
  `Matrix.weightedNorm_inv_eq_norm_inv_sqrt`,
  `Matrix.abs_inner_le_weightedNorm_inv_mul_weightedNorm`,
  `Matrix.inner_le_weightedNorm_inv_mul_weightedNorm`, `Matrix.weightedNorm_le_of_le`,
  `Matrix.weightedDist_le_of_le`, `Matrix.weightedClosedBall_subset_of_le`,
  `Matrix.inv_le_and_le_inv_of_loewner`, `Matrix.weightedNorm_inv_le_of_le`,
  `Matrix.weightedNorm_smul_one`, `Matrix.weightedClosedBall_subset_closedBall_of_smul_one_le`.
* `Matrix.weightedNorm_sub_le_of_weighted_monotone`,
  `Matrix.existsUnique_weightedLocalInverse_of_pos`, `Matrix.existsUnique_weightedLocalInverse`,
  `Matrix.existsUnique_weightedLocalInverse_sub`, `Matrix.existsUnique_weightedLocalInverse_at`.
* `TauCeti.iInf_eq_of_isMinOn`, `TauCeti.lipschitzOn_argMin_of_strongConvexOn`,
  `TauCeti.lipschitz_argMin_of_strongConvexOn`, `TauCeti.lipschitzWith_argMin_of_strongConvexOn`,
  `TauCeti.hasGradientAt_iInf_of_isMinOn`, `TauCeti.hasGradientAt_iInf_of_strongConvexOn`,
  `TauCeti.hasLipschitzGrad_iInf_of_strongConvexOn`.
* `TauCeti.hasFDerivAt_implicit_of_equiv`, `TauCeti.norm_ringInverse_le_of_coercive`,
  `TauCeti.hasFDerivAt_implicit_of_coercive`, `TauCeti.hasFDerivAt_comp_implicit_of_equiv`,
  `TauCeti.hasFDerivAt_comp_implicit_of_coercive`,
  `TauCeti.hasGradientAt_comp_implicit_of_coercive`,
  `TauCeti.hasGradientAt_comp_implicit_of_coercive_selfAdjoint`.
* `Matrix.weightedLocalInverse_witness_fin_two`, `TauCeti.danskin_quadratic_witness_real`,
  `TauCeti.implicit_hypergradient_witness_real`.

## References

* Qihao Zhou, Shanshui Niu, *Accelerating Finite-Sum Bilevel Optimization with Fully First-Order
  Oracles*, arXiv:2610.24538 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open PaperLib.Optimization.FirstOrder
open scoped Matrix MatrixOrder InnerProductSpace RealInnerProductSpace NNReal

/-! ### Pillar 1: Weighted Ellipsoid Cauchy–Schwarz, Loewner Comparison, and Local Inverse -/

namespace Matrix

section WeightedDualityAndLoewner

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma inner_toEuclideanLin_eq_dot (M : Matrix d d ℝ) (x y : EuclideanSpace ℝ d) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ M *ᵥ y.ofLp := by
  simpa only [toEuclideanCLM_apply] using inner_toEuclideanCLM M x y

private lemma inner_toEuclideanLin_transpose (M : Matrix d d ℝ) (x y : EuclideanSpace ℝ d) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = ⟪Mᵀ.toEuclideanLin x, y⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dot, real_inner_comm, inner_toEuclideanLin_eq_dot,
    dotProduct_comm, dotProduct_mulVec, vecMul_transpose]

/-- For a positive-definite real matrix `H`, `(weightedNorm H⁻¹ a) ^ 2 = ⟪a, H⁻¹ a⟫_ℝ`. -/
theorem weightedNorm_inv_sq_eq_inner {H : Matrix d d ℝ} (hH : H.PosDef)
    (a : EuclideanSpace ℝ d) :
    weightedNorm H⁻¹ a ^ 2 = ⟪a, H⁻¹.toEuclideanLin a⟫_ℝ :=
  weightedNorm_sq_of_posSemidef hH.inv.posSemidef a

/-- For a positive-semidefinite real matrix `H`, `weightedNorm H u = ‖(CFC.sqrt H) u‖`. -/
theorem weightedNorm_eq_norm_sqrt {H : Matrix d d ℝ} (hH : H.PosSemidef)
    (u : EuclideanSpace ℝ d) :
    weightedNorm H u = ‖(CFC.sqrt H).toEuclideanLin u‖ := by
  have htr : (CFC.sqrt H)ᵀ = CFC.sqrt H := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg H)).isHermitian.eq
  exact weightedNorm_eq_norm_toEuclideanLin (by rw [htr, CFC.sqrt_mul_sqrt_self H hH.nonneg]) u

/-- For a positive-definite real matrix `H`, `weightedNorm H⁻¹ a = ‖(CFC.sqrt H)⁻¹ a‖`. -/
theorem weightedNorm_inv_eq_norm_inv_sqrt {H : Matrix d d ℝ} (hH : H.PosDef)
    (a : EuclideanSpace ℝ d) :
    weightedNorm H⁻¹ a = ‖(CFC.sqrt H)⁻¹.toEuclideanLin a‖ := by
  rw [weightedNorm_eq_norm_sqrt hH.inv.posSemidef, ← hH.posSemidef.inv_sqrt]

/-- **Weighted-norm Cauchy–Schwarz inequality**: for `H.PosDef`,
`|⟪a, u⟫_ℝ| ≤ weightedNorm H⁻¹ a * weightedNorm H u`. -/
theorem abs_inner_le_weightedNorm_inv_mul_weightedNorm {H : Matrix d d ℝ} (hH : H.PosDef)
    (a u : EuclideanSpace ℝ d) :
    |⟪a, u⟫_ℝ| ≤ weightedNorm H⁻¹ a * weightedNorm H u := by
  have hunit : IsUnit (CFC.sqrt H) := hH.isStrictlyPositive.isUnit_cfcSqrt H
  have hmul : (CFC.sqrt H)⁻¹ * CFC.sqrt H = 1 :=
    nonsing_inv_mul (CFC.sqrt H) ((isUnit_iff_isUnit_det _).mp hunit)
  have htr_sqrt : (CFC.sqrt H)ᵀ = CFC.sqrt H := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg H)).isHermitian.eq
  have htr : ((CFC.sqrt H)⁻¹)ᵀ = (CFC.sqrt H)⁻¹ := by
    rw [transpose_nonsing_inv, htr_sqrt]
  have hinner : ⟪a, u⟫_ℝ =
      ⟪(CFC.sqrt H)⁻¹.toEuclideanLin a, (CFC.sqrt H).toEuclideanLin u⟫_ℝ := by
    calc ⟪a, u⟫_ℝ
        = ⟪a, ((1 : Matrix d d ℝ).toEuclideanLin) u⟫_ℝ := by
            rw [toEuclideanLin, toLpLin_one, LinearMap.id_apply]
      _ = ⟪a, ((CFC.sqrt H)⁻¹ * CFC.sqrt H).toEuclideanLin u⟫_ℝ := by rw [hmul]
      _ = ⟪a, (CFC.sqrt H)⁻¹.toEuclideanLin ((CFC.sqrt H).toEuclideanLin u)⟫_ℝ := by
            rw [mul_toEuclideanLin_apply]
      _ = ⟪((CFC.sqrt H)⁻¹)ᵀ.toEuclideanLin a, (CFC.sqrt H).toEuclideanLin u⟫_ℝ :=
            inner_toEuclideanLin_transpose (CFC.sqrt H)⁻¹ a ((CFC.sqrt H).toEuclideanLin u)
      _ = ⟪(CFC.sqrt H)⁻¹.toEuclideanLin a, (CFC.sqrt H).toEuclideanLin u⟫_ℝ := by rw [htr]
  rw [hinner, weightedNorm_inv_eq_norm_inv_sqrt hH, weightedNorm_eq_norm_sqrt hH.posSemidef]
  exact abs_real_inner_le_norm _ _

/-- Signed form of the weighted-norm Cauchy–Schwarz inequality for `H.PosDef`. -/
theorem inner_le_weightedNorm_inv_mul_weightedNorm {H : Matrix d d ℝ} (hH : H.PosDef)
    (a u : EuclideanSpace ℝ d) :
    ⟪a, u⟫_ℝ ≤ weightedNorm H⁻¹ a * weightedNorm H u :=
  (le_abs_self _).trans (abs_inner_le_weightedNorm_inv_mul_weightedNorm hH a u)

/-- Loewner monotonicity of `Matrix.weightedNorm`: if `A ≤ B`, then
`weightedNorm A x ≤ weightedNorm B x`. -/
theorem weightedNorm_le_of_le {A B : Matrix d d ℝ} (hAB : A ≤ B) (x : EuclideanSpace ℝ d) :
    weightedNorm A x ≤ weightedNorm B x := by
  rw [weightedNorm_def, weightedNorm_def]
  refine Real.sqrt_le_sqrt ?_
  have hnn := (Matrix.le_iff.mp hAB).dotProduct_mulVec_nonneg x.ofLp
  rw [star_trivial, sub_mulVec, dotProduct_sub] at hnn
  rw [inner_toEuclideanLin_eq_dot, inner_toEuclideanLin_eq_dot]
  linarith

/-- Loewner monotonicity of `Matrix.weightedDist`: if `A ≤ B`, then
`weightedDist A x y ≤ weightedDist B x y`. -/
theorem weightedDist_le_of_le {A B : Matrix d d ℝ} (hAB : A ≤ B)
    (x y : EuclideanSpace ℝ d) :
    weightedDist A x y ≤ weightedDist B x y := by
  rw [weightedDist_def, weightedDist_def]
  exact weightedNorm_le_of_le hAB (x - y)

/-- Loewner antitonicity of weighted ellipsoidal closed balls: if `A ≤ B`, then
`weightedClosedBall B x₀ r ⊆ weightedClosedBall A x₀ r`. -/
theorem weightedClosedBall_subset_of_le {A B : Matrix d d ℝ} (hAB : A ≤ B)
    (x₀ : EuclideanSpace ℝ d) (r : ℝ) :
    weightedClosedBall B x₀ r ⊆ weightedClosedBall A x₀ r := fun x hx ↦ by
  rw [mem_weightedClosedBall_iff] at hx ⊢
  exact (weightedDist_le_of_le hAB x₀ x).trans hx

/-- Two-sided Loewner comparison of inverses: if `A.PosDef`, `A ≤ H`, and `H ≤ B`, then
`B⁻¹ ≤ H⁻¹` and `H⁻¹ ≤ A⁻¹`. -/
theorem inv_le_and_le_inv_of_loewner {A H B : Matrix d d ℝ} (hA : A.PosDef)
    (hAH : A ≤ H) (hHB : H ≤ B) :
    B⁻¹ ≤ H⁻¹ ∧ H⁻¹ ≤ A⁻¹ := by
  have hH : H.PosDef := by
    simpa only [add_sub_cancel] using hA.add_posSemidef (Matrix.le_iff.mp hAH)
  exact ⟨hH.inv_le_inv hHB, hA.inv_le_inv hAH⟩

/-- Loewner antitonicity of the dual weighted norm: if `A.PosDef` and `A ≤ B`, then
`weightedNorm B⁻¹ x ≤ weightedNorm A⁻¹ x`. -/
theorem weightedNorm_inv_le_of_le {A B : Matrix d d ℝ} (hA : A.PosDef) (hAB : A ≤ B)
    (x : EuclideanSpace ℝ d) :
    weightedNorm B⁻¹ x ≤ weightedNorm A⁻¹ x :=
  weightedNorm_le_of_le (hA.inv_le_inv hAB) x

/-- Weighted norm for a nonnegative scalar multiple of the identity:
`weightedNorm (μ • 1) x = Real.sqrt μ * ‖x‖` for `0 ≤ μ`. -/
theorem weightedNorm_smul_one {μ : ℝ} (hμ : 0 ≤ μ) (x : EuclideanSpace ℝ d) :
    weightedNorm (μ • (1 : Matrix d d ℝ)) x = Real.sqrt μ * ‖x‖ := by
  rw [weightedNorm_def, map_smul, LinearMap.smul_apply, toEuclideanLin, toLpLin_one,
    LinearMap.id_apply, inner_smul_right, real_inner_self_eq_norm_sq, Real.sqrt_mul hμ,
    Real.sqrt_sq (norm_nonneg x)]

/-- **Ellipsoid–ball inclusion**: if `0 < μ₀`, `μ₀ • 1 ≤ H`, and
`‖u₁ - u₀‖ + R / Real.sqrt μ₀ ≤ r`, then `weightedClosedBall H u₁ R ⊆ Metric.closedBall u₀ r`. -/
theorem weightedClosedBall_subset_closedBall_of_smul_one_le {H : Matrix d d ℝ} {μ₀ R r : ℝ}
    {u₀ u₁ : EuclideanSpace ℝ d} (hμ₀ : 0 < μ₀) (hH : μ₀ • (1 : Matrix d d ℝ) ≤ H)
    (hr : ‖u₁ - u₀‖ + R / Real.sqrt μ₀ ≤ r) :
    weightedClosedBall H u₁ R ⊆ Metric.closedBall u₀ r := by
  intro u hu
  rw [mem_weightedClosedBall_iff, weightedDist_comm, weightedDist_def] at hu
  have hsqrt_pos : 0 < Real.sqrt μ₀ := Real.sqrt_pos.mpr hμ₀
  have hcmp : Real.sqrt μ₀ * ‖u - u₁‖ ≤ weightedNorm H (u - u₁) := by
    rw [← weightedNorm_smul_one hμ₀.le]
    exact weightedNorm_le_of_le hH (u - u₁)
  have hnorm : ‖u - u₁‖ ≤ R / Real.sqrt μ₀ :=
    (le_div_iff₀' hsqrt_pos).mpr (hcmp.trans hu)
  rw [Metric.mem_closedBall, dist_eq_norm, show u - u₀ = (u - u₁) + (u₁ - u₀) by abel]
  exact (norm_add_le (u - u₁) (u₁ - u₀)).trans (by linarith)

end WeightedDualityAndLoewner

section WeightedLocalInverse

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Quantitative weighted-norm localization bound**: if `φ : EuclideanSpace ℝ d → ℝ` is convex
with gradient `F`, `H.PosDef`, `F` is locally `c`-weighted-monotone (`0 < c`) on
`weightedClosedBall H u₁ R`, `weightedNorm H⁻¹ (F u₁ + a) < c * R`, and `uStar` solves
`F uStar + a = 0`, then `uStar ∈ weightedClosedBall H u₁ R` and
`weightedNorm H (uStar - u₁) ≤ weightedNorm H⁻¹ (F u₁ + a) / c`. -/
theorem weightedNorm_sub_le_of_weighted_monotone
    {φ : EuclideanSpace ℝ d → ℝ} {F : EuclideanSpace ℝ d → EuclideanSpace ℝ d}
    {H : Matrix d d ℝ} {u₁ a uStar : EuclideanSpace ℝ d} {c R : ℝ}
    (hφ : ConvexOn ℝ univ φ) (hF : ∀ u, HasGradientAt φ (F u) u) (hH : H.PosDef) (hc : 0 < c)
    (hloc : ∀ u ∈ weightedClosedBall H u₁ R, ∀ v ∈ weightedClosedBall H u₁ R,
      c * weightedNorm H (u - v) ^ 2 ≤ ⟪F u - F v, u - v⟫_ℝ)
    (hsmall : weightedNorm H⁻¹ (F u₁ + a) < c * R) (hsol : F uStar + a = 0) :
    uStar ∈ weightedClosedBall H u₁ R ∧
      weightedNorm H (uStar - u₁) ≤ weightedNorm H⁻¹ (F u₁ + a) / c := by
  have hR_pos : 0 < R :=
    (mul_pos_iff_of_pos_left hc).mp ((weightedNorm_nonneg _ _).trans_lt hsmall)
  have hu₁_mem : u₁ ∈ weightedClosedBall H u₁ R := mem_weightedClosedBall_self hR_pos.le
  have hmono : ∀ u v : EuclideanSpace ℝ d, 0 ≤ ⟪F v - F u, v - u⟫_ℝ := fun u v ↦
    (convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ (fun z _ ↦ hF z)).mp hφ
      u (mem_univ u) v (mem_univ v)
  set r : ℝ := weightedNorm H (uStar - u₁)
  have hr_le : r ≤ R := by
    by_contra hr_gt; push Not at hr_gt
    have hr_pos : 0 < r := hR_pos.trans hr_gt
    let t : ℝ := R / r
    have ht_pos : 0 < t := div_pos hR_pos hr_pos
    have ht_lt : t < 1 := (div_lt_one hr_pos).mpr hr_gt
    let ut : EuclideanSpace ℝ d := u₁ + t • (uStar - u₁)
    have hut_sub : ut - u₁ = t • (uStar - u₁) := by simp [ut]
    have hut_norm : weightedNorm H (ut - u₁) = R := by
      rw [hut_sub, weightedNorm_smul, abs_of_pos ht_pos]; exact div_mul_cancel₀ R hr_pos.ne'
    have hut_mem : ut ∈ weightedClosedBall H u₁ R := by
      rw [mem_weightedClosedBall_iff, weightedDist_comm, weightedDist_def, hut_norm]
    have hstar_sub : uStar - ut = ((1 - t) / t) • (ut - u₁) := by
      rw [hut_sub, smul_smul, div_mul_cancel₀ _ ht_pos.ne']; simp only [ut]; module
    have hdir_nonpos : ⟪F ut + a, ut - u₁⟫_ℝ ≤ 0 := by
      have hm := hmono ut uStar
      have hdiff : F uStar - F ut = -(F ut + a) := by
        rw [eq_neg_of_add_eq_zero_left hsol]; abel
      rw [hdiff, hstar_sub, inner_neg_left, inner_smul_right] at hm
      have hneg : 0 ≤ -⟪F ut + a, ut - u₁⟫_ℝ :=
        nonneg_of_mul_nonneg_right (by linarith) (div_pos (sub_pos.mpr ht_lt) ht_pos)
      linarith
    have hloc_ut := hloc ut hut_mem u₁ hu₁_mem; rw [hut_norm] at hloc_ut
    have hsplit : ⟪F ut - F u₁, ut - u₁⟫_ℝ = ⟪F ut + a, ut - u₁⟫_ℝ - ⟪F u₁ + a, ut - u₁⟫_ℝ := by
      rw [show F ut - F u₁ = (F ut + a) - (F u₁ + a) by abel, inner_sub_left]
    have hcs : -⟪F u₁ + a, ut - u₁⟫_ℝ ≤ weightedNorm H⁻¹ (F u₁ + a) * R := by
      rw [← hut_norm]
      exact (neg_le_abs _).trans (abs_inner_le_weightedNorm_inv_mul_weightedNorm hH (F u₁ + a) _)
    exact hsmall.not_ge
      (le_of_mul_le_mul_right (by linarith : (c * R) * R ≤ weightedNorm H⁻¹ (F u₁ + a) * R) hR_pos)
  have huStar_mem : uStar ∈ weightedClosedBall H u₁ R := by
    rw [mem_weightedClosedBall_iff, weightedDist_comm, weightedDist_def]; exact hr_le
  refine ⟨huStar_mem, ?_⟩
  rcases (weightedNorm_nonneg H (uStar - u₁)).eq_or_lt with hr0 | hr_pos
  · rw [show r = 0 from hr0.symm]; exact div_nonneg (weightedNorm_nonneg _ _) hc.le
  · have hloc_star := hloc uStar huStar_mem u₁ hu₁_mem
    rw [show F uStar - F u₁ = -(F u₁ + a) by rw [eq_neg_of_add_eq_zero_left hsol]; abel,
      inner_neg_left] at hloc_star
    have hcs : -⟪F u₁ + a, uStar - u₁⟫_ℝ ≤ weightedNorm H⁻¹ (F u₁ + a) * r :=
      (neg_le_abs _).trans (abs_inner_le_weightedNorm_inv_mul_weightedNorm hH (F u₁ + a) _)
    exact (le_div_iff₀' hc).mpr
      (le_of_mul_le_mul_right (by linarith : (c * r) * r ≤ weightedNorm H⁻¹ (F u₁ + a) * r) hr_pos)

/-- **Weighted local inverse localization theorem (general monotonicity constant `c > 0`)**:
for a `μ₀`-strongly convex potential `φ` (`0 < μ₀`) with gradient `F`, positive-definite weight
`H`, local `c`-weighted monotonicity of `F` on `weightedClosedBall H u₁ R`, and residual
`weightedNorm H⁻¹ (F u₁ + a) < c * R`, there exists a globally unique `uStar` solving
`F uStar + a = 0`, and it satisfies `uStar ∈ weightedClosedBall H u₁ R` with
`weightedNorm H (uStar - u₁) ≤ weightedNorm H⁻¹ (F u₁ + a) / c`. -/
theorem existsUnique_weightedLocalInverse_of_pos
    {φ : EuclideanSpace ℝ d → ℝ} {F : EuclideanSpace ℝ d → EuclideanSpace ℝ d}
    {H : Matrix d d ℝ} {u₁ a : EuclideanSpace ℝ d} {μ₀ c R : ℝ}
    (hμ₀ : 0 < μ₀) (hφ : StrongConvexOn univ μ₀ φ) (hF : ∀ u, HasGradientAt φ (F u) u)
    (hH : H.PosDef) (hc : 0 < c)
    (hloc : ∀ u ∈ weightedClosedBall H u₁ R, ∀ v ∈ weightedClosedBall H u₁ R,
      c * weightedNorm H (u - v) ^ 2 ≤ ⟪F u - F v, u - v⟫_ℝ)
    (hsmall : weightedNorm H⁻¹ (F u₁ + a) < c * R) :
    ∃ uStar : EuclideanSpace ℝ d, F uStar + a = 0 ∧
      (∀ u : EuclideanSpace ℝ d, F u + a = 0 → u = uStar) ∧
      uStar ∈ weightedClosedBall H u₁ R ∧
      weightedNorm H (uStar - u₁) ≤ weightedNorm H⁻¹ (F u₁ + a) / c := by
  let ψ : EuclideanSpace ℝ d → ℝ := fun u ↦ φ u + ⟪a, u⟫_ℝ
  have hψ_grad : ∀ u, HasGradientAt ψ (F u + a) u := fun u ↦ by
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    exact ((hasGradientAt_iff_hasFDerivAt_innerSL.mp (hF u)).add
      (innerSL ℝ a).hasFDerivAt).congr_fderiv (by ext v; simp)
  have hψ_sc : StrongConvexOn univ μ₀ ψ := by
    rw [strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ (fun z _ ↦ hψ_grad z)]
    have htan := (strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ
      (fun z _ ↦ hF z)).mp hφ
    intro u _ v _
    have h := htan u (mem_univ u) v (mem_univ v)
    simp only [ψ, inner_add_left, inner_sub_right] at h ⊢; linarith
  obtain ⟨uStar, huStar_min, huStar_uniq⟩ := existsUnique_isMinOn_of_strongConvexOn hμ₀ hψ_sc
  have hiff : ∀ u, IsMinOn ψ univ u ↔ F u + a = 0 :=
    isMinOn_iff_gradient_eq_zero_of_convexOn (hψ_sc.convexOn fun _ ↦ by positivity) hψ_grad
  have hsol : F uStar + a = 0 := (hiff uStar).mp huStar_min
  have hbound := weightedNorm_sub_le_of_weighted_monotone
    (hφ.convexOn fun _ ↦ by positivity) hF hH hc hloc hsmall hsol
  exact ⟨uStar, hsol, fun u hu ↦ huStar_uniq u ((hiff u).mpr hu), hbound.1, hbound.2⟩

/-- **Weighted local inverse localization theorem (`c = 1 / 2`)**: if `φ` is `μ₀`-strongly convex
(`0 < μ₀`) with gradient `F`, `H.PosDef`, `(1 / 2) * weightedNorm H (u - v) ^ 2 ≤
⟪F u - F v, u - v⟫_ℝ` on `weightedClosedBall H u₁ R`, and `weightedNorm H⁻¹ (F u₁ + a) < R / 2`,
then there exists a globally unique `uStar` solving `F uStar + a = 0`, with
`uStar ∈ weightedClosedBall H u₁ R` and
`weightedNorm H (uStar - u₁) ≤ 2 * weightedNorm H⁻¹ (F u₁ + a)`. -/
theorem existsUnique_weightedLocalInverse
    {φ : EuclideanSpace ℝ d → ℝ} {F : EuclideanSpace ℝ d → EuclideanSpace ℝ d}
    {H : Matrix d d ℝ} {u₁ a : EuclideanSpace ℝ d} {μ₀ R : ℝ}
    (hμ₀ : 0 < μ₀) (hφ : StrongConvexOn univ μ₀ φ) (hF : ∀ u, HasGradientAt φ (F u) u)
    (hH : H.PosDef)
    (hloc : ∀ u ∈ weightedClosedBall H u₁ R, ∀ v ∈ weightedClosedBall H u₁ R,
      (1 / 2 : ℝ) * weightedNorm H (u - v) ^ 2 ≤ ⟪F u - F v, u - v⟫_ℝ)
    (hsmall : weightedNorm H⁻¹ (F u₁ + a) < R / 2) :
    ∃ uStar : EuclideanSpace ℝ d, F uStar + a = 0 ∧
      (∀ u : EuclideanSpace ℝ d, F u + a = 0 → u = uStar) ∧
      uStar ∈ weightedClosedBall H u₁ R ∧
      weightedNorm H (uStar - u₁) ≤ 2 * weightedNorm H⁻¹ (F u₁ + a) := by
  obtain ⟨uStar, hsol, huniq, hmem, hbd⟩ :=
    existsUnique_weightedLocalInverse_of_pos (a := a) hμ₀ hφ hF hH (by norm_num : (0 : ℝ) < 1 / 2)
      hloc (by linarith)
  exact ⟨uStar, hsol, huniq, hmem, by linarith⟩

/-- Shifted-value form of `Matrix.existsUnique_weightedLocalInverse` centered at `u₁`, solving
`F uStar - F u₀ + a = 0`. -/
theorem existsUnique_weightedLocalInverse_sub
    {φ : EuclideanSpace ℝ d → ℝ} {F : EuclideanSpace ℝ d → EuclideanSpace ℝ d}
    {H : Matrix d d ℝ} {u₀ u₁ a : EuclideanSpace ℝ d} {μ₀ R : ℝ}
    (hμ₀ : 0 < μ₀) (hφ : StrongConvexOn univ μ₀ φ) (hF : ∀ u, HasGradientAt φ (F u) u)
    (hH : H.PosDef)
    (hloc : ∀ u ∈ weightedClosedBall H u₁ R, ∀ v ∈ weightedClosedBall H u₁ R,
      (1 / 2 : ℝ) * weightedNorm H (u - v) ^ 2 ≤ ⟪F u - F v, u - v⟫_ℝ)
    (hsmall : weightedNorm H⁻¹ (F u₁ - F u₀ + a) < R / 2) :
    ∃ uStar : EuclideanSpace ℝ d, F uStar - F u₀ + a = 0 ∧
      (∀ u : EuclideanSpace ℝ d, F u - F u₀ + a = 0 → u = uStar) ∧
      uStar ∈ weightedClosedBall H u₁ R ∧
      weightedNorm H (uStar - u₁) ≤ 2 * weightedNorm H⁻¹ (F u₁ - F u₀ + a) := by
  have heq : ∀ u : EuclideanSpace ℝ d, F u + (a - F u₀) = F u - F u₀ + a := fun u ↦ by abel
  obtain ⟨uStar, hsol, huniq, hmem, hbd⟩ :=
    existsUnique_weightedLocalInverse hμ₀ hφ hF hH hloc (by rwa [heq u₁])
  exact ⟨uStar, by rwa [heq uStar] at hsol, fun u hu ↦ huniq u (by rwa [heq u]), hmem,
    by rwa [heq u₁] at hbd⟩

/-- Basepoint-centered form of `Matrix.existsUnique_weightedLocalInverse`, solving
`F uStar - F u₀ + a = 0` inside `weightedClosedBall H u₀ R` under `weightedNorm H⁻¹ a < R / 2`. -/
theorem existsUnique_weightedLocalInverse_at
    {φ : EuclideanSpace ℝ d → ℝ} {F : EuclideanSpace ℝ d → EuclideanSpace ℝ d}
    {H : Matrix d d ℝ} {u₀ a : EuclideanSpace ℝ d} {μ₀ R : ℝ}
    (hμ₀ : 0 < μ₀) (hφ : StrongConvexOn univ μ₀ φ) (hF : ∀ u, HasGradientAt φ (F u) u)
    (hH : H.PosDef)
    (hloc : ∀ u ∈ weightedClosedBall H u₀ R, ∀ v ∈ weightedClosedBall H u₀ R,
      (1 / 2 : ℝ) * weightedNorm H (u - v) ^ 2 ≤ ⟪F u - F v, u - v⟫_ℝ)
    (hsmall : weightedNorm H⁻¹ a < R / 2) :
    ∃ uStar : EuclideanSpace ℝ d, F uStar - F u₀ + a = 0 ∧
      (∀ u : EuclideanSpace ℝ d, F u - F u₀ + a = 0 → u = uStar) ∧
      uStar ∈ weightedClosedBall H u₀ R ∧
      weightedNorm H (uStar - u₀) ≤ 2 * weightedNorm H⁻¹ a := by
  simpa only [sub_self, zero_add] using
    existsUnique_weightedLocalInverse_sub (u₀ := u₀) (u₁ := u₀) (a := a) hμ₀ hφ hF hH hloc
      (by simpa only [sub_self, zero_add] using hsmall)

end WeightedLocalInverse

end Matrix

/-! ### Pillar 2: Strongly Convex Envelope (Danskin) and Implicit Minimizer Differentiation -/

namespace TauCeti

/-- If `y₀` globally minimizes `f : F → ℝ` on `Set.univ`, then `⨅ y, f y = f y₀`. -/
theorem iInf_eq_of_isMinOn {F : Type*} {f : F → ℝ} {y₀ : F} (hmin : IsMinOn f univ y₀) :
    (⨅ y : F, f y) = f y₀ := by
  have : Nonempty F := ⟨y₀⟩
  exact le_antisymm
    (ciInf_le ⟨f y₀, by rintro _ ⟨y, rfl⟩; exact hmin (mem_univ y)⟩ y₀)
    (le_ciInf fun y ↦ hmin (mem_univ y))

section StronglyConvexArgmin

variable {E F : Type*} [NormedAddCommGroup E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **Local Lipschitz stability of strongly convex minimizers** on a subset `s : Set E`:
uniform `μ`-strong convexity in `y` (`0 < μ`) and `Lxy`-Lipschitz dependence of `gy · y` on `s`
yield `‖yStar x₁ - yStar x₂‖ ≤ (Lxy / μ) * ‖x₁ - x₂‖` for `x₁, x₂ ∈ s`. -/
theorem lipschitzOn_argMin_of_strongConvexOn
    {ψ : E → F → ℝ} {gy : E → F → F} {yStar : E → F} {s : Set E} {μ Lxy : ℝ}
    (hμ : 0 < μ)
    (hconv : ∀ x ∈ s, StrongConvexOn univ μ (ψ x))
    (hgy : ∀ x ∈ s, ∀ y, HasGradientAt (ψ x) (gy x y) y)
    (hlip : ∀ x₁ ∈ s, ∀ x₂ ∈ s, ∀ y, ‖gy x₁ y - gy x₂ y‖ ≤ Lxy * ‖x₁ - x₂‖)
    (hmin : ∀ x ∈ s, IsMinOn (ψ x) univ (yStar x))
    {x₁ x₂ : E} (hx₁ : x₁ ∈ s) (hx₂ : x₂ ∈ s) :
    ‖yStar x₁ - yStar x₂‖ ≤ (Lxy / μ) * ‖x₁ - x₂‖ := by
  have hg1 : gy x₁ (yStar x₁) = 0 :=
    (isMinOn_iff_gradient_eq_zero_of_convexOn ((hconv x₁ hx₁).convexOn fun _ ↦ by positivity)
      (hgy x₁ hx₁) (yStar x₁)).mp (hmin x₁ hx₁)
  have herr := norm_sub_le_div_of_strongConvexOn_of_isMinOn hμ (hconv x₂ hx₂) (hgy x₂ hx₂)
    (hmin x₂ hx₂) (yStar x₁)
  have hdiff : ‖gy x₂ (yStar x₁)‖ ≤ Lxy * ‖x₁ - x₂‖ := by
    have heq : gy x₂ (yStar x₁) = -(gy x₁ (yStar x₁) - gy x₂ (yStar x₁)) := by rw [hg1]; abel
    rw [heq, norm_neg]
    exact hlip x₁ hx₁ x₂ hx₂ (yStar x₁)
  calc ‖yStar x₁ - yStar x₂‖
      ≤ ‖gy x₂ (yStar x₁)‖ / μ := herr
    _ ≤ (Lxy * ‖x₁ - x₂‖) / μ := div_le_div_of_nonneg_right hdiff hμ.le
    _ = (Lxy / μ) * ‖x₁ - x₂‖ := mul_div_right_comm Lxy ‖x₁ - x₂‖ μ

/-- **Global Lipschitz stability of strongly convex minimizers**: uniform `μ`-strong convexity in
`y` (`0 < μ`) and `Lxy`-Lipschitz cross-dependence of `gy` imply
`‖yStar x₁ - yStar x₂‖ ≤ (Lxy / μ) * ‖x₁ - x₂‖` for all `x₁, x₂ : E`. -/
theorem lipschitz_argMin_of_strongConvexOn
    {ψ : E → F → ℝ} {gy : E → F → F} {yStar : E → F} {μ Lxy : ℝ}
    (hμ : 0 < μ)
    (hconv : ∀ x, StrongConvexOn univ μ (ψ x))
    (hgy : ∀ x y, HasGradientAt (ψ x) (gy x y) y)
    (hlip : ∀ x₁ x₂ y, ‖gy x₁ y - gy x₂ y‖ ≤ Lxy * ‖x₁ - x₂‖)
    (hmin : ∀ x, IsMinOn (ψ x) univ (yStar x))
    (x₁ x₂ : E) :
    ‖yStar x₁ - yStar x₂‖ ≤ (Lxy / μ) * ‖x₁ - x₂‖ :=
  lipschitzOn_argMin_of_strongConvexOn hμ (fun x _ ↦ hconv x) (fun x _ y ↦ hgy x y)
    (fun x₁ _ x₂ _ y ↦ hlip x₁ x₂ y) (fun x _ ↦ hmin x) (mem_univ x₁) (mem_univ x₂)

/-- `LipschitzWith` formulation of `TauCeti.lipschitz_argMin_of_strongConvexOn` for `0 ≤ Lxy`. -/
theorem lipschitzWith_argMin_of_strongConvexOn
    {ψ : E → F → ℝ} {gy : E → F → F} {yStar : E → F} {μ Lxy : ℝ}
    (hμ : 0 < μ) (hLxy : 0 ≤ Lxy)
    (hconv : ∀ x, StrongConvexOn univ μ (ψ x))
    (hgy : ∀ x y, HasGradientAt (ψ x) (gy x y) y)
    (hlip : ∀ x₁ x₂ y, ‖gy x₁ y - gy x₂ y‖ ≤ Lxy * ‖x₁ - x₂‖)
    (hmin : ∀ x, IsMinOn (ψ x) univ (yStar x)) :
    LipschitzWith (Real.toNNReal (Lxy / μ)) yStar :=
  LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    simpa [dist_eq_norm, Real.coe_toNNReal _ (div_nonneg hLxy hμ.le)] using
      lipschitz_argMin_of_strongConvexOn hμ hconv hgy hlip hmin x₁ x₂

end StronglyConvexArgmin

section DanskinEnvelope

/-- **Elementary sandwich Danskin theorem** for a continuous minimizer branch `yStar`:
given local optimality near `x₀`, continuity of `yStar` at `x₀` and `gx x₀` at `yStar x₀`,
differentiability of `x ↦ ψ x (yStar x₀)` at `x₀`, and a uniform quadratic lower remainder along
`yStar x`, the value function `x ↦ ⨅ y, ψ x y` has gradient `gx x₀ (yStar x₀)` at `x₀`. -/
theorem hasGradientAt_iInf_of_isMinOn {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace F]
    {ψ : E → F → ℝ} {gx : E → F → E} {yStar : E → F} {x₀ : E}
    (hmin : ∀ᶠ x in 𝓝 x₀, IsMinOn (ψ x) univ (yStar x))
    (hycont : ContinuousAt yStar x₀)
    (hgx_cont : ContinuousAt (gx x₀) (yStar x₀))
    (hd0 : HasGradientAt (fun x ↦ ψ x (yStar x₀)) (gx x₀ (yStar x₀)) x₀)
    (hrem : ∃ C ≥ 0, ∀ᶠ x in 𝓝 x₀,
      ⟪gx x₀ (yStar x), x - x₀⟫_ℝ - C * ‖x - x₀‖ ^ 2 ≤ ψ x (yStar x) - ψ x₀ (yStar x)) :
    HasGradientAt (fun x ↦ ⨅ y : F, ψ x y) (gx x₀ (yStar x₀)) x₀ := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL, hasFDerivAt_iff_isLittleO_nhds_zero]
  have hmin0 : IsMinOn (ψ x₀) univ (yStar x₀) := hmin.self_of_nhds
  have hv0 : (⨅ y : F, ψ x₀ y) = ψ x₀ (yStar x₀) := iInf_eq_of_isMinOn hmin0
  have hd0_lo := hasFDerivAt_iff_isLittleO_nhds_zero.mp
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp hd0)
  obtain ⟨C, _, hrem_ev⟩ := hrem
  have hshift : Tendsto (fun h : E ↦ x₀ + h) (𝓝 0) (𝓝 x₀) := by
    simpa only [add_zero] using (continuous_const_add x₀).tendsto 0
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hup_ev : ∀ᶠ h in 𝓝 (0 : E),
      ‖ψ (x₀ + h) (yStar x₀) - ψ x₀ (yStar x₀) - ⟪gx x₀ (yStar x₀), h⟫_ℝ‖ ≤ ε * ‖h‖ := by
    simpa only [innerSL_apply_apply] using (Asymptotics.isLittleO_iff.mp hd0_lo hε)
  have hgx_small : ∀ᶠ h in 𝓝 (0 : E), ‖gx x₀ (yStar (x₀ + h)) - gx x₀ (yStar x₀)‖ ≤ ε / 2 := by
    have hcomp : Tendsto (fun h : E ↦ gx x₀ (yStar (x₀ + h))) (𝓝 0) (𝓝 (gx x₀ (yStar x₀))) :=
      hgx_cont.tendsto.comp (hycont.tendsto.comp hshift)
    have ht : Tendsto (fun h : E ↦ ‖gx x₀ (yStar (x₀ + h)) - gx x₀ (yStar x₀)‖) (𝓝 0) (𝓝 0) := by
      simpa only [sub_self, norm_zero] using
        (hcomp.sub (tendsto_const_nhds (x := gx x₀ (yStar x₀)))).norm
    exact (ht.eventually (Iio_mem_nhds hε2)).mono fun _ h ↦ h.le
  have hC_small : ∀ᶠ h in 𝓝 (0 : E), C * ‖h‖ ≤ ε / 2 := by
    have hc : Continuous fun h : E ↦ C * ‖h‖ := by fun_prop
    have ht : Tendsto (fun h : E ↦ C * ‖h‖) (𝓝 0) (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using hc.tendsto 0
    exact (ht.eventually (Iio_mem_nhds hε2)).mono fun _ h ↦ h.le
  have hmin_shift : ∀ᶠ h in 𝓝 (0 : E), IsMinOn (ψ (x₀ + h)) univ (yStar (x₀ + h)) :=
    hshift.eventually hmin
  have hrem_shift : ∀ᶠ h in 𝓝 (0 : E),
      ⟪gx x₀ (yStar (x₀ + h)), h⟫_ℝ - C * ‖h‖ ^ 2 ≤
        ψ (x₀ + h) (yStar (x₀ + h)) - ψ x₀ (yStar (x₀ + h)) :=
    (hshift.eventually hrem_ev).mono fun h hh ↦ by simpa only [add_sub_cancel_left] using hh
  filter_upwards [hup_ev, hgx_small, hC_small, hmin_shift, hrem_shift] with h hup hgx hC hm hr
  rw [iInf_eq_of_isMinOn hm, hv0, innerSL_apply_apply, Real.norm_eq_abs, abs_le]
  rw [Real.norm_eq_abs] at hup
  have hupper : ψ (x₀ + h) (yStar (x₀ + h)) - ψ x₀ (yStar x₀) ≤
      ψ (x₀ + h) (yStar x₀) - ψ x₀ (yStar x₀) :=
    sub_le_sub_right (hm (mem_univ (yStar x₀))) _
  have hlower : ψ (x₀ + h) (yStar (x₀ + h)) - ψ x₀ (yStar (x₀ + h)) ≤
      ψ (x₀ + h) (yStar (x₀ + h)) - ψ x₀ (yStar x₀) :=
    sub_le_sub_left (hmin0 (mem_univ (yStar (x₀ + h)))) _
  have hcs : |⟪gx x₀ (yStar (x₀ + h)) - gx x₀ (yStar x₀), h⟫_ℝ| ≤ (ε / 2) * ‖h‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hgx (norm_nonneg h))
  have hinner_split : ⟪gx x₀ (yStar (x₀ + h)), h⟫_ℝ - ⟪gx x₀ (yStar x₀), h⟫_ℝ =
      ⟪gx x₀ (yStar (x₀ + h)) - gx x₀ (yStar x₀), h⟫_ℝ := (inner_sub_left _ _ _).symm
  have hCsq : C * ‖h‖ ^ 2 ≤ (ε / 2) * ‖h‖ :=
    (by ring : C * ‖h‖ ^ 2 = (C * ‖h‖) * ‖h‖).trans_le
      (mul_le_mul_of_nonneg_right hC (norm_nonneg h))
  exact ⟨by linarith [(abs_le.mp hcs).1], by linarith [(abs_le.mp hup).2]⟩

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **Danskin's theorem for strongly convex envelopes**: if `ψ x` is `μ`-strongly convex (`0 < μ`)
with `y`-gradient `gy` that is `Lxy`-Lipschitz in `x`, `yStar x` globally minimizes `ψ x`,
`x ↦ ψ x y` is `Lx`-smooth with gradient `gx · y` uniformly in `y`, and `gx x₀` is continuous at
`yStar x₀`, then `x ↦ ⨅ y, ψ x y` has gradient `gx x₀ (yStar x₀)` at `x₀`. -/
theorem hasGradientAt_iInf_of_strongConvexOn
    {ψ : E → F → ℝ} {gx : E → F → E} {gy : E → F → F} {yStar : E → F}
    {μ Lxy Lx : ℝ} {x₀ : E} (hμ : 0 < μ)
    (hconv : ∀ x, StrongConvexOn univ μ (ψ x))
    (hgy : ∀ x y, HasGradientAt (ψ x) (gy x y) y)
    (hLxy : ∀ x₁ x₂ y, ‖gy x₁ y - gy x₂ y‖ ≤ Lxy * ‖x₁ - x₂‖)
    (hmin : ∀ x, IsMinOn (ψ x) univ (yStar x))
    (hLx : ∀ y, HasLipschitzGrad Lx (fun x ↦ ψ x y) (fun x ↦ gx x y))
    (hgx_cont : ContinuousAt (gx x₀) (yStar x₀)) :
    HasGradientAt (fun x ↦ ⨅ y : F, ψ x y) (gx x₀ (yStar x₀)) x₀ := by
  have hycont : ContinuousAt yStar x₀ :=
    (lipschitzWith_argMin_of_strongConvexOn hμ (le_max_right Lxy 0) hconv hgy
      (fun x₁ x₂ y ↦ (hLxy x₁ x₂ y).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      hmin).continuous.continuousAt
  have hd0 : HasGradientAt (fun x ↦ ψ x (yStar x₀)) (gx x₀ (yStar x₀)) x₀ :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mpr ((hLx (yStar x₀)).hasFDerivAt x₀)
  have hLx0 : 0 ≤ Lx := (hLx (yStar x₀)).nonneg
  refine hasGradientAt_iInf_of_isMinOn (Eventually.of_forall hmin) hycont hgx_cont hd0
    ⟨Lx / 2, by positivity, Eventually.of_forall fun x ↦ ?_⟩
  linarith [(abs_le.mp ((hLx (yStar x)).abs_sub_sub_inner_le x₀ x)).1]

/-- **Smoothness of the strongly convex value function**: under the hypotheses of
`TauCeti.hasGradientAt_iInf_of_strongConvexOn` together with joint Lipschitzness
`‖gx x₁ y₁ - gx x₂ y₂‖ ≤ Lxx * ‖x₁ - x₂‖ + Lxy' * ‖y₁ - y₂‖` (`0 ≤ Lxx`, `0 ≤ Lxy'`, `0 ≤ Lxy`),
the envelope `x ↦ ⨅ y, ψ x y` is `(Lxx + Lxy' * Lxy / μ)`-smooth with gradient
`x ↦ gx x (yStar x)`. -/
theorem hasLipschitzGrad_iInf_of_strongConvexOn
    {ψ : E → F → ℝ} {gx : E → F → E} {gy : E → F → F} {yStar : E → F}
    {μ Lxy Lxx Lxy' : ℝ}
    (hμ : 0 < μ) (hLxy0 : 0 ≤ Lxy) (hLxx0 : 0 ≤ Lxx) (hLxy'0 : 0 ≤ Lxy')
    (hconv : ∀ x, StrongConvexOn univ μ (ψ x))
    (hgy : ∀ x y, HasGradientAt (ψ x) (gy x y) y)
    (hLxy : ∀ x₁ x₂ y, ‖gy x₁ y - gy x₂ y‖ ≤ Lxy * ‖x₁ - x₂‖)
    (hmin : ∀ x, IsMinOn (ψ x) univ (yStar x))
    (hgx_fd : ∀ x y, HasFDerivAt (fun z ↦ ψ z y) (innerSL ℝ (gx x y)) x)
    (hgx_lip : ∀ x₁ x₂ y₁ y₂,
      ‖gx x₁ y₁ - gx x₂ y₂‖ ≤ Lxx * ‖x₁ - x₂‖ + Lxy' * ‖y₁ - y₂‖) :
    HasLipschitzGrad (Lxx + Lxy' * Lxy / μ) (fun x ↦ ⨅ y : F, ψ x y) (fun x ↦ gx x (yStar x)) := by
  have hLx : ∀ y, HasLipschitzGrad Lxx (fun x ↦ ψ x y) (fun x ↦ gx x y) := fun y ↦
    ⟨hLxx0, fun x ↦ hgx_fd x y, fun x₁ x₂ ↦ by
      simpa only [sub_self, norm_zero, mul_zero, add_zero] using hgx_lip x₁ x₂ y y⟩
  have hgx_cont : ∀ x, ContinuousAt (gx x) (yStar x) := fun x ↦
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal Lxy') fun y₁ y₂ ↦ by
      simpa only [dist_eq_norm, sub_self, norm_zero, mul_zero, zero_add,
        Real.coe_toNNReal _ hLxy'0] using hgx_lip x x y₁ y₂).continuous.continuousAt
  refine ⟨by positivity, fun x ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp
    (hasGradientAt_iInf_of_strongConvexOn hμ hconv hgy hLxy hmin hLx (hgx_cont x)),
    fun x₁ x₂ ↦ ?_⟩
  have hy := lipschitz_argMin_of_strongConvexOn hμ hconv hgy hLxy hmin x₁ x₂
  calc ‖gx x₁ (yStar x₁) - gx x₂ (yStar x₂)‖
      ≤ Lxx * ‖x₁ - x₂‖ + Lxy' * ‖yStar x₁ - yStar x₂‖ := hgx_lip x₁ x₂ (yStar x₁) (yStar x₂)
    _ ≤ Lxx * ‖x₁ - x₂‖ + Lxy' * ((Lxy / μ) * ‖x₁ - x₂‖) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hy hLxy'0)
    _ = (Lxx + Lxy' * Lxy / μ) * ‖x₁ - x₂‖ := by ring

end DanskinEnvelope

section ImplicitMinimizerDifferentiation

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Elementary implicit differentiation (invertible partial derivative `H : F ≃L[ℝ] F`)**:
if `gy (x, yStar x) = 0` near `x₀`, `yStar` is locally Lipschitz at `x₀`, and `gy` has Fréchet
derivative `K ∘L fst + H ∘L snd` at `(x₀, yStar x₀)`, then `yStar` is Fréchet differentiable at
`x₀` with derivative `-(H.symm ∘L K)`. -/
theorem hasFDerivAt_implicit_of_equiv
    {gy : E × F → F} {yStar : E → F} {x₀ : E} {K : E →L[ℝ] F} {H : F ≃L[ℝ] F}
    (hzero : ∀ᶠ x in 𝓝 x₀, gy (x, yStar x) = 0)
    (hlocLip : ∃ C ≥ 0, ∀ᶠ x in 𝓝 x₀, ‖yStar x - yStar x₀‖ ≤ C * ‖x - x₀‖)
    (hgy : HasFDerivAt gy
      (K.comp (.fst ℝ E F) + H.toContinuousLinearMap.comp (.snd ℝ E F)) (x₀, yStar x₀)) :
    HasFDerivAt yStar (-(H.symm.toContinuousLinearMap.comp K)) x₀ := by
  let y₀ : F := yStar x₀
  let L : E × F →L[ℝ] F := K.comp (.fst ℝ E F) + H.toContinuousLinearMap.comp (.snd ℝ E F)
  let A : E →L[ℝ] F := -(H.symm.toContinuousLinearMap.comp K)
  have hzero0 : gy (x₀, y₀) = 0 := hzero.self_of_nhds
  obtain ⟨C, _, hlip_ev⟩ := hlocLip
  have hγ_bigO : (fun x : E ↦ ((x, yStar x) : E × F) - (x₀, y₀)) =O[𝓝 x₀] (fun x ↦ x - x₀) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨max 1 C, hlip_ev.mono fun x hx ↦ ?_⟩
    change max ‖x - x₀‖ ‖yStar x - y₀‖ ≤ max 1 C * ‖x - x₀‖
    exact max_le
      (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (le_max_left 1 C) (norm_nonneg (x - x₀)))
      (hx.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C) (norm_nonneg (x - x₀))))
  have hγ_tendsto : Tendsto (fun x : E ↦ (x, yStar x)) (𝓝 x₀) (𝓝 (x₀, y₀)) := by
    have hy_tendsto : Tendsto yStar (𝓝 x₀) (𝓝 y₀) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hsmall : ∀ᶠ x in 𝓝 x₀, C * ‖x - x₀‖ < ε := by
        have hc : Continuous fun x : E ↦ C * ‖x - x₀‖ := by fun_prop
        have ht : Tendsto (fun x : E ↦ C * ‖x - x₀‖) (𝓝 x₀) (𝓝 0) := by
          simpa only [sub_self, norm_zero, mul_zero] using hc.tendsto x₀
        exact ht.eventually (Iio_mem_nhds hε)
      filter_upwards [hlip_ev, hsmall] with x hx hlt
      rw [dist_eq_norm]; exact hx.trans_lt hlt
    exact tendsto_id.prodMk_nhds hy_tendsto
  have hr_lo : (fun x : E ↦ gy (x, yStar x) - gy (x₀, y₀) - L ((x, yStar x) - (x₀, y₀)))
      =o[𝓝 x₀] (fun x ↦ x - x₀) :=
    (hgy.isLittleO.comp_tendsto hγ_tendsto).trans_isBigO hγ_bigO
  rw [hasFDerivAt_iff_isLittleO]
  have heq : (fun x : E ↦ yStar x - y₀ - A (x - x₀)) =ᶠ[𝓝 x₀]
      fun x : E ↦ -(H.symm (gy (x, yStar x) - gy (x₀, y₀) - L ((x, yStar x) - (x₀, y₀)))) := by
    filter_upwards [hzero] with x hx
    rw [hx, hzero0, sub_self, zero_sub, map_neg, neg_neg]
    have hL : L ((x, yStar x) - (x₀, y₀)) = K (x - x₀) + H (yStar x - y₀) := by simp [L]
    rw [hL, map_add, ContinuousLinearEquiv.symm_apply_apply]
    simp only [A, FunLike.coe_neg, Pi.neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    abel
  have hcomp := ((H.symm.toContinuousLinearMap.isBigO_comp _ _).trans_isLittleO hr_lo).neg_left
  exact hcomp.congr' heq.symm EventuallyEq.rfl

/-- **Chain rule for composition with an implicitly defined map** (`H : F ≃L[ℝ] F`). -/
theorem hasFDerivAt_comp_implicit_of_equiv
    {gy : E × F → F} {yStar : E → F} {f : E × F → G} {x₀ : E}
    {K : E →L[ℝ] F} {H : F ≃L[ℝ] F} {dfx : E →L[ℝ] G} {dfy : F →L[ℝ] G}
    (hzero : ∀ᶠ x in 𝓝 x₀, gy (x, yStar x) = 0)
    (hlocLip : ∃ C ≥ 0, ∀ᶠ x in 𝓝 x₀, ‖yStar x - yStar x₀‖ ≤ C * ‖x - x₀‖)
    (hgy : HasFDerivAt gy
      (K.comp (.fst ℝ E F) + H.toContinuousLinearMap.comp (.snd ℝ E F)) (x₀, yStar x₀))
    (hf : HasFDerivAt f (dfx.comp (.fst ℝ E F) + dfy.comp (.snd ℝ E F)) (x₀, yStar x₀)) :
    HasFDerivAt (fun x ↦ f (x, yStar x))
      (dfx - dfy.comp (H.symm.toContinuousLinearMap.comp K)) x₀ := by
  have hpair := (hasFDerivAt_id x₀).prodMk (hasFDerivAt_implicit_of_equiv hzero hlocLip hgy)
  refine (hf.comp x₀ hpair).congr_fderiv ?_
  ext v; simp [sub_eq_add_neg]

end ImplicitMinimizerDifferentiation

section ImplicitCoerciveHilbert

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Operator-norm bound `‖Ring.inverse H‖ ≤ μ⁻¹` for a uniformly coercive operator `H : F →L[ℝ] F`
satisfying `∀ v, μ * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ` with `0 < μ`. -/
theorem norm_ringInverse_le_of_coercive (H : F →L[ℝ] F) {μ : ℝ} (hμ : 0 < μ)
    (hcoer : ∀ v : F, μ * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ) :
    ‖Ring.inverse H‖ ≤ μ⁻¹ := by
  have hunit : IsUnit H := ContinuousLinearMap.isUnit_of_coercive H hμ (by simpa using hcoer)
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hμ.le) fun w ↦ ?_
  have hcancel : H (Ring.inverse H w) = w := by
    have hmul : H * Ring.inverse H = 1 := Ring.mul_inverse_cancel H hunit
    simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using
      DFunLike.congr_fun hmul w
  have hlow := ContinuousLinearMap.mul_norm_le_norm_apply_of_coercive H
    (by simpa using hcoer) (Ring.inverse H w)
  rw [hcancel] at hlow
  exact (le_inv_mul_iff₀ hμ).mpr hlow

/-- **Elementary implicit differentiation under uniform coercivity**: if `gy (x, yStar x) = 0` near
`x₀`, `yStar` is locally Lipschitz at `x₀`, `gy` has Fréchet derivative `K ∘L fst + H ∘L snd` at
`(x₀, yStar x₀)`, and `H : F →L[ℝ] F` is uniformly `μ`-coercive (`0 < μ`,
`∀ v, μ * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ`), then `yStar` is Fréchet differentiable at `x₀` with derivative
`-(Ring.inverse H ∘L K)`. -/
theorem hasFDerivAt_implicit_of_coercive
    {gy : E × F → F} {yStar : E → F} {x₀ : E} {K : E →L[ℝ] F} {H : F →L[ℝ] F} {μ : ℝ}
    (hμ : 0 < μ) (hcoer : ∀ v : F, μ * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ)
    (hzero : ∀ᶠ x in 𝓝 x₀, gy (x, yStar x) = 0)
    (hlocLip : ∃ C ≥ 0, ∀ᶠ x in 𝓝 x₀, ‖yStar x - yStar x₀‖ ≤ C * ‖x - x₀‖)
    (hgy : HasFDerivAt gy (K.comp (.fst ℝ E F) + H.comp (.snd ℝ E F)) (x₀, yStar x₀)) :
    HasFDerivAt yStar (-((Ring.inverse H).comp K)) x₀ := by
  have hunit : IsUnit H := ContinuousLinearMap.isUnit_of_coercive H hμ (by simpa using hcoer)
  let eH : F ≃L[ℝ] F := ContinuousLinearEquiv.ofUnit hunit.unit
  have heH_coe : eH.toContinuousLinearMap = H := by
    ext v; exact DFunLike.congr_fun hunit.unit_spec v
  have heH_symm : eH.symm.toContinuousLinearMap = Ring.inverse H := by
    rw [← hunit.unit_spec, Ring.inverse_unit]; rfl
  have hfd := hasFDerivAt_implicit_of_equiv (H := eH) hzero hlocLip (by rwa [heH_coe])
  rwa [heH_symm] at hfd

/-- **Chain rule for composition with a coercively defined implicit map**: under the hypotheses of
`TauCeti.hasFDerivAt_implicit_of_coercive` and
`HasFDerivAt f (dfx ∘L fst + dfy ∘L snd) (x₀, yStar x₀)`, `x ↦ f (x, yStar x)` has Fréchet
derivative `dfx - dfy ∘L (Ring.inverse H ∘L K)` at `x₀`. -/
theorem hasFDerivAt_comp_implicit_of_coercive
    {gy : E × F → F} {yStar : E → F} {f : E × F → G} {x₀ : E}
    {K : E →L[ℝ] F} {H : F →L[ℝ] F} {dfx : E →L[ℝ] G} {dfy : F →L[ℝ] G} {μ : ℝ}
    (hμ : 0 < μ) (hcoer : ∀ v : F, μ * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ)
    (hzero : ∀ᶠ x in 𝓝 x₀, gy (x, yStar x) = 0)
    (hlocLip : ∃ C ≥ 0, ∀ᶠ x in 𝓝 x₀, ‖yStar x - yStar x₀‖ ≤ C * ‖x - x₀‖)
    (hgy : HasFDerivAt gy (K.comp (.fst ℝ E F) + H.comp (.snd ℝ E F)) (x₀, yStar x₀))
    (hf : HasFDerivAt f (dfx.comp (.fst ℝ E F) + dfy.comp (.snd ℝ E F)) (x₀, yStar x₀)) :
    HasFDerivAt (fun x ↦ f (x, yStar x))
      (dfx - dfy.comp ((Ring.inverse H).comp K)) x₀ := by
  have hpair := (hasFDerivAt_id x₀).prodMk
    (hasFDerivAt_implicit_of_coercive hμ hcoer hzero hlocLip hgy)
  refine (hf.comp x₀ hpair).congr_fderiv ?_
  ext v; simp [sub_eq_add_neg]

end ImplicitCoerciveHilbert

section Hypergradient

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **Bilevel hypergradient chain rule (general coercive `H`)**: for a scalar objective
`f : E × F → ℝ` with partial gradients `gx_f : E` and `gy_f : F` at `(x₀, yStar x₀)`,
the reduced objective `x ↦ f (x, yStar x)` has gradient
`gx_f - K.adjoint ((Ring.inverse H).adjoint gy_f)` at `x₀`. -/
theorem hasGradientAt_comp_implicit_of_coercive
    {gy : E × F → F} {yStar : E → F} {f : E × F → ℝ} {x₀ gx_f : E} {gy_f : F}
    {K : E →L[ℝ] F} {H : F →L[ℝ] F} {μ : ℝ}
    (hμ : 0 < μ) (hcoer : ∀ v : F, μ * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ)
    (hzero : ∀ᶠ x in 𝓝 x₀, gy (x, yStar x) = 0)
    (hlocLip : ∃ C ≥ 0, ∀ᶠ x in 𝓝 x₀, ‖yStar x - yStar x₀‖ ≤ C * ‖x - x₀‖)
    (hgy : HasFDerivAt gy (K.comp (.fst ℝ E F) + H.comp (.snd ℝ E F)) (x₀, yStar x₀))
    (hf : HasFDerivAt f
      ((innerSL ℝ gx_f).comp (.fst ℝ E F) + (innerSL ℝ gy_f).comp (.snd ℝ E F)) (x₀, yStar x₀)) :
    HasGradientAt (fun x ↦ f (x, yStar x))
      (gx_f - K.adjoint ((Ring.inverse H).adjoint gy_f)) x₀ := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  refine (hasFDerivAt_comp_implicit_of_coercive hμ hcoer hzero hlocLip hgy hf).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    inner_sub_left]
  rw [ContinuousLinearMap.adjoint_inner_left K,
    ContinuousLinearMap.adjoint_inner_left (Ring.inverse H)]

/-- **Bilevel hypergradient chain rule (self-adjoint coercive `H`)**: when additionally
`H.adjoint = H`, `(Ring.inverse H).adjoint = Ring.inverse H`, so `x ↦ f (x, yStar x)` has
gradient `gx_f - K.adjoint (Ring.inverse H gy_f)` at `x₀`. -/
theorem hasGradientAt_comp_implicit_of_coercive_selfAdjoint
    {gy : E × F → F} {yStar : E → F} {f : E × F → ℝ} {x₀ gx_f : E} {gy_f : F}
    {K : E →L[ℝ] F} {H : F →L[ℝ] F} {μ : ℝ}
    (hμ : 0 < μ) (hcoer : ∀ v : F, μ * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ) (hsa : H.adjoint = H)
    (hzero : ∀ᶠ x in 𝓝 x₀, gy (x, yStar x) = 0)
    (hlocLip : ∃ C ≥ 0, ∀ᶠ x in 𝓝 x₀, ‖yStar x - yStar x₀‖ ≤ C * ‖x - x₀‖)
    (hgy : HasFDerivAt gy (K.comp (.fst ℝ E F) + H.comp (.snd ℝ E F)) (x₀, yStar x₀))
    (hf : HasFDerivAt f
      ((innerSL ℝ gx_f).comp (.fst ℝ E F) + (innerSL ℝ gy_f).comp (.snd ℝ E F)) (x₀, yStar x₀)) :
    HasGradientAt (fun x ↦ f (x, yStar x))
      (gx_f - K.adjoint (Ring.inverse H gy_f)) x₀ := by
  have hunit : IsUnit H := ContinuousLinearMap.isUnit_of_coercive H hμ (by simpa using hcoer)
  have hinv_sa : (Ring.inverse H).adjoint = Ring.inverse H := by
    have hmul : H * Ring.inverse H = 1 := Ring.mul_inverse_cancel H hunit
    have hadj : (Ring.inverse H).adjoint * H = 1 := by
      have h1 : (H.comp (Ring.inverse H)).adjoint = (1 : F →L[ℝ] F).adjoint :=
        congrArg _ (by simpa only [ContinuousLinearMap.mul_def] using hmul)
      simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_one, hsa,
        ContinuousLinearMap.mul_def] using h1
    calc (Ring.inverse H).adjoint
        = (Ring.inverse H).adjoint * (H * Ring.inverse H) := by rw [hmul, mul_one]
      _ = ((Ring.inverse H).adjoint * H) * Ring.inverse H := (mul_assoc _ _ _).symm
      _ = Ring.inverse H := by rw [hadj, one_mul]
  simpa only [hinv_sa] using
    hasGradientAt_comp_implicit_of_coercive hμ hcoer hzero hlocLip hgy hf

end Hypergradient

end TauCeti

/-! ### Pillar 3: Non-Vacuity and Sharpness Witnesses -/

namespace Matrix

/-- Active `Fin 2` witness for `Matrix.existsUnique_weightedLocalInverse` and
`Matrix.weightedClosedBall_subset_closedBall_of_smul_one_le`: with `H = diagonal ![1, 4]`,
`φ u = (1 / 2) * ⟪u, H u⟫_ℝ`, `F u = H u`, `a = ![-1, -2]`, and `R = 4`, the unique solution
`uStar = ![1, 1 / 2]` satisfies `weightedNorm H uStar = √2 ≤ 2 * weightedNorm H⁻¹ a`, while
`weightedClosedBall H 0 4 ⊆ Metric.closedBall 0 4` is strictly smaller (`weightedNorm H e₁ = 2`). -/
theorem weightedLocalInverse_witness_fin_two :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun u ↦ H.toEuclideanLin u
    let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), -2]
    let uStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1 / 2]
    Nontrivial (Fin 2) ∧ H.PosDef ∧
      weightedClosedBall H 0 4 ⊆ Metric.closedBall 0 4 ∧
      weightedNorm H (EuclideanSpace.single 1 1) = 2 ∧
      F uStar + a = 0 ∧ (∀ u, F u + a = 0 → u = uStar) ∧
      uStar ∈ weightedClosedBall H 0 4 ∧
      weightedNorm H (uStar - 0) ≤ 2 * weightedNorm H⁻¹ (F 0 + a) := by
  dsimp only
  set H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  set F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun u ↦ H.toEuclideanLin u
  set φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ (1 / 2 : ℝ) * ⟪u, F u⟫_ℝ
  set a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), -2]
  set uStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1 / 2]
  have hH_pos : H.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hH_ge : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ H := by
    rw [Matrix.le_iff, one_smul]
    have hsub : H - (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![0, 3] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [H]; norm_num
    rw [hsub]; exact PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hsub_ball : weightedClosedBall H 0 4 ⊆ Metric.closedBall 0 4 :=
    weightedClosedBall_subset_closedBall_of_smul_one_le zero_lt_one hH_ge (by simp)
  have he1 : weightedNorm H (EuclideanSpace.single 1 1) = 2 := by
    rw [weightedNorm_def, inner_toEuclideanLin_eq_dot,
      show (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)).ofLp ⬝ᵥ
        H *ᵥ (EuclideanSpace.single 1 1).ofLp = 4 by simp [H, dotProduct, mulVec_diagonal],
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsym : ∀ u v : EuclideanSpace ℝ (Fin 2), ⟪u, F v⟫_ℝ = ⟪F u, v⟫_ℝ := fun u v ↦ by
    simpa only [F, show Hᵀ = H by simp [H]] using inner_toEuclideanLin_transpose H u v
  have hF_grad : ∀ u, HasGradientAt φ (F u) u := fun u ↦ by
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := toEuclideanCLM (𝕜 := ℝ) H
    have hfd := ((hasFDerivAt_id u).inner ℝ (T.hasFDerivAt (x := u))).const_mul (1 / 2 : ℝ)
    refine hfd.congr_fderiv ?_
    ext v
    have hTv : ⟪u, T v⟫_ℝ = ⟪F u, v⟫_ℝ := by simpa only [T, toEuclideanCLM_apply, F] using hsym u v
    have hTu : ⟪v, T u⟫_ℝ = ⟪F u, v⟫_ℝ := by rw [real_inner_comm]; rfl
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      innerSL_apply_apply, smul_eq_mul, id_eq, hTv, hTu]; ring
  have hquad : ∀ u v, ⟪F u - F v, u - v⟫_ℝ = weightedNorm H (u - v) ^ 2 := fun u v ↦ by
    rw [weightedNorm_sq_of_posSemidef hH_pos.posSemidef, show F u - F v = F (u - v) from
      (map_sub H.toEuclideanLin u v).symm, real_inner_comm]
  have hφ_sc : StrongConvexOn univ 1 φ := by
    rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ (fun z _ ↦ hF_grad z)]
    intro u _ v _
    have hle : ‖v - u‖ ≤ weightedNorm H (v - u) := by
      simpa only [one_smul, weightedNorm_one] using weightedNorm_le_of_le hH_ge (v - u)
    rw [hquad v u, one_mul]; nlinarith [norm_nonneg (v - u), weightedNorm_nonneg H (v - u)]
  have hloc : ∀ u ∈ weightedClosedBall H 0 4, ∀ v ∈ weightedClosedBall H 0 4,
      (1 / 2 : ℝ) * weightedNorm H (u - v) ^ 2 ≤ ⟪F u - F v, u - v⟫_ℝ := fun u _ v _ ↦ by
    rw [hquad u v]; nlinarith [sq_nonneg (weightedNorm H (u - v))]
  have hH_inv : H⁻¹ = Matrix.diagonal ![(1 : ℝ), 1 / 4] :=
    inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp [H, mul_diagonal])
  have hsmall : weightedNorm H⁻¹ (F 0 + a) < 4 / 2 := by
    rw [show F 0 = 0 from map_zero H.toEuclideanLin, zero_add, weightedNorm_def,
      inner_toEuclideanLin_eq_dot, hH_inv,
      show a.ofLp ⬝ᵥ Matrix.diagonal ![(1 : ℝ), 1 / 4] *ᵥ a.ofLp = 2 by
        simp [a, dotProduct, mulVec_diagonal]; norm_num]
    have hlt : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hlt; linarith
  obtain ⟨u₀, _, huniq₀, hmem₀, hbd₀⟩ :=
    existsUnique_weightedLocalInverse zero_lt_one hφ_sc hF_grad hH_pos hloc hsmall
  have hsol_star : F uStar + a = 0 := by
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp [F, H, uStar, a, toEuclideanLin, mulVec_diagonal]; norm_num
  have heq_u : uStar = u₀ := huniq₀ uStar hsol_star
  exact ⟨inferInstance, hH_pos, hsub_ball, he1, hsol_star,
    fun u hu ↦ (huniq₀ u hu).trans heq_u.symm, heq_u ▸ hmem₀, heq_u ▸ hbd₀⟩

end Matrix

namespace TauCeti

/-- Active `ℝ` witness for `TauCeti.lipschitz_argMin_of_strongConvexOn` and
`TauCeti.hasGradientAt_iInf_of_strongConvexOn`: `ψ x y = (1 / 2) * (y - x) ^ 2 + x ^ 2` has
exact minimizer `yStar x = x` attaining the sharp Lipschitz constant `Lxy / μ = 1`, and its
envelope `x ↦ ⨅ y, ψ x y = x ^ 2` has gradient `2 * x₀` at every `x₀ : ℝ`. -/
theorem danskin_quadratic_witness_real (x₀ : ℝ) :
    let ψ : ℝ → ℝ → ℝ := fun x y ↦ (1 / 2 : ℝ) * (y - x) ^ 2 + x ^ 2
    let yStar : ℝ → ℝ := fun x ↦ x
    (∀ x₁ x₂ : ℝ, ‖yStar x₁ - yStar x₂‖ ≤ (1 / 1 : ℝ) * ‖x₁ - x₂‖) ∧
      ‖yStar 1 - yStar 0‖ = 1 ∧
      HasGradientAt (fun x ↦ ⨅ y : ℝ, ψ x y) (2 * x₀) x₀ := by
  dsimp only
  set ψ : ℝ → ℝ → ℝ := fun x y ↦ (1 / 2 : ℝ) * (y - x) ^ 2 + x ^ 2
  set gx : ℝ → ℝ → ℝ := fun x y ↦ 3 * x - y
  set gy : ℝ → ℝ → ℝ := fun x y ↦ y - x
  set yStar : ℝ → ℝ := fun x ↦ x
  have hsq : ∀ c t : ℝ, HasFDerivAt (fun s : ℝ ↦ (s - c) ^ 2) (innerSL ℝ (2 * (t - c))) t :=
    fun c t ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (HasDerivAt.hasGradientAt'
      (by simpa [mul_comm] using HasDerivAt.fun_pow ((hasDerivAt_id' t).sub_const c) 2))
  have hgy : ∀ x y, HasGradientAt (ψ x) (gy x y) y := fun x y ↦ by
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    convert ((hsq x y).const_smul (1 / 2 : ℝ)).add_const (x ^ 2) using 1
    ext; simp [gy]
  have hconv : ∀ x, StrongConvexOn univ 1 (ψ x) := fun x ↦ by
    rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ (fun y _ ↦ hgy x y)]
    intro y₁ _ y₂ _; simp only [gy, Real.inner_apply, Real.norm_eq_abs, sq_abs]; nlinarith
  have hLxy : ∀ x₁ x₂ y, ‖gy x₁ y - gy x₂ y‖ ≤ 1 * ‖x₁ - x₂‖ := fun x₁ x₂ y ↦ by
    simp only [gy, one_mul, Real.norm_eq_abs]
    rw [show y - x₁ - (y - x₂) = -(x₁ - x₂) by ring, abs_neg]
  have hmin : ∀ x, IsMinOn (ψ x) univ (yStar x) := fun x y _ ↦ by
    change (1 / 2 : ℝ) * (x - x) ^ 2 + x ^ 2 ≤ (1 / 2 : ℝ) * (y - x) ^ 2 + x ^ 2
    nlinarith [sq_nonneg (y - x)]
  have hLx : ∀ y, HasLipschitzGrad 3 (fun x ↦ ψ x y) (fun x ↦ gx x y) := fun y ↦ by
    refine ⟨by norm_num, fun x ↦ ?_, fun x₁ x₂ ↦ ?_⟩
    · rw [show (fun t : ℝ ↦ ψ t y) = fun t : ℝ ↦ (1 / 2 : ℝ) • (t - y) ^ 2 + (t - 0) ^ 2 by
        ext t; dsimp [ψ]; simp only [sub_zero]; ring]
      convert ((hsq y x).const_smul (1 / 2 : ℝ)).add (hsq 0 x) using 1
      ext; simp [gx]; ring
    · simp only [gx, Real.norm_eq_abs]
      rw [show 3 * x₁ - y - (3 * x₂ - y) = 3 * (x₁ - x₂) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hgrad := hasGradientAt_iInf_of_strongConvexOn (x₀ := x₀) zero_lt_one hconv hgy hLxy hmin
    hLx (continuous_const.sub continuous_id).continuousAt
  rw [show gx x₀ (yStar x₀) = 2 * x₀ by dsimp [gx, yStar]; ring] at hgrad
  exact ⟨lipschitz_argMin_of_strongConvexOn zero_lt_one hconv hgy hLxy hmin, by simp, hgrad⟩

/-- Active `ℝ` witness for `TauCeti.hasFDerivAt_implicit_of_coercive` and
`TauCeti.hasGradientAt_comp_implicit_of_coercive_selfAdjoint`: with `gy (x, y) = 2 * y - 6 * x`
(so `yStar x = 3 * x`, `K = -6 • id`, `H = 2 • id`) and `f (x, y) = x ^ 2 + y ^ 2`,
the implicit derivative is `3 • id` and the bilevel hypergradient at `x₀` is `20 * x₀`. -/
theorem implicit_hypergradient_witness_real (x₀ : ℝ) :
    let gy : ℝ × ℝ → ℝ := fun p ↦ 2 * p.2 - 6 * p.1
    let yStar : ℝ → ℝ := fun x ↦ 3 * x
    let f : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 + p.2 ^ 2
    let K : ℝ →L[ℝ] ℝ := (-6 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let H : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    gy (x₀, yStar x₀) = 0 ∧ HasFDerivAt yStar (-((Ring.inverse H).comp K)) x₀ ∧
      (-((Ring.inverse H).comp K)) 1 = 3 ∧
      HasGradientAt (fun x ↦ f (x, yStar x)) (20 * x₀) x₀ := by
  dsimp only
  set gy : ℝ × ℝ → ℝ := fun p ↦ 2 * p.2 - 6 * p.1
  set yStar : ℝ → ℝ := fun x ↦ 3 * x
  set f : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 + p.2 ^ 2
  set K : ℝ →L[ℝ] ℝ := (-6 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  set H : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hcoer : ∀ v : ℝ, (2 : ℝ) * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ := fun v ↦ by
    simp only [H, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      Real.inner_apply, Real.norm_eq_abs, sq_abs]; nlinarith
  have hadj_smul : ∀ c : ℝ, (c • ContinuousLinearMap.id ℝ ℝ).adjoint =
      c • ContinuousLinearMap.id ℝ ℝ := fun c ↦ by
    apply ContinuousLinearMap.ext; intro v; apply ext_inner_right ℝ; intro w
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      Real.inner_apply]; ring
  have hzero : ∀ᶠ x in 𝓝 x₀, gy (x, yStar x) = 0 :=
    Eventually.of_forall fun x ↦ by dsimp [gy, yStar]; ring
  have hlocLip : ∃ C ≥ 0, ∀ᶠ x in 𝓝 x₀, ‖yStar x - yStar x₀‖ ≤ C * ‖x - x₀‖ :=
    ⟨3, by norm_num, Eventually.of_forall fun x ↦ by
      simp only [yStar, Real.norm_eq_abs]
      rw [show 3 * x - 3 * x₀ = 3 * (x - x₀) by ring, abs_mul, abs_of_pos (by norm_num)]⟩
  have hgy_fd : HasFDerivAt gy (K.comp (.fst ℝ ℝ ℝ) + H.comp (.snd ℝ ℝ ℝ)) (x₀, yStar x₀) := by
    rw [show gy = fun p ↦ (K.comp (.fst ℝ ℝ ℝ) + H.comp (.snd ℝ ℝ ℝ)) p by
      ext p; simp [gy, K, H]; ring]
    exact (K.comp (.fst ℝ ℝ ℝ) + H.comp (.snd ℝ ℝ ℝ)).hasFDerivAt
  have hf_fd : HasFDerivAt f
      ((innerSL ℝ (2 * x₀)).comp (.fst ℝ ℝ ℝ) + (innerSL ℝ (2 * yStar x₀)).comp (.snd ℝ ℝ ℝ))
      (x₀, yStar x₀) := by
    have hsq : ∀ t : ℝ, HasFDerivAt (fun s : ℝ ↦ s ^ 2) (innerSL ℝ (2 * t)) t := fun t ↦
      hasGradientAt_iff_hasFDerivAt_innerSL.mp (HasDerivAt.hasGradientAt'
        (by simpa using HasDerivAt.fun_pow (hasDerivAt_id' t) 2))
    exact ((hsq x₀).comp (x₀, yStar x₀) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).add
      ((hsq (yStar x₀)).comp (x₀, yStar x₀) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
  have hinv_eq : Ring.inverse H = (2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℝ :=
    Ring.inverse_unit (Units.mk H ((2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      (by ext; simp [H, ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def])
      (by ext; simp [H, ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def]))
  have hgrad := hasGradientAt_comp_implicit_of_coercive_selfAdjoint (by norm_num : (0 : ℝ) < 2)
    hcoer (hadj_smul 2) hzero hlocLip hgy_fd hf_fd
  rw [show 2 * x₀ - K.adjoint (Ring.inverse H (2 * yStar x₀)) = 20 * x₀ by
    rw [hadj_smul (-6), hinv_eq]
    simp only [yStar, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul]; ring] at hgrad
  refine ⟨hzero.self_of_nhds,
    hasFDerivAt_implicit_of_coercive (by norm_num : (0 : ℝ) < 2) hcoer hzero hlocLip hgy_fd,
    ?_, hgrad⟩
  rw [hinv_eq]
  simp only [K, FunLike.coe_neg, FunLike.coe_smul, Pi.neg_apply, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; norm_num

end TauCeti

end
