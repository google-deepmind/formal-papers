/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Hermitian Rank-One Forms and Block Coordinate Descent

This module provides complex Hermitian rank-one outer products, weighted Hermitian sample
averages, convexity of positive semidefinite Hermitian quadratic forms on `EuclideanSpace ℂ`,
convexity of scalar square-root affine functions on $[0, \infty)$ with a negative-coefficient
nonconvexity witness, and monotone objective convergence for three-block coordinate descent
sequences:

1. **Hermitian rank-one outer products**: `PaperLib.Optimization.hermitianRankOne`, entrywise
   evaluation `PaperLib.Optimization.hermitianRankOne_apply`, Hermiticity
   `PaperLib.Optimization.isHermitian_hermitianRankOne`, positive semidefiniteness
   `PaperLib.Optimization.posSemidef_hermitianRankOne`, and the quadratic-form identity
   `PaperLib.Optimization.re_quadForm_hermitianRankOne`.
2. **Weighted Hermitian sample averages**: `PaperLib.Optimization.weightedHermitianAvg`,
   zero-sample simplification `PaperLib.Optimization.weightedHermitianAvg_zero_samples`,
   Hermiticity `PaperLib.Optimization.isHermitian_weightedHermitianAvg`, positive
   semidefiniteness under nonnegative weights
   `PaperLib.Optimization.posSemidef_weightedHermitianAvg`, and the quadratic-form identity
   `PaperLib.Optimization.re_quadForm_weightedHermitianAvg`.
3. **Convexity of PSD Hermitian quadratic forms**:
   `PaperLib.Optimization.convexOn_re_hermitianQuadForm`, proved via the exact convex-combination
   identity $(1 - t) Q(x) + t Q(y) - Q((1 - t) x + t y) = t (1 - t) Q(x - y) \ge 0$.
4. **Square-root affine convexity and sharpness**:
   `PaperLib.Optimization.convexOn_linear_sub_sqrt` for $p \mapsto a p - 2 b \sqrt{p} + c$ on
   $\{p \in \mathbb{R} \mid 0 \le p\}$ when $0 \le b$, paired with
   `PaperLib.Optimization.not_convexOn_linear_sub_sqrt` and
   `PaperLib.Optimization.not_convexOn_linear_sub_sqrt_of_neg` showing nonconvexity when $b < 0$
   (and in particular $p \mapsto p + 2\sqrt{p}$ at $b = -1$).
5. **Three-block coordinate descent (BCD) convergence**:
   `PaperLib.Optimization.IsThreeBlockBCDStep` and `PaperLib.Optimization.IsThreeBlockBCDSeq`,
   substep and full-cycle antitonicity (`PaperLib.Optimization.threeBlockBCD_step1_antitone`,
   `PaperLib.Optimization.threeBlockBCD_step2_antitone`,
   `PaperLib.Optimization.threeBlockBCD_step3_antitone`,
   `PaperLib.Optimization.threeBlockBCD_antitone`), infimal convergence under lower boundedness
   (`PaperLib.Optimization.threeBlockBCD_tendsto`), vanishing step differences
   (`PaperLib.Optimization.threeBlockBCD_step_diff_tendsto_zero`,
   `PaperLib.Optimization.threeBlockBCD_exists_step_diff_lt`), and a nontrivial three-block
   quadratic descent witness (`PaperLib.Optimization.exists_nontrivial_threeBlockBCDSeq`).

## Main declarations

- `PaperLib.Optimization.hermitianRankOne`, `PaperLib.Optimization.hermitianRankOne_def`,
  `PaperLib.Optimization.hermitianRankOne_apply`,
  `PaperLib.Optimization.isHermitian_hermitianRankOne`,
  `PaperLib.Optimization.posSemidef_hermitianRankOne`,
  `PaperLib.Optimization.quadForm_hermitianRankOne`,
  `PaperLib.Optimization.re_quadForm_hermitianRankOne`.
- `PaperLib.Optimization.weightedHermitianAvg`, `PaperLib.Optimization.weightedHermitianAvg_def`,
  `PaperLib.Optimization.weightedHermitianAvg_apply`,
  `PaperLib.Optimization.weightedHermitianAvg_zero_samples`,
  `PaperLib.Optimization.isHermitian_weightedHermitianAvg`,
  `PaperLib.Optimization.posSemidef_weightedHermitianAvg`,
  `PaperLib.Optimization.re_quadForm_weightedHermitianAvg`.
- `PaperLib.Optimization.re_hermitianQuadForm_convex_combo`,
  `PaperLib.Optimization.convexOn_re_hermitianQuadForm`,
  `PaperLib.Optimization.convexOn_re_quadForm_weightedHermitianAvg`.
- `PaperLib.Optimization.convexOn_linear_sub_sqrt`,
  `PaperLib.Optimization.not_convexOn_linear_sub_sqrt`,
  `PaperLib.Optimization.not_convexOn_linear_sub_sqrt_of_neg`.
- `PaperLib.Optimization.IsThreeBlockBCDStep`, `PaperLib.Optimization.isThreeBlockBCDStep_def`,
  `PaperLib.Optimization.isThreeBlockBCDStep_iff`,
  `PaperLib.Optimization.isThreeBlockBCDStep_iff_isMinOn`,
  `PaperLib.Optimization.IsThreeBlockBCDStep.step1_le`,
  `PaperLib.Optimization.IsThreeBlockBCDStep.step2_le`,
  `PaperLib.Optimization.IsThreeBlockBCDStep.step3_le`,
  `PaperLib.Optimization.IsThreeBlockBCDStep.le`,
  `PaperLib.Optimization.IsThreeBlockBCDSeq`, `PaperLib.Optimization.isThreeBlockBCDSeq_def`,
  `PaperLib.Optimization.isThreeBlockBCDSeq_iff`,
  `PaperLib.Optimization.isThreeBlockBCDSeq_of_init`,
  `PaperLib.Optimization.threeBlockBCD_feasible`,
  `PaperLib.Optimization.threeBlockBCD_step1_antitone`,
  `PaperLib.Optimization.threeBlockBCD_step2_antitone`,
  `PaperLib.Optimization.threeBlockBCD_step3_antitone`,
  `PaperLib.Optimization.threeBlockBCD_antitone`, `PaperLib.Optimization.threeBlockBCD_tendsto`,
  `PaperLib.Optimization.threeBlockBCD_step_diff_tendsto_zero`,
  `PaperLib.Optimization.threeBlockBCD_exists_step_diff_lt`,
  `PaperLib.Optimization.exists_nontrivial_threeBlockBCDSeq`.

## References

* Bojiang Li, Wen Chen, Zhendong Li, Qingqing Wu, Nan Cheng, et al., *Robust Weighted Sum-Rate
  Maximization for Transmissive RIS Transmitter Enabled RSMA Networks*, arXiv:2307.12307 (2023)
  (source licensed under CC0 1.0).
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace PaperLib.Optimization

/-! ### 1. Hermitian Rank-One Outer Products -/

section HermitianRankOne

/-- The complex Hermitian rank-one outer product $v v^{\mathrm{H}}$ associated with
`v : EuclideanSpace ℂ (Fin N)`. -/
def hermitianRankOne {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.vecMulVec v.ofLp (star v.ofLp)

/-- Definitional unfolding of `PaperLib.Optimization.hermitianRankOne`. -/
theorem hermitianRankOne_def {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) :
    hermitianRankOne v = Matrix.vecMulVec v.ofLp (star v.ofLp) := by
  rfl

/-- Entrywise evaluation of `PaperLib.Optimization.hermitianRankOne`. -/
@[simp, grind =]
theorem hermitianRankOne_apply {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) (i j : Fin N) :
    hermitianRankOne v i j = v i * star (v j) := by
  rfl

/-- Every rank-one outer product `hermitianRankOne v` is Hermitian. -/
theorem isHermitian_hermitianRankOne {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) :
    (hermitianRankOne v).IsHermitian := by
  ext i j
  simp [mul_comm]

/-- Every rank-one outer product `hermitianRankOne v` is positive semidefinite. -/
theorem posSemidef_hermitianRankOne {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) :
    (hermitianRankOne v).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star v.ofLp

/-- Complex quadratic-form identity for `hermitianRankOne v` on `EuclideanSpace ℂ (Fin N)`. -/
theorem quadForm_hermitianRankOne {N : ℕ} (v x : EuclideanSpace ℂ (Fin N)) :
    star x.ofLp ⬝ᵥ (hermitianRankOne v *ᵥ x.ofLp) = (Complex.normSq ⟪v, x⟫_ℂ : ℂ) := by
  rw [hermitianRankOne_def, Matrix.vecMulVec_mulVec, dotProduct_smul, op_smul_eq_mul]
  have hconj : star x.ofLp ⬝ᵥ v.ofLp = star (star v.ofLp ⬝ᵥ x.ofLp) := by
    simp [dotProduct, mul_comm]
  rw [hconj, Complex.normSq_eq_conj_mul_self, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm]
  simp

/-- Real-part quadratic-form identity
$\mathrm{Re}(x^{\mathrm{H}} (v v^{\mathrm{H}}) x) = |\langle v, x \rangle|^2$. -/
theorem re_quadForm_hermitianRankOne {N : ℕ} (v x : EuclideanSpace ℂ (Fin N)) :
    RCLike.re (star x.ofLp ⬝ᵥ (hermitianRankOne v *ᵥ x.ofLp)) = Complex.normSq ⟪v, x⟫_ℂ := by
  rw [quadForm_hermitianRankOne]
  simp

end HermitianRankOne

/-! ### 2. Weighted Hermitian Sample Averages -/

section WeightedHermitianAvg

/-- The sample-normalized weighted Hermitian outer-product sum
$\frac{1}{M} \sum_{m=0}^{M-1} w_m v_m v_m^{\mathrm{H}}$ (with Lean's totalized $0^{-1} = 0$
convention when $M = 0$). -/
noncomputable def weightedHermitianAvg {N M : ℕ} (w : Fin M → ℝ)
    (v : Fin M → EuclideanSpace ℂ (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  ((M : ℂ)⁻¹) • ∑ m : Fin M, (w m : ℂ) • hermitianRankOne (v m)

/-- Definitional unfolding of `PaperLib.Optimization.weightedHermitianAvg`. -/
theorem weightedHermitianAvg_def {N M : ℕ} (w : Fin M → ℝ)
    (v : Fin M → EuclideanSpace ℂ (Fin N)) :
    weightedHermitianAvg w v =
      ((M : ℂ)⁻¹) • ∑ m : Fin M, (w m : ℂ) • hermitianRankOne (v m) := by
  rfl

/-- Entrywise evaluation of `PaperLib.Optimization.weightedHermitianAvg`. -/
@[simp, grind =]
theorem weightedHermitianAvg_apply {N M : ℕ} (w : Fin M → ℝ)
    (v : Fin M → EuclideanSpace ℂ (Fin N)) (i j : Fin N) :
    weightedHermitianAvg w v i j =
      (M : ℂ)⁻¹ * ∑ m : Fin M, (w m : ℂ) * (v m i * star (v m j)) := by
  simp [weightedHermitianAvg_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

/-- When `M = 0`, `weightedHermitianAvg` vanishes identically. -/
@[simp, grind =]
theorem weightedHermitianAvg_zero_samples {N : ℕ} (w : Fin 0 → ℝ)
    (v : Fin 0 → EuclideanSpace ℂ (Fin N)) :
    weightedHermitianAvg w v = 0 := by
  simp [weightedHermitianAvg_def]

/-- For any real weight vector `w : Fin M → ℝ`, `weightedHermitianAvg w v` is Hermitian. -/
theorem isHermitian_weightedHermitianAvg {N M : ℕ} (w : Fin M → ℝ)
    (v : Fin M → EuclideanSpace ℂ (Fin N)) :
    (weightedHermitianAvg w v).IsHermitian := by
  ext i j
  simp [mul_comm]

/-- Whenever all weights `w m` are nonnegative, `weightedHermitianAvg w v` is positive
semidefinite. -/
theorem posSemidef_weightedHermitianAvg {N M : ℕ} {w : Fin M → ℝ} (hw : ∀ m, 0 ≤ w m)
    (v : Fin M → EuclideanSpace ℂ (Fin N)) :
    (weightedHermitianAvg w v).PosSemidef := by
  rw [weightedHermitianAvg_def]
  have hM : (0 : ℂ) ≤ (M : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr (Nat.cast_nonneg M))
  refine Matrix.PosSemidef.smul ?_ hM
  refine Finset.sum_induction _ (fun A : Matrix (Fin N) (Fin N) ℂ ↦ A.PosSemidef)
    (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun m _ ↦ ?_
  exact (posSemidef_hermitianRankOne (v m)).smul (RCLike.ofReal_nonneg.mpr (hw m))

/-- Real-part quadratic-form identity for `weightedHermitianAvg w v`:
$\mathrm{Re}(x^{\mathrm{H}} \bar{R} x) =
  M^{-1} \sum_{m=0}^{M-1} w_m |\langle v_m, x \rangle|^2$. -/
theorem re_quadForm_weightedHermitianAvg {N M : ℕ} (w : Fin M → ℝ)
    (v : Fin M → EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℂ (Fin N)) :
    RCLike.re (star x.ofLp ⬝ᵥ (weightedHermitianAvg w v *ᵥ x.ofLp)) =
      (M : ℝ)⁻¹ * ∑ m : Fin M, w m * Complex.normSq ⟪v m, x⟫_ℂ := by
  rw [weightedHermitianAvg_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.sum_mulVec, dotProduct_sum]
  simp_rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, quadForm_hermitianRankOne]
  have hcast : ((M : ℂ)⁻¹) * ∑ m : Fin M, (w m : ℂ) * (Complex.normSq ⟪v m, x⟫_ℂ : ℂ) =
      (((M : ℝ)⁻¹ * ∑ m : Fin M, w m * Complex.normSq ⟪v m, x⟫_ℂ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast]
  simp

end WeightedHermitianAvg

/-! ### 3. Convexity of Positive Semidefinite Hermitian Quadratic Forms -/

section HermitianQuadConvex

private noncomputable def hermitianBilinRe {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (u v : Fin N → ℂ) : ℝ :=
  RCLike.re (star u ⬝ᵥ (A *ᵥ v))

private lemma hermitianBilinRe_add_left {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (u₁ u₂ v : Fin N → ℂ) :
    hermitianBilinRe A (u₁ + u₂) v = hermitianBilinRe A u₁ v + hermitianBilinRe A u₂ v := by
  simp [hermitianBilinRe]

private lemma hermitianBilinRe_add_right {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (u v₁ v₂ : Fin N → ℂ) :
    hermitianBilinRe A u (v₁ + v₂) = hermitianBilinRe A u v₁ + hermitianBilinRe A u v₂ := by
  simp [hermitianBilinRe, Matrix.mulVec_add]

private lemma hermitianBilinRe_sub_left {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (u₁ u₂ v : Fin N → ℂ) :
    hermitianBilinRe A (u₁ - u₂) v = hermitianBilinRe A u₁ v - hermitianBilinRe A u₂ v := by
  simp [hermitianBilinRe]

private lemma hermitianBilinRe_sub_right {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (u v₁ v₂ : Fin N → ℂ) :
    hermitianBilinRe A u (v₁ - v₂) = hermitianBilinRe A u v₁ - hermitianBilinRe A u v₂ := by
  simp [hermitianBilinRe, Matrix.mulVec_sub]

private lemma hermitianBilinRe_real_smul_left {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (r : ℝ) (u v : Fin N → ℂ) :
    hermitianBilinRe A ((r : ℂ) • u) v = r * hermitianBilinRe A u v := by
  simp [hermitianBilinRe]

private lemma hermitianBilinRe_real_smul_right {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (r : ℝ) (u v : Fin N → ℂ) :
    hermitianBilinRe A u ((r : ℂ) • v) = r * hermitianBilinRe A u v := by
  simp [hermitianBilinRe, Matrix.mulVec_smul]

/-- Exact algebraic parallelogram identity for real parts of Hermitian quadratic forms along
convex combinations:
$(1 - t) Q(x) + t Q(y) - Q((1 - t) x + t y) = t (1 - t) Q(x - y)$. -/
theorem re_hermitianQuadForm_convex_combo {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (x y : EuclideanSpace ℂ (Fin N)) (t : ℝ) :
    (1 - t) * RCLike.re (star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)) +
        t * RCLike.re (star y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)) -
        RCLike.re (star ((1 - t) • x + t • y).ofLp ⬝ᵥ (A *ᵥ ((1 - t) • x + t • y).ofLp)) =
      t * (1 - t) * RCLike.re (star (x.ofLp - y.ofLp) ⬝ᵥ (A *ᵥ (x.ofLp - y.ofLp))) := by
  change (1 - t) * hermitianBilinRe A x.ofLp x.ofLp +
      t * hermitianBilinRe A y.ofLp y.ofLp -
      hermitianBilinRe A (((1 - t) • x + t • y).ofLp) (((1 - t) • x + t • y).ofLp) =
    t * (1 - t) * hermitianBilinRe A (x.ofLp - y.ofLp) (x.ofLp - y.ofLp)
  have hcomb : ((1 - t) • x + t • y).ofLp = ((1 - t : ℝ) : ℂ) • x.ofLp + (t : ℂ) • y.ofLp :=
    rfl
  rw [hcomb]
  simp only [hermitianBilinRe_add_left, hermitianBilinRe_add_right,
    hermitianBilinRe_real_smul_left, hermitianBilinRe_real_smul_right,
    hermitianBilinRe_sub_left, hermitianBilinRe_sub_right]
  ring

/-- For any positive semidefinite complex matrix `A` and convex set `s`, the real quadratic form
`x ↦ RCLike.re (star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp))` is convex on `s`. -/
theorem convexOn_re_hermitianQuadForm {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.PosSemidef) {s : Set (EuclideanSpace ℂ (Fin N))} (hs : Convex ℝ s) :
    ConvexOn ℝ s (fun x ↦ RCLike.re (star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp))) := by
  refine ⟨hs, fun x _ y _ a b ha hb hab ↦ ?_⟩
  obtain rfl : a = 1 - b := eq_sub_of_add_eq hab
  simp only [smul_eq_mul]
  have hid := re_hermitianQuadForm_convex_combo A x y b
  have hnonneg : 0 ≤ b * (1 - b) *
      RCLike.re (star (x.ofLp - y.ofLp) ⬝ᵥ (A *ᵥ (x.ofLp - y.ofLp))) :=
    mul_nonneg (mul_nonneg hb ha) (hA.re_dotProduct_nonneg (x.ofLp - y.ofLp))
  linarith

/-- For any nonnegative weight vector `w : Fin M → ℝ` and convex set `s`, the weighted
sample-averaged quadratic form
`x ↦ RCLike.re (star x.ofLp ⬝ᵥ (weightedHermitianAvg w v *ᵥ x.ofLp))` is convex on `s`. -/
theorem convexOn_re_quadForm_weightedHermitianAvg {N M : ℕ} {w : Fin M → ℝ}
    (hw : ∀ m, 0 ≤ w m) (v : Fin M → EuclideanSpace ℂ (Fin N))
    {s : Set (EuclideanSpace ℂ (Fin N))} (hs : Convex ℝ s) :
    ConvexOn ℝ s (fun x ↦ RCLike.re (star x.ofLp ⬝ᵥ (weightedHermitianAvg w v *ᵥ x.ofLp))) :=
  convexOn_re_hermitianQuadForm (posSemidef_weightedHermitianAvg hw v) hs

end HermitianQuadConvex

/-! ### 4. Convexity of Square-Root Affine Functions on `[0, ∞)` -/

section LinearSubSqrt

private lemma sqrt_convex_comb_ge {p₁ p₂ u v : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    u * Real.sqrt p₁ + v * Real.sqrt p₂ ≤ Real.sqrt (u * p₁ + v * p₂) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hsq1 : Real.sqrt p₁ ^ 2 = p₁ := Real.sq_sqrt hp₁
  have hsq2 : Real.sqrt p₂ ^ 2 = p₂ := Real.sq_sqrt hp₂
  have hid : u * p₁ + v * p₂ - (u * Real.sqrt p₁ + v * Real.sqrt p₂) ^ 2 =
      u * v * (Real.sqrt p₁ - Real.sqrt p₂) ^ 2 := by
    obtain rfl : u = 1 - v := eq_sub_of_add_eq huv
    nlinarith [hsq1, hsq2]
  have hnonneg : 0 ≤ u * v * (Real.sqrt p₁ - Real.sqrt p₂) ^ 2 := by positivity
  linarith

/-- For any `a b c : ℝ` with `0 ≤ b`, the function `p ↦ a * p - 2 * b * Real.sqrt p + c` is
convex on `{p : ℝ | 0 ≤ p}`. -/
theorem convexOn_linear_sub_sqrt {a b c : ℝ} (hb : 0 ≤ b) :
    ConvexOn ℝ {p : ℝ | 0 ≤ p} (fun p ↦ a * p - 2 * b * Real.sqrt p + c) := by
  refine ⟨convex_Ici 0, fun p₁ hp₁ p₂ hp₂ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul]
  have hsqrt : u * Real.sqrt p₁ + v * Real.sqrt p₂ ≤ Real.sqrt (u * p₁ + v * p₂) :=
    sqrt_convex_comb_ge hp₁ hp₂ hu hv huv
  have hmul : 2 * b * (u * Real.sqrt p₁ + v * Real.sqrt p₂) ≤
      2 * b * Real.sqrt (u * p₁ + v * p₂) :=
    mul_le_mul_of_nonneg_left hsqrt (by positivity)
  have hc : c = u * c + v * c := by
    rw [← add_mul, huv, one_mul]
  linarith

/-- Whenever `b < 0`, `p ↦ a * p - 2 * b * Real.sqrt p + c` fails to be convex on
`{p : ℝ | 0 ≤ p}`. -/
theorem not_convexOn_linear_sub_sqrt {a b c : ℝ} (hb : b < 0) :
    ¬ ConvexOn ℝ {p : ℝ | 0 ≤ p} (fun p ↦ a * p - 2 * b * Real.sqrt p + c) := by
  intro hconv
  have hp0 : (0 : ℝ) ∈ {p : ℝ | 0 ≤ p} := by simp
  have hp4 : (4 : ℝ) ∈ {p : ℝ | 0 ≤ p} := by norm_num
  have hmid := hconv.2 hp0 hp4 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcomb : (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 4 = 2 := by norm_num
  simp only [smul_eq_mul, hcomb, Real.sqrt_zero, hsqrt4] at hmid
  have hsqrt2 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hneg : 2 * b * (Real.sqrt 2 - 1) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hsqrt2)
  linarith

/-- Concrete sharpness witness at `(a, b, c) = (1, -1, 0)`: `p ↦ p + 2 * Real.sqrt p` is not
convex on `{p : ℝ | 0 ≤ p}`. -/
theorem not_convexOn_linear_sub_sqrt_of_neg :
    ¬ ConvexOn ℝ {p : ℝ | 0 ≤ p} (fun p ↦ p + 2 * Real.sqrt p) := by
  have heq : (fun p : ℝ ↦ (1 : ℝ) * p - 2 * (-1 : ℝ) * Real.sqrt p + 0) =
      fun p ↦ p + 2 * Real.sqrt p := by
    ext p
    ring
  simpa [heq] using not_convexOn_linear_sub_sqrt (a := 1) (b := -1) (c := 0) (by norm_num)

end LinearSubSqrt

/-! ### 5. Three-Block Coordinate Descent Convergence -/

section ThreeBlockBCD

/-- One full cycle of three-block coordinate descent from `(a, b, c)` to `(a', b', c')` for
objective `f : α → β → γ → ℝ` subject to feasibility predicate `P : α → β → γ → Prop`. -/
def IsThreeBlockBCDStep {α β γ : Type*} (f : α → β → γ → ℝ) (P : α → β → γ → Prop)
    (a : α) (b : β) (c : γ) (a' : α) (b' : β) (c' : γ) : Prop :=
  P a b c ∧
    P a' b c ∧ (∀ x, P x b c → f a' b c ≤ f x b c) ∧
    P a' b' c ∧ (∀ y, P a' y c → f a' b' c ≤ f a' y c) ∧
    P a' b' c' ∧ (∀ z, P a' b' z → f a' b' c' ≤ f a' b' z)

/-- Definitional unfolding of `PaperLib.Optimization.IsThreeBlockBCDStep`. -/
theorem isThreeBlockBCDStep_def {α β γ : Type*} (f : α → β → γ → ℝ) (P : α → β → γ → Prop)
    (a : α) (b : β) (c : γ) (a' : α) (b' : β) (c' : γ) :
    IsThreeBlockBCDStep f P a b c a' b' c' =
      (P a b c ∧
        P a' b c ∧ (∀ x, P x b c → f a' b c ≤ f x b c) ∧
        P a' b' c ∧ (∀ y, P a' y c → f a' b' c ≤ f a' y c) ∧
        P a' b' c' ∧ (∀ z, P a' b' z → f a' b' c' ≤ f a' b' z)) := by
  rfl

/-- Logical equivalence unfolding `PaperLib.Optimization.IsThreeBlockBCDStep`. -/
@[grind =]
theorem isThreeBlockBCDStep_iff {α β γ : Type*} {f : α → β → γ → ℝ} {P : α → β → γ → Prop}
    {a : α} {b : β} {c : γ} {a' : α} {b' : β} {c' : γ} :
    IsThreeBlockBCDStep f P a b c a' b' c' ↔
      P a b c ∧
        P a' b c ∧ (∀ x, P x b c → f a' b c ≤ f x b c) ∧
        P a' b' c ∧ (∀ y, P a' y c → f a' b' c ≤ f a' y c) ∧
        P a' b' c' ∧ (∀ z, P a' b' z → f a' b' c' ≤ f a' b' z) :=
  Iff.rfl

/-- Characterization of `PaperLib.Optimization.IsThreeBlockBCDStep` in terms of `IsMinOn`. -/
theorem isThreeBlockBCDStep_iff_isMinOn {α β γ : Type*}
    {f : α → β → γ → ℝ} {P : α → β → γ → Prop}
    {a : α} {b : β} {c : γ} {a' : α} {b' : β} {c' : γ} :
    IsThreeBlockBCDStep f P a b c a' b' c' ↔
      P a b c ∧
        P a' b c ∧ IsMinOn (fun x ↦ f x b c) {x | P x b c} a' ∧
        P a' b' c ∧ IsMinOn (fun y ↦ f a' y c) {y | P a' y c} b' ∧
        P a' b' c' ∧ IsMinOn (fun z ↦ f a' b' z) {z | P a' b' z} c' :=
  Iff.rfl

/-- First block update of a single `IsThreeBlockBCDStep` decreases the objective:
`f a' b c ≤ f a b c`. -/
theorem IsThreeBlockBCDStep.step1_le {α β γ : Type*}
    {f : α → β → γ → ℝ} {P : α → β → γ → Prop}
    {a : α} {b : β} {c : γ} {a' : α} {b' : β} {c' : γ}
    (h : IsThreeBlockBCDStep f P a b c a' b' c') : f a' b c ≤ f a b c :=
  h.2.2.1 a h.1

/-- Second block update of a single `IsThreeBlockBCDStep` decreases the objective:
`f a' b' c ≤ f a' b c`. -/
theorem IsThreeBlockBCDStep.step2_le {α β γ : Type*}
    {f : α → β → γ → ℝ} {P : α → β → γ → Prop}
    {a : α} {b : β} {c : γ} {a' : α} {b' : β} {c' : γ}
    (h : IsThreeBlockBCDStep f P a b c a' b' c') : f a' b' c ≤ f a' b c :=
  h.2.2.2.2.1 b h.2.1

/-- Third block update of a single `IsThreeBlockBCDStep` decreases the objective:
`f a' b' c' ≤ f a' b' c`. -/
theorem IsThreeBlockBCDStep.step3_le {α β γ : Type*}
    {f : α → β → γ → ℝ} {P : α → β → γ → Prop}
    {a : α} {b : β} {c : γ} {a' : α} {b' : β} {c' : γ}
    (h : IsThreeBlockBCDStep f P a b c a' b' c') : f a' b' c' ≤ f a' b' c :=
  h.2.2.2.2.2.2 c h.2.2.2.1

/-- A full cycle `IsThreeBlockBCDStep` decreases the objective: `f a' b' c' ≤ f a b c`. -/
theorem IsThreeBlockBCDStep.le {α β γ : Type*}
    {f : α → β → γ → ℝ} {P : α → β → γ → Prop}
    {a : α} {b : β} {c : γ} {a' : α} {b' : β} {c' : γ}
    (h : IsThreeBlockBCDStep f P a b c a' b' c') : f a' b' c' ≤ f a b c :=
  h.step3_le.trans (h.step2_le.trans h.step1_le)

/-- A three-block coordinate descent sequence `(a, b, c)` advancing via
`IsThreeBlockBCDStep` at every iteration. -/
def IsThreeBlockBCDSeq {α β γ : Type*} (f : α → β → γ → ℝ) (P : α → β → γ → Prop)
    (a : ℕ → α) (b : ℕ → β) (c : ℕ → γ) : Prop :=
  ∀ n : ℕ, IsThreeBlockBCDStep f P (a n) (b n) (c n) (a (n + 1)) (b (n + 1)) (c (n + 1))

/-- Definitional unfolding of `PaperLib.Optimization.IsThreeBlockBCDSeq`. -/
theorem isThreeBlockBCDSeq_def {α β γ : Type*} (f : α → β → γ → ℝ) (P : α → β → γ → Prop)
    (a : ℕ → α) (b : ℕ → β) (c : ℕ → γ) :
    IsThreeBlockBCDSeq f P a b c =
      ∀ n : ℕ, IsThreeBlockBCDStep f P (a n) (b n) (c n) (a (n + 1)) (b (n + 1)) (c (n + 1)) := by
  rfl

/-- Logical equivalence unfolding `PaperLib.Optimization.IsThreeBlockBCDSeq`. -/
@[grind =]
theorem isThreeBlockBCDSeq_iff {α β γ : Type*} {f : α → β → γ → ℝ} {P : α → β → γ → Prop}
    {a : ℕ → α} {b : ℕ → β} {c : ℕ → γ} :
    IsThreeBlockBCDSeq f P a b c ↔
      ∀ n : ℕ, IsThreeBlockBCDStep f P (a n) (b n) (c n) (a (n + 1)) (b (n + 1)) (c (n + 1)) :=
  Iff.rfl

/-- Construct `PaperLib.Optimization.IsThreeBlockBCDSeq` from initial feasibility
`P (a 0) (b 0) (c 0)` and the three block-minimization updates at each step `n`. -/
theorem isThreeBlockBCDSeq_of_init {α β γ : Type*}
    {f : α → β → γ → ℝ} {P : α → β → γ → Prop}
    {a : ℕ → α} {b : ℕ → β} {c : ℕ → γ}
    (h0 : P (a 0) (b 0) (c 0))
    (hstep : ∀ n : ℕ,
      P (a (n + 1)) (b n) (c n) ∧
        (∀ x, P x (b n) (c n) → f (a (n + 1)) (b n) (c n) ≤ f x (b n) (c n)) ∧
      P (a (n + 1)) (b (n + 1)) (c n) ∧
        (∀ y, P (a (n + 1)) y (c n) → f (a (n + 1)) (b (n + 1)) (c n) ≤ f (a (n + 1)) y (c n)) ∧
      P (a (n + 1)) (b (n + 1)) (c (n + 1)) ∧
        (∀ z, P (a (n + 1)) (b (n + 1)) z →
          f (a (n + 1)) (b (n + 1)) (c (n + 1)) ≤ f (a (n + 1)) (b (n + 1)) z)) :
    IsThreeBlockBCDSeq f P a b c := by
  have hfeas : ∀ n : ℕ, P (a n) (b n) (c n) := by
    intro n
    induction n with
    | zero => exact h0
    | succ k _ => exact (hstep k).2.2.2.2.1
  intro n
  exact ⟨hfeas n, hstep n⟩

/-- Feasibility is preserved at every iteration `n` of a three-block BCD sequence. -/
theorem threeBlockBCD_feasible {α β γ : Type*} {f : α → β → γ → ℝ} {P : α → β → γ → Prop}
    {a : ℕ → α} {b : ℕ → β} {c : ℕ → γ} (h : IsThreeBlockBCDSeq f P a b c) (n : ℕ) :
    P (a n) (b n) (c n) :=
  (h n).1

/-- First block update decreases the objective:
`f (a (n + 1)) (b n) (c n) ≤ f (a n) (b n) (c n)`. -/
theorem threeBlockBCD_step1_antitone {α β γ : Type*}
    {f : α → β → γ → ℝ} {P : α → β → γ → Prop}
    {a : ℕ → α} {b : ℕ → β} {c : ℕ → γ} (h : IsThreeBlockBCDSeq f P a b c) (n : ℕ) :
    f (a (n + 1)) (b n) (c n) ≤ f (a n) (b n) (c n) :=
  (h n).step1_le

/-- Second block update decreases the objective:
`f (a (n + 1)) (b (n + 1)) (c n) ≤ f (a (n + 1)) (b n) (c n)`. -/
theorem threeBlockBCD_step2_antitone {α β γ : Type*}
    {f : α → β → γ → ℝ} {P : α → β → γ → Prop}
    {a : ℕ → α} {b : ℕ → β} {c : ℕ → γ} (h : IsThreeBlockBCDSeq f P a b c) (n : ℕ) :
    f (a (n + 1)) (b (n + 1)) (c n) ≤ f (a (n + 1)) (b n) (c n) :=
  (h n).step2_le

/-- Third block update decreases the objective:
`f (a (n + 1)) (b (n + 1)) (c (n + 1)) ≤ f (a (n + 1)) (b (n + 1)) (c n)`. -/
theorem threeBlockBCD_step3_antitone {α β γ : Type*}
    {f : α → β → γ → ℝ} {P : α → β → γ → Prop}
    {a : ℕ → α} {b : ℕ → β} {c : ℕ → γ} (h : IsThreeBlockBCDSeq f P a b c) (n : ℕ) :
    f (a (n + 1)) (b (n + 1)) (c (n + 1)) ≤ f (a (n + 1)) (b (n + 1)) (c n) :=
  (h n).step3_le

/-- The objective sequence `n ↦ f (a n) (b n) (c n)` along any three-block BCD sequence is
antitone (monotonically nonincreasing). -/
theorem threeBlockBCD_antitone {α β γ : Type*}
    {f : α → β → γ → ℝ} {P : α → β → γ → Prop}
    {a : ℕ → α} {b : ℕ → β} {c : ℕ → γ} (h : IsThreeBlockBCDSeq f P a b c) :
    Antitone (fun n ↦ f (a n) (b n) (c n)) :=
  antitone_nat_of_succ_le fun n ↦ (h n).le

/-- If the objective values along a three-block BCD sequence are bounded below, the objective
sequence converges to its infimum `⨅ n, f (a n) (b n) (c n)`. -/
theorem threeBlockBCD_tendsto {α β γ : Type*}
    {f : α → β → γ → ℝ} {P : α → β → γ → Prop}
    {a : ℕ → α} {b : ℕ → β} {c : ℕ → γ} (h : IsThreeBlockBCDSeq f P a b c)
    (hbdd : BddBelow (Set.range fun n ↦ f (a n) (b n) (c n))) :
    Filter.Tendsto (fun n ↦ f (a n) (b n) (c n)) Filter.atTop
      (nhds (⨅ n, f (a n) (b n) (c n))) :=
  tendsto_atTop_ciInf (threeBlockBCD_antitone h) hbdd

/-- If the objective values along a three-block BCD sequence are bounded below, consecutive
step differences `f (a (n + 1)) (b (n + 1)) (c (n + 1)) - f (a n) (b n) (c n)` converge to
`0`. -/
theorem threeBlockBCD_step_diff_tendsto_zero {α β γ : Type*}
    {f : α → β → γ → ℝ} {P : α → β → γ → Prop}
    {a : ℕ → α} {b : ℕ → β} {c : ℕ → γ} (h : IsThreeBlockBCDSeq f P a b c)
    (hbdd : BddBelow (Set.range fun n ↦ f (a n) (b n) (c n))) :
    Filter.Tendsto
      (fun n ↦ f (a (n + 1)) (b (n + 1)) (c (n + 1)) - f (a n) (b n) (c n))
      Filter.atTop (nhds 0) := by
  have ht := threeBlockBCD_tendsto h hbdd
  have hsucc : Filter.Tendsto (fun n ↦ f (a (n + 1)) (b (n + 1)) (c (n + 1))) Filter.atTop
      (nhds (⨅ n, f (a n) (b n) (c n))) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr ht
  simpa using hsucc.sub ht

/-- For every `ε > 0`, a bounded-below three-block BCD sequence eventually has consecutive
objective difference strictly smaller than `ε` in absolute value. -/
theorem threeBlockBCD_exists_step_diff_lt {α β γ : Type*}
    {f : α → β → γ → ℝ} {P : α → β → γ → Prop}
    {a : ℕ → α} {b : ℕ → β} {c : ℕ → γ} (h : IsThreeBlockBCDSeq f P a b c)
    (hbdd : BddBelow (Set.range fun n ↦ f (a n) (b n) (c n))) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, |f (a (n + 1)) (b (n + 1)) (c (n + 1)) - f (a n) (b n) (c n)| < ε := by
  have hzero := Metric.tendsto_atTop.mp (threeBlockBCD_step_diff_tendsto_zero h hbdd) ε hε
  simpa [Real.dist_eq] using hzero

private noncomputable def threeBlockWitnessStep (cur : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let a' := cur.2.1
  let b' := (a' + cur.2.2) / 2
  let c' := b' / 2
  (a', b', c')

/-- Nontrivial non-constant witness for `PaperLib.Optimization.IsThreeBlockBCDSeq` and
`PaperLib.Optimization.threeBlockBCD_tendsto`: alternating minimization of
$f(a, b, c) = (a - b)^2 + (b - c)^2 + c^2$ starting at $(1, 1, 1)$ produces a strictly
decreasing trajectory $(a_n, b_n, c_n)$ with $f(a_1, b_1, c_1) < f(a_0, b_0, c_0)$ and
bounded-below objective values. -/
theorem exists_nontrivial_threeBlockBCDSeq :
    ∃ (f : ℝ → ℝ → ℝ → ℝ) (P : ℝ → ℝ → ℝ → Prop) (a b c : ℕ → ℝ),
      IsThreeBlockBCDSeq f P a b c ∧
        BddBelow (Set.range fun n ↦ f (a n) (b n) (c n)) ∧
        f (a 1) (b 1) (c 1) < f (a 0) (b 0) (c 0) := by
  let f : ℝ → ℝ → ℝ → ℝ := fun a b c ↦ (a - b) ^ 2 + (b - c) ^ 2 + c ^ 2
  let P : ℝ → ℝ → ℝ → Prop := fun _ _ _ ↦ True
  let seq : ℕ → ℝ × ℝ × ℝ := fun n ↦ threeBlockWitnessStep^[n] (1, 1, 1)
  let a : ℕ → ℝ := fun n ↦ (seq n).1
  let b : ℕ → ℝ := fun n ↦ (seq n).2.1
  let c : ℕ → ℝ := fun n ↦ (seq n).2.2
  refine ⟨f, P, a, b, c, fun n ↦ ?_, ⟨0, ?_⟩, ?_⟩
  · have hsucc : seq (n + 1) = threeBlockWitnessStep (seq n) :=
      Function.iterate_succ_apply' threeBlockWitnessStep n (1, 1, 1)
    refine ⟨trivial, trivial, fun x _ ↦ ?_, trivial, fun y _ ↦ ?_, trivial, fun z _ ↦ ?_⟩
    · dsimp [f, a, b, c]
      rw [hsucc]
      dsimp [threeBlockWitnessStep]
      nlinarith [sq_nonneg (x - (seq n).2.1)]
    · dsimp [f, a, b, c]
      rw [hsucc]
      dsimp [threeBlockWitnessStep]
      nlinarith [sq_nonneg (y - ((seq n).2.1 + (seq n).2.2) / 2)]
    · dsimp [f, a, b, c]
      rw [hsucc]
      dsimp [threeBlockWitnessStep]
      nlinarith [sq_nonneg (z - ((seq n).2.1 + (seq n).2.2) / 2 / 2)]
  · rintro _ ⟨n, rfl⟩
    dsimp [f]
    positivity
  · norm_num [f, a, b, c, seq, threeBlockWitnessStep]

end ThreeBlockBCD

end PaperLib.Optimization
