module

public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Convex.Deriv

/-!
# Hyperbolic Entropy Mirror Map and Bregman Divergence

Develops the scalar and multivariate hyperbolic entropy (hypentropy) potential, its coordinatewise
inverse-hyperbolic-sine mirror map, its associated Bregman divergence on `EuclideanSpace ℝ ι`,
quadratic-factorization sinh identities, and small-scale weighted-$\ell_1$ asymptotics under
standard Lean axioms (Ghai, Hazan, and Singer, ALT 2020; Woodworth et al., COLT 2020):
$$\psi_\delta(\theta) = \frac{1}{4}\left(2\theta\,\mathrm{arsinh}\left(\frac{2\theta}{\delta}\right)
  - \sqrt{4\theta^2 + \delta^2} + \delta\right), \qquad
  \psi_\delta'(\theta) = \frac{1}{2}\,\mathrm{arsinh}\left(\frac{2\theta}{\delta}\right).$$

## Main declarations

- **Scalar calculus & convexity**: `Optimization.hyperbolicEntropyCoord`,
  `Optimization.gradHyperbolicEntropyCoord`, `Optimization.hasDerivAt_hyperbolicEntropyCoord`,
  `Optimization.deriv_hyperbolicEntropyCoord`, `Optimization.hasDerivAt_gradHyperbolicEntropyCoord`,
  `Optimization.contDiff_gradHyperbolicEntropyCoord`,
  `Optimization.contDiff_hyperbolicEntropyCoord`,
  `Optimization.gradHyperbolicEntropyCoord_strictMono`,
  `Optimization.strictConvexOn_hyperbolicEntropyCoord`,
  `Optimization.convexOn_hyperbolicEntropyCoord`.
- **Coordinate & multivariate Bregman geometry**: `Optimization.hyperbolicBregmanDivCoord`,
  `Optimization.hyperbolicBregmanDivCoord_pos_of_ne`,
  `Optimization.hyperbolicBregmanDivCoord_eq_zero_iff`, `Optimization.hyperbolicEntropy`,
  `Optimization.gradHyperbolicEntropy`, `Optimization.hasGradientAt_hyperbolicEntropy`,
  `Optimization.gradient_hyperbolicEntropy`, `Optimization.strictConvexOn_hyperbolicEntropy`,
  `Optimization.hyperbolicBregmanDiv`, `Optimization.hyperbolicBregmanDiv_eq_sum`,
  `Optimization.hyperbolicBregmanDiv_pos_of_ne`, `Optimization.hyperbolicBregmanDiv_eq_zero_iff`,
  `Optimization.mem_hilbertSubdiff_hyperbolicEntropy`,
  `Optimization.hyperbolicBregmanDiv_three_point`,
  `Optimization.hyperbolicBregmanDiv_unique_minimizer`.
- **Quadratic-factorization identities & $\ell_1$ asymptotics**:
  `Optimization.arsinh_sq_sub_sq_div_two_abs_mul`, `Optimization.theta_eq_half_delta_mul_sinh`,
  `Optimization.gradHyperbolicEntropyCoord_sub_phi_eq_xi`,
  `Optimization.gradHyperbolicEntropyCoord_sq_sub_sq_div_four`,
  `Optimization.arsinh_asymptotic_atTop`, `Optimization.hyperbolicEntropyCoord_asymptotic`,
  `Optimization.isEquivalent_hyperbolicEntropy_nhdsGT_zero`,
  `Optimization.tendsto_hyperbolicEntropy_div_l1`,
  `Optimization.tendsto_hyperbolicBregmanDiv_div_hyperbolicEntropy`,
  `Optimization.hyperbolicBregmanDiv_finTwo_pos`,
  `Optimization.tendsto_hyperbolicEntropy_finTwo_div_quarter_l1`,
  `Optimization.not_isEquivalent_hyperbolicEntropy_finTwo_quarter`.

## References

* Hristo Papazov, Scott Pesme, Nicolas Flammarion, *Leveraging Continuous Time to Understand
  Momentum When Training Diagonal Linear Networks*, arXiv:2403.05293 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Optimization

/-! ### 1. Scalar coordinate hyperbolic entropy and calculus -/

/-- Scalar hyperbolic entropy coordinate potential at scale `δ`:
`(1 / 4) * (2 * θ * arsinh (2 * θ / δ) - √(4 * θ ^ 2 + δ ^ 2) + δ)`. -/
noncomputable def hyperbolicEntropyCoord (δ θ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (2 * θ * Real.arsinh (2 * θ / δ) - √(4 * θ ^ 2 + δ ^ 2) + δ)

theorem hyperbolicEntropyCoord_def (δ θ : ℝ) :
    hyperbolicEntropyCoord δ θ =
      (1 / 4 : ℝ) * (2 * θ * Real.arsinh (2 * θ / δ) - √(4 * θ ^ 2 + δ ^ 2) + δ) := by rfl

/-- First derivative of `hyperbolicEntropyCoord δ` with respect to `θ`:
`(1 / 2) * arsinh (2 * θ / δ)`. -/
noncomputable def gradHyperbolicEntropyCoord (δ θ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.arsinh (2 * θ / δ)

theorem gradHyperbolicEntropyCoord_def (δ θ : ℝ) :
    gradHyperbolicEntropyCoord δ θ = (1 / 2 : ℝ) * Real.arsinh (2 * θ / δ) := by rfl

@[simp, grind =] theorem gradHyperbolicEntropyCoord_zero (δ : ℝ) :
    gradHyperbolicEntropyCoord δ 0 = 0 := by simp [gradHyperbolicEntropyCoord_def]

@[simp, grind =] theorem gradHyperbolicEntropyCoord_neg (δ θ : ℝ) :
    gradHyperbolicEntropyCoord δ (-θ) = -gradHyperbolicEntropyCoord δ θ := by
  simp [gradHyperbolicEntropyCoord_def, neg_div]

@[simp, grind =] theorem hyperbolicEntropyCoord_neg (δ θ : ℝ) :
    hyperbolicEntropyCoord δ (-θ) = hyperbolicEntropyCoord δ θ := by
  simp only [hyperbolicEntropyCoord_def, mul_neg, neg_div, Real.arsinh_neg, neg_mul, neg_neg,
    even_two.neg_pow]

@[simp, grind =] theorem hyperbolicEntropyCoord_abs (δ θ : ℝ) :
    hyperbolicEntropyCoord δ |θ| = hyperbolicEntropyCoord δ θ := by
  rcases le_total 0 θ with hθ | hθ
  · rw [abs_of_nonneg hθ]
  · rw [abs_of_nonpos hθ, hyperbolicEntropyCoord_neg]

/-- At `θ = 0`, the scalar hyperbolic entropy vanishes for `0 < δ`. -/
@[simp] theorem hyperbolicEntropyCoord_zero {δ : ℝ} (hδ : 0 < δ) :
    hyperbolicEntropyCoord δ 0 = 0 := by simp [hyperbolicEntropyCoord_def, Real.sqrt_sq hδ.le]

private lemma sqrt_one_add_div_sq {δ θ : ℝ} (hδ : 0 < δ) :
    √(1 + (2 * θ / δ) ^ 2) = √(4 * θ ^ 2 + δ ^ 2) / δ := by
  have h1 : 1 + (2 * θ / δ) ^ 2 = (4 * θ ^ 2 + δ ^ 2) / δ ^ 2 := by
    have : δ ≠ 0 := hδ.ne'; field_simp; ring
  rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hδ.le]

/-- For `0 < δ`, the derivative of `hyperbolicEntropyCoord δ` at `θ` is
`gradHyperbolicEntropyCoord δ θ`. -/
theorem hasDerivAt_hyperbolicEntropyCoord {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) :
    HasDerivAt (hyperbolicEntropyCoord δ) (gradHyperbolicEntropyCoord δ θ) θ := by
  have h2x : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 θ := by simpa using (hasDerivAt_id' θ).const_mul 2
  have hterm1 := h2x.mul (h2x.div_const δ).arsinh
  have hquad : HasDerivAt (fun x : ℝ ↦ 4 * x ^ 2 + δ ^ 2) (8 * θ) θ :=
    ((((hasDerivAt_id' θ).pow 2).const_mul 4).add_const (δ ^ 2)).congr_deriv (by ring)
  have hpos : 0 < 4 * θ ^ 2 + δ ^ 2 := by positivity
  have hcomb := (((hterm1.sub (hquad.sqrt hpos.ne')).add_const δ).const_mul (1 / 4 : ℝ))
  refine hcomb.congr_deriv ?_
  rw [sqrt_one_add_div_sq hδ, gradHyperbolicEntropyCoord_def, smul_eq_mul]
  have hsqrt_ne : √(4 * θ ^ 2 + δ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hδ_ne : δ ≠ 0 := hδ.ne'
  field_simp; ring

/-- For `0 < δ`, `deriv (hyperbolicEntropyCoord δ) θ = gradHyperbolicEntropyCoord δ θ`. -/
theorem deriv_hyperbolicEntropyCoord {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) :
    deriv (hyperbolicEntropyCoord δ) θ = gradHyperbolicEntropyCoord δ θ :=
  (hasDerivAt_hyperbolicEntropyCoord hδ θ).deriv

/-- For `0 < δ`, the derivative of `gradHyperbolicEntropyCoord δ` at `θ` is
`1 / √(4 * θ ^ 2 + δ ^ 2)`. -/
theorem hasDerivAt_gradHyperbolicEntropyCoord {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) :
    HasDerivAt (gradHyperbolicEntropyCoord δ) (1 / √(4 * θ ^ 2 + δ ^ 2)) θ := by
  have h2x : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 θ := by simpa using (hasDerivAt_id' θ).const_mul 2
  refine ((h2x.div_const δ).arsinh.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  rw [sqrt_one_add_div_sq hδ, smul_eq_mul]
  have hpos : 0 < 4 * θ ^ 2 + δ ^ 2 := by positivity
  have hsqrt_ne : √(4 * θ ^ 2 + δ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hδ_ne : δ ≠ 0 := hδ.ne'
  field_simp

/-- The scalar mirror map `gradHyperbolicEntropyCoord δ` is smooth ($C^\infty$) on `ℝ`. -/
theorem contDiff_gradHyperbolicEntropyCoord (δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (gradHyperbolicEntropyCoord δ) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ ↦ (1 / 2 : ℝ) * Real.arsinh (2 * θ / δ)); fun_prop

/-- For `0 < δ`, the scalar hyperbolic entropy `hyperbolicEntropyCoord δ` is smooth ($C^\infty$)
on `ℝ`. -/
theorem contDiff_hyperbolicEntropyCoord {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ (⊤ : ℕ∞) (hyperbolicEntropyCoord δ) := by
  have hsqrt : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ ↦ √(4 * θ ^ 2 + δ ^ 2)) :=
    ContDiff.sqrt (by fun_prop) fun θ ↦ (by positivity : 0 < 4 * θ ^ 2 + δ ^ 2).ne'
  have harsinh : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ ↦ 2 * θ * Real.arsinh (2 * θ / δ)) := by fun_prop
  exact contDiff_const.mul ((harsinh.sub hsqrt).add contDiff_const)

/-- For `0 < δ`, the scalar mirror map `gradHyperbolicEntropyCoord δ` is strictly increasing. -/
theorem gradHyperbolicEntropyCoord_strictMono {δ : ℝ} (hδ : 0 < δ) :
    StrictMono (gradHyperbolicEntropyCoord δ) := fun x y hxy ↦ by
  simp only [gradHyperbolicEntropyCoord_def]
  linarith [Real.arsinh_strictMono (div_lt_div_of_pos_right (by linarith : 2 * x < 2 * y) hδ)]

/-- For `0 < δ`, `hyperbolicEntropyCoord δ` is strictly convex on `Set.univ`. -/
theorem strictConvexOn_hyperbolicEntropyCoord {δ : ℝ} (hδ : 0 < δ) :
    StrictConvexOn ℝ Set.univ (hyperbolicEntropyCoord δ) :=
  StrictMono.strictConvexOn_univ_of_deriv (contDiff_hyperbolicEntropyCoord hδ).continuous
    (funext (deriv_hyperbolicEntropyCoord hδ) ▸ gradHyperbolicEntropyCoord_strictMono hδ)

/-- For `0 < δ`, `hyperbolicEntropyCoord δ` is convex on `Set.univ`. -/
theorem convexOn_hyperbolicEntropyCoord {δ : ℝ} (hδ : 0 < δ) :
    ConvexOn ℝ Set.univ (hyperbolicEntropyCoord δ) :=
  (strictConvexOn_hyperbolicEntropyCoord hδ).convexOn

/-! ### 2. Coordinate and multivariate hyperbolic Bregman divergence -/

/-- Scalar coordinate Bregman divergence associated with `hyperbolicEntropyCoord δ`. -/
noncomputable def hyperbolicBregmanDivCoord (δ θ₁ θ₂ : ℝ) : ℝ :=
  hyperbolicEntropyCoord δ θ₁ - hyperbolicEntropyCoord δ θ₂ -
    gradHyperbolicEntropyCoord δ θ₂ * (θ₁ - θ₂)

theorem hyperbolicBregmanDivCoord_def (δ θ₁ θ₂ : ℝ) :
    hyperbolicBregmanDivCoord δ θ₁ θ₂ =
      hyperbolicEntropyCoord δ θ₁ - hyperbolicEntropyCoord δ θ₂ -
        gradHyperbolicEntropyCoord δ θ₂ * (θ₁ - θ₂) := by rfl

@[simp, grind =] theorem hyperbolicBregmanDivCoord_self (δ θ : ℝ) :
    hyperbolicBregmanDivCoord δ θ θ = 0 := by simp [hyperbolicBregmanDivCoord_def]

/-- For `0 < δ` and `θ₁ ≠ θ₂`, the coordinate hyperbolic Bregman divergence is strictly positive. -/
theorem hyperbolicBregmanDivCoord_pos_of_ne {δ : ℝ} (hδ : 0 < δ) {θ₁ θ₂ : ℝ} (hne : θ₁ ≠ θ₂) :
    0 < hyperbolicBregmanDivCoord δ θ₁ θ₂ := by
  have hderiv (x : ℝ) : HasDerivAt (fun t ↦ hyperbolicBregmanDivCoord δ t θ₂)
      (gradHyperbolicEntropyCoord δ x - gradHyperbolicEntropyCoord δ θ₂) x := by
    have h2 : HasDerivAt (fun t ↦ gradHyperbolicEntropyCoord δ θ₂ * (t - θ₂))
        (gradHyperbolicEntropyCoord δ θ₂) x := by
      simpa using ((hasDerivAt_id' x).sub_const θ₂).const_mul (gradHyperbolicEntropyCoord δ θ₂)
    exact ((hasDerivAt_hyperbolicEntropyCoord hδ x).sub_const _).sub h2
  have hcont (a b : ℝ) : ContinuousOn (fun t ↦ hyperbolicBregmanDivCoord δ t θ₂) (Icc a b) :=
    fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt
  rcases hne.lt_or_gt with hlt | hgt
  · obtain ⟨c, ⟨_, hc2⟩, hEq⟩ := exists_hasDerivAt_eq_slope _ _ hlt (hcont θ₁ θ₂) fun x _ ↦ hderiv x
    rw [hyperbolicBregmanDivCoord_self, zero_sub] at hEq
    have hpos : 0 < θ₂ - θ₁ := sub_pos.mpr hlt
    have hmul := mul_neg_of_neg_of_pos
      (sub_neg.mpr (gradHyperbolicEntropyCoord_strictMono hδ hc2)) hpos
    rw [hEq, div_mul_cancel₀ _ hpos.ne'] at hmul; linarith
  · obtain ⟨c, ⟨hc1, _⟩, hEq⟩ := exists_hasDerivAt_eq_slope _ _ hgt (hcont θ₂ θ₁) fun x _ ↦ hderiv x
    rw [hyperbolicBregmanDivCoord_self, sub_zero] at hEq
    have hpos : 0 < θ₁ - θ₂ := sub_pos.mpr hgt
    have hmul := mul_pos (sub_pos.mpr (gradHyperbolicEntropyCoord_strictMono hδ hc1)) hpos
    rwa [hEq, div_mul_cancel₀ _ hpos.ne'] at hmul

/-- For `0 < δ`, the coordinate hyperbolic Bregman divergence is nonnegative. -/
theorem hyperbolicBregmanDivCoord_nonneg {δ : ℝ} (hδ : 0 < δ) (θ₁ θ₂ : ℝ) :
    0 ≤ hyperbolicBregmanDivCoord δ θ₁ θ₂ := by
  rcases eq_or_ne θ₁ θ₂ with rfl | hne; · simp
  exact (hyperbolicBregmanDivCoord_pos_of_ne hδ hne).le

/-- For `0 < δ`, the coordinate hyperbolic Bregman divergence vanishes if and only if `θ₁ = θ₂`. -/
theorem hyperbolicBregmanDivCoord_eq_zero_iff {δ : ℝ} (hδ : 0 < δ) (θ₁ θ₂ : ℝ) :
    hyperbolicBregmanDivCoord δ θ₁ θ₂ = 0 ↔ θ₁ = θ₂ :=
  ⟨fun h ↦ by_contra fun hne ↦ (hyperbolicBregmanDivCoord_pos_of_ne hδ hne).ne' h,
   fun h ↦ h ▸ by simp⟩

/-- For `0 < δ` and `θ ≠ 0`, the scalar hyperbolic entropy is strictly positive. -/
theorem hyperbolicEntropyCoord_pos_of_ne_zero {δ : ℝ} (hδ : 0 < δ) {θ : ℝ} (hθ : θ ≠ 0) :
    0 < hyperbolicEntropyCoord δ θ := by
  simpa [hyperbolicBregmanDivCoord_def, hyperbolicEntropyCoord_zero hδ] using
    hyperbolicBregmanDivCoord_pos_of_ne hδ hθ

/-- For `0 < δ`, the scalar hyperbolic entropy is nonnegative. -/
theorem hyperbolicEntropyCoord_nonneg {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) :
    0 ≤ hyperbolicEntropyCoord δ θ := by
  rcases eq_or_ne θ 0 with rfl | hθ; · rw [hyperbolicEntropyCoord_zero hδ]
  exact (hyperbolicEntropyCoord_pos_of_ne_zero hδ hθ).le

section Multivariate

/-- Separable multivariate hyperbolic entropy potential on `EuclideanSpace ℝ ι`. -/
noncomputable def hyperbolicEntropy {ι : Type*} [Fintype ι] (Δ θ : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i, hyperbolicEntropyCoord (Δ.ofLp i) (θ.ofLp i)

theorem hyperbolicEntropy_def {ι : Type*} [Fintype ι] (Δ θ : EuclideanSpace ℝ ι) :
    hyperbolicEntropy Δ θ = ∑ i, hyperbolicEntropyCoord (Δ.ofLp i) (θ.ofLp i) := by rfl

/-- At `θ = 0`, the multivariate hyperbolic entropy vanishes when `∀ i, 0 < Δ.ofLp i`. -/
theorem hyperbolicEntropy_zero {ι : Type*} [Fintype ι] {Δ : EuclideanSpace ℝ ι}
    (hΔ : ∀ i, 0 < Δ.ofLp i) : hyperbolicEntropy Δ 0 = 0 := by
  simp [hyperbolicEntropy_def, hyperbolicEntropyCoord_zero (hΔ _)]

/-- When `∀ i, 0 < Δ.ofLp i`, the multivariate hyperbolic entropy is nonnegative. -/
theorem hyperbolicEntropy_nonneg {ι : Type*} [Fintype ι] {Δ : EuclideanSpace ℝ ι}
    (hΔ : ∀ i, 0 < Δ.ofLp i) (θ : EuclideanSpace ℝ ι) : 0 ≤ hyperbolicEntropy Δ θ :=
  Finset.sum_nonneg fun i _ ↦ hyperbolicEntropyCoord_nonneg (hΔ i) (θ.ofLp i)

/-- When `∀ i, 0 < Δ.ofLp i` and `θ ≠ 0`, `hyperbolicEntropy Δ θ` is strictly positive. -/
theorem hyperbolicEntropy_pos_of_ne_zero {ι : Type*} [Fintype ι] {Δ : EuclideanSpace ℝ ι}
    (hΔ : ∀ i, 0 < Δ.ofLp i) {θ : EuclideanSpace ℝ ι} (hθ : θ ≠ 0) :
    0 < hyperbolicEntropy Δ θ := by
  obtain ⟨i, hi⟩ : ∃ i, θ.ofLp i ≠ 0 := by
    by_contra! h; exact hθ (WithLp.ofLp_injective 2 (funext h))
  exact Finset.sum_pos' (fun j _ ↦ hyperbolicEntropyCoord_nonneg (hΔ j) (θ.ofLp j))
    ⟨i, Finset.mem_univ i, hyperbolicEntropyCoord_pos_of_ne_zero (hΔ i) hi⟩

/-- Coordinatewise gradient mirror map of `hyperbolicEntropy` on `EuclideanSpace ℝ ι`. -/
noncomputable def gradHyperbolicEntropy {ι : Type*} (Δ θ : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ gradHyperbolicEntropyCoord (Δ.ofLp i) (θ.ofLp i))

theorem gradHyperbolicEntropy_def {ι : Type*} (Δ θ : EuclideanSpace ℝ ι) :
    gradHyperbolicEntropy Δ θ =
      WithLp.toLp 2 (fun i ↦ gradHyperbolicEntropyCoord (Δ.ofLp i) (θ.ofLp i)) := by rfl

@[simp, grind =] theorem gradHyperbolicEntropy_ofLp {ι : Type*}
    (Δ θ : EuclideanSpace ℝ ι) (i : ι) :
    (gradHyperbolicEntropy Δ θ).ofLp i = gradHyperbolicEntropyCoord (Δ.ofLp i) (θ.ofLp i) := by rfl

@[simp, grind =] theorem gradHyperbolicEntropy_zero {ι : Type*} (Δ : EuclideanSpace ℝ ι) :
    gradHyperbolicEntropy Δ 0 = 0 := by ext i; simp [gradHyperbolicEntropy_ofLp]

/-- When `∀ i, 0 < Δ.ofLp i`, `hyperbolicEntropy Δ` has Euclidean gradient
`gradHyperbolicEntropy Δ θ` at `θ` (without requiring `[DecidableEq ι]`). -/
theorem hasGradientAt_hyperbolicEntropy {ι : Type*} [Fintype ι] {Δ : EuclideanSpace ℝ ι}
    (hΔ : ∀ i, 0 < Δ.ofLp i) (θ : EuclideanSpace ℝ ι) :
    HasGradientAt (hyperbolicEntropy Δ) (gradHyperbolicEntropy Δ θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let proj (i : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv ι ℝ).toContinuousLinearMap
  have hsum := HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
    (hasDerivAt_hyperbolicEntropyCoord (hΔ i) (θ.ofLp i)).comp_hasFDerivAt θ (proj i).hasFDerivAt
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
    simp [hyperbolicEntropy_def, Finset.sum_apply, proj])).congr_fderiv ?_
  ext v; simp [proj, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, mul_comm]

/-- When `∀ i, 0 < Δ.ofLp i`, `gradient (hyperbolicEntropy Δ) θ = gradHyperbolicEntropy Δ θ`. -/
theorem gradient_hyperbolicEntropy {ι : Type*} [Fintype ι] {Δ : EuclideanSpace ℝ ι}
    (hΔ : ∀ i, 0 < Δ.ofLp i) (θ : EuclideanSpace ℝ ι) :
    gradient (hyperbolicEntropy Δ) θ = gradHyperbolicEntropy Δ θ :=
  (hasGradientAt_hyperbolicEntropy hΔ θ).gradient

/-- When `∀ i, 0 < Δ.ofLp i`, `hyperbolicEntropy Δ` is strictly convex on `Set.univ`. -/
theorem strictConvexOn_hyperbolicEntropy {ι : Type*} [Fintype ι] {Δ : EuclideanSpace ℝ ι}
    (hΔ : ∀ i, 0 < Δ.ofLp i) : StrictConvexOn ℝ Set.univ (hyperbolicEntropy Δ) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i, x.ofLp i ≠ y.ofLp i := by
    by_contra! h; exact hxy (WithLp.ofLp_injective 2 (funext h))
  have hle (i : ι) := (convexOn_hyperbolicEntropyCoord (hΔ i)).2 (mem_univ (x.ofLp i))
    (mem_univ (y.ofLp i)) ha.le hb.le hab
  have hlt := (strictConvexOn_hyperbolicEntropyCoord (hΔ i₀)).2 (mem_univ (x.ofLp i₀))
    (mem_univ (y.ofLp i₀)) hi₀ ha hb hab
  simp only [smul_eq_mul] at hle hlt
  calc hyperbolicEntropy Δ (a • x + b • y)
      < ∑ i, (a * hyperbolicEntropyCoord (Δ.ofLp i) (x.ofLp i) +
          b * hyperbolicEntropyCoord (Δ.ofLp i) (y.ofLp i)) :=
        Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hlt⟩
    _ = a * hyperbolicEntropy Δ x + b * hyperbolicEntropy Δ y := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hyperbolicEntropy_def,
          hyperbolicEntropy_def]

/-- When `∀ i, 0 < Δ.ofLp i`, `hyperbolicEntropy Δ` is convex on `Set.univ`. -/
theorem convexOn_hyperbolicEntropy {ι : Type*} [Fintype ι] {Δ : EuclideanSpace ℝ ι}
    (hΔ : ∀ i, 0 < Δ.ofLp i) : ConvexOn ℝ Set.univ (hyperbolicEntropy Δ) :=
  (strictConvexOn_hyperbolicEntropy hΔ).convexOn

/-- Multivariate hyperbolic Bregman divergence on `EuclideanSpace ℝ ι`, defined as a specialization
of `Optimization.subgradBregmanDiv`. -/
noncomputable def hyperbolicBregmanDiv {ι : Type*} [Fintype ι]
    (Δ θ₁ θ₂ : EuclideanSpace ℝ ι) : ℝ :=
  subgradBregmanDiv (hyperbolicEntropy Δ) (gradHyperbolicEntropy Δ θ₂) θ₁ θ₂

theorem hyperbolicBregmanDiv_def {ι : Type*} [Fintype ι] (Δ θ₁ θ₂ : EuclideanSpace ℝ ι) :
    hyperbolicBregmanDiv Δ θ₁ θ₂ =
      subgradBregmanDiv (hyperbolicEntropy Δ) (gradHyperbolicEntropy Δ θ₂) θ₁ θ₂ := by rfl

@[simp, grind =] theorem hyperbolicBregmanDiv_self {ι : Type*} [Fintype ι]
    (Δ θ : EuclideanSpace ℝ ι) : hyperbolicBregmanDiv Δ θ θ = 0 := by
  simp [hyperbolicBregmanDiv_def]

/-- Coordinate sum decomposition of `hyperbolicBregmanDiv` on `EuclideanSpace ℝ ι`. -/
theorem hyperbolicBregmanDiv_eq_sum {ι : Type*} [Fintype ι] (Δ θ₁ θ₂ : EuclideanSpace ℝ ι) :
    hyperbolicBregmanDiv Δ θ₁ θ₂ =
      ∑ i, hyperbolicBregmanDivCoord (Δ.ofLp i) (θ₁.ofLp i) (θ₂.ofLp i) := by
  rw [hyperbolicBregmanDiv_def, subgradBregmanDiv_def, hyperbolicEntropy_def,
    hyperbolicEntropy_def, PiLp.inner_apply]
  simp only [gradHyperbolicEntropy_ofLp, WithLp.ofLp_sub, Pi.sub_apply, Real.inner_apply,
    hyperbolicBregmanDivCoord_def]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]

/-- When `∀ i, 0 < Δ.ofLp i`, the multivariate hyperbolic Bregman divergence is nonnegative. -/
theorem hyperbolicBregmanDiv_nonneg {ι : Type*} [Fintype ι] {Δ : EuclideanSpace ℝ ι}
    (hΔ : ∀ i, 0 < Δ.ofLp i) (θ₁ θ₂ : EuclideanSpace ℝ ι) :
    0 ≤ hyperbolicBregmanDiv Δ θ₁ θ₂ := by
  rw [hyperbolicBregmanDiv_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦
    hyperbolicBregmanDivCoord_nonneg (hΔ i) (θ₁.ofLp i) (θ₂.ofLp i)

/-- When `∀ i, 0 < Δ.ofLp i` and `θ₁ ≠ θ₂`, `hyperbolicBregmanDiv Δ θ₁ θ₂` is strictly
positive. -/
theorem hyperbolicBregmanDiv_pos_of_ne {ι : Type*} [Fintype ι] {Δ : EuclideanSpace ℝ ι}
    (hΔ : ∀ i, 0 < Δ.ofLp i) {θ₁ θ₂ : EuclideanSpace ℝ ι} (hne : θ₁ ≠ θ₂) :
    0 < hyperbolicBregmanDiv Δ θ₁ θ₂ := by
  rw [hyperbolicBregmanDiv_eq_sum]
  obtain ⟨i, hi⟩ : ∃ i, θ₁.ofLp i ≠ θ₂.ofLp i := by
    by_contra! h; exact hne (WithLp.ofLp_injective 2 (funext h))
  exact Finset.sum_pos' (fun j _ ↦ hyperbolicBregmanDivCoord_nonneg (hΔ j) (θ₁.ofLp j) (θ₂.ofLp j))
    ⟨i, Finset.mem_univ i, hyperbolicBregmanDivCoord_pos_of_ne (hΔ i) hi⟩

/-- When `∀ i, 0 < Δ.ofLp i`, `hyperbolicBregmanDiv Δ θ₁ θ₂` vanishes if and only if `θ₁ = θ₂`. -/
theorem hyperbolicBregmanDiv_eq_zero_iff {ι : Type*} [Fintype ι] {Δ : EuclideanSpace ℝ ι}
    (hΔ : ∀ i, 0 < Δ.ofLp i) (θ₁ θ₂ : EuclideanSpace ℝ ι) :
    hyperbolicBregmanDiv Δ θ₁ θ₂ = 0 ↔ θ₁ = θ₂ :=
  ⟨fun h ↦ by_contra fun hne ↦ (hyperbolicBregmanDiv_pos_of_ne hΔ hne).ne' h,
   fun h ↦ h ▸ by simp⟩

/-- When `∀ i, 0 < Δ.ofLp i`, `gradHyperbolicEntropy Δ θ` belongs to the Hilbert-space
subdifferential `hilbertSubdiff (hyperbolicEntropy Δ) θ`. -/
theorem mem_hilbertSubdiff_hyperbolicEntropy {ι : Type*} [Fintype ι] {Δ : EuclideanSpace ℝ ι}
    (hΔ : ∀ i, 0 < Δ.ofLp i) (θ : EuclideanSpace ℝ ι) :
    gradHyperbolicEntropy Δ θ ∈ hilbertSubdiff (hyperbolicEntropy Δ) θ :=
  mem_hilbertSubdiff_iff_forall_subgradBregmanDiv_nonneg.mpr fun u ↦
    hyperbolicBregmanDiv_nonneg hΔ u θ

/-- **Three-point identity** (Bregman cosine law) for `hyperbolicBregmanDiv` on
`EuclideanSpace ℝ ι`. -/
theorem hyperbolicBregmanDiv_three_point {ι : Type*} [Fintype ι]
    (Δ θStar θInf θ₀ : EuclideanSpace ℝ ι) :
    hyperbolicBregmanDiv Δ θStar θ₀ =
      hyperbolicBregmanDiv Δ θStar θInf + hyperbolicBregmanDiv Δ θInf θ₀ +
        ⟪θStar - θInf, gradHyperbolicEntropy Δ θInf - gradHyperbolicEntropy Δ θ₀⟫_ℝ := by
  have h := subgradBregmanDiv_three_point (hyperbolicEntropy Δ)
    (gradHyperbolicEntropy Δ θInf) (gradHyperbolicEntropy Δ θ₀) θStar θInf θ₀
  simp only [← hyperbolicBregmanDiv_def] at h
  have hcomm : ⟪θStar - θInf, gradHyperbolicEntropy Δ θInf - gradHyperbolicEntropy Δ θ₀⟫_ℝ =
      -⟪gradHyperbolicEntropy Δ θ₀ - gradHyperbolicEntropy Δ θInf, θStar - θInf⟫_ℝ := by
    rw [real_inner_comm, ← neg_sub (gradHyperbolicEntropy Δ θ₀), inner_neg_left]
  linarith

/-- **Unique Bregman projection characterization**: if `∀ i, 0 < Δ.ofLp i`, `θInf ∈ S`, and
`θStar - θInf` is orthogonal to `gradHyperbolicEntropy Δ θInf - gradHyperbolicEntropy Δ θ₀` for all
`θStar ∈ S`, then `θInf` minimizes `θStar ↦ hyperbolicBregmanDiv Δ θStar θ₀` over `S` and is the
unique minimizer in `S`. -/
theorem hyperbolicBregmanDiv_unique_minimizer {ι : Type*} [Fintype ι]
    {S : Set (EuclideanSpace ℝ ι)} {Δ θInf θ₀ : EuclideanSpace ℝ ι}
    (hΔ : ∀ i, 0 < Δ.ofLp i) (hInf : θInf ∈ S)
    (horth : ∀ θStar ∈ S,
      ⟪θStar - θInf, gradHyperbolicEntropy Δ θInf - gradHyperbolicEntropy Δ θ₀⟫_ℝ = 0) :
    IsMinOn (fun θStar ↦ hyperbolicBregmanDiv Δ θStar θ₀) S θInf ∧
      (∀ θStar ∈ S,
        hyperbolicBregmanDiv Δ θStar θ₀ = hyperbolicBregmanDiv Δ θInf θ₀ ↔ θStar = θInf) ∧
      (∀ θStar ∈ S,
        IsMinOn (fun u ↦ hyperbolicBregmanDiv Δ u θ₀) S θStar ↔ θStar = θInf) := by
  have hpt (θStar : EuclideanSpace ℝ ι) (hStar : θStar ∈ S) :
      hyperbolicBregmanDiv Δ θInf θ₀ ≤ hyperbolicBregmanDiv Δ θStar θ₀ ∧
        (hyperbolicBregmanDiv Δ θStar θ₀ = hyperbolicBregmanDiv Δ θInf θ₀ ↔ θStar = θInf) := by
    have h3 := hyperbolicBregmanDiv_three_point Δ θStar θInf θ₀
    rw [horth θStar hStar, add_zero] at h3
    have hnn := hyperbolicBregmanDiv_nonneg hΔ θStar θInf
    exact ⟨by linarith, ⟨fun _ ↦ (hyperbolicBregmanDiv_eq_zero_iff hΔ θStar θInf).mp (by linarith),
      fun h ↦ h ▸ rfl⟩⟩
  have hmin : IsMinOn (fun θStar ↦ hyperbolicBregmanDiv Δ θStar θ₀) S θInf :=
    fun θStar hStar ↦ (hpt θStar hStar).1
  refine ⟨hmin, fun θStar hStar ↦ (hpt θStar hStar).2, fun θStar hStar ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · exact (hpt θStar hStar).2.mp (le_antisymm (h hInf) (hmin hStar))
  · rintro rfl; exact hmin

end Multivariate

/-! ### 3. Hyperbolic-sinh and quadratic-factorization mirror-map identities -/

/-- For nonzero scalars `aPlus` and `aMinus`,
`(1 / 2) * arsinh ((aPlus ^ 2 - aMinus ^ 2) / (2 * |aPlus * aMinus|)) =
  (1 / 2) * log (|aPlus| / |aMinus|)`. -/
theorem arsinh_sq_sub_sq_div_two_abs_mul {aPlus aMinus : ℝ}
    (hPlus : aPlus ≠ 0) (hMinus : aMinus ≠ 0) :
    (1 / 2 : ℝ) * Real.arsinh ((aPlus ^ 2 - aMinus ^ 2) / (2 * |aPlus * aMinus|)) =
      (1 / 2 : ℝ) * Real.log (|aPlus| / |aMinus|) := by
  congr 1
  have hP : 0 < |aPlus| := abs_pos.mpr hPlus
  have hM : 0 < |aMinus| := abs_pos.mpr hMinus
  have hsinh : Real.sinh (Real.log (|aPlus| / |aMinus|)) =
      (aPlus ^ 2 - aMinus ^ 2) / (2 * |aPlus * aMinus|) := by
    rw [Real.sinh_eq, Real.exp_log (div_pos hP hM), Real.exp_neg,
      Real.exp_log (div_pos hP hM), inv_div, abs_mul]
    have hPne : |aPlus| ≠ 0 := hP.ne'
    have hMne : |aMinus| ≠ 0 := hM.ne'
    have hsqP : |aPlus| ^ 2 = aPlus ^ 2 := sq_abs aPlus
    have hsqM : |aMinus| ^ 2 = aMinus ^ 2 := sq_abs aMinus
    field_simp; linarith
  rw [← hsinh, Real.arsinh_sinh]

/-- Hyperbolic-sinh identity for exponentially scaled quadratic factorizations: for nonzero
`aPlus` and `aMinus`,
`(1 / 4) * (aPlus ^ 2 * exp (2 * ξ) - aMinus ^ 2 * exp (-2 * ξ)) =
  (1 / 2) * |aPlus * aMinus| * sinh (2 * ξ + log (|aPlus| / |aMinus|))`. -/
theorem theta_eq_half_delta_mul_sinh {aPlus aMinus : ℝ}
    (hPlus : aPlus ≠ 0) (hMinus : aMinus ≠ 0) (ξ : ℝ) :
    (1 / 4 : ℝ) * (aPlus ^ 2 * Real.exp (2 * ξ) - aMinus ^ 2 * Real.exp (-2 * ξ)) =
      (1 / 2 : ℝ) * |aPlus * aMinus| *
        Real.sinh (2 * ξ + Real.log (|aPlus| / |aMinus|)) := by
  have hP : 0 < |aPlus| := abs_pos.mpr hPlus
  have hM : 0 < |aMinus| := abs_pos.mpr hMinus
  rw [Real.sinh_eq, Real.exp_add, Real.exp_log (div_pos hP hM), neg_add, Real.exp_add,
    Real.exp_neg (Real.log _), Real.exp_log (div_pos hP hM), inv_div, abs_mul]
  have hPne : |aPlus| ≠ 0 := hP.ne'
  have hMne : |aMinus| ≠ 0 := hM.ne'
  field_simp; rw [sq_abs, sq_abs]; ring

/-- Mirror-map linearization of exponentially scaled quadratic factorizations: for nonzero `aPlus`
and `aMinus` with scale `δ = |aPlus * aMinus|`, evaluating `gradHyperbolicEntropyCoord δ` at
`(1 / 4) * (aPlus ^ 2 * exp (2 * ξ) - aMinus ^ 2 * exp (-2 * ξ))` shifts its basepoint value by
`ξ`. -/
theorem gradHyperbolicEntropyCoord_sub_phi_eq_xi {aPlus aMinus : ℝ}
    (hPlus : aPlus ≠ 0) (hMinus : aMinus ≠ 0) (ξ : ℝ) :
    gradHyperbolicEntropyCoord |aPlus * aMinus|
        ((1 / 4 : ℝ) * (aPlus ^ 2 * Real.exp (2 * ξ) - aMinus ^ 2 * Real.exp (-2 * ξ))) -
      (1 / 2 : ℝ) * Real.arsinh ((aPlus ^ 2 - aMinus ^ 2) / (2 * |aPlus * aMinus|)) = ξ := by
  rw [theta_eq_half_delta_mul_sinh hPlus hMinus ξ,
    arsinh_sq_sub_sq_div_two_abs_mul hPlus hMinus, gradHyperbolicEntropyCoord_def]
  have hδ : |aPlus * aMinus| ≠ 0 := abs_ne_zero.mpr (mul_ne_zero hPlus hMinus)
  have hcancel :
      2 * ((1 / 2 : ℝ) * |aPlus * aMinus| * Real.sinh (2 * ξ + Real.log (|aPlus| / |aMinus|))) /
        |aPlus * aMinus| =
      Real.sinh (2 * ξ + Real.log (|aPlus| / |aMinus|)) := by field_simp
  rw [hcancel, Real.arsinh_sinh]; ring

/-- Evaluation of `gradHyperbolicEntropyCoord |aPlus * aMinus|` at `(aPlus ^ 2 - aMinus ^ 2) / 4`.
-/
theorem gradHyperbolicEntropyCoord_sq_sub_sq_div_four (aPlus aMinus : ℝ) :
    gradHyperbolicEntropyCoord |aPlus * aMinus| ((aPlus ^ 2 - aMinus ^ 2) / 4) =
      (1 / 2 : ℝ) * Real.arsinh ((aPlus ^ 2 - aMinus ^ 2) / (2 * |aPlus * aMinus|)) := by
  simp only [gradHyperbolicEntropyCoord_def]; congr 2; ring

/-! ### 4. Small-scale weighted-$\ell_1$ asymptotics and sharpness -/

private lemma log_le_arsinh {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.arsinh x := by
  rw [Real.arsinh]; exact Real.log_le_log hx (by linarith [Real.sqrt_nonneg (1 + x ^ 2)])

private lemma arsinh_le_log_add_log_three {x : ℝ} (hx : 1 ≤ x) :
    Real.arsinh x ≤ Real.log 3 + Real.log x := by
  rw [Real.arsinh]
  have hx0 : 0 < x := by linarith
  have hsqrt : √(1 + x ^ 2) ≤ 2 * x := (Real.sqrt_le_sqrt
    (by nlinarith : 1 + x ^ 2 ≤ (2 * x) ^ 2)).trans_eq (Real.sqrt_sq (by linarith))
  exact (Real.log_le_log (by linarith [Real.sqrt_nonneg (1 + x ^ 2)]) (by linarith)).trans_eq
    (Real.log_mul (by norm_num) hx0.ne')

/-- As `x → +∞`, `arsinh x / log x → 1`. -/
theorem arsinh_asymptotic_atTop :
    Tendsto (fun x : ℝ ↦ Real.arsinh x / Real.log x) atTop (𝓝 1) := by
  have hupper : Tendsto (fun x : ℝ ↦ 1 + Real.log 3 / Real.log x) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact (le_div_iff₀ (Real.log_pos hx)).mpr (by linarith [log_le_arsinh (zero_lt_one.trans hx)])
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hlog : 0 < Real.log x := Real.log_pos hx
    rw [div_le_iff₀ hlog, show (1 + Real.log 3 / Real.log x) * Real.log x =
      Real.log 3 + Real.log x by have := hlog.ne'; field_simp; ring]
    exact arsinh_le_log_add_log_three hx.le

private lemma tendsto_log_one_div_nhdsGT_zero :
    Tendsto (fun δ : ℝ ↦ Real.log (1 / δ)) (𝓝[>] 0) atTop :=
  (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).congr fun δ ↦ by simp [one_div]

private lemma tendsto_arsinh_two_mul_div_log_one_div {a : ℝ} (ha : 0 < a) :
    Tendsto (fun δ : ℝ ↦ Real.arsinh (2 * a / δ) / Real.log (1 / δ)) (𝓝[>] 0) (𝓝 1) := by
  have htop : Tendsto (fun δ : ℝ ↦ 2 * a / δ) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using Tendsto.const_mul_atTop (by positivity : 0 < 2 * a)
      tendsto_inv_nhdsGT_zero
  have h1 := arsinh_asymptotic_atTop.comp htop
  have h2 : Tendsto (fun δ : ℝ ↦ 1 + Real.log (2 * a) / Real.log (1 / δ)) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop tendsto_log_one_div_nhdsGT_zero)
  have hmul := h1.mul h2; rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (by positivity : 0 < 2 * a))] with δ ⟨hδ0, hδ⟩
  have hlog1 : Real.log (1 / δ) ≠ 0 :=
    (Real.log_pos ((one_lt_div hδ0).mpr (lt_of_lt_of_le hδ (min_le_left _ _)))).ne'
  have hlog2 : Real.log (2 * a / δ) ≠ 0 :=
    (Real.log_pos ((one_lt_div hδ0).mpr (lt_of_lt_of_le hδ (min_le_right _ _)))).ne'
  have hadd : Real.log (2 * a / δ) = Real.log (2 * a) + Real.log (1 / δ) := by
    rw [div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity)]
  dsimp only [Function.comp_def]; rw [hadd] at hlog2 ⊢; field_simp; ring

/-- For `θ ≠ 0`, as `δ → 0⁺`,
`hyperbolicEntropyCoord δ θ / ((1 / 2) * log (1 / δ) * |θ|) → 1`. -/
theorem hyperbolicEntropyCoord_asymptotic {θ : ℝ} (hθ : θ ≠ 0) :
    Tendsto (fun δ : ℝ ↦ hyperbolicEntropyCoord δ θ / ((1 / 2 : ℝ) * Real.log (1 / δ) * |θ|))
      (𝓝[>] 0) (𝓝 1) := by
  have ha : 0 < |θ| := abs_pos.mpr hθ
  have hrem_num : Tendsto (fun δ : ℝ ↦ (-√(4 * |θ| ^ 2 + δ ^ 2) + δ) / (2 * |θ|))
      (𝓝[>] 0) (𝓝 ((-√(4 * |θ| ^ 2 + (0 : ℝ) ^ 2) + 0) / (2 * |θ|))) :=
    ((((tendsto_const_nhds.add ((continuous_pow 2).tendsto 0)).sqrt).neg.add
      tendsto_id).div_const (2 * |θ|)).mono_left nhdsWithin_le_nhds
  have hsum : Tendsto (fun δ : ℝ ↦ Real.arsinh (2 * |θ| / δ) / Real.log (1 / δ) +
      ((-√(4 * |θ| ^ 2 + δ ^ 2) + δ) / (2 * |θ|)) / Real.log (1 / δ)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_arsinh_two_mul_div_log_one_div ha).add
      (hrem_num.div_atTop tendsto_log_one_div_nhdsGT_zero)
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ ⟨hδ0, hδ1⟩
  have hlog : Real.log (1 / δ) ≠ 0 := (Real.log_pos ((one_lt_div hδ0).mpr hδ1)).ne'
  have ha_ne : |θ| ≠ 0 := ha.ne'
  rw [← hyperbolicEntropyCoord_abs δ θ, hyperbolicEntropyCoord_def]; field_simp; ring

/-- For every `θ : ℝ` (including `θ = 0`), `hyperbolicEntropyCoord δ θ` is asymptotically
equivalent to `(1 / 2) * log (1 / δ) * |θ|` as `δ → 0⁺`. -/
theorem isEquivalent_hyperbolicEntropyCoord_nhdsGT_zero (θ : ℝ) :
    Asymptotics.IsEquivalent (𝓝[>] (0 : ℝ))
      (fun δ ↦ hyperbolicEntropyCoord δ θ)
      (fun δ ↦ (1 / 2 : ℝ) * Real.log (1 / δ) * |θ|) := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · refine Filter.EventuallyEq.isEquivalent ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ; simp [hyperbolicEntropyCoord_zero hδ]
  · exact Asymptotics.isEquivalent_of_tendsto_one (hyperbolicEntropyCoord_asymptotic hθ)

/-- **Multivariate small-scale weighted-$\ell_1$ asymptotic equivalence**: along the product filter
`Filter.pi fun _ ↦ 𝓝[>] 0` (independent coordinatewise scales `Δ_i → 0⁺`),
`hyperbolicEntropy (WithLp.toLp 2 Δ) θ` is asymptotically equivalent to
`(1 / 2) * ∑ i, log (1 / Δ i) * |θ.ofLp i|` for every `θ : EuclideanSpace ℝ ι`. -/
theorem isEquivalent_hyperbolicEntropy_nhdsGT_zero {ι : Type*} [Fintype ι]
    (θ : EuclideanSpace ℝ ι) :
    Asymptotics.IsEquivalent (Filter.pi fun _ : ι ↦ 𝓝[>] (0 : ℝ))
      (fun Δ : ι → ℝ ↦ hyperbolicEntropy (WithLp.toLp 2 Δ) θ)
      (fun Δ : ι → ℝ ↦ (1 / 2 : ℝ) * ∑ i, Real.log (1 / Δ i) * |θ.ofLp i|) := by
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  let g (Δ : ι → ℝ) (i : ι) : ℝ := (1 / 2 : ℝ) * Real.log (1 / Δ i) * |θ.ofLp i|
  have hcoord (i : ι) : ∀ᶠ Δ : ι → ℝ in Filter.pi (fun _ : ι ↦ 𝓝[>] (0 : ℝ)),
      |hyperbolicEntropyCoord (Δ i) (θ.ofLp i) - g Δ i| ≤ c * g Δ i ∧ 0 ≤ g Δ i := by
    have hproj : Tendsto (fun Δ : ι → ℝ ↦ Δ i)
        (Filter.pi fun _ : ι ↦ 𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
      Filter.tendsto_eval_pi (fun _ : ι ↦ 𝓝[>] (0 : ℝ)) i
    have hlittle := Asymptotics.isLittleO_iff.mp
      ((isEquivalent_hyperbolicEntropyCoord_nhdsGT_zero (θ.ofLp i)).comp_tendsto hproj).isLittleO hc
    filter_upwards [hlittle, hproj.eventually (Ioo_mem_nhdsGT zero_lt_one)] with Δ hΔ ⟨hΔ0, hΔ1⟩
    have hnn : 0 ≤ g Δ i := mul_nonneg
      (mul_nonneg (by norm_num) (Real.log_pos ((one_lt_div hΔ0).mpr hΔ1)).le) (abs_nonneg _)
    simp only [Function.comp_def, Pi.sub_apply, Real.norm_eq_abs, g, abs_of_nonneg hnn] at hΔ ⊢
    exact ⟨hΔ, hnn⟩
  filter_upwards [Filter.eventually_all.mpr hcoord] with Δ hΔ
  have hsum_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i, Real.log (1 / Δ i) * |θ.ofLp i| := by
    rw [Finset.mul_sum]; exact Finset.sum_nonneg fun i _ ↦ by simpa [g, mul_assoc] using (hΔ i).2
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hsum_nn, hyperbolicEntropy_def]
  have hrew : (∑ i, hyperbolicEntropyCoord (Δ i) (θ.ofLp i)) -
      (1 / 2 : ℝ) * ∑ i, Real.log (1 / Δ i) * |θ.ofLp i| =
      ∑ i, (hyperbolicEntropyCoord (Δ i) (θ.ofLp i) - g Δ i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [g]; ring
  rw [hrew]
  calc |∑ i, (hyperbolicEntropyCoord (Δ i) (θ.ofLp i) - g Δ i)|
      ≤ ∑ i, |hyperbolicEntropyCoord (Δ i) (θ.ofLp i) - g Δ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, c * g Δ i := Finset.sum_le_sum fun i _ ↦ (hΔ i).1
    _ = c * ((1 / 2 : ℝ) * ∑ i, Real.log (1 / Δ i) * |θ.ofLp i|) := by
        simp only [g, Finset.mul_sum, mul_assoc]

private lemma tendsto_hyperbolicEntropyCoord_div_half_log (θ : ℝ) :
    Tendsto (fun δ : ℝ ↦ hyperbolicEntropyCoord δ θ / ((1 / 2 : ℝ) * Real.log (1 / δ)))
      (𝓝[>] 0) (𝓝 |θ|) := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · rw [abs_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ; rw [hyperbolicEntropyCoord_zero hδ, zero_div]
  · have h := (hyperbolicEntropyCoord_asymptotic hθ).const_mul |θ|
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ _
    have : |θ| ≠ 0 := abs_ne_zero.mpr hθ; field_simp

/-- Uniform-scale small-initialization ratio limit for `hyperbolicEntropy`. -/
theorem tendsto_hyperbolicEntropy_div_l1 {ι : Type*} [Fintype ι] {θ : EuclideanSpace ℝ ι}
    (hθ : ∃ i, θ.ofLp i ≠ 0) :
    Tendsto (fun δ : ℝ ↦ hyperbolicEntropy (WithLp.toLp 2 fun _ ↦ δ) θ /
      ((1 / 2 : ℝ) * ∑ i, Real.log (1 / δ) * |θ.ofLp i|)) (𝓝[>] 0) (𝓝 1) := by
  have heq := (isEquivalent_hyperbolicEntropy_nhdsGT_zero θ).comp_tendsto
    (Filter.tendsto_pi.mpr fun _ ↦ tendsto_id)
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp heq
  obtain ⟨i₀, hi₀⟩ := hθ
  have hsum_pos : 0 < ∑ i, |θ.ofLp i| :=
    Finset.sum_pos' (fun i _ ↦ abs_nonneg _) ⟨i₀, Finset.mem_univ i₀, abs_pos.mpr hi₀⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ ⟨hδ0, hδ1⟩
  change ((1 / 2 : ℝ) * ∑ i, Real.log (1 / δ) * |θ.ofLp i|) ≠ 0; rw [← Finset.mul_sum]
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  positivity

private lemma tendsto_hyperbolicBregmanDivCoord_rem_div_half_log (θStar : ℝ) {θ₀ : ℝ → ℝ}
    (hθ₀ : ∃ C > 0, ∀ δ > 0, |θ₀ δ| ≤ C * δ) :
    Tendsto (fun δ : ℝ ↦ (hyperbolicEntropyCoord δ (θ₀ δ) +
      gradHyperbolicEntropyCoord δ (θ₀ δ) * (θStar - θ₀ δ)) / ((1 / 2 : ℝ) * Real.log (1 / δ)))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := hθ₀
  let M : ℝ := (1 / 4 : ℝ) * (2 * C * Real.arsinh (2 * C) + √(4 * C ^ 2 + 1) + 1) +
    (1 / 2 : ℝ) * Real.arsinh (2 * C) * (|θStar| + C)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_const_nhds.div_atTop tendsto_log_one_div_nhdsGT_zero :
        Tendsto (fun δ : ℝ ↦ (2 * M) / Real.log (1 / δ)) (𝓝[>] 0) (𝓝 0)))
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ ⟨hδ0, hδ1⟩
  have hθ₀_le : |θ₀ δ| ≤ C * δ := hbound δ hδ0
  have hθ₀_le_C : |θ₀ δ| ≤ C := by nlinarith
  have hquot : |2 * θ₀ δ / δ| ≤ 2 * C := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hδ0, div_le_iff₀ hδ0]
    linarith
  have harsinh_le : |Real.arsinh (2 * θ₀ δ / δ)| ≤ Real.arsinh (2 * C) :=
    abs_le.mpr ⟨by simpa using Real.arsinh_le_arsinh.mpr (abs_le.mp hquot).1,
      Real.arsinh_le_arsinh.mpr (abs_le.mp hquot).2⟩
  have hgrad_le : |gradHyperbolicEntropyCoord δ (θ₀ δ)| ≤ (1 / 2 : ℝ) * Real.arsinh (2 * C) := by
    rw [gradHyperbolicEntropyCoord_def, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hent_le : |hyperbolicEntropyCoord δ (θ₀ δ)| ≤
      (1 / 4 : ℝ) * (2 * C * Real.arsinh (2 * C) + √(4 * C ^ 2 + 1) + 1) := by
    rw [abs_of_nonneg (hyperbolicEntropyCoord_nonneg hδ0 (θ₀ δ)),
      ← hyperbolicEntropyCoord_abs δ (θ₀ δ), hyperbolicEntropyCoord_def]
    have harsinh_abs : Real.arsinh (2 * |θ₀ δ| / δ) ≤ Real.arsinh (2 * C) :=
      Real.arsinh_le_arsinh.mpr ((div_le_iff₀ hδ0).mpr (by linarith))
    have harsinh_nn : 0 ≤ Real.arsinh (2 * |θ₀ δ| / δ) :=
      Real.arsinh_nonneg_iff.mpr (by positivity)
    have hterm1 : 2 * |θ₀ δ| * Real.arsinh (2 * |θ₀ δ| / δ) ≤ 2 * C * Real.arsinh (2 * C) := by
      nlinarith
    linarith [Real.sqrt_nonneg (4 * |θ₀ δ| ^ 2 + δ ^ 2), Real.sqrt_nonneg (4 * C ^ 2 + 1)]
  have hnum_le : |hyperbolicEntropyCoord δ (θ₀ δ) +
      gradHyperbolicEntropyCoord δ (θ₀ δ) * (θStar - θ₀ δ)| ≤ M := by
    refine (abs_add_le _ _).trans ?_; rw [abs_mul]
    exact add_le_add hent_le (mul_le_mul hgrad_le ((abs_sub _ _).trans (by linarith))
      (abs_nonneg _) (mul_nonneg (by norm_num) (Real.arsinh_nonneg_iff.mpr (by positivity))))
  have hdenom_pos : 0 < (1 / 2 : ℝ) * Real.log (1 / δ) :=
    mul_pos (by norm_num) (Real.log_pos ((one_lt_div hδ0).mpr hδ1))
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hdenom_pos]
  exact (div_le_div_of_nonneg_right hnum_le hdenom_pos.le).trans_eq (by ring)

/-- Multivariate Bregman-to-entropy asymptotic ratio when `|(θ₀ δ).ofLp i| ≤ C * δ`. -/
theorem tendsto_hyperbolicBregmanDiv_div_hyperbolicEntropy {ι : Type*} [Fintype ι]
    {θStar : EuclideanSpace ℝ ι} (hθ : ∃ i, θStar.ofLp i ≠ 0)
    {θ₀ : ℝ → EuclideanSpace ℝ ι} (hθ₀ : ∃ C > 0, ∀ δ > 0, ∀ i, |(θ₀ δ).ofLp i| ≤ C * δ) :
    Tendsto (fun δ : ℝ ↦ hyperbolicBregmanDiv (WithLp.toLp 2 fun _ ↦ δ) θStar (θ₀ δ) /
      hyperbolicEntropy (WithLp.toLp 2 fun _ ↦ δ) θStar) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨i₀, hi₀⟩ := hθ; obtain ⟨C, hC, hbound⟩ := hθ₀
  have hsum_pos : 0 < ∑ i, |θStar.ofLp i| :=
    Finset.sum_pos' (fun i _ ↦ abs_nonneg _) ⟨i₀, Finset.mem_univ i₀, abs_pos.mpr hi₀⟩
  let rem (δ : ℝ) : ℝ := ∑ i, (hyperbolicEntropyCoord δ ((θ₀ δ).ofLp i) +
    gradHyperbolicEntropyCoord δ ((θ₀ δ).ofLp i) * (θStar.ofLp i - (θ₀ δ).ofLp i)) /
    ((1 / 2 : ℝ) * Real.log (1 / δ))
  let ent (δ : ℝ) : ℝ := ∑ i, hyperbolicEntropyCoord δ (θStar.ofLp i) /
    ((1 / 2 : ℝ) * Real.log (1 / δ))
  have hrem_sum : Tendsto rem (𝓝[>] 0) (𝓝 0) := by
    simpa [rem] using tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_hyperbolicBregmanDivCoord_rem_div_half_log (θStar.ofLp i)
        ⟨C, hC, fun δ hδ ↦ hbound δ hδ i⟩
  have hent_sum : Tendsto ent (𝓝[>] 0) (𝓝 (∑ i, |θStar.ofLp i|)) :=
    tendsto_finsetSum _ fun i _ ↦ tendsto_hyperbolicEntropyCoord_div_half_log (θStar.ofLp i)
  have hsub : Tendsto (fun δ ↦ 1 - rem δ / ent δ) (𝓝[>] 0) (𝓝 1) := by
    simpa [zero_div] using tendsto_const_nhds.sub (hrem_sum.div hent_sum hsum_pos.ne')
  refine hsub.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ ⟨hδ0, hδ1⟩
  have hlog : Real.log (1 / δ) ≠ 0 := (Real.log_pos ((one_lt_div hδ0).mpr hδ1)).ne'
  have hent_ne : (∑ i, hyperbolicEntropyCoord δ (θStar.ofLp i)) ≠ 0 :=
    (Finset.sum_pos' (fun i _ ↦ hyperbolicEntropyCoord_nonneg hδ0 (θStar.ofLp i))
      ⟨i₀, Finset.mem_univ i₀, hyperbolicEntropyCoord_pos_of_ne_zero hδ0 hi₀⟩).ne'
  simp only [rem, ent, hyperbolicBregmanDiv_eq_sum, hyperbolicEntropy_def,
    hyperbolicBregmanDivCoord_def, ← Finset.sum_div]
  have hsplit : (∑ i, (hyperbolicEntropyCoord δ (θStar.ofLp i) -
      hyperbolicEntropyCoord δ ((θ₀ δ).ofLp i) -
      gradHyperbolicEntropyCoord δ ((θ₀ δ).ofLp i) * (θStar.ofLp i - (θ₀ δ).ofLp i))) =
      (∑ i, hyperbolicEntropyCoord δ (θStar.ofLp i)) -
        ∑ i, (hyperbolicEntropyCoord δ ((θ₀ δ).ofLp i) +
          gradHyperbolicEntropyCoord δ ((θ₀ δ).ofLp i) * (θStar.ofLp i - (θ₀ δ).ofLp i)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit]; field_simp

/-- Scalar Bregman-to-entropy asymptotic ratio when `θStar ≠ 0` and `|θ₀ δ| ≤ C * δ`. -/
theorem tendsto_hyperbolicBregmanDivCoord_div_hyperbolicEntropyCoord {θStar : ℝ} (hθ : θStar ≠ 0)
    {θ₀ : ℝ → ℝ} (hθ₀ : ∃ C > 0, ∀ δ > 0, |θ₀ δ| ≤ C * δ) :
    Tendsto (fun δ : ℝ ↦ hyperbolicBregmanDivCoord δ θStar (θ₀ δ) / hyperbolicEntropyCoord δ θStar)
      (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨C, hC, hbound⟩ := hθ₀
  simpa [hyperbolicBregmanDiv_eq_sum, hyperbolicEntropy_def] using
    tendsto_hyperbolicBregmanDiv_div_hyperbolicEntropy
      (θStar := WithLp.toLp 2 fun _ : Unit ↦ θStar) ⟨(), hθ⟩
      (θ₀ := fun δ ↦ WithLp.toLp 2 fun _ : Unit ↦ θ₀ δ) ⟨C, hC, fun δ hδ _ ↦ hbound δ hδ⟩

/-! ### 5. Two-dimensional witnesses and leading-constant sharpness -/

/-- Concrete two-dimensional positivity witness on `EuclideanSpace ℝ (Fin 2)` at `θ = !₂[1, -2]`. -/
theorem hyperbolicBregmanDiv_finTwo_pos :
    0 < hyperbolicBregmanDiv (!₂[(1 : ℝ), 1]) (!₂[(1 : ℝ), -2]) 0 := by
  refine hyperbolicBregmanDiv_pos_of_ne (fun i ↦ by fin_cases i <;> norm_num) fun h ↦ ?_
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h; norm_num at h0

/-- Normalizing `hyperbolicEntropy` at `!₂[1, -2]` by `1 / 4` instead of `1 / 2` gives limit `2`. -/
theorem tendsto_hyperbolicEntropy_finTwo_div_quarter_l1 :
    Tendsto (fun δ : ℝ ↦ hyperbolicEntropy (WithLp.toLp 2 fun _ : Fin 2 ↦ δ) (!₂[(1 : ℝ), -2]) /
      ((1 / 4 : ℝ) * ∑ i : Fin 2,
        Real.log (1 / δ) * |(!₂[(1 : ℝ), -2] : EuclideanSpace ℝ (Fin 2)).ofLp i|))
      (𝓝[>] 0) (𝓝 2) := by
  have hne : ∃ i : Fin 2, (!₂[(1 : ℝ), -2] : EuclideanSpace ℝ (Fin 2)).ofLp i ≠ 0 :=
    ⟨0, by norm_num⟩
  have h := (tendsto_hyperbolicEntropy_div_l1 hne).const_mul 2; rw [mul_one] at h
  exact h.congr' (Filter.Eventually.of_forall fun _ ↦ by ring)

/-- Sharpness of the `1 / 2` prefactor in `isEquivalent_hyperbolicEntropy_nhdsGT_zero` on
`EuclideanSpace ℝ (Fin 2)` at `θ = !₂[1, -2]`. -/
theorem not_isEquivalent_hyperbolicEntropy_finTwo_quarter :
    ¬ Asymptotics.IsEquivalent (Filter.pi fun _ : Fin 2 ↦ 𝓝[>] (0 : ℝ))
      (fun Δ : Fin 2 → ℝ ↦ hyperbolicEntropy (WithLp.toLp 2 Δ) (!₂[(1 : ℝ), -2]))
      (fun Δ : Fin 2 → ℝ ↦ (1 / 4 : ℝ) * ∑ i : Fin 2,
        Real.log (1 / Δ i) * |(!₂[(1 : ℝ), -2] : EuclideanSpace ℝ (Fin 2)).ofLp i|) := by
  intro heq
  let v : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), -2]
  have heq_diag := heq.comp_tendsto (Filter.tendsto_pi.mpr fun _ ↦ (tendsto_id :
    Tendsto id (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ))))
  have hnz : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ((1 / 4 : ℝ) * ∑ i : Fin 2, Real.log (1 / δ) * |v.ofLp i|) ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ ⟨hδ0, hδ1⟩
    have hlog : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
    have hsum : ∑ i : Fin 2, Real.log (1 / δ) * |v.ofLp i| = 3 * Real.log (1 / δ) := by
      simp [v, Fin.sum_univ_two]; ring
    rw [hsum]; positivity
  have h1 := (Asymptotics.isEquivalent_iff_tendsto_one hnz).mp heq_diag
  have h12 : (1 : ℝ) = 2 := tendsto_nhds_unique h1 tendsto_hyperbolicEntropy_finTwo_div_quarter_l1
  norm_num at h12

end Optimization
