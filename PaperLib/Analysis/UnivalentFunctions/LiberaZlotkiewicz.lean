module

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.CaratheodoryCoeff

import PaperLib.Analysis.UnivalentFunctions.BiUnivalent
import PaperLib.Analysis.UnivalentFunctions.CaratheodorySchur

/-!
# Rotational Carathéodory Scaling, Real Quadratic Extremals, and Libera–Złotkiewicz Bridges

This module provides `Complex.taylorCoeffZero` bridges for the third-order Carathéodory–Schur and
Libera–Złotkiewicz theory on `Metric.ball (0 : ℂ) 1`, general rotational/radial scaling of Taylor
coefficients under precomposition with `z ↦ u * z`, unimodular normalization of `c₁` to
`(‖c₁‖ : ℂ)`, and the real quadratic extremal Carathéodory family
$q_\tau(z) = (1 - \tau z + z^2) / (1 - z^2)$ for $\tau \in [-2, 2]$.

## Main declarations

- `Complex.taylorCoeffZero_comp_mul`,
  `Complex.IsNormalizedCaratheodory.taylorCoeffZero_comp_mul`,
  `Complex.IsNormalizedCaratheodory.exists_unit_comp_mul_taylorCoeffZero_one_eq_norm`: scaling of
  `Complex.taylorCoeffZero` under precomposition with `z ↦ u * z` (`‖u‖ ≤ 1`) and unimodular
  rotation normalizing `c₁` to `(‖c₁‖ : ℂ)`.
- `Complex.taylorCoeffZero_caratheodoryExtremalOne_one`,
  `Complex.taylorCoeffZero_caratheodoryExtremalOne_two`,
  `Complex.taylorCoeffZero_caratheodoryExtremalOne_three`,
  `Complex.taylorCoeffZero_caratheodoryExtremalTwo_one`,
  `Complex.taylorCoeffZero_caratheodoryExtremalTwo_two`,
  `Complex.taylorCoeffZero_caratheodoryExtremalTwo_three`: explicit first-, second-, and
  third-order `taylorCoeffZero` formulas for `Complex.caratheodoryExtremalOne` and
  `Complex.caratheodoryExtremalTwo`.
- `Complex.caratheodoryRealQuad`, `Complex.isNormalizedCaratheodory_caratheodoryRealQuad`,
  `Complex.taylorCoeffZero_caratheodoryRealQuad_one`,
  `Complex.taylorCoeffZero_caratheodoryRealQuad_two`,
  `Complex.taylorCoeffZero_caratheodoryRealQuad_three`: the real quadratic Carathéodory family
  `(1 - τ z + z²) / (1 - z²)` on `τ ∈ [-2, 2]` and its Taylor coefficients up to order three.
- `Complex.IsNormalizedCaratheodory.exists_liberaZlotkiewicz_of_real_nonneg`: closed-disc
  third-order Libera–Złotkiewicz parameterization of `taylorCoeffZero p` for nonnegative real `c₁`.

## References

* Vasudevarao Allu, Amal Shaji, *Second Hankel determinant for logarithmic inverse coefficients
  of strongly convex and strongly starlike functions*, arXiv:2309.11760 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Rotational scaling on Taylor coefficients and normalization of `c₁` -/

section RotationalScaling

/-- Precomposing a holomorphic function `f` on `Metric.ball (0 : ℂ) 1` with multiplication by any
scalar `u : ℂ` satisfying `‖u‖ ≤ 1` scales its `n`-th Taylor coefficient at `0` by `u ^ n`. -/
theorem taylorCoeffZero_comp_mul {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {u : ℂ} (hu : ‖u‖ ≤ 1) (n : ℕ) :
    taylorCoeffZero (fun z ↦ f (u * z)) n = u ^ n * taylorCoeffZero f n := by
  refine taylorCoeffZero_eq_of_hasSum_on_ball
    (f := fun z ↦ f (u * z)) (a := fun k ↦ u ^ k * taylorCoeffZero f k) (fun z hz ↦ ?_) n
  have huz : u * z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul]
    calc ‖u‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg z)
      _ < 1 := by simpa using mem_ball_zero_iff.mp hz
  exact (hasSum_taylorCoeffZero_mul_pow hf huz).congr_fun fun k ↦ by
    rw [mul_pow]
    ring

/-- For every normalized Carathéodory function `p` and scalar `u : ℂ` with `‖u‖ ≤ 1`,
precomposing with `z ↦ u * z` scales the `n`-th Taylor coefficient at `0` by `u ^ n`. -/
theorem IsNormalizedCaratheodory.taylorCoeffZero_comp_mul {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) {u : ℂ} (hu : ‖u‖ ≤ 1) (n : ℕ) :
    taylorCoeffZero (fun z ↦ p (u * z)) n = u ^ n * taylorCoeffZero p n :=
  Complex.taylorCoeffZero_comp_mul
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1 hu n

/-- Every normalized Carathéodory function `p` admits a unimodular rotation `u : ℂ` (`‖u‖ = 1`)
such that `z ↦ p (u * z)` belongs to `Complex.IsNormalizedCaratheodory` and has first Taylor
coefficient `(‖taylorCoeffZero p 1‖ : ℂ)` at `0`. -/
theorem IsNormalizedCaratheodory.exists_unit_comp_mul_taylorCoeffZero_one_eq_norm {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ IsNormalizedCaratheodory (fun z ↦ p (u * z)) ∧
      taylorCoeffZero (fun z ↦ p (u * z)) 1 = (‖taylorCoeffZero p 1‖ : ℂ) := by
  set c₁ : ℂ := taylorCoeffZero p 1
  by_cases hc₁ : c₁ = 0
  · refine ⟨1, norm_one, hp.comp_mul norm_one.le, ?_⟩
    rw [hp.taylorCoeffZero_comp_mul norm_one.le 1, show taylorCoeffZero p 1 = c₁ from rfl, hc₁]
    simp
  · have hnorm_ne : ‖c₁‖ ≠ 0 := norm_ne_zero_iff.mpr hc₁
    have hcoe_ne : ((‖c₁‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hnorm_ne
    let u : ℂ := starRingEnd ℂ c₁ / (‖c₁‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      simp only [u, norm_div, norm_conj, norm_real, Real.norm_of_nonneg (norm_nonneg c₁)]
      exact div_self hnorm_ne
    refine ⟨u, hu_norm, hp.comp_mul hu_norm.le, ?_⟩
    rw [hp.taylorCoeffZero_comp_mul hu_norm.le 1, pow_one, show taylorCoeffZero p 1 = c₁ from rfl]
    dsimp only [u]
    rw [div_mul_eq_mul_div, conj_mul', sq, mul_div_cancel_right₀ _ hcoe_ne]

end RotationalScaling

/-! ### `taylorCoeffZero` of Carathéodory extremals and the real quadratic family -/

section ExtremalsAndRealQuad

private lemma isNormalizedCaratheodory_congr {p₁ p₂ : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p₁) (heq : EqOn p₁ p₂ (Metric.ball 0 1)) :
    IsNormalizedCaratheodory p₂ := by
  obtain ⟨hp_disc, hp0⟩ := isNormalizedCaratheodory_iff.mp hp
  obtain ⟨hp_diff, hp_re⟩ := isCaratheodoryOnDisc_iff.mp hp_disc
  refine isNormalizedCaratheodory_iff.mpr ⟨isCaratheodoryOnDisc_iff.mpr
    ⟨hp_diff.congr heq.symm, fun z hz ↦ ?_⟩, ?_⟩
  · rw [← heq hz]
    exact hp_re z hz
  · rw [← heq (mem_ball_self one_pos)]
    exact hp0

/-- First Taylor coefficient at `0` of `Complex.caratheodoryExtremalTwo t₁ t₂`. -/
theorem taylorCoeffZero_caratheodoryExtremalTwo_one (t₁ t₂ : ℂ) :
    taylorCoeffZero (caratheodoryExtremalTwo t₁ t₂) 1 = 2 * t₁ := by
  rw [_root_.Complex.taylorCoeffZero_one, deriv_caratheodoryExtremalTwo_zero]

/-- Second Taylor coefficient at `0` of `Complex.caratheodoryExtremalTwo t₁ t₂`. -/
theorem taylorCoeffZero_caratheodoryExtremalTwo_two (t₁ t₂ : ℂ) :
    taylorCoeffZero (caratheodoryExtremalTwo t₁ t₂) 2 =
      2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ := by
  rw [taylorCoeffZero_two, iteratedDeriv_two_caratheodoryExtremalTwo_zero_div_two]

/-- Third Taylor coefficient at `0` of `Complex.caratheodoryExtremalTwo t₁ t₂`. -/
theorem taylorCoeffZero_caratheodoryExtremalTwo_three (t₁ t₂ : ℂ) :
    taylorCoeffZero (caratheodoryExtremalTwo t₁ t₂) 3 =
      2 * t₁ ^ 3 + 4 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₁ * t₂ -
        2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * t₂ ^ 2 := by
  rw [taylorCoeffZero_three, iteratedDeriv_three_caratheodoryExtremalTwo_zero_div_six]

/-- First Taylor coefficient at `0` of `Complex.caratheodoryExtremalOne t₁`. -/
theorem taylorCoeffZero_caratheodoryExtremalOne_one (t₁ : ℂ) :
    taylorCoeffZero (caratheodoryExtremalOne t₁) 1 = 2 * t₁ := by
  rw [_root_.Complex.taylorCoeffZero_one, deriv_caratheodoryExtremalOne_zero]

/-- Second Taylor coefficient at `0` of `Complex.caratheodoryExtremalOne t₁`. -/
theorem taylorCoeffZero_caratheodoryExtremalOne_two (t₁ : ℂ) :
    taylorCoeffZero (caratheodoryExtremalOne t₁) 2 = 2 * t₁ ^ 2 := by
  rw [taylorCoeffZero_two, iteratedDeriv_two_caratheodoryExtremalOne_zero_div_two]

/-- Third Taylor coefficient at `0` of `Complex.caratheodoryExtremalOne t₁`. -/
theorem taylorCoeffZero_caratheodoryExtremalOne_three (t₁ : ℂ) :
    taylorCoeffZero (caratheodoryExtremalOne t₁) 3 = 2 * t₁ ^ 3 := by
  rw [taylorCoeffZero_three, iteratedDeriv_three_caratheodoryExtremalOne_zero_div_six]

/-- The real quadratic Carathéodory function `q_τ(z) = (1 - τ z + z²) / (1 - z²)` parameterized by
`τ : ℝ`. -/
noncomputable def caratheodoryRealQuad (τ : ℝ) (z : ℂ) : ℂ :=
  (1 - (τ : ℂ) * z + z ^ 2) / (1 - z ^ 2)

/-- Definitional formula for `Complex.caratheodoryRealQuad τ` as a function `ℂ → ℂ`. -/
theorem caratheodoryRealQuad_def (τ : ℝ) :
    caratheodoryRealQuad τ = fun z ↦ (1 - (τ : ℂ) * z + z ^ 2) / (1 - z ^ 2) := by
  rfl

/-- Pointwise evaluation formula for `Complex.caratheodoryRealQuad`. -/
@[simp, grind =]
theorem caratheodoryRealQuad_apply (τ : ℝ) (z : ℂ) :
    caratheodoryRealQuad τ z = (1 - (τ : ℂ) * z + z ^ 2) / (1 - z ^ 2) := by
  rfl

/-- Every real quadratic Carathéodory function takes the value `1` at `0`. -/
theorem caratheodoryRealQuad_zero (τ : ℝ) : caratheodoryRealQuad τ 0 = 1 := by
  simp

/-- Identification of `Complex.caratheodoryRealQuad τ` with the second-order extremal function
`caratheodoryExtremalTwo (-(τ : ℂ) / 2) 1`. -/
theorem caratheodoryRealQuad_eq_caratheodoryExtremalTwo (τ : ℝ) (z : ℂ) :
    caratheodoryRealQuad τ z = caratheodoryExtremalTwo (-(τ : ℂ) / 2) 1 z := by
  rw [caratheodoryRealQuad_apply, caratheodoryExtremalTwo_apply]
  have hconj : starRingEnd ℂ (-(τ : ℂ) / 2) = -(τ : ℂ) / 2 := by
    rw [map_div₀, map_neg, conj_ofReal, map_ofNat]
  rw [hconj]
  congr 1 <;> ring

/-- For every `τ ∈ [-2, 2]`, `Complex.caratheodoryRealQuad τ` belongs to the normalized
Carathéodory class $\mathcal{P}$. -/
theorem isNormalizedCaratheodory_caratheodoryRealQuad {τ : ℝ} (hτ : τ ∈ Set.Icc (-2 : ℝ) 2) :
    IsNormalizedCaratheodory (caratheodoryRealQuad τ) := by
  rcases hτ with ⟨hlo, hhi⟩
  rcases hlo.eq_or_lt with rfl | hlo'
  · refine isNormalizedCaratheodory_congr
      (isNormalizedCaratheodory_caratheodoryExtremalOne (t₁ := 1) (by simp)) fun z hz ↦ ?_
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1sub : 1 - z ≠ 0 := fun h0 ↦ by
      have hz_eq : z = 1 := by linear_combination -h0
      rw [hz_eq, norm_one] at hz1
      exact lt_irrefl 1 hz1
    have h1add : 1 + z ≠ 0 := fun h0 ↦ by
      have hz_eq : z = -1 := by linear_combination h0
      rw [hz_eq, norm_neg, norm_one] at hz1
      exact lt_irrefl 1 hz1
    have h1sq : 1 - z ^ 2 ≠ 0 := by
      rw [show 1 - z ^ 2 = (1 - z) * (1 + z) by ring]
      exact mul_ne_zero h1sub h1add
    rw [caratheodoryExtremalOne_apply, caratheodoryRealQuad_apply, one_mul]
    push_cast
    rw [div_eq_div_iff h1sub h1sq]
    ring
  · rcases hhi.eq_or_lt with rfl | hhi'
    · refine isNormalizedCaratheodory_congr
        (isNormalizedCaratheodory_caratheodoryExtremalOne (t₁ := -1) (by simp)) fun z hz ↦ ?_
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have h1sub : 1 - z ≠ 0 := fun h0 ↦ by
        have hz_eq : z = 1 := by linear_combination -h0
        rw [hz_eq, norm_one] at hz1
        exact lt_irrefl 1 hz1
      have h1add : 1 - (-1 : ℂ) * z ≠ 0 := fun h0 ↦ by
        have hz_eq : z = -1 := by linear_combination h0
        rw [hz_eq, norm_neg, norm_one] at hz1
        exact lt_irrefl 1 hz1
      have h1sq : 1 - z ^ 2 ≠ 0 := by
        rw [show 1 - z ^ 2 = (1 - z) * (1 - (-1 : ℂ) * z) by ring]
        exact mul_ne_zero h1sub h1add
      rw [caratheodoryExtremalOne_apply, caratheodoryRealQuad_apply]
      push_cast
      rw [div_eq_div_iff h1add h1sq]
      ring
    · rw [funext (caratheodoryRealQuad_eq_caratheodoryExtremalTwo τ)]
      refine isNormalizedCaratheodory_caratheodoryExtremalTwo ?_ (by simp)
      rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have habs : |τ| < 2 := abs_lt.mpr ⟨hlo', hhi'⟩
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2]
      linarith

/-- First Taylor coefficient at `0` of `Complex.caratheodoryRealQuad τ`. -/
theorem taylorCoeffZero_caratheodoryRealQuad_one (τ : ℝ) :
    taylorCoeffZero (caratheodoryRealQuad τ) 1 = -(τ : ℂ) := by
  rw [funext (caratheodoryRealQuad_eq_caratheodoryExtremalTwo τ),
    taylorCoeffZero_caratheodoryExtremalTwo_one]
  ring

/-- Second Taylor coefficient at `0` of `Complex.caratheodoryRealQuad τ`. -/
theorem taylorCoeffZero_caratheodoryRealQuad_two (τ : ℝ) :
    taylorCoeffZero (caratheodoryRealQuad τ) 2 = 2 := by
  rw [funext (caratheodoryRealQuad_eq_caratheodoryExtremalTwo τ),
    taylorCoeffZero_caratheodoryExtremalTwo_two]
  have hnorm : ‖-(τ : ℂ) / 2‖ ^ 2 = τ ^ 2 / 4 := by
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
    norm_num
  rw [hnorm]
  push_cast
  ring

/-- Third Taylor coefficient at `0` of `Complex.caratheodoryRealQuad τ`. -/
theorem taylorCoeffZero_caratheodoryRealQuad_three (τ : ℝ) :
    taylorCoeffZero (caratheodoryRealQuad τ) 3 = -(τ : ℂ) := by
  rw [funext (caratheodoryRealQuad_eq_caratheodoryExtremalTwo τ),
    taylorCoeffZero_caratheodoryExtremalTwo_three]
  have hnorm : ‖-(τ : ℂ) / 2‖ ^ 2 = τ ^ 2 / 4 := by
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
    norm_num
  have hconj : starRingEnd ℂ (-(τ : ℂ) / 2) = -(τ : ℂ) / 2 := by
    rw [map_div₀, map_neg, conj_ofReal, map_ofNat]
  rw [hnorm, hconj]
  push_cast
  ring

end ExtremalsAndRealQuad

/-! ### Third-order Libera–Złotkiewicz parameterization in `taylorCoeffZero` form -/

section LiberaZlotkiewicz

/-- **Third-order Libera–Złotkiewicz parameterization for nonnegative real `c₁`.** If `p` is a
normalized Carathéodory function with `taylorCoeffZero p 1 = (c : ℂ)` for some `c ≥ 0`, then
`c ≤ 2` and there exist `z, w ∈ Metric.closedBall (0 : ℂ) 1` parameterizing
`2 * taylorCoeffZero p 2` and `4 * taylorCoeffZero p 3`. -/
theorem IsNormalizedCaratheodory.exists_liberaZlotkiewicz_of_real_nonneg {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) {c : ℝ} (hc : 0 ≤ c)
    (hc₁ : taylorCoeffZero p 1 = (c : ℂ)) :
    c ≤ 2 ∧
      ∃ z ∈ Metric.closedBall (0 : ℂ) 1, ∃ w ∈ Metric.closedBall (0 : ℂ) 1,
        2 * taylorCoeffZero p 2 = (c : ℂ) ^ 2 + ((4 - c ^ 2 : ℝ) : ℂ) * z ∧
        4 * taylorCoeffZero p 3 =
          (c : ℂ) ^ 3 + 2 * ((4 - c ^ 2 : ℝ) : ℂ) * (c : ℂ) * z -
            (c : ℂ) * ((4 - c ^ 2 : ℝ) : ℂ) * z ^ 2 +
            2 * ((4 - c ^ 2 : ℝ) : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * w := by
  have hdp1 : deriv p 0 = (c : ℂ) := by
    rwa [← _root_.Complex.taylorCoeffZero_one]
  have hc_le : c ≤ 2 := by
    have hnorm : ‖taylorCoeffZero p 1‖ ≤ 2 := by
      rw [taylorCoeffZero_def]
      exact hp.norm_iteratedDeriv_zero_div_factorial_le le_rfl
    rwa [hc₁, Complex.norm_real, Real.norm_of_nonneg hc] at hnorm
  have him : (deriv p 0).im = 0 := by
    rw [hdp1, ofReal_im]
  obtain ⟨z, w, hz, hw, hp2, hp3⟩ := hp.exists_liberaZlotkiewicz_repr_of_im_zero him
  refine ⟨hc_le, z, mem_closedBall_zero_iff.mpr hz, w, mem_closedBall_zero_iff.mpr hw, ?_, ?_⟩
  · rw [taylorCoeffZero_two, hp2, hdp1]
    push_cast
    ring
  · rw [taylorCoeffZero_three, hp3, hdp1]
    push_cast
    ring

end LiberaZlotkiewicz

end Complex
