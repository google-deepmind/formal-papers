module

public import PaperLib.Analysis.UnivalentFunctions.FeketeSzego

import PaperLib.Analysis.UnivalentFunctions.CaratheodoryFourCoeff
import PaperLib.Analysis.UnivalentFunctions.QuadraticDiscMax
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Efraimidis Higher-Order Coefficient Bounds for the Schwarz Class

Establishes the fourth-order Schur coefficient parameterization on `Complex.IsSchwarzMap`,
Efraimidis's sharp third- and fourth-order Taylor coefficient inequalities (`|c₃| ≤ 1 - |c₁|² -
|c₂|² / (1 + |c₁|)` and `|c₄| ≤ 1 - |c₁|² - |c₂|²`) extending `FeketeSzego`'s first- and
second-coefficient bounds (`Complex.IsSchwarzMap.norm_taylorCoeffZero_one_le`,
`Complex.IsSchwarzMap.norm_taylorCoeffZero_two_le`), and simultaneous sharpness witnesses via the
monomials `z ↦ z ^ 3`, `z ↦ z ^ 4`, and the two-parameter Blaschke pair `Complex.blaschkePair`.

## Main declarations

- `Complex.IsSchwarzMap.exists_coeff_one_to_four_repr`: fourth-order Schur parameterization of
  `taylorCoeffZero ω 1..4` by parameters `t₁, t₂, t₃, t₄` in the closed unit disc.
- `Complex.IsSchwarzMap.norm_taylorCoeffZero_three_le`: Efraimidis's third-coefficient inequality
  `‖taylorCoeffZero ω 3‖ ≤ 1 - ‖taylorCoeffZero ω 1‖ ^ 2 - ‖taylorCoeffZero ω 2‖ ^ 2 /
  (1 + ‖taylorCoeffZero ω 1‖)`.
- `Complex.IsSchwarzMap.norm_taylorCoeffZero_four_le`: Efraimidis's fourth-coefficient inequality
  `‖taylorCoeffZero ω 4‖ ≤ 1 - ‖taylorCoeffZero ω 1‖ ^ 2 - ‖taylorCoeffZero ω 2‖ ^ 2`.
- `Complex.isSchwarzMap_cube`, `Complex.norm_taylorCoeffZero_three_cube`,
  `Complex.isSchwarzMap_pow_four`, `Complex.norm_taylorCoeffZero_four_pow_four`: monomial sharpness
  witnesses for orders three and four.
- `Complex.blaschkePair`, `Complex.isSchwarzMap_blaschkePair`,
  `Complex.taylorCoeffZero_blaschkePair_one_to_four`: finite Blaschke family simultaneously
  attaining equality in `norm_taylorCoeffZero_two_le`, `norm_taylorCoeffZero_three_le`, and
  `norm_taylorCoeffZero_four_le`.

## References

* Sanju Mandal, Partha Pratim Roy, Molla Basir Ahamed, *Sharp bounds for second Hankel
  determinant of logarithmic coefficients for certain classes of univalent functions*,
  arXiv:2305.12500 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Fourth-order Schur parameterization on `Complex.IsSchwarzMap` -/

section SchurParam

private lemma taylorCoeffZero_cayley_schwarz_of_norm {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    let p : ℂ → ℂ := fun z ↦ (1 + ω z) / (1 - ω z)
    IsNormalizedCaratheodory p ∧
      taylorCoeffZero p 1 = 2 * taylorCoeffZero ω 1 ∧
      taylorCoeffZero p 2 = 2 * taylorCoeffZero ω 2 + taylorCoeffZero ω 1 * taylorCoeffZero p 1 ∧
      taylorCoeffZero p 3 =
        2 * taylorCoeffZero ω 3 + taylorCoeffZero ω 1 * taylorCoeffZero p 2 +
          taylorCoeffZero ω 2 * taylorCoeffZero p 1 ∧
      taylorCoeffZero p 4 =
        2 * taylorCoeffZero ω 4 + taylorCoeffZero ω 1 * taylorCoeffZero p 3 +
          taylorCoeffZero ω 2 * taylorCoeffZero p 2 +
          taylorCoeffZero ω 3 * taylorCoeffZero p 1 := by
  intro p
  have hp : IsNormalizedCaratheodory p := isNormalizedCaratheodory_iff_exists_schwarz.mpr
    ⟨ω, hω.differentiableOn, hω.map_zero, fun _ hz ↦ hω.norm_le_norm hz, fun _ _ ↦ rfl⟩
  have hω_an : AnalyticAt ℂ ω 0 :=
    hω.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hp_an : AnalyticAt ℂ p 0 :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1.analyticAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hD_an : AnalyticAt ℂ (fun z ↦ 1 - ω z) 0 := analyticAt_const.sub hω_an
  have hN_an : AnalyticAt ℂ (fun z ↦ 1 + ω z) 0 := analyticAt_const.add hω_an
  have hD0 : (1 - ω 0 : ℂ) = 1 := by simp [hω.map_zero]
  have hev : (fun z ↦ (1 - ω z) * p z) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 1 + ω z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have hne : 1 - ω z ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω.mapsTo hz))).ne_zero
    simp only [p]
    exact mul_div_cancel₀ _ hne
  have hp0 : taylorCoeffZero p 0 = 1 := by
    simp [taylorCoeffZero_zero, (isNormalizedCaratheodory_iff.mp hp).2]
  have hD_eq : ∀ k : ℕ, 1 ≤ k → taylorCoeffZero (fun z ↦ 1 - ω z) k = -taylorCoeffZero ω k :=
    fun k hk ↦ by
      simp only [taylorCoeffZero_def, sub_eq_add_neg, iteratedDeriv_const_add hk,
        iteratedDeriv_fun_neg]
      ring
  have hN_eq : ∀ n : ℕ, 1 ≤ n → taylorCoeffZero (fun z ↦ 1 + ω z) n = taylorCoeffZero ω n :=
    fun n hn ↦ by simp only [taylorCoeffZero_def, iteratedDeriv_const_add hn]
  have hrec : ∀ n : ℕ, 1 ≤ n →
      taylorCoeffZero p n =
        taylorCoeffZero ω n +
          ∑ k ∈ Finset.Ico 1 (n + 1), taylorCoeffZero ω k * taylorCoeffZero p (n - k) := by
    intro n hn
    have hr := taylorCoeffZero_eq_sub_sum_of_mul_eventuallyEq hD_an hp_an hD0 hev n
    rw [hN_eq n hn] at hr
    rw [hr, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hD_eq k (Finset.mem_Ico.mp hk).1, neg_mul, neg_neg]
  refine ⟨hp, ?_, ?_, ?_, ?_⟩
  · have h1 := hrec 1 le_rfl
    rw [show Finset.Ico 1 (1 + 1) = {1} by decide, Finset.sum_singleton] at h1
    simp only [Nat.sub_self, hp0, mul_one] at h1
    rw [h1]; ring
  · have h2 := hrec 2 (by decide)
    rw [show Finset.Ico 1 (2 + 1) = {1, 2} by decide, Finset.sum_pair (by decide)] at h2
    simp only [show (2 - 1 : ℕ) = 1 by rfl, Nat.sub_self, hp0, mul_one] at h2
    rw [h2]; ring
  · have h3 := hrec 3 (by decide)
    rw [show Finset.Ico 1 (3 + 1) = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h3
    simp only [show (3 - 1 : ℕ) = 2 by rfl, show (3 - 2 : ℕ) = 1 by rfl, Nat.sub_self, hp0,
      mul_one] at h3
    rw [h3]; ring
  · have h4 := hrec 4 (by decide)
    rw [show Finset.Ico 1 (4 + 1) = {1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)] at h4
    simp only [show (4 - 1 : ℕ) = 3 by rfl, show (4 - 2 : ℕ) = 2 by rfl,
      show (4 - 3 : ℕ) = 1 by rfl, Nat.sub_self, hp0, mul_one] at h4
    rw [h4]; ring

/-- **Fourth-order Schur coefficient parameterization on `Complex.IsSchwarzMap`.**
For every Schwarz map `ω`, writing `cₖ := taylorCoeffZero ω k = ω⁽ᵏ⁾(0) / k!`, there exist
`t₁, t₂, t₃, t₄ : ℂ` with `‖tₖ‖ ≤ 1` (`k = 1, 2, 3, 4`) expressing `c₁, c₂, c₃, c₄` explicitly.
-/
theorem IsSchwarzMap.exists_coeff_one_to_four_repr {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    ∃ t₁ t₂ t₃ t₄ : ℂ,
      ‖t₁‖ ≤ 1 ∧ ‖t₂‖ ≤ 1 ∧ ‖t₃‖ ≤ 1 ∧ ‖t₄‖ ≤ 1 ∧
      taylorCoeffZero ω 1 = t₁ ∧
      taylorCoeffZero ω 2 = ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ ∧
      taylorCoeffZero ω 3 =
        ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃ -
          starRingEnd ℂ t₁ * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ ^ 2 ∧
      taylorCoeffZero ω 4 =
        ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) *
          (((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₃‖ ^ 2 : ℝ) : ℂ) * t₄ -
            starRingEnd ℂ t₂ * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃ ^ 2 -
            2 * starRingEnd ℂ t₁ * t₂ * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃ +
            starRingEnd ℂ t₁ ^ 2 * t₂ ^ 3) := by
  obtain ⟨hp, hp1, hp2, hp3, hp4⟩ := taylorCoeffZero_cayley_schwarz_of_norm hω
  obtain ⟨t₁, t₂, t₃, t₄, ht₁, ht₂, ht₃, ht₄, hr1, hr2, hr3, hr4⟩ :=
    hp.exists_coeff_one_to_four_repr
  have hc1 : taylorCoeffZero ω 1 = t₁ := by linear_combination (hp1.symm.trans hr1) / 2
  have hc2 : taylorCoeffZero ω 2 = ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ := by
    rw [hp1, hc1] at hp2
    linear_combination (hp2.symm.trans hr2) / 2
  have hc3 : taylorCoeffZero ω 3 =
      ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃ -
        starRingEnd ℂ t₁ * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ ^ 2 := by
    rw [hp1, hc1, hc2] at hp3
    rw [hr2] at hp3
    linear_combination (hp3.symm.trans hr3) / 2
  have hreal1 : ((‖t₁‖ ^ 2 : ℝ) : ℂ) = t₁ * starRingEnd ℂ t₁ := by
    push_cast; rw [mul_comm, conj_mul']
  have hc4 : taylorCoeffZero ω 4 =
      ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) *
        (((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₃‖ ^ 2 : ℝ) : ℂ) * t₄ -
          starRingEnd ℂ t₂ * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃ ^ 2 -
          2 * starRingEnd ℂ t₁ * t₂ * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃ +
          starRingEnd ℂ t₁ ^ 2 * t₂ ^ 3) := by
    rw [hp1, hc1, hc2, hc3] at hp4
    rw [hr2, hr3] at hp4
    have h4' := hp4.symm.trans hr4
    have hdiff : ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) = 1 - t₁ * starRingEnd ℂ t₁ := by
      push_cast; rw [mul_comm, conj_mul']
    have hdiff2 : ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) = 1 - t₂ * starRingEnd ℂ t₂ := by
      push_cast; rw [mul_comm, conj_mul']
    have hdiff3 : ((1 - ‖t₃‖ ^ 2 : ℝ) : ℂ) = 1 - t₃ * starRingEnd ℂ t₃ := by
      push_cast; rw [mul_comm, conj_mul']
    rw [hreal1] at h4'
    rw [hdiff, hdiff2, hdiff3] at h4' ⊢
    linear_combination h4' / 2
  exact ⟨t₁, t₂, t₃, t₄, ht₁, ht₂, ht₃, ht₄, hc1, hc2, hc3, hc4⟩

end SchurParam

/-! ### Efraimidis third- and fourth-coefficient bounds -/

section EfraimidisBounds

private lemma norm_ofReal_one_sub_sq {r : ℝ} (hr : r ≤ 1) (hr0 : 0 ≤ r) :
    ‖((1 - r ^ 2 : ℝ) : ℂ)‖ = 1 - r ^ 2 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]

/-- **Efraimidis's third-coefficient inequality on `Complex.IsSchwarzMap`.**
For every Schwarz map `ω`,
`‖taylorCoeffZero ω 3‖ ≤ 1 - ‖taylorCoeffZero ω 1‖ ^ 2 -`
`‖taylorCoeffZero ω 2‖ ^ 2 / (1 + ‖taylorCoeffZero ω 1‖)`. -/
theorem IsSchwarzMap.norm_taylorCoeffZero_three_le {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    ‖taylorCoeffZero ω 3‖ ≤
      1 - ‖taylorCoeffZero ω 1‖ ^ 2 -
        ‖taylorCoeffZero ω 2‖ ^ 2 / (1 + ‖taylorCoeffZero ω 1‖) := by
  obtain ⟨t₁, t₂, t₃, _, ht₁, ht₂, ht₃, _, hc1, hc2, hc3, _⟩ :=
    hω.exists_coeff_one_to_four_repr
  set x : ℝ := ‖t₁‖
  set y : ℝ := ‖t₂‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hy0 : 0 ≤ y := norm_nonneg _
  have hp0 : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hp1 : 0 ≤ 1 - y ^ 2 := by nlinarith
  rw [hc1, hc2]
  rcases ht₁.eq_or_lt with hx1 | hx_lt
  · have h1x : ((1 - x ^ 2 : ℝ) : ℂ) = 0 := by simp [x, hx1]
    rw [hc3, h1x]
    simp [x, hx1]
  · have hpx_pos : 0 < 1 - x ^ 2 := by nlinarith
    have h1px_pos : 0 < 1 + x := by linarith
    have hc2_norm : ‖((1 - x ^ 2 : ℝ) : ℂ) * t₂‖ = (1 - x ^ 2) * y := by
      rw [norm_mul, norm_ofReal_one_sub_sq ht₁ hx0]
    have hc3_le : ‖taylorCoeffZero ω 3‖ ≤
        (1 - x ^ 2) * (1 - y ^ 2) + x * (1 - x ^ 2) * y ^ 2 := by
      rw [hc3]
      calc ‖((1 - x ^ 2 : ℝ) : ℂ) * ((1 - y ^ 2 : ℝ) : ℂ) * t₃ -
              starRingEnd ℂ t₁ * ((1 - x ^ 2 : ℝ) : ℂ) * t₂ ^ 2‖
          ≤ ‖((1 - x ^ 2 : ℝ) : ℂ) * ((1 - y ^ 2 : ℝ) : ℂ) * t₃‖ +
              ‖starRingEnd ℂ t₁ * ((1 - x ^ 2 : ℝ) : ℂ) * t₂ ^ 2‖ := norm_sub_le _ _
        _ = (1 - x ^ 2) * (1 - y ^ 2) * ‖t₃‖ + x * (1 - x ^ 2) * y ^ 2 := by
            simp only [norm_mul, norm_pow, Complex.norm_conj, norm_ofReal_one_sub_sq ht₁ hx0,
              norm_ofReal_one_sub_sq ht₂ hy0, x, y]
        _ ≤ (1 - x ^ 2) * (1 - y ^ 2) * 1 + x * (1 - x ^ 2) * y ^ 2 := by
            gcongr
        _ = (1 - x ^ 2) * (1 - y ^ 2) + x * (1 - x ^ 2) * y ^ 2 := by ring
    rw [hc2_norm]
    have hid :
        (1 - x ^ 2) * (1 - y ^ 2) + x * (1 - x ^ 2) * y ^ 2 =
          1 - x ^ 2 - ((1 - x ^ 2) * y) ^ 2 / (1 + x) := by
      have h1x_ne : 1 + x ≠ 0 := h1px_pos.ne'
      field_simp [h1x_ne]
      ring
    linarith

private lemma one_sub_sq_mul_choiKimSugawaY_le {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) :
    (1 - y ^ 2) * choiKimSugawaY (-(x ^ 2 * y ^ 3 / (1 - y ^ 2))) (2 * x * y) y ≤
      1 - y ^ 2 + x ^ 2 * y ^ 2 := by
  set A : ℝ := -(x ^ 2 * y ^ 3 / (1 - y ^ 2))
  set B : ℝ := 2 * x * y
  set C : ℝ := y
  have h1y_pos : 0 < 1 - y ^ 2 := by nlinarith
  have h1y_ne : 1 - y ^ 2 ≠ 0 := h1y_pos.ne'
  have hA_neg : A < 0 := by
    dsimp only [A]
    exact neg_lt_zero.mpr (div_pos (mul_pos (sq_pos_of_pos hx0) (pow_pos hy0 3)) h1y_pos)
  have hAC : A * C < 0 := mul_neg_of_neg_of_pos hA_neg hy0
  have hA_abs : |A| = x ^ 2 * y ^ 3 / (1 - y ^ 2) := by
    dsimp only [A]
    rw [abs_neg, abs_of_pos (div_pos (mul_pos (sq_pos_of_pos hx0) (pow_pos hy0 3)) h1y_pos)]
  have hB_abs : |B| = 2 * x * y := abs_of_pos (by positivity)
  have hC_abs : |C| = y := abs_of_pos hy0
  have hBsq_eq : B ^ 2 = -4 * A * C * (C ^ (-2 : ℤ) - 1) := by
    have hpow : C ^ (-2 : ℤ) = 1 / y ^ 2 := by simp [C, zpow_neg, zpow_ofNat, one_div]
    have h1 : A * C = -(x ^ 2 * y ^ 4) / (1 - y ^ 2) := by dsimp [A, C]; ring
    have hy2_ne : y ^ 2 ≠ 0 := pow_ne_zero 2 hy0.ne'
    dsimp only [B]
    rw [show -4 * A * C = -4 * (A * C) by ring, hpow, h1]
    calc (2 * x * y) ^ 2 = 4 * x ^ 2 * y ^ 2 := by ring
      _ = 4 * (x ^ 2 * y ^ 4 / (1 - y ^ 2)) * ((1 - y ^ 2) / y ^ 2) := by
          field_simp [h1y_ne, hy2_ne]
      _ = -4 * (-(x ^ 2 * y ^ 4) / (1 - y ^ 2)) * (1 / y ^ 2 - 1) := by
          rw [show (1 : ℝ) / y ^ 2 - 1 = (1 - y ^ 2) / y ^ 2 by rw [sub_div, div_self hy2_ne]]
          ring
  by_cases hxy : |B| < 2 * (1 - |C|)
  · rw [choiKimSugawaY_of_mul_neg_of_first hAC (le_of_eq hBsq_eq.symm) hxy]
    rw [hA_abs, hC_abs]
    have hden : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.ne'
    have hfour : (4 : ℝ) ≠ 0 := by norm_num
    have hid :
        (1 - y ^ 2) * (1 - x ^ 2 * y ^ 3 / (1 - y ^ 2) + B ^ 2 / (4 * (1 - y))) =
          1 - y ^ 2 + x ^ 2 * y ^ 2 := by
      have hB2 : B ^ 2 / (4 * (1 - y)) = x ^ 2 * y ^ 2 / (1 - y) := by
        dsimp only [B]
        rw [show (2 * x * y) ^ 2 = 4 * (x ^ 2 * y ^ 2) by ring, mul_div_mul_left _ _ hfour]
      have hterm : (1 - y ^ 2) * (x ^ 2 * y ^ 2 / (1 - y)) = (1 + y) * (x ^ 2 * y ^ 2) := by
        rw [show 1 - y ^ 2 = (1 + y) * (1 - y) by ring,
          show (1 + y) * (1 - y) * (x ^ 2 * y ^ 2 / (1 - y)) =
            (1 + y) * (x ^ 2 * y ^ 2) * ((1 - y) / (1 - y)) by ring,
          div_self hden, mul_one]
      rw [hB2, mul_add, mul_sub, mul_one, mul_div_cancel₀ _ h1y_ne, hterm]
      ring
    linarith
  · have hnot2 : ¬ B ^ 2 < min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C ^ (-2 : ℤ) - 1)) := by
      rw [← hBsq_eq]
      exact not_lt_of_ge (min_le_right _ _)
    rw [choiKimSugawaY_of_mul_neg_of_otherwise hAC (fun h ↦ hxy h.2) (not_lt.mp hnot2)]
    have hxy_ge : 1 - y ≤ x * y := by
      rw [hB_abs, hC_abs] at hxy
      linarith
    have hsub1 : |A * B| < |C| * (|B| + 4 * |A|) := by
      rw [abs_mul, hA_abs, hB_abs, hC_abs]
      have hdiff :
          y * (2 * x * y + 4 * (x ^ 2 * y ^ 3 / (1 - y ^ 2))) -
              x ^ 2 * y ^ 3 / (1 - y ^ 2) * (2 * x * y) =
            2 * x * y ^ 2 + 2 * x ^ 2 * y ^ 4 * (2 - x) / (1 - y ^ 2) := by
        field_simp [h1y_ne]
        ring
      have hpos : 0 < 2 * x * y ^ 2 + 2 * x ^ 2 * y ^ 4 * (2 - x) / (1 - y ^ 2) := by
        have h2x : 0 < 2 - x := by linarith
        positivity
      linarith
    have hnot_first : ¬ |C| * (|B| + 4 * |A|) ≤ |A * B| := not_le_of_gt hsub1
    by_cases hsub2 : |A * B| ≤ |C| * (|B| - 4 * |A|)
    · have hprod_le : 1 ≤ y * (1 + x) := by linarith
      have hyx_eq : y * (1 + x) = 1 := by
        rw [abs_mul, hA_abs, hB_abs, hC_abs] at hsub2
        have hdiff :
            (1 - y ^ 2) * (y * (2 * x * y - 4 * (x ^ 2 * y ^ 3 / (1 - y ^ 2))) -
                x ^ 2 * y ^ 3 / (1 - y ^ 2) * (2 * x * y)) =
              2 * x * y ^ 2 * (1 - y * (1 + x)) * (1 + y * (1 + x)) := by
          field_simp [h1y_ne]
          ring
        have hnonneg : 0 ≤ (1 - y ^ 2) * (y * (2 * x * y - 4 * (x ^ 2 * y ^ 3 / (1 - y ^ 2))) -
            x ^ 2 * y ^ 2 * y / (1 - y ^ 2) * (2 * x * y)) := by
          have hs : 0 ≤ y * (2 * x * y - 4 * (x ^ 2 * y ^ 3 / (1 - y ^ 2))) -
              x ^ 2 * y ^ 3 / (1 - y ^ 2) * (2 * x * y) := sub_nonneg.mpr hsub2
          calc 0 ≤ (1 - y ^ 2) * (y * (2 * x * y - 4 * (x ^ 2 * y ^ 3 / (1 - y ^ 2))) -
              x ^ 2 * y ^ 3 / (1 - y ^ 2) * (2 * x * y)) := mul_nonneg h1y_pos.le hs
            _ = _ := by ring
        rw [show x ^ 2 * y ^ 2 * y = x ^ 2 * y ^ 3 by ring] at hnonneg
        rw [hdiff] at hnonneg
        have hpos_fac : 0 < 2 * x * y ^ 2 * (1 + y * (1 + x)) := by positivity
        have hle0 : 1 - y * (1 + x) ≤ 0 := by linarith
        have hge0 : 0 ≤ 1 - y * (1 + x) := by
          nlinarith [mul_le_mul_of_nonneg_left (sub_nonneg.mpr hprod_le) hpos_fac.le]
        linarith
      rw [choiKimSugawaR_of_le_second hAC hsub2, hA_abs, hB_abs, hC_abs]
      have hxy_eq : x * y = 1 - y := by linarith
      have hid :
          (1 - y ^ 2) * (-(x ^ 2 * y ^ 3 / (1 - y ^ 2)) + 2 * x * y + y) =
            1 - y ^ 2 + x ^ 2 * y ^ 2 := by
        rw [mul_add, mul_add, mul_neg, mul_div_cancel₀ _ h1y_ne]
        calc -(x ^ 2 * y ^ 3) + (1 - y ^ 2) * (2 * x * y) + (1 - y ^ 2) * y
            = -(x * y) ^ 2 * y + (1 - y ^ 2) * (2 * (x * y) + y) := by ring
          _ = -(1 - y) ^ 2 * y + (1 - y ^ 2) * (2 * (1 - y) + y) := by rw [hxy_eq]
          _ = 1 - y ^ 2 + (1 - y) ^ 2 := by ring
          _ = 1 - y ^ 2 + (x * y) ^ 2 := by rw [hxy_eq]
          _ = 1 - y ^ 2 + x ^ 2 * y ^ 2 := by ring
      linarith
    · rw [choiKimSugawaR_of_otherwise hsub1 (not_le.mp hsub2), hA_abs, hC_abs]
      have hy_sq_ne : y ^ 2 ≠ 0 := pow_ne_zero 2 hy0.ne'
      have hrad : 1 - B ^ 2 / (4 * A * C) = (1 / y) ^ 2 := by
        have hfac : 4 * A * C = -4 * x ^ 2 * y ^ 4 / (1 - y ^ 2) := by dsimp [A, C]; ring
        have hdiv : B ^ 2 / (4 * A * C) = -(1 - y ^ 2) / y ^ 2 := by
          dsimp only [B]
          rw [hfac, div_div_eq_mul_div,
            show (2 * x * y) ^ 2 * (1 - y ^ 2) = (-(1 - y ^ 2)) * (-4 * x ^ 2 * y ^ 2) by ring,
            show (-4 * x ^ 2 * y ^ 4 : ℝ) = y ^ 2 * (-4 * x ^ 2 * y ^ 2) by ring,
            mul_div_mul_right _ _ (by positivity)]
        rw [hdiv, neg_div, sub_neg_eq_add, one_add_div hy_sq_ne, add_sub_cancel, div_pow, one_pow]
      rw [hrad, Real.sqrt_sq (by positivity)]
      have hid :
          (1 - y ^ 2) * ((x ^ 2 * y ^ 3 / (1 - y ^ 2) + y) * (1 / y)) =
            1 - y ^ 2 + x ^ 2 * y ^ 2 := by
        have hinner : (1 - y ^ 2) * (x ^ 2 * y ^ 3 / (1 - y ^ 2) + y) =
            (x ^ 2 * y ^ 2 + (1 - y ^ 2)) * y := by
          rw [mul_add, mul_div_cancel₀ _ h1y_ne]
          ring
        rw [← mul_assoc, hinner, mul_one_div, mul_div_cancel_right₀ _ hy0.ne']
        ring
      linarith

/-- **Efraimidis's fourth-coefficient inequality on `Complex.IsSchwarzMap`.**
For every Schwarz map `ω`,
`‖taylorCoeffZero ω 4‖ ≤ 1 - ‖taylorCoeffZero ω 1‖ ^ 2 - ‖taylorCoeffZero ω 2‖ ^ 2`. -/
theorem IsSchwarzMap.norm_taylorCoeffZero_four_le {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    ‖taylorCoeffZero ω 4‖ ≤
      1 - ‖taylorCoeffZero ω 1‖ ^ 2 - ‖taylorCoeffZero ω 2‖ ^ 2 := by
  obtain ⟨t₁, t₂, t₃, t₄, ht₁, ht₂, ht₃, ht₄, hc1, hc2, _, hc4⟩ :=
    hω.exists_coeff_one_to_four_repr
  set x : ℝ := ‖t₁‖
  set y : ℝ := ‖t₂‖
  set u : ℝ := ‖t₃‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hy0 : 0 ≤ y := norm_nonneg _
  have hu0 : 0 ≤ u := norm_nonneg _
  have hp0 : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hp1 : 0 ≤ 1 - y ^ 2 := by nlinarith
  have hp2 : 0 ≤ 1 - u ^ 2 := by nlinarith
  rw [hc1, hc2]
  rcases ht₁.eq_or_lt with hx1 | hx_lt
  · have h1x : ((1 - x ^ 2 : ℝ) : ℂ) = 0 := by simp [x, hx1]
    rw [hc4, h1x]
    simp [x, hx1]
  · have hc2_norm : ‖((1 - x ^ 2 : ℝ) : ℂ) * t₂‖ = (1 - x ^ 2) * y := by
      rw [norm_mul, norm_ofReal_one_sub_sq ht₁ hx0]
    rw [hc2_norm]
    have hinner :
        ‖((1 - y ^ 2 : ℝ) : ℂ) * ((1 - u ^ 2 : ℝ) : ℂ) * t₄ -
            starRingEnd ℂ t₂ * ((1 - y ^ 2 : ℝ) : ℂ) * t₃ ^ 2 -
            2 * starRingEnd ℂ t₁ * t₂ * ((1 - y ^ 2 : ℝ) : ℂ) * t₃ +
            starRingEnd ℂ t₁ ^ 2 * t₂ ^ 3‖ ≤ 1 - (1 - x ^ 2) * y ^ 2 := by
      set Q : ℂ :=
        -(starRingEnd ℂ t₂ * ((1 - y ^ 2 : ℝ) : ℂ) * t₃ ^ 2 +
            2 * starRingEnd ℂ t₁ * t₂ * ((1 - y ^ 2 : ℝ) : ℂ) * t₃) +
          starRingEnd ℂ t₁ ^ 2 * t₂ ^ 3
      have htri :
          ‖((1 - y ^ 2 : ℝ) : ℂ) * ((1 - u ^ 2 : ℝ) : ℂ) * t₄ -
              starRingEnd ℂ t₂ * ((1 - y ^ 2 : ℝ) : ℂ) * t₃ ^ 2 -
              2 * starRingEnd ℂ t₁ * t₂ * ((1 - y ^ 2 : ℝ) : ℂ) * t₃ +
              starRingEnd ℂ t₁ ^ 2 * t₂ ^ 3‖ ≤
            (1 - y ^ 2) * (1 - u ^ 2) + ‖Q‖ := by
        have heq :
            ((1 - y ^ 2 : ℝ) : ℂ) * ((1 - u ^ 2 : ℝ) : ℂ) * t₄ -
                starRingEnd ℂ t₂ * ((1 - y ^ 2 : ℝ) : ℂ) * t₃ ^ 2 -
                2 * starRingEnd ℂ t₁ * t₂ * ((1 - y ^ 2 : ℝ) : ℂ) * t₃ +
                starRingEnd ℂ t₁ ^ 2 * t₂ ^ 3 =
              ((1 - y ^ 2 : ℝ) : ℂ) * ((1 - u ^ 2 : ℝ) : ℂ) * t₄ + Q := by
          dsimp only [Q]; ring
        rw [heq]
        calc ‖((1 - y ^ 2 : ℝ) : ℂ) * ((1 - u ^ 2 : ℝ) : ℂ) * t₄ + Q‖
            ≤ ‖((1 - y ^ 2 : ℝ) : ℂ) * ((1 - u ^ 2 : ℝ) : ℂ) * t₄‖ + ‖Q‖ := norm_add_le _ _
          _ = (1 - y ^ 2) * (1 - u ^ 2) * ‖t₄‖ + ‖Q‖ := by
              simp only [norm_mul, norm_ofReal_one_sub_sq ht₂ hy0,
                norm_ofReal_one_sub_sq ht₃ hu0]
          _ ≤ (1 - y ^ 2) * (1 - u ^ 2) * 1 + ‖Q‖ := by gcongr
          _ = (1 - y ^ 2) * (1 - u ^ 2) + ‖Q‖ := by ring
      refine htri.trans ?_
      rcases hy0.eq_or_lt with hy_eq0 | hy_pos
      · have ht2_zero : t₂ = 0 := norm_eq_zero.mp hy_eq0.symm
        have hQ0 : Q = 0 := by simp [Q, ht2_zero]
        rw [hQ0, norm_zero, add_zero, ← hy_eq0]
        nlinarith [sq_nonneg u]
      · rcases ht₂.eq_or_lt with hy_eq1 | hy_lt1
        · have h1y0 : ((1 - y ^ 2 : ℝ) : ℂ) = 0 := by simp [y, hy_eq1]
          have hQ_eq : Q = starRingEnd ℂ t₁ ^ 2 * t₂ ^ 3 := by simp [Q, h1y0]
          rw [hQ_eq, norm_mul, norm_pow, norm_pow, Complex.norm_conj,
            show ‖t₁‖ = x from rfl, show ‖t₂‖ = y from rfl, hy_eq1]
          nlinarith
        · rcases hx0.eq_or_lt with hx_eq0 | hx_pos
          · have ht1_zero : t₁ = 0 := norm_eq_zero.mp hx_eq0.symm
            have hQ_eq : Q = -(starRingEnd ℂ t₂ * ((1 - y ^ 2 : ℝ) : ℂ) * t₃ ^ 2) := by
              simp [Q, ht1_zero]
            rw [hQ_eq, norm_neg, norm_mul, norm_mul, norm_pow, Complex.norm_conj,
              norm_ofReal_one_sub_sq ht₂ hy0, show ‖t₂‖ = y from rfl, show ‖t₃‖ = u from rfl,
              ← hx_eq0]
            have hrem : 0 ≤ (1 - y ^ 2) * (1 - y) * u ^ 2 :=
              mul_nonneg (mul_nonneg hp1 (sub_nonneg.mpr hy_lt1.le)) (sq_nonneg u)
            linarith
          · have h1y_pos : 0 < 1 - y ^ 2 := by nlinarith
            have h1y_ne : 1 - y ^ 2 ≠ 0 := h1y_pos.ne'
            set α : ℂ := t₁ / (x : ℂ)
            set β : ℂ := t₂ / (y : ℂ)
            have hα_norm : ‖α‖ = 1 := by
              simp [α, Complex.norm_real, x, hx_pos.ne']
            have hβ_norm : ‖β‖ = 1 := by
              simp [β, Complex.norm_real, y, hy_pos.ne']
            have ht1_eq : t₁ = (x : ℂ) * α := by
              dsimp only [α]
              field_simp [Complex.ofReal_ne_zero.mpr hx_pos.ne']
            have ht2_eq : t₂ = (y : ℂ) * β := by
              dsimp only [β]
              field_simp [Complex.ofReal_ne_zero.mpr hy_pos.ne']
            have hβ_conj_mul : starRingEnd ℂ β * β = 1 := by
              rw [conj_mul', hβ_norm]; norm_num
            have hα_conj_norm : ‖starRingEnd ℂ α‖ = 1 := by simp [hα_norm]
            set z : ℂ := t₃ * α * (starRingEnd ℂ β) ^ 2
            have hz_mem : z ∈ closedBall (0 : ℂ) 1 := by
              rw [mem_closedBall_zero_iff, norm_mul, norm_mul, norm_pow, hα_norm,
                Complex.norm_conj, hβ_norm, one_pow, mul_one, mul_one]
              exact ht₃
            have hQ_rot :
                Q = ((1 - y ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ α ^ 2 * β ^ 3) *
                  (-((-(x ^ 2 * y ^ 3 / (1 - y ^ 2)) : ℝ) : ℂ) -
                    ((2 * x * y : ℝ) : ℂ) * z - (y : ℂ) * z ^ 2) := by
              have hz_inv : t₃ = z * β ^ 2 * starRingEnd ℂ α := by
                dsimp only [z]
                have hα_mul : α * starRingEnd ℂ α = 1 := by
                  rw [mul_conj', hα_norm]; norm_num
                calc t₃ = t₃ * (α * starRingEnd ℂ α) * (starRingEnd ℂ β * β) ^ 2 := by
                      rw [hα_mul, hβ_conj_mul]; ring
                  _ = _ := by ring
              have ht1c : starRingEnd ℂ t₁ = (x : ℂ) * starRingEnd ℂ α := by
                rw [ht1_eq, map_mul, Complex.conj_ofReal]
              have ht2c : starRingEnd ℂ t₂ = (y : ℂ) * starRingEnd ℂ β := by
                rw [ht2_eq, map_mul, Complex.conj_ofReal]
              dsimp only [Q]
              rw [ht1c, ht2c, ht2_eq, hz_inv]
              have hc1y : ((1 - y ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1y_ne
              calc -(y * starRingEnd ℂ β * ((1 - y ^ 2 : ℝ) : ℂ) *
                      (z * β ^ 2 * starRingEnd ℂ α) ^ 2 +
                    2 * ((x : ℂ) * starRingEnd ℂ α) * ((y : ℂ) * β) *
                      ((1 - y ^ 2 : ℝ) : ℂ) * (z * β ^ 2 * starRingEnd ℂ α)) +
                    ((x : ℂ) * starRingEnd ℂ α) ^ 2 * ((y : ℂ) * β) ^ 3
                  = ((1 - y ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ α ^ 2 * β ^ 3) *
                      (x ^ 2 * y ^ 3 / ((1 - y ^ 2 : ℝ) : ℂ) -
                        2 * x * y * z - y * (starRingEnd ℂ β * β) * z ^ 2) := by
                    field_simp [hc1y]; ring
                _ = _ := by rw [hβ_conj_mul]; push_cast; ring
            have hQ_norm :
                ‖Q‖ = (1 - y ^ 2) *
                  ‖((-(x ^ 2 * y ^ 3 / (1 - y ^ 2)) : ℝ) : ℂ) +
                    ((2 * x * y : ℝ) : ℂ) * z + (y : ℂ) * z ^ 2‖ := by
              simp only [hQ_rot, norm_mul, norm_pow, norm_ofReal_one_sub_sq ht₂ hy0,
                hα_conj_norm, hβ_norm, one_pow, mul_one]
              rw [show -((-(x ^ 2 * y ^ 3 / (1 - y ^ 2)) : ℝ) : ℂ) - ((2 * x * y : ℝ) : ℂ) * z -
                    (y : ℂ) * z ^ 2 =
                  -(((-(x ^ 2 * y ^ 3 / (1 - y ^ 2)) : ℝ) : ℂ) +
                    ((2 * x * y : ℝ) : ℂ) * z + (y : ℂ) * z ^ 2) by ring, norm_neg]
            have hz_norm : ‖z‖ = u := by
              simp only [z, norm_mul, norm_pow, hα_norm, Complex.norm_conj, hβ_norm, one_pow,
                mul_one, u]
            have hcks := norm_quad_add_one_sub_norm_sq_le_choiKimSugawaY
              (-(x ^ 2 * y ^ 3 / (1 - y ^ 2))) (2 * x * y) y hz_mem
            have hcks_le := one_sub_sq_mul_choiKimSugawaY_le hx_pos hx_lt hy_pos hy_lt1
            rw [hQ_norm, ← hz_norm]
            have hcalc : (1 - y ^ 2) * (1 - ‖z‖ ^ 2) +
                (1 - y ^ 2) *
                  ‖((-(x ^ 2 * y ^ 3 / (1 - y ^ 2)) : ℝ) : ℂ) +
                    ((2 * x * y : ℝ) : ℂ) * z + (y : ℂ) * z ^ 2‖ =
                (1 - y ^ 2) *
                  (‖((-(x ^ 2 * y ^ 3 / (1 - y ^ 2)) : ℝ) : ℂ) +
                    ((2 * x * y : ℝ) : ℂ) * z + (y : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2) := by ring
            rw [hcalc]
            calc (1 - y ^ 2) *
                  (‖((-(x ^ 2 * y ^ 3 / (1 - y ^ 2)) : ℝ) : ℂ) +
                    ((2 * x * y : ℝ) : ℂ) * z + (y : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2)
                ≤ (1 - y ^ 2) *
                    choiKimSugawaY (-(x ^ 2 * y ^ 3 / (1 - y ^ 2))) (2 * x * y) y :=
                  mul_le_mul_of_nonneg_left hcks h1y_pos.le
              _ ≤ 1 - y ^ 2 + x ^ 2 * y ^ 2 := hcks_le
              _ = 1 - (1 - x ^ 2) * y ^ 2 := by ring
    rw [hc4, norm_mul, norm_ofReal_one_sub_sq ht₁ hx0]
    have hmul : (1 - x ^ 2) *
        ‖((1 - y ^ 2 : ℝ) : ℂ) * ((1 - u ^ 2 : ℝ) : ℂ) * t₄ -
            starRingEnd ℂ t₂ * ((1 - y ^ 2 : ℝ) : ℂ) * t₃ ^ 2 -
            2 * starRingEnd ℂ t₁ * t₂ * ((1 - y ^ 2 : ℝ) : ℂ) * t₃ +
            starRingEnd ℂ t₁ ^ 2 * t₂ ^ 3‖ ≤
        (1 - x ^ 2) * (1 - (1 - x ^ 2) * y ^ 2) :=
      mul_le_mul_of_nonneg_left hinner hp0
    linarith [show (1 - x ^ 2) * (1 - (1 - x ^ 2) * y ^ 2) =
      1 - x ^ 2 - ((1 - x ^ 2) * y) ^ 2 by ring]

end EfraimidisBounds

/-! ### Sharpness witnesses -/

section SharpnessWitnesses

/-- The cubic monomial `z ↦ z ^ 3` belongs to `Complex.IsSchwarzMap`. -/
theorem isSchwarzMap_cube : IsSchwarzMap (fun z : ℂ ↦ z ^ 3) := by
  rw [isSchwarzMap_iff]
  refine ⟨differentiableOn_id.pow 3, fun z hz ↦ ?_, by simp⟩
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) hz (by decide)

/-- The third Taylor coefficient of `z ↦ z ^ 3` has norm `1`, attaining equality in
`Complex.IsSchwarzMap.norm_taylorCoeffZero_three_le`. -/
theorem norm_taylorCoeffZero_three_cube :
    ‖taylorCoeffZero (fun z : ℂ ↦ z ^ 3) 3‖ = 1 := by
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ (if k = 3 then (1 : ℂ) else 0) * z ^ k) (z ^ 3) := fun z _ ↦ by
    have hsing : ∑ k ∈ Finset.range 4, (if k = 3 then (1 : ℂ) else 0) * z ^ k = z ^ 3 := by
      simp
    rw [← hsing]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    have hk3 : k ≠ 3 := fun h ↦ hk (by subst h; simp)
    simp [hk3]
  rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum 3]
  simp

/-- The quartic monomial `z ↦ z ^ 4` belongs to `Complex.IsSchwarzMap`. -/
theorem isSchwarzMap_pow_four : IsSchwarzMap (fun z : ℂ ↦ z ^ 4) := by
  rw [isSchwarzMap_iff]
  refine ⟨differentiableOn_id.pow 4, fun z hz ↦ ?_, by simp⟩
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) hz (by decide)

/-- The fourth Taylor coefficient of `z ↦ z ^ 4` has norm `1`, attaining equality in
`Complex.IsSchwarzMap.norm_taylorCoeffZero_four_le`. -/
theorem norm_taylorCoeffZero_four_pow_four :
    ‖taylorCoeffZero (fun z : ℂ ↦ z ^ 4) 4‖ = 1 := by
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ (if k = 4 then (1 : ℂ) else 0) * z ^ k) (z ^ 4) := fun z _ ↦ by
    have hsing : ∑ k ∈ Finset.range 5, (if k = 4 then (1 : ℂ) else 0) * z ^ k = z ^ 4 := by
      simp
    rw [← hsing]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    have hk4 : k ≠ 4 := fun h ↦ hk (by subst h; simp)
    simp [hk4]
  rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum 4]
  simp

/-- Two-factor finite Blaschke pair `z ↦ z * ((a + z) / (1 + conj a * z))` realizing interior
simultaneous sharpness in Efraimidis's bounds when `‖a‖ < 1`. -/
noncomputable def blaschkePair (a z : ℂ) : ℂ :=
  z * ((a + z) / (1 + starRingEnd ℂ a * z))

/-- Function-level definitional formula for `Complex.blaschkePair`. -/
theorem blaschkePair_def (a : ℂ) :
    blaschkePair a = fun z ↦ z * ((a + z) / (1 + starRingEnd ℂ a * z)) := by
  rfl

/-- Pointwise evaluation formula for `Complex.blaschkePair`. -/
@[simp, grind =]
theorem blaschkePair_apply (a z : ℂ) :
    blaschkePair a z = z * ((a + z) / (1 + starRingEnd ℂ a * z)) := by
  rfl

/-- For every `a : ℂ` with `‖a‖ < 1`, `Complex.blaschkePair a` belongs to `Complex.IsSchwarzMap`.
-/
theorem isSchwarzMap_blaschkePair {a : ℂ} (ha : ‖a‖ < 1) :
    IsSchwarzMap (blaschkePair a) := by
  let ψ : ℂ → ℂ := fun z ↦ (a + z) / (1 + starRingEnd ℂ a * z)
  have hneg : ‖-a‖ < 1 := by simpa using ha
  have hψ_eq : ψ = fun w : ℂ ↦ (w - (-a)) / (1 - starRingEnd ℂ (-a) * w) := by
    ext z
    simp [ψ, sub_neg_eq_add, add_comm]
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) := by
    rw [hψ_eq]
    exact TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hneg
  have hψ_maps : MapsTo ψ (Metric.ball 0 1) (Metric.ball 0 1) := by
    rw [hψ_eq]
    exact TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hneg
  refine isSchwarzMap_iff.mpr ⟨differentiableOn_id.mul hψ_diff, fun z hz ↦ ?_, by simp⟩
  rw [mem_ball_zero_iff, blaschkePair_apply, norm_mul]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hψ1 : ‖ψ z‖ < 1 := mem_ball_zero_iff.mp (hψ_maps hz)
  calc ‖z‖ * ‖ψ z‖ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hψ1.le (norm_nonneg z)
    _ < 1 := by simpa using hz1

/-- Exact Taylor coefficients of `Complex.blaschkePair a` (`‖a‖ < 1`) at orders `1` to `4`:
`c₁ = a`, `c₂ = 1 - ‖a‖²`, `c₃ = -conj a * (1 - ‖a‖²)`, `c₄ = (conj a)² * (1 - ‖a‖²)`,
simultaneously attaining equality in `norm_taylorCoeffZero_two_le`,
`norm_taylorCoeffZero_three_le`, and `norm_taylorCoeffZero_four_le`. -/
theorem taylorCoeffZero_blaschkePair_one_to_four {a : ℂ} (ha : ‖a‖ < 1) :
    taylorCoeffZero (blaschkePair a) 1 = a ∧
      taylorCoeffZero (blaschkePair a) 2 = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ∧
      taylorCoeffZero (blaschkePair a) 3 = -(starRingEnd ℂ a * ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)) ∧
      taylorCoeffZero (blaschkePair a) 4 = starRingEnd ℂ a ^ 2 * ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
  let ψ : ℂ → ℂ := fun z ↦ (a + z) / (1 + starRingEnd ℂ a * z)
  have hneg : ‖-a‖ < 1 := by simpa using ha
  have hψ_eq : ψ = fun w : ℂ ↦ (w - (-a)) / (1 - starRingEnd ℂ (-a) * w) := by
    ext z
    simp [ψ, sub_neg_eq_add, add_comm]
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) := by
    rw [hψ_eq]
    exact TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hneg
  have hψ_an : AnalyticAt ℂ ψ 0 :=
    hψ_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hD_an : AnalyticAt ℂ (fun z ↦ 1 + starRingEnd ℂ a * z) 0 :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hD0 : (1 + starRingEnd ℂ a * 0 : ℂ) = 1 := by simp
  have hev : (fun z ↦ (1 + starRingEnd ℂ a * z) * ψ z) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ a + z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have hprod : ‖starRingEnd ℂ a * z‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      nlinarith [norm_nonneg a, norm_nonneg z, mem_ball_zero_iff.mp hz]
    have hden : 1 + starRingEnd ℂ a * z ≠ 0 := by
      intro h0
      have heq : -(starRingEnd ℂ a * z) = 1 := by linear_combination -h0
      have hn : ‖starRingEnd ℂ a * z‖ = 1 := by simpa [norm_neg] using congrArg norm heq
      linarith
    exact mul_div_cancel₀ _ hden
  have hD1 : taylorCoeffZero (fun z ↦ 1 + starRingEnd ℂ a * z) 1 = starRingEnd ℂ a := by
    rw [taylorCoeffZero_one]
    have hd : HasDerivAt (fun z ↦ 1 + starRingEnd ℂ a * z) (starRingEnd ℂ a) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (starRingEnd ℂ a)).const_add 1
    exact hd.deriv
  have hDk : ∀ k : ℕ, 2 ≤ k → taylorCoeffZero (fun z ↦ 1 + starRingEnd ℂ a * z) k = 0 := by
    intro k hk
    rw [taylorCoeffZero_def]
    have hc : iteratedDeriv k (fun z ↦ 1 + starRingEnd ℂ a * z) 0 = 0 := by
      rw [iteratedDeriv_const_add (by omega : 1 ≤ k), iteratedDeriv_const_mul_field]
      have hk1 : k ≠ 1 := by omega
      simp [iteratedDeriv_fun_id_zero, hk1]
    rw [hc, zero_div]
  have hN1 : taylorCoeffZero (fun z ↦ a + z) 1 = 1 := by
    rw [taylorCoeffZero_one]
    have hd : HasDerivAt (fun z ↦ a + z) 1 0 := (hasDerivAt_id (0 : ℂ)).const_add a
    exact hd.deriv
  have hNk : ∀ k : ℕ, 2 ≤ k → taylorCoeffZero (fun z ↦ a + z) k = 0 := by
    intro k hk
    rw [taylorCoeffZero_def]
    have hc : iteratedDeriv k (fun z ↦ a + z) 0 = 0 := by
      rw [iteratedDeriv_const_add (by omega : 1 ≤ k)]
      have hk1 : k ≠ 1 := by omega
      simp [iteratedDeriv_fun_id_zero, hk1]
    rw [hc, zero_div]
  have hψ0 : taylorCoeffZero ψ 0 = a := by simp [taylorCoeffZero_zero, ψ]
  have hψ1 : taylorCoeffZero ψ 1 = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    have hr := taylorCoeffZero_eq_sub_sum_of_mul_eventuallyEq hD_an hψ_an hD0 hev 1
    rw [show Finset.Ico 1 (1 + 1) = {1} by decide, Finset.sum_singleton] at hr
    simp only [Nat.sub_self, hN1, hD1, hψ0] at hr
    have hconj : starRingEnd ℂ a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [conj_mul', ofReal_pow]
    rw [hr, hconj]; push_cast; ring
  have hψ2 : taylorCoeffZero ψ 2 = -(starRingEnd ℂ a * ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)) := by
    have hr := taylorCoeffZero_eq_sub_sum_of_mul_eventuallyEq hD_an hψ_an hD0 hev 2
    rw [show Finset.Ico 1 (2 + 1) = {1, 2} by decide, Finset.sum_pair (by decide)] at hr
    simp only [show (2 - 1 : ℕ) = 1 by rfl, Nat.sub_self, hNk 2 le_rfl, hD1, hDk 2 le_rfl,
      hψ1, zero_mul, add_zero, zero_sub] at hr
    exact hr
  have hψ3 : taylorCoeffZero ψ 3 = starRingEnd ℂ a ^ 2 * ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    have hr := taylorCoeffZero_eq_sub_sum_of_mul_eventuallyEq hD_an hψ_an hD0 hev 3
    rw [show Finset.Ico 1 (3 + 1) = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hr
    simp only [show (3 - 1 : ℕ) = 2 by rfl, show (3 - 2 : ℕ) = 1 by rfl, Nat.sub_self,
      hNk 3 (by decide), hD1, hDk 2 le_rfl, hDk 3 (by decide), hψ2, zero_mul, add_zero,
      zero_sub] at hr
    rw [hr]; ring
  have hbp : blaschkePair a = fun z ↦ z * ψ z := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hbp, taylorCoeffZero_id_mul hψ_an 0, hψ0]
  · rw [hbp, taylorCoeffZero_id_mul hψ_an 1, hψ1]
  · rw [hbp, taylorCoeffZero_id_mul hψ_an 2, hψ2]
  · rw [hbp, taylorCoeffZero_id_mul hψ_an 3, hψ3]

end SharpnessWitnesses

end Complex
