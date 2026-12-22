module

public import PaperLib.Probability.VariationalSPDE.CylindricalStop

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Smoothed Itô $L^p$ Moment Inequality for Bounded Cylindrical Wiener Integrals

Establishes the smoothed power-function Taylor expansion and dyadic quadratic-variation
approximation yielding the $L^p$ ($p > 2$) Itô differential moment inequality for uniformly bounded
cylindrical Hilbert–Schmidt Wiener integrals on `[0, u] ⊆ [0, T]`:

$$\mathbb{E}\bigl[\|X_u\|_H^p\bigr]
  \le \frac{p(p-1)}{2}
    \mathbb{E}\!\left[\int_0^u \|X_s\|_H^{p-2} \|\Psi_s\|_{\mathrm{HS}}^2\,\mathrm{d}s\right].$$

## Main declarations

* `ProbabilityTheory.integral_norm_rpow_le_setIntegral_of_bounded`: $L^p$ ($p > 2$) Itô moment
  inequality for uniformly bounded cylindrical Hilbert–Schmidt Wiener integrals.

## References

* Georgy Chargaziya, Alexei Daletskii, *Stochastic differential equations in a scale of Hilbert
  spaces 2. Global solutions*, arXiv:2107.11875 (2021) (source licensed under CC0 1.0).
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Section 1: Elementary calculus, Taylor, and Young estimates -/

section AnalyticHelpers

private lemma rpow_add_le_max {R ε α y : ℝ} (hε : 0 < ε) (hy0 : 0 ≤ y) (hyR : y ≤ R ^ 2) :
    (y + ε) ^ α ≤ max (ε ^ α) ((R ^ 2 + ε) ^ α) := by
  by_cases hα : 0 ≤ α
  · exact (Real.rpow_le_rpow (by linarith) (by linarith) hα).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos hε (by linarith) (le_of_not_ge hα)).trans (le_max_left _ _)

private lemma hasDerivAt_add_rpow {ε α y : ℝ} (hε : 0 < ε) (hy : 0 ≤ y) :
    HasDerivAt (fun t : ℝ ↦ (t + ε) ^ α) (α * (y + ε) ^ (α - 1)) y := by
  have hne : y + ε ≠ 0 := by linarith
  have h := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hne)).comp y
    ((hasDerivAt_id y).add_const ε)
  simpa only [Function.comp_def, id_eq, mul_one] using h

private lemma taylor_add_rpow_second {p ε R y₁ y₂ : ℝ} (hε : 0 < ε)
    (hy₁0 : 0 ≤ y₁) (hy₁R : y₁ ≤ R ^ 2) (hy₂0 : 0 ≤ y₂) (hy₂R : y₂ ≤ R ^ 2) :
    ∃ η ∈ Icc (0 : ℝ) (R ^ 2), |η - y₁| ≤ |y₂ - y₁| ∧
      (y₂ + ε) ^ (p / 2) - (y₁ + ε) ^ (p / 2) =
        (p / 2) * (y₁ + ε) ^ (p / 2 - 1) * (y₂ - y₁) +
          (1 / 2) * ((p / 2) * (p / 2 - 1) * (η + ε) ^ (p / 2 - 2)) * (y₂ - y₁) ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ (t + ε) ^ (p / 2)
  let g' : ℝ → ℝ := fun t ↦ (p / 2) * (t + ε) ^ (p / 2 - 1)
  let g'' : ℝ → ℝ := fun t ↦ (p / 2) * (p / 2 - 1) * (t + ε) ^ (p / 2 - 2)
  have hg (t : ℝ) (ht : 0 ≤ t) : HasDerivAt g (g' t) t := hasDerivAt_add_rpow hε ht
  have hg' (t : ℝ) (ht : 0 ≤ t) : HasDerivAt g' (g'' t) t := by
    have h := (hasDerivAt_add_rpow (α := p / 2 - 1) hε ht).const_mul (p / 2)
    simpa only [g', g'', mul_assoc, show p / 2 - 1 - 1 = p / 2 - 2 by ring] using h
  let F : ℝ → ℝ := fun t ↦ g t - g y₁ - g' y₁ * (t - y₁)
  let F' : ℝ → ℝ := fun t ↦ g' t - g' y₁
  let G : ℝ → ℝ := fun t ↦ (t - y₁) ^ 2 / 2
  let G' : ℝ → ℝ := fun t ↦ t - y₁
  have hF (t : ℝ) (ht : 0 ≤ t) : HasDerivAt F (F' t) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ g' y₁ * (s - y₁)) (g' y₁) t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).sub_const y₁).const_mul (g' y₁)
    exact ((hg t ht).sub_const (g y₁)).sub hlin
  have hG (t : ℝ) : HasDerivAt G (G' t) t := by
    have hsq : HasDerivAt (fun s : ℝ ↦ (s - y₁) ^ 2) (2 * (t - y₁)) t := by
      have h := ((hasDerivAt_id t).sub_const y₁).pow 2
      convert h using 1
      · ext s; simp
      · simp
    simpa only [G, G', mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hsq.div_const 2
  rcases lt_trichotomy y₁ y₂ with hlt | rfl | hgt
  · obtain ⟨ξ, hξ, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F F' hlt
      (fun t ht ↦ (hF t (hy₁0.trans ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hF t (hy₁0.trans ht.1.le)) G G'
      (fun t _ ↦ (hG t).continuousAt.continuousWithinAt) (fun t _ ↦ hG t)
    obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope g' g'' hξ.1
      (fun t ht ↦ (hg' t (hy₁0.trans ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hg' t (hy₁0.trans ht.1.le))
    have hξne : ξ - y₁ ≠ 0 := sub_ne_zero.mpr hξ.1.ne'
    have hg'_eq : g' ξ - g' y₁ = g'' η * (ξ - y₁) := ((eq_div_iff hξne).mp hslope).symm
    have hF1 : F y₁ = 0 := by simp [F]
    have hG1 : G y₁ = 0 := by simp [G]
    rw [hF1, hG1, sub_zero, sub_zero] at hratio
    dsimp only [F', G'] at hratio
    rw [hg'_eq] at hratio
    have hF2 : F y₂ = G y₂ * g'' η := mul_right_cancel₀ hξne (by linarith)
    refine ⟨η, ⟨hy₁0.trans hη.1.le, (hη.2.trans hξ.2).le.trans hy₂R⟩, ?_, ?_⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hη.1.le), abs_of_nonneg (sub_nonneg.mpr hlt.le)]
      linarith [hη.2, hξ.2]
    · dsimp only [F, G, g, g', g''] at hF2; linarith
  · refine ⟨y₁, ⟨hy₁0, hy₁R⟩, by simp, by ring⟩
  · obtain ⟨ξ, hξ, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F F' hgt
      (fun t ht ↦ (hF t (hy₂0.trans ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hF t (hy₂0.trans ht.1.le)) G G'
      (fun t _ ↦ (hG t).continuousAt.continuousWithinAt) (fun t _ ↦ hG t)
    obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope g' g'' hξ.2
      (fun t ht ↦ (hg' t (hy₂0.trans (hξ.1.le.trans ht.1))).continuousAt.continuousWithinAt)
      (fun t ht ↦ hg' t (hy₂0.trans (hξ.1.le.trans ht.1.le)))
    have hξne : y₁ - ξ ≠ 0 := sub_ne_zero.mpr hξ.2.ne'
    have hg'_eq : g' ξ - g' y₁ = g'' η * (ξ - y₁) := by
      have h1 : g'' η * (y₁ - ξ) = g' y₁ - g' ξ := (eq_div_iff hξne).mp hslope
      linarith
    have hF1 : F y₁ = 0 := by simp [F]
    have hG1 : G y₁ = 0 := by simp [G]
    rw [hF1, hG1, zero_sub, zero_sub] at hratio
    dsimp only [F', G'] at hratio
    rw [hg'_eq] at hratio
    have hF2 : F y₂ = G y₂ * g'' η := mul_right_cancel₀ (sub_ne_zero.mpr hξ.2.ne) (by linarith)
    refine ⟨η, ⟨hy₂0.trans (hξ.1.trans hη.1).le, hη.2.le.trans hy₁R⟩, ?_, ?_⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr hη.2.le), abs_of_nonpos (sub_nonpos.mpr hgt.le)]
      linarith [hξ.1, hη.1]
    · dsimp only [F, G, g, g', g''] at hF2; linarith

private lemma abs_g''_sub_le {p ε R y₁ y₂ : ℝ} (hε : 0 < ε)
    (hy₁0 : 0 ≤ y₁) (hy₁R : y₁ ≤ R ^ 2) (hy₂0 : 0 ≤ y₂) (hy₂R : y₂ ≤ R ^ 2) :
    let g'' : ℝ → ℝ := fun t ↦ (p / 2) * (p / 2 - 1) * (t + ε) ^ (p / 2 - 2)
    let M₃ : ℝ := |(p / 2) * (p / 2 - 1) * (p / 2 - 2)| *
      max (ε ^ (p / 2 - 3)) ((R ^ 2 + ε) ^ (p / 2 - 3))
    |g'' y₂ - g'' y₁| ≤ M₃ * |y₂ - y₁| := by
  intro g'' M₃
  let g''' : ℝ → ℝ := fun t ↦ (p / 2) * (p / 2 - 1) * (p / 2 - 2) * (t + ε) ^ (p / 2 - 3)
  have hg'' (t : ℝ) (ht : 0 ≤ t) : HasDerivAt g'' (g''' t) t := by
    have h := (hasDerivAt_add_rpow (α := p / 2 - 2) hε ht).const_mul ((p / 2) * (p / 2 - 1))
    simpa only [g'', g''', mul_assoc, show p / 2 - 2 - 1 = p / 2 - 3 by ring] using h
  have hg'''_bd {c : ℝ} (hc0 : 0 ≤ c) (hcR : c ≤ R ^ 2) : |g''' c| ≤ M₃ := by
    dsimp only [g''', M₃]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact mul_le_mul_of_nonneg_left (rpow_add_le_max hε hc0 hcR) (abs_nonneg _)
  rcases lt_trichotomy y₁ y₂ with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g'' g''' hlt
      (fun t ht ↦ (hg'' t (hy₁0.trans ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hg'' t (hy₁0.trans ht.1.le))
    rw [((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope).symm, abs_mul]
    exact mul_le_mul_of_nonneg_right (hg'''_bd (hy₁0.trans hc.1.le) (hc.2.le.trans hy₂R))
      (abs_nonneg _)
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g'' g''' hgt
      (fun t ht ↦ (hg'' t (hy₂0.trans ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hg'' t (hy₂0.trans ht.1.le))
    have heq : g'' y₂ - g'' y₁ = g''' c * (y₂ - y₁) := by
      have h1 : g''' c * (y₁ - y₂) = g'' y₁ - g'' y₂ :=
        (eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp hslope
      linarith
    rw [heq, abs_mul]
    exact mul_le_mul_of_nonneg_right (hg'''_bd (hy₂0.trans hc.1.le) (hc.2.le.trans hy₁R))
      (abs_nonneg _)

private lemma norm_sq_add_rpow_step_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {p ε R : ℝ} (hp : 2 < p) (hε : 0 < ε) (hR : 0 < R)
    {x y : H} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    let g : ℝ → ℝ := fun t ↦ (t + ε) ^ (p / 2)
    let g' : ℝ → ℝ := fun t ↦ (p / 2) * (t + ε) ^ (p / 2 - 1)
    let g'' : ℝ → ℝ := fun t ↦ (p / 2) * (p / 2 - 1) * (t + ε) ^ (p / 2 - 2)
    let M₂ : ℝ := (p / 2) * (p / 2 - 1) * max (ε ^ (p / 2 - 2)) ((R ^ 2 + ε) ^ (p / 2 - 2))
    let M₃ : ℝ := |(p / 2) * (p / 2 - 1) * (p / 2 - 2)| *
      max (ε ^ (p / 2 - 3)) ((R ^ 2 + ε) ^ (p / 2 - 3))
    let C_rem : ℝ := 32 * M₃ * R ^ 3 + 3 * M₂ * R
    g (‖y‖ ^ 2) - g (‖x‖ ^ 2) ≤
      2 * g' (‖x‖ ^ 2) * ⟪x, y - x⟫_ℝ +
      g' (‖x‖ ^ 2) * ‖y - x‖ ^ 2 +
      2 * g'' (‖x‖ ^ 2) * ⟪x, y - x⟫_ℝ ^ 2 +
      C_rem * ‖y - x‖ * ‖y - x‖ ^ 2 := by
  intro g g' g'' M₂ M₃ C_rem
  have hx2 : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hy2 : ‖y‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
  obtain ⟨η, hη_mem, hη_dist, htay⟩ := taylor_add_rpow_second (p := p) hε (sq_nonneg _) hx2
    (sq_nonneg _) hy2
  set Δ : H := y - x
  have hΔ_bd : ‖Δ‖ ≤ 2 * R := (norm_sub_le y x).trans (by linarith)
  have hΔY : ‖y‖ ^ 2 - ‖x‖ ^ 2 = 2 * ⟪x, Δ⟫_ℝ + ‖Δ‖ ^ 2 := by
    have hy_eq : y = x + Δ := by simp [Δ]
    conv_lhs => rw [hy_eq, norm_add_sq_real]
    ring
  have hinner_bd : |⟪x, Δ⟫_ℝ| ≤ R * ‖Δ‖ :=
    (abs_real_inner_le_norm x Δ).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hΔY_bd : |‖y‖ ^ 2 - ‖x‖ ^ 2| ≤ 4 * R * ‖Δ‖ := by
    rw [hΔY]
    have h1 : |2 * ⟪x, Δ⟫_ℝ + ‖Δ‖ ^ 2| ≤ 2 * |⟪x, Δ⟫_ℝ| + ‖Δ‖ ^ 2 :=
      (abs_add_le _ _).trans_eq (by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (sq_nonneg ‖Δ‖)])
    have h2 : ‖Δ‖ ^ 2 ≤ 2 * R * ‖Δ‖ := by
      have := mul_le_mul_of_nonneg_right hΔ_bd (norm_nonneg Δ)
      linarith [sq ‖Δ‖]
    linarith
  have hg''_nn : 0 ≤ g'' (‖x‖ ^ 2) :=
    mul_nonneg (by nlinarith) (Real.rpow_nonneg (by positivity) _)
  have hg''_le : g'' (‖x‖ ^ 2) ≤ M₂ :=
    mul_le_mul_of_nonneg_left (rpow_add_le_max hε (sq_nonneg _) hx2) (by nlinarith)
  have hM₃_nn : 0 ≤ M₃ := mul_nonneg (abs_nonneg _)
    ((Real.rpow_nonneg hε.le _).trans (le_max_left _ _))
  have hdiff_g'' : |g'' η - g'' (‖x‖ ^ 2)| ≤ M₃ * (4 * R * ‖Δ‖) :=
    (abs_g''_sub_le (p := p) hε (sq_nonneg _) hx2 hη_mem.1 hη_mem.2).trans
      (mul_le_mul_of_nonneg_left (hη_dist.trans hΔY_bd) hM₃_nn)
  have hrem1 : (1 / 2) * (g'' η - g'' (‖x‖ ^ 2)) * (‖y‖ ^ 2 - ‖x‖ ^ 2) ^ 2 ≤
      32 * M₃ * R ^ 3 * ‖Δ‖ * ‖Δ‖ ^ 2 := by
    have hsq_bd : (‖y‖ ^ 2 - ‖x‖ ^ 2) ^ 2 ≤ (4 * R * ‖Δ‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hΔY_bd 2
    have habs : |(1 / 2) * (g'' η - g'' (‖x‖ ^ 2)) * (‖y‖ ^ 2 - ‖x‖ ^ 2) ^ 2| ≤
        (1 / 2) * (M₃ * (4 * R * ‖Δ‖)) * (4 * R * ‖Δ‖) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg (sq_nonneg (‖y‖ ^ 2 - ‖x‖ ^ 2))]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hdiff_g'' (by norm_num)) hsq_bd (sq_nonneg _)
        (by positivity)
    exact (le_abs_self _).trans (habs.trans_eq (by ring))
  have hrem2 : 2 * g'' (‖x‖ ^ 2) * ⟪x, Δ⟫_ℝ * ‖Δ‖ ^ 2 ≤ 2 * M₂ * R * ‖Δ‖ * ‖Δ‖ ^ 2 := by
    have h1 : 2 * g'' (‖x‖ ^ 2) * ⟪x, Δ⟫_ℝ ≤ 2 * M₂ * (R * ‖Δ‖) :=
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hinner_bd) (by linarith)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans_eq (by ring)
  have hrem3 : (1 / 2) * g'' (‖x‖ ^ 2) * ‖Δ‖ ^ 4 ≤ M₂ * R * ‖Δ‖ * ‖Δ‖ ^ 2 := by
    have hM₂_nn : 0 ≤ M₂ := hg''_nn.trans hg''_le
    have h4 : ‖Δ‖ ^ 4 ≤ 2 * R * ‖Δ‖ * ‖Δ‖ ^ 2 := by
      rw [show ‖Δ‖ ^ 4 = ‖Δ‖ * ‖Δ‖ * ‖Δ‖ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΔ_bd (norm_nonneg _))
        (sq_nonneg _)
    calc (1 / 2) * g'' (‖x‖ ^ 2) * ‖Δ‖ ^ 4
        ≤ (1 / 2) * M₂ * (2 * R * ‖Δ‖ * ‖Δ‖ ^ 2) :=
          mul_le_mul (by linarith) h4 (by positivity) (by positivity)
      _ = M₂ * R * ‖Δ‖ * ‖Δ‖ ^ 2 := by ring
  have hexpand : g (‖y‖ ^ 2) - g (‖x‖ ^ 2) =
      2 * g' (‖x‖ ^ 2) * ⟪x, Δ⟫_ℝ + g' (‖x‖ ^ 2) * ‖Δ‖ ^ 2 +
      2 * g'' (‖x‖ ^ 2) * ⟪x, Δ⟫_ℝ ^ 2 +
      (2 * g'' (‖x‖ ^ 2) * ⟪x, Δ⟫_ℝ * ‖Δ‖ ^ 2 + (1 / 2) * g'' (‖x‖ ^ 2) * ‖Δ‖ ^ 4 +
        (1 / 2) * (g'' η - g'' (‖x‖ ^ 2)) * (‖y‖ ^ 2 - ‖x‖ ^ 2) ^ 2) := by
    dsimp only [g, g', g''] at htay ⊢
    rw [htay, hΔY]; ring
  rw [hexpand]
  have hC : C_rem * ‖Δ‖ * ‖Δ‖ ^ 2 =
      32 * M₃ * R ^ 3 * ‖Δ‖ * ‖Δ‖ ^ 2 + 2 * M₂ * R * ‖Δ‖ * ‖Δ‖ ^ 2 +
        M₂ * R * ‖Δ‖ * ‖Δ‖ ^ 2 := by
    dsimp only [C_rem]; ring
  linarith

private lemma young_rpow_two_mul {p δ x y : ℝ} (hp : 2 < p) (hδ : 0 < δ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ (p - 2) * y ^ 2 ≤
      ((p - 2) / p) * δ * x ^ p + (2 / p) * δ ^ (-(p - 2) / 2) * y ^ p := by
  have hp0 : 0 < p := by linarith
  have hw1 : 0 ≤ (p - 2) / p := by positivity
  have hw2 : 0 ≤ 2 / p := by positivity
  have hsum : (p - 2) / p + 2 / p = 1 := by field_simp; ring
  have ham := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (mul_nonneg hδ.le (Real.rpow_nonneg hx p))
    (mul_nonneg (Real.rpow_nonneg hδ.le (-(p - 2) / 2)) (Real.rpow_nonneg hy p)) hsum
  have hL1 : (δ * x ^ p) ^ ((p - 2) / p) = δ ^ ((p - 2) / p) * x ^ (p - 2) := by
    rw [Real.mul_rpow hδ.le (Real.rpow_nonneg hx p), ← Real.rpow_mul hx, mul_div_cancel₀ _ hp0.ne']
  have hL2 : (δ ^ (-(p - 2) / 2) * y ^ p) ^ (2 / p) = δ ^ (-((p - 2) / p)) * y ^ 2 := by
    rw [Real.mul_rpow (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg hy p),
      ← Real.rpow_mul hδ.le, ← Real.rpow_mul hy, mul_div_cancel₀ _ hp0.ne', Real.rpow_two]
    congr 2; field_simp
  have hprod : (δ * x ^ p) ^ ((p - 2) / p) * (δ ^ (-(p - 2) / 2) * y ^ p) ^ (2 / p) =
      x ^ (p - 2) * y ^ 2 := by
    rw [hL1, hL2]
    calc δ ^ ((p - 2) / p) * x ^ (p - 2) * (δ ^ (-((p - 2) / p)) * y ^ 2)
        = (δ ^ ((p - 2) / p) * δ ^ (-((p - 2) / p))) * (x ^ (p - 2) * y ^ 2) := by ring
      _ = δ ^ ((p - 2) / p + -((p - 2) / p)) * (x ^ (p - 2) * y ^ 2) := by
          rw [← Real.rpow_add hδ]
      _ = x ^ (p - 2) * y ^ 2 := by simp
  linarith [hprod ▸ ham]

end AnalyticHelpers

/-! ### Section 2: Smoothed Itô bound for uniformly bounded cylindrical Wiener integrals -/

section BoundedItoMoment

variable {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [TopologicalSpace.SeparableSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma isCompact_Iic_nnreal (T : ℝ≥0) : IsCompact (Iic T) := by
  rw [← Set.Icc_bot]; exact isCompact_Icc

private lemma norm_innerSL_eq (x : H) : ‖innerSL ℝ x‖ = ‖x‖ := by
  have heq : innerSL ℝ x = InnerProductSpace.toDual ℝ H x := rfl
  rw [heq, (InnerProductSpace.toDual ℝ H).norm_map]

private lemma dyadic_pt_le (u : ℝ≥0) {m a b : ℕ} (hab : a ≤ b) :
    (a : ℝ≥0) / (2 ^ m : ℝ≥0) * u ≤ (b : ℝ≥0) / (2 ^ m : ℝ≥0) * u :=
  mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) zero_le) zero_le

private lemma dyadic_pt_le_end (u : ℝ≥0) {m k : ℕ} (hk : k ≤ 2 ^ m) :
    (k : ℝ≥0) / (2 ^ m : ℝ≥0) * u ≤ u := by
  have h1 : (k : ℝ≥0) / (2 ^ m : ℝ≥0) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hk)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 zero_le

private lemma dyadic_pt_end (u : ℝ≥0) (m : ℕ) :
    ((2 ^ m : ℕ) : ℝ≥0) / (2 ^ m : ℝ≥0) * u = u := by
  rw [Nat.cast_pow, Nat.cast_ofNat, div_self (pow_ne_zero m two_ne_zero), one_mul]

private lemma dyadic_step_sub (u : ℝ≥0) (m k : ℕ) :
    (((k + 1 : ℕ) / (2 ^ m : ℝ≥0) * u : ℝ≥0) : ℝ) -
      (((k : ℝ≥0) / (2 ^ m : ℝ≥0) * u : ℝ≥0) : ℝ) = (u : ℝ) / (2 : ℝ) ^ m := by
  push_cast; ring

private lemma tendsto_dyadic_step_zero (u : ℝ≥0) :
    Tendsto (fun m : ℕ ↦ (u : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 0) := by
  have hpow0 : Tendsto (fun m : ℕ ↦ ((2 : ℝ) ^ m)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2⁻¹ : ℝ) < 1)
  simpa only [div_eq_mul_inv, mul_zero] using hpow0.const_mul (u : ℝ)

private lemma setIntegral_Icc_eq_sum_dyadic_Ioc {f : ℝ → ℝ} {u : ℝ≥0}
    (hf : IntegrableOn f (Icc (0 : ℝ) u)) (m : ℕ) :
    ∫ r in Icc (0 : ℝ) u, f r =
      ∑ k ∈ Finset.range (2 ^ m),
        ∫ r in Ioc (((k : ℝ≥0) / (2 ^ m : ℝ≥0) * u : ℝ≥0) : ℝ)
          ((((k + 1 : ℕ) / (2 ^ m : ℝ≥0) * u : ℝ≥0) : ℝ)), f r := by
  let s : ℕ → ℝ≥0 := fun k ↦ (k : ℝ≥0) / (2 ^ m : ℝ≥0) * u
  have hrec : ∀ j ≤ 2 ^ m, ∫ r in Ioc (0 : ℝ) (s j : ℝ), f r =
      ∑ k ∈ Finset.range j, ∫ r in Ioc (s k : ℝ) (s (k + 1) : ℝ), f r := by
    intro j hj
    induction j with
    | zero => simp [s]
    | succ j ih =>
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hj)]
      have hle1 : (0 : ℝ) ≤ (s j : ℝ) := (s j).val_nonneg
      have hle2 : (s j : ℝ) ≤ (s (j + 1) : ℝ) :=
        NNReal.coe_le_coe.mpr (dyadic_pt_le u (m := m) (Nat.le_succ j))
      have hle3 : (s (j + 1) : ℝ) ≤ (u : ℝ) :=
        NNReal.coe_le_coe.mpr (dyadic_pt_le_end u hj)
      rw [← Ioc_union_Ioc_eq_Ioc hle1 hle2]
      exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hf.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (hle2.trans hle3))))
        (hf.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hle1 hle3)))
  rw [integral_Icc_eq_integral_Ioc]
  simpa only [s, dyadic_pt_end] using hrec (2 ^ m) le_rfl

private lemma integrable_setIntegral_Icc_hs_le
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {T u : ℝ≥0} (hu : u ≤ T)
    {Ψ : ℝ≥0 → Ω → (U →L[ℝ] H)} {X : ℝ≥0 → Ω → H}
    (hX : IsCylindricalHSWienerIntegral ℱ P β e T Ψ X) :
    Integrable
      (fun ω ↦ ∫ r in Icc (0 : ℝ) u, (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
  have hprog := isStronglyProgressiveOn_hilbertSchmidtNorm_sq e
    hX.isStronglyProgressiveOn (fun _ ht ↦ hX.isHilbertSchmidt ht)
  have hsm := (hprog.stronglyMeasurable_setIntegral_Icc hu).mono (ℱ.le u)
  refine hX.integrable_integral_hilbertSchmidtNorm_sq.mono' hsm.aestronglyMeasurable ?_
  filter_upwards [hX.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
  rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
  exact setIntegral_mono_set hω (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall fun _ hr ↦ ⟨hr.1, hr.2.trans (NNReal.coe_le_coe.mpr hu)⟩)

private lemma integrable_setIntegral_Ioc_hs_le
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {T s₁ s₂ : ℝ≥0} (hs₁₂ : s₁ ≤ s₂) (hs₂T : s₂ ≤ T)
    {Ψ : ℝ≥0 → Ω → (U →L[ℝ] H)} {X : ℝ≥0 → Ω → H}
    (hX : IsCylindricalHSWienerIntegral ℱ P β e T Ψ X) :
    Integrable
      (fun ω ↦ ∫ r in Ioc (s₁ : ℝ) (s₂ : ℝ), (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
  refine ((integrable_setIntegral_Icc_hs_le hs₂T hX).sub
    (integrable_setIntegral_Icc_hs_le (hs₁₂.trans hs₂T) hX)).congr ?_
  filter_upwards [hX.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
  dsimp only [Pi.sub_apply]
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
  have hIoc := hω.mono_set (Ioc_subset_Icc_self.trans
    (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hs₂T)))
  have hunion : Ioc (0 : ℝ) (s₂ : ℝ) = Ioc (0 : ℝ) (s₁ : ℝ) ∪ Ioc (s₁ : ℝ) (s₂ : ℝ) :=
    (Ioc_union_Ioc_eq_Ioc s₁.val_nonneg (NNReal.coe_le_coe.mpr hs₁₂)).symm
  rw [hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hIoc.mono_set (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hs₁₂)))
    (hIoc.mono_set (Ioc_subset_Ioc_left s₁.val_nonneg))]
  ring

private lemma dyadic_step_expectations_le
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T s₁ s₂ : ℝ≥0}
    (hs₁₂ : s₁ ≤ s₂) (hs₂T : s₂ ≤ T) {p ε R : ℝ} (hp : 2 < p) (hε : 0 < ε) (hR : 0 < R)
    {Ψ : ℝ≥0 → Ω → (U →L[ℝ] H)} {X : ℝ≥0 → Ω → H}
    (hX : IsCylindricalHSWienerIntegral ℱ P β e T Ψ X)
    (hX_bd : ∀ ω, ‖X s₁ ω‖ ≤ R) :
    let g' : ℝ → ℝ := fun t ↦ (p / 2) * (t + ε) ^ (p / 2 - 1)
    let g'' : ℝ → ℝ := fun t ↦ (p / 2) * (p / 2 - 1) * (t + ε) ^ (p / 2 - 2)
    (∫ ω, 2 * g' (‖X s₁ ω‖ ^ 2) * ⟪X s₁ ω, X s₂ ω - X s₁ ω⟫_ℝ ∂P = 0) ∧
    (∫ ω, g' (‖X s₁ ω‖ ^ 2) * ‖X s₂ ω - X s₁ ω‖ ^ 2 ∂P +
      ∫ ω, 2 * g'' (‖X s₁ ω‖ ^ 2) * ⟪X s₁ ω, X s₂ ω - X s₁ ω⟫_ℝ ^ 2 ∂P ≤
      (p * (p - 1) / 2) *
        ∫ ω, (‖X s₁ ω‖ ^ 2 + ε) ^ (p / 2 - 1) *
          (∫ r in Ioc (s₁ : ℝ) (s₂ : ℝ), (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) := by
  intro g' g''
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hs₁T : s₁ ≤ T := hs₁₂.trans hs₂T
  have hX₁_meas : StronglyMeasurable[ℱ s₁] (X s₁) :=
    hX.hasContinuousSupMoment.stronglyAdapted hs₁T
  have hcont_add : Continuous (fun v : H ↦ ‖v‖ ^ 2 + ε) :=
    (continuous_norm.pow 2).add continuous_const
  have hcont_g' : Continuous (fun v : H ↦ g' (‖v‖ ^ 2)) :=
    continuous_const.mul (hcont_add.rpow_const fun _ ↦ Or.inl (by positivity))
  have hcont_g'' : Continuous (fun v : H ↦ g'' (‖v‖ ^ 2)) :=
    continuous_const.mul (hcont_add.rpow_const fun _ ↦ Or.inl (by positivity))
  let M₁ : ℝ := (p / 2) * max (ε ^ (p / 2 - 1)) ((R ^ 2 + ε) ^ (p / 2 - 1))
  let M₂ : ℝ := (p / 2) * (p / 2 - 1) * max (ε ^ (p / 2 - 2)) ((R ^ 2 + ε) ^ (p / 2 - 2))
  have hg'_nn (ω : Ω) : 0 ≤ g' (‖X s₁ ω‖ ^ 2) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _)
  have hg''_nn (ω : Ω) : 0 ≤ g'' (‖X s₁ ω‖ ^ 2) :=
    mul_nonneg (by nlinarith) (Real.rpow_nonneg (by positivity) _)
  have hg'_le (ω : Ω) : g' (‖X s₁ ω‖ ^ 2) ≤ M₁ :=
    mul_le_mul_of_nonneg_left (rpow_add_le_max hε (sq_nonneg _)
      (pow_le_pow_left₀ (norm_nonneg _) (hX_bd ω) 2)) (by linarith)
  have hg''_le (ω : Ω) : g'' (‖X s₁ ω‖ ^ 2) ≤ M₂ :=
    mul_le_mul_of_nonneg_left (rpow_add_le_max hε (sq_nonneg _)
      (pow_le_pow_left₀ (norm_nonneg _) (hX_bd ω) 2)) (by nlinarith)
  have hM₁_nn : 0 ≤ M₁ := mul_nonneg (by linarith)
    ((Real.rpow_nonneg hε.le _).trans (le_max_left _ _))
  have hM₂_nn : 0 ≤ M₂ := mul_nonneg (by nlinarith)
    ((Real.rpow_nonneg hε.le _).trans (le_max_left _ _))
  have hmem_iff (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) (s₂ : ℝ)) :
      r.toNNReal ∈ Ioc s₁ s₂ ↔ r ∈ Ioc (s₁ : ℝ) (s₂ : ℝ) := by
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by simpa [Real.coe_toNNReal r hr.1.le] using NNReal.coe_lt_coe.mpr h1,
        by simpa [Real.coe_toNNReal r hr.1.le] using NNReal.coe_le_coe.mpr h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Real.lt_toNNReal_iff_coe_lt.mpr h1, Real.toNNReal_le_iff_le_coe.mpr h2⟩
  have hinter : Ioc (0 : ℝ) (s₂ : ℝ) ∩ Ioc (s₁ : ℝ) (s₂ : ℝ) = Ioc (s₁ : ℝ) (s₂ : ℝ) :=
    inter_eq_self_of_subset_right (Ioc_subset_Ioc_left s₁.val_nonneg)
  constructor
  · let L : Ω → (H →L[ℝ] ℝ) := fun ω ↦ (2 * g' (‖X s₁ ω‖ ^ 2)) • innerSL ℝ (X s₁ ω)
    have hL_meas : StronglyMeasurable[ℱ s₁] L :=
      ((continuous_const.mul hcont_g').smul
        (InnerProductSpace.toDual ℝ H).continuous).comp_stronglyMeasurable hX₁_meas
    have hL_bd (ω : Ω) : ‖L ω‖ ≤ 2 * M₁ * R := by
      dsimp only [L]
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hg'_nn ω]), norm_innerSL_eq]
      exact mul_le_mul (by linarith [hg'_le ω]) (hX_bd ω) (norm_nonneg _) (by linarith)
    have hWL := hX.indicator_Ioc_comp_left hβ hs₁₂ hs₂T hL_meas (by positivity) hL_bd
    simpa only [L, max_eq_left hs₁₂, min_self, smul_apply, innerSL_apply_apply, smul_eq_mul]
      using hWL.integral_eq_zero hs₂T
  · let M : Ω → (H →L[ℝ] H) :=
      fun ω ↦ Real.sqrt (g' (‖X s₁ ω‖ ^ 2)) • ContinuousLinearMap.id ℝ H
    have hM_meas : StronglyMeasurable[ℱ s₁] M :=
      ((Real.continuous_sqrt.comp hcont_g').smul continuous_const).comp_stronglyMeasurable
        hX₁_meas
    have hM_bd (ω : Ω) : ‖M ω‖ ≤ Real.sqrt M₁ := by
      dsimp only [M]
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) ContinuousLinearMap.norm_id_le).trans
        (Real.sqrt_le_sqrt (hg'_le ω))
    have hWM := hX.indicator_Ioc_comp_left hβ hs₁₂ hs₂T hM_meas (Real.sqrt_nonneg _) hM_bd
    have hM_eq : ∫ ω, g' (‖X s₁ ω‖ ^ 2) * ‖X s₂ ω - X s₁ ω‖ ^ 2 ∂P =
        ∫ ω, g' (‖X s₁ ω‖ ^ 2) *
          (∫ r in Ioc (s₁ : ℝ) (s₂ : ℝ), (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P := by
      have hiso := hWM.integral_norm_sq_eq hs₂T
      have hlhs : (fun ω ↦ ‖M ω (X (min (max s₂ s₁) s₂) ω - X s₁ ω)‖ ^ 2) =
          fun ω ↦ g' (‖X s₁ ω‖ ^ 2) * ‖X s₂ ω - X s₁ ω‖ ^ 2 := by
        funext ω
        simp only [M, max_eq_left hs₁₂, min_self, smul_apply, ContinuousLinearMap.id_apply,
          norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hg'_nn ω)]
      rw [hlhs] at hiso
      refine hiso.trans (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_))
      dsimp only
      rw [integral_Icc_eq_integral_Ioc]
      have hrew : ∫ r in Ioc (0 : ℝ) (s₂ : ℝ),
          (if r.toNNReal ∈ Ioc s₁ s₂ then (M ω).comp (Ψ r.toNNReal ω)
            else 0).hilbertSchmidtNorm ^ 2 =
          ∫ r in Ioc (0 : ℝ) (s₂ : ℝ), (Ioc (s₁ : ℝ) (s₂ : ℝ)).indicator
            (fun r : ℝ ↦ g' (‖X s₁ ω‖ ^ 2) * (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2) r := by
        refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
        by_cases hmem : r ∈ Ioc (s₁ : ℝ) (s₂ : ℝ)
        · rw [Set.indicator_of_mem hmem, ite_eq_left_iff.mpr
          fun hn ↦ absurd ((hmem_iff r hr).mpr hmem) hn]
          have hcomp : (M ω).comp (Ψ r.toNNReal ω) =
              Real.sqrt (g' (‖X s₁ ω‖ ^ 2)) • Ψ r.toNNReal ω := by ext u; simp [M]
          rw [hcomp, ContinuousLinearMap.hilbertSchmidtNorm_smul, mul_pow,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hg'_nn ω)]
        · rw [Set.indicator_of_notMem hmem,
            ite_eq_right_iff.mpr fun h ↦ absurd ((hmem_iff r hr).mp h) hmem,
            ContinuousLinearMap.hilbertSchmidtNorm_zero, zero_pow two_ne_zero]
      rw [hrew, setIntegral_indicator measurableSet_Ioc, hinter, integral_const_mul]
    let N : Ω → (H →L[ℝ] ℝ) :=
      fun ω ↦ Real.sqrt (2 * g'' (‖X s₁ ω‖ ^ 2)) • innerSL ℝ (X s₁ ω)
    have hN_meas : StronglyMeasurable[ℱ s₁] N :=
      ((Real.continuous_sqrt.comp (continuous_const.mul hcont_g'')).smul
        (InnerProductSpace.toDual ℝ H).continuous).comp_stronglyMeasurable hX₁_meas
    have hN_bd (ω : Ω) : ‖N ω‖ ≤ Real.sqrt (2 * M₂) * R := by
      dsimp only [N]
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_innerSL_eq]
      exact mul_le_mul (Real.sqrt_le_sqrt (by linarith [hg''_le ω])) (hX_bd ω)
        (norm_nonneg _) (Real.sqrt_nonneg _)
    have hWN := hX.indicator_Ioc_comp_left hβ hs₁₂ hs₂T hN_meas (by positivity) hN_bd
    have hQ_int := integrable_setIntegral_Ioc_hs_le hs₁₂ hs₂T hX
    have h1_int : Integrable (fun ω ↦ g' (‖X s₁ ω‖ ^ 2) *
        ∫ r in Ioc (s₁ : ℝ) (s₂ : ℝ), (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
      refine (hQ_int.const_mul M₁).mono'
        (((hcont_g'.comp_stronglyMeasurable hX₁_meas).mono (ℱ.le _)).aestronglyMeasurable.mul
          hQ_int.aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
      have hnn := setIntegral_nonneg (μ := volume) (s := Ioc (s₁ : ℝ) (s₂ : ℝ)) measurableSet_Ioc
        fun r _ ↦ sq_nonneg (Ψ (Real.toNNReal r) ω).hilbertSchmidtNorm
      rw [Real.norm_of_nonneg (mul_nonneg (hg'_nn ω) hnn)]
      exact mul_le_mul_of_nonneg_right (hg'_le ω) hnn
    have h2_int : Integrable (fun ω ↦ 2 * g'' (‖X s₁ ω‖ ^ 2) * (‖X s₁ ω‖ ^ 2 + ε) *
        ∫ r in Ioc (s₁ : ℝ) (s₂ : ℝ), (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
      have hcoef_cont : Continuous (fun v : H ↦ 2 * g'' (‖v‖ ^ 2) * (‖v‖ ^ 2 + ε)) :=
        (continuous_const.mul hcont_g'').mul hcont_add
      refine (hQ_int.const_mul (2 * M₂ * (R ^ 2 + ε))).mono'
        (((hcoef_cont.comp_stronglyMeasurable hX₁_meas).mono (ℱ.le _)).aestronglyMeasurable.mul
          hQ_int.aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
      have hnn := setIntegral_nonneg (μ := volume) (s := Ioc (s₁ : ℝ) (s₂ : ℝ)) measurableSet_Ioc
        fun r _ ↦ sq_nonneg (Ψ (Real.toNNReal r) ω).hilbertSchmidtNorm
      have hx2 : ‖X s₁ ω‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hX_bd ω) 2
      have hpos_prod : 0 ≤ 2 * g'' (‖X s₁ ω‖ ^ 2) * (‖X s₁ ω‖ ^ 2 + ε) *
          ∫ r in Ioc (s₁ : ℝ) (s₂ : ℝ), (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2 :=
        mul_nonneg (mul_nonneg (by linarith [hg''_nn ω]) (by positivity)) hnn
      rw [Real.norm_of_nonneg hpos_prod]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith [hg''_le ω]) (by linarith) (by positivity) (by linarith)) hnn
    have hN_le : ∫ ω, 2 * g'' (‖X s₁ ω‖ ^ 2) * ⟪X s₁ ω, X s₂ ω - X s₁ ω⟫_ℝ ^ 2 ∂P ≤
        ∫ ω, 2 * g'' (‖X s₁ ω‖ ^ 2) * (‖X s₁ ω‖ ^ 2 + ε) *
          (∫ r in Ioc (s₁ : ℝ) (s₂ : ℝ), (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P := by
      have hiso := hWN.integral_norm_sq_eq hs₂T
      have hlhs : (fun ω ↦ ‖N ω (X (min (max s₂ s₁) s₂) ω - X s₁ ω)‖ ^ 2) =
          fun ω ↦ 2 * g'' (‖X s₁ ω‖ ^ 2) * ⟪X s₁ ω, X s₂ ω - X s₁ ω⟫_ℝ ^ 2 := by
        funext ω
        have hsq : Real.sqrt (2 * g'' (‖X s₁ ω‖ ^ 2)) ^ 2 = 2 * g'' (‖X s₁ ω‖ ^ 2) :=
          Real.sq_sqrt (by linarith [hg''_nn ω])
        simp only [N, max_eq_left hs₁₂, min_self, smul_apply, innerSL_apply_apply, smul_eq_mul,
          Real.norm_eq_abs, sq_abs, mul_pow, hsq]
      rw [hlhs] at hiso
      rw [hiso]
      have hWN_int := integrable_setIntegral_Icc_hs_le hs₂T hWN
      refine integral_mono_ae hWN_int h2_int ?_
      filter_upwards [hWN.ae_integrableOn_hilbertSchmidtNorm_sq,
        hX.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hNω hXω
      rw [integral_Icc_eq_integral_Ioc]
      have hX_Ioc : IntegrableOn (fun r : ℝ ↦ (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2)
          (Ioc (s₁ : ℝ) (s₂ : ℝ)) :=
        hXω.mono_set (Ioc_subset_Icc_self.trans
          (Icc_subset_Icc s₁.val_nonneg (NNReal.coe_le_coe.mpr hs₂T)))
      have hmeas_Ioc : MeasurableSet (Ioc (s₁ : ℝ) (s₂ : ℝ)) := measurableSet_Ioc
      have hdom_int : IntegrableOn (fun r : ℝ ↦ (Ioc (s₁ : ℝ) (s₂ : ℝ)).indicator
          (fun r : ℝ ↦ 2 * g'' (‖X s₁ ω‖ ^ 2) * (‖X s₁ ω‖ ^ 2 + ε) *
            (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2) r) (Ioc (0 : ℝ) (s₂ : ℝ)) := by
        rw [IntegrableOn, integrable_indicator_iff hmeas_Ioc]
        exact (hX_Ioc.const_mul _).mono_measure
          (Measure.restrict_mono Subset.rfl Measure.restrict_le_self)
      have hle_Ioc : ∫ r in Ioc (0 : ℝ) (s₂ : ℝ),
          (if r.toNNReal ∈ Ioc s₁ s₂ then
            (N ω).comp (Ψ r.toNNReal ω) else 0).hilbertSchmidtNorm ^ 2 ≤
          ∫ r in Ioc (0 : ℝ) (s₂ : ℝ), (Ioc (s₁ : ℝ) (s₂ : ℝ)).indicator
            (fun r : ℝ ↦ 2 * g'' (‖X s₁ ω‖ ^ 2) * (‖X s₁ ω‖ ^ 2 + ε) *
              (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2) r := by
        refine setIntegral_mono_on
          (hNω.mono_set (Ioc_subset_Icc_self.trans
            (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hs₂T))))
          hdom_int measurableSet_Ioc fun r hr ↦ ?_
        by_cases hmem : r ∈ Ioc (s₁ : ℝ) (s₂ : ℝ)
        · rw [Set.indicator_of_mem hmem,
            ite_eq_left_iff.mpr fun hn ↦ absurd ((hmem_iff r hr).mpr hmem) hn]
          have hrT : r.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans hs₂T
          have hhs := hilbertSchmidtNorm_comp_left_le (hX.isHilbertSchmidt hrT ω) (N ω)
          have hsq := pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) hhs 2
          rw [mul_pow] at hsq
          have hNnorm : ‖N ω‖ ^ 2 = 2 * g'' (‖X s₁ ω‖ ^ 2) * ‖X s₁ ω‖ ^ 2 := by
            dsimp only [N]
            rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_innerSL_eq,
              mul_pow, Real.sq_sqrt (by linarith [hg''_nn ω])]
          rw [hNnorm] at hsq
          exact hsq.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖X s₁ ω‖])
              (by linarith [hg''_nn ω])) (sq_nonneg _))
        · rw [Set.indicator_of_notMem hmem,
            ite_eq_right_iff.mpr fun h ↦ absurd ((hmem_iff r hr).mp h) hmem,
            ContinuousLinearMap.hilbertSchmidtNorm_zero, zero_pow two_ne_zero]
      exact hle_Ioc.trans_eq (by rw [setIntegral_indicator measurableSet_Ioc, hinter,
        integral_const_mul])
    have hcomb (ω : Ω) :
        g' (‖X s₁ ω‖ ^ 2) + 2 * g'' (‖X s₁ ω‖ ^ 2) * (‖X s₁ ω‖ ^ 2 + ε) =
          (p * (p - 1) / 2) * (‖X s₁ ω‖ ^ 2 + ε) ^ (p / 2 - 1) := by
      dsimp only [g', g'']
      have hpos : 0 < ‖X s₁ ω‖ ^ 2 + ε := by positivity
      have hrpow : (‖X s₁ ω‖ ^ 2 + ε) ^ (p / 2 - 2) * (‖X s₁ ω‖ ^ 2 + ε) =
          (‖X s₁ ω‖ ^ 2 + ε) ^ (p / 2 - 1) := by
        have h1 : (‖X s₁ ω‖ ^ 2 + ε) ^ (p / 2 - 2) * (‖X s₁ ω‖ ^ 2 + ε) ^ (1 : ℝ) =
            (‖X s₁ ω‖ ^ 2 + ε) ^ (p / 2 - 2 + 1) := (Real.rpow_add hpos _ _).symm
        rw [Real.rpow_one] at h1
        exact h1.trans (by ring_nf)
      calc (p / 2) * (‖X s₁ ω‖ ^ 2 + ε) ^ (p / 2 - 1) +
            2 * ((p / 2) * (p / 2 - 1) * (‖X s₁ ω‖ ^ 2 + ε) ^ (p / 2 - 2)) *
              (‖X s₁ ω‖ ^ 2 + ε)
          = (p / 2) * (‖X s₁ ω‖ ^ 2 + ε) ^ (p / 2 - 1) +
            2 * (p / 2) * (p / 2 - 1) *
              ((‖X s₁ ω‖ ^ 2 + ε) ^ (p / 2 - 2) * (‖X s₁ ω‖ ^ 2 + ε)) := by ring
        _ = (p / 2) * (‖X s₁ ω‖ ^ 2 + ε) ^ (p / 2 - 1) +
            2 * (p / 2) * (p / 2 - 1) * (‖X s₁ ω‖ ^ 2 + ε) ^ (p / 2 - 1) := by rw [hrpow]
        _ = (p * (p - 1) / 2) * (‖X s₁ ω‖ ^ 2 + ε) ^ (p / 2 - 1) := by ring
    calc ∫ ω, g' (‖X s₁ ω‖ ^ 2) * ‖X s₂ ω - X s₁ ω‖ ^ 2 ∂P +
          ∫ ω, 2 * g'' (‖X s₁ ω‖ ^ 2) * ⟪X s₁ ω, X s₂ ω - X s₁ ω⟫_ℝ ^ 2 ∂P
        ≤ ∫ ω, g' (‖X s₁ ω‖ ^ 2) *
            (∫ r in Ioc (s₁ : ℝ) (s₂ : ℝ), (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P +
          ∫ ω, 2 * g'' (‖X s₁ ω‖ ^ 2) * (‖X s₁ ω‖ ^ 2 + ε) *
            (∫ r in Ioc (s₁ : ℝ) (s₂ : ℝ), (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P := by
          rw [hM_eq]; linarith
      _ = ∫ ω, (p * (p - 1) / 2) * ((‖X s₁ ω‖ ^ 2 + ε) ^ (p / 2 - 1) *
            (∫ r in Ioc (s₁ : ℝ) (s₂ : ℝ), (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2)) ∂P := by
          rw [← integral_add h1_int h2_int]
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          have hc := hcomb ω
          calc g' (‖X s₁ ω‖ ^ 2) *
                (∫ r in Ioc (s₁ : ℝ) (s₂ : ℝ), (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2) +
                2 * g'' (‖X s₁ ω‖ ^ 2) * (‖X s₁ ω‖ ^ 2 + ε) *
                (∫ r in Ioc (s₁ : ℝ) (s₂ : ℝ), (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2)
              = (g' (‖X s₁ ω‖ ^ 2) + 2 * g'' (‖X s₁ ω‖ ^ 2) * (‖X s₁ ω‖ ^ 2 + ε)) *
                (∫ r in Ioc (s₁ : ℝ) (s₂ : ℝ), (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2) := by ring
            _ = (p * (p - 1) / 2) * ((‖X s₁ ω‖ ^ 2 + ε) ^ (p / 2 - 1) *
                (∫ r in Ioc (s₁ : ℝ) (s₂ : ℝ), (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2)) := by
                rw [hc]; ring
      _ = (p * (p - 1) / 2) * ∫ ω, (‖X s₁ ω‖ ^ 2 + ε) ^ (p / 2 - 1) *
            (∫ r in Ioc (s₁ : ℝ) (s₂ : ℝ), (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P :=
          integral_const_mul _ _

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma tendsto_dyadic_sup_inc_zero {u : ℝ≥0} {f : ℝ≥0 → H}
    (hf : ContinuousOn f (Iic u)) :
    Tendsto (fun m : ℕ ↦ (Finset.range (2 ^ m)).sup'
        ⟨0, Finset.mem_range.mpr (by positivity)⟩
        (fun k ↦ ‖f (((k + 1 : ℕ) / (2 ^ m : ℝ≥0)) * u) - f (((k : ℝ≥0) / (2 ^ m : ℝ≥0)) * u)‖))
      atTop (𝓝 0) := by
  have hunif : UniformContinuousOn f (Iic u) :=
    (isCompact_Iic_nnreal u).uniformContinuousOn_of_continuous hf
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif (η / 2) (by positivity)
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp (tendsto_dyadic_step_zero u)) δ hδ
  refine ⟨M, fun m hm ↦ ?_⟩
  have hstep_nn : (0 : ℝ) ≤ (u : ℝ) / (2 : ℝ) ^ m := div_nonneg u.val_nonneg (by positivity)
  have hstep_lt : (u : ℝ) / (2 : ℝ) ^ m < δ := by
    have h := hM m hm
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hstep_nn] at h
  have hnn : 0 ≤ (Finset.range (2 ^ m)).sup' ⟨0, Finset.mem_range.mpr (by positivity)⟩
      (fun k ↦
        ‖f (((k + 1 : ℕ) / (2 ^ m : ℝ≥0)) * u) - f (((k : ℝ≥0) / (2 ^ m : ℝ≥0)) * u)‖) :=
    (norm_nonneg _).trans (Finset.le_sup' (f := fun k ↦
      ‖f (((k + 1 : ℕ) / (2 ^ m : ℝ≥0)) * u) - f (((k : ℝ≥0) / (2 ^ m : ℝ≥0)) * u)‖)
      (Finset.mem_range.mpr (by positivity)))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hsup_le : (Finset.range (2 ^ m)).sup' ⟨0, Finset.mem_range.mpr (by positivity)⟩
      (fun k ↦ ‖f (((k + 1 : ℕ) / (2 ^ m : ℝ≥0)) * u) -
        f (((k : ℝ≥0) / (2 ^ m : ℝ≥0)) * u)‖) ≤ η / 2 := by
    refine Finset.sup'_le _ _ fun k hk ↦ ?_
    have hk_lt : k < 2 ^ m := Finset.mem_range.mp hk
    have hdist : dist (((k + 1 : ℕ) / (2 ^ m : ℝ≥0)) * u) (((k : ℝ≥0) / (2 ^ m : ℝ≥0)) *
      u) < δ := by
      rw [NNReal.dist_eq, dyadic_step_sub, abs_of_nonneg hstep_nn]
      exact hstep_lt
    have hlt := hδ_unif _ (dyadic_pt_le_end u (Nat.succ_le_of_lt hk_lt))
      _ (dyadic_pt_le_end u hk_lt.le) hdist
    rw [dist_eq_norm] at hlt
    exact hlt.le
  linarith

private lemma tendsto_dyadic_riemann_weight {u : ℝ≥0} {φ : ℝ≥0 → ℝ} {w : ℝ → ℝ}
    (hφ : ContinuousOn φ (Iic u)) (hw : IntegrableOn w (Icc (0 : ℝ) u))
    (hw_nn : ∀ r, 0 ≤ w r) :
    Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range (2 ^ m),
        φ (((k : ℝ≥0) / (2 ^ m : ℝ≥0)) * u) *
          ∫ r in Ioc (((k : ℝ≥0) / (2 ^ m : ℝ≥0) * u : ℝ≥0) : ℝ)
            ((((k + 1 : ℕ) / (2 ^ m : ℝ≥0) * u : ℝ≥0) : ℝ)), w r)
      atTop (𝓝 (∫ r in Icc (0 : ℝ) u, φ r.toNNReal * w r)) := by
  let s : ℕ → ℕ → ℝ≥0 := fun m k ↦ (k : ℝ≥0) / (2 ^ m : ℝ≥0) * u
  let W : ℝ := ∫ r in Icc (0 : ℝ) u, w r
  have hW_nn : 0 ≤ W := setIntegral_nonneg measurableSet_Icc fun r _ ↦ hw_nn r
  have hφw : IntegrableOn (fun r : ℝ ↦ φ r.toNNReal * w r) (Icc (0 : ℝ) u) := by
    have hsm : AEStronglyMeasurable (fun r : ℝ ↦ φ r.toNNReal) (volume.restrict (Icc (0 : ℝ) u)) :=
      (hφ.comp continuous_real_toNNReal.continuousOn fun r (hr : r ∈ Icc (0 : ℝ) u) ↦
        Real.toNNReal_le_iff_le_coe.mpr hr.2).aestronglyMeasurable measurableSet_Icc
    let M := sSup ((fun t : ℝ≥0 ↦ ‖φ t‖) '' Iic u)
    refine (hw.const_mul M).mono' (hsm.mul hw.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    rw [norm_mul, Real.norm_of_nonneg (hw_nn r)]
    exact mul_le_mul_of_nonneg_right
      (norm_le_sSup_image_Iic (Real.toNNReal_le_iff_le_coe.mpr hr.2) hφ) (hw_nn r)
  have hunif : UniformContinuousOn φ (Iic u) :=
    (isCompact_Iic_nnreal u).uniformContinuousOn_of_continuous hφ
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := ε / (2 * (W + 1))
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif η hη
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp (tendsto_dyadic_step_zero u)) δ hδ
  refine ⟨M, fun m hm ↦ ?_⟩
  have hstep_nn : (0 : ℝ) ≤ (u : ℝ) / (2 : ℝ) ^ m := div_nonneg u.val_nonneg (by positivity)
  have hstep_lt : (u : ℝ) / (2 : ℝ) ^ m < δ := by
    have h := hM m hm
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hstep_nn] at h
  rw [Real.dist_eq, setIntegral_Icc_eq_sum_dyadic_Ioc hφw m, ← Finset.sum_sub_distrib]
  have hle : |∑ k ∈ Finset.range (2 ^ m),
      (φ (s m k) * (∫ r in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), w r) -
        ∫ r in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), φ r.toNNReal * w r)| ≤ η * W := by
    calc |∑ k ∈ Finset.range (2 ^ m),
          (φ (s m k) * (∫ r in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), w r) -
            ∫ r in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), φ r.toNNReal * w r)|
        ≤ ∑ k ∈ Finset.range (2 ^ m),
          |φ (s m k) * (∫ r in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), w r) -
            ∫ r in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), φ r.toNNReal * w r| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (2 ^ m),
          ∫ r in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), η * w r := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_lt : k < 2 ^ m := Finset.mem_range.mp hk
          have hsub : Ioc (s m k : ℝ) (s m (k + 1) : ℝ) ⊆ Icc (0 : ℝ) u :=
            Ioc_subset_Icc_self.trans (Icc_subset_Icc (s m k).val_nonneg
              (NNReal.coe_le_coe.mpr (dyadic_pt_le_end u (Nat.succ_le_of_lt hk_lt))))
          have hw_k := hw.mono_set hsub
          have hφw_k := hφw.mono_set hsub
          rw [← integral_const_mul, ← integral_sub (hw_k.const_mul _) hφw_k]
          refine abs_integral_le_integral_abs.trans
            (setIntegral_mono_on ((hw_k.const_mul _).sub hφw_k).abs (hw_k.const_mul η)
              measurableSet_Ioc fun r hr ↦ ?_)
          have hr0 : 0 ≤ r := (s m k).val_nonneg.trans hr.1.le
          have hru : r.toNNReal ≤ u := Real.toNNReal_le_iff_le_coe.mpr (hsub hr).2
          have hdist : dist (s m k) r.toNNReal < δ := by
            rw [NNReal.dist_eq, Real.coe_toNNReal r hr0,
              abs_of_nonpos (sub_nonpos.mpr hr.1.le), neg_sub]
            exact (sub_le_sub_right hr.2 _).trans_lt (by rwa [dyadic_step_sub])
          have hφ_lt : |φ (s m k) - φ r.toNNReal| < η := by
            simpa only [Real.dist_eq] using
              hδ_unif (s m k) (dyadic_pt_le_end u hk_lt.le) r.toNNReal hru hdist
          rw [← sub_mul, abs_mul, abs_of_nonneg (hw_nn r)]
          exact mul_le_mul_of_nonneg_right hφ_lt.le (hw_nn r)
      _ = η * W := by
          simp_rw [integral_const_mul, ← Finset.mul_sum]
          rw [← setIntegral_Icc_eq_sum_dyadic_Ioc hw m]
  have h1 : η * W ≤ ε / 2 := by
    dsimp only [η]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  linarith

omit [TopologicalSpace.SeparableSpace U] [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma measurable_dyadic_sup_inc {u : ℝ≥0} {X : ℝ≥0 → Ω → H}
    (hX_meas : ∀ r ≤ u, StronglyMeasurable (X r)) (m : ℕ) :
    Measurable (fun ω ↦ (Finset.range (2 ^ m)).sup' ⟨0, Finset.mem_range.mpr (by positivity)⟩
      (fun k ↦ ‖X (((k + 1 : ℕ) / (2 ^ m : ℝ≥0)) * u) ω -
        X (((k : ℝ≥0) / (2 ^ m : ℝ≥0)) * u) ω‖)) := by
  let s : ℕ → ℝ≥0 := fun k ↦ (k : ℝ≥0) / (2 ^ m : ℝ≥0) * u
  have hrec : ∀ n (hn : n ≤ 2 ^ m) (hpos : 0 < n),
      Measurable (fun ω ↦ (Finset.range n).sup' ⟨0, Finset.mem_range.mpr hpos⟩
        (fun k ↦ ‖X (s (k + 1)) ω - X (s k) ω‖)) := by
    intro n
    induction n with
    | zero => intro _ hpos; exact absurd hpos (lt_irrefl 0)
    | succ n ih =>
      intro hn _
      by_cases hn0 : n = 0
      · subst hn0
        have heq : (fun ω ↦ (Finset.range 1).sup' ⟨0, Finset.mem_range.mpr Nat.zero_lt_one⟩
            (fun k ↦ ‖X (s (k + 1)) ω - X (s k) ω‖)) = fun ω ↦ ‖X (s 1) ω - X (s 0) ω‖ := by
          funext ω; simp
        rw [heq]
        exact ((hX_meas (s 1) (dyadic_pt_le_end u hn)).sub
          (hX_meas (s 0) (dyadic_pt_le_end u (Nat.zero_le _)))).norm.measurable
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
        have heq : (fun ω ↦ (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
            (fun k ↦ ‖X (s (k + 1)) ω - X (s k) ω‖)) =
            fun ω ↦ ((Finset.range n).sup' ⟨0, Finset.mem_range.mpr hnpos⟩
              (fun k ↦ ‖X (s (k + 1)) ω - X (s k) ω‖)) ⊔ ‖X (s (n + 1)) ω - X (s n) ω‖ := by
          funext ω; simp only [Finset.range_add_one]
          rw [Finset.sup'_insert (H := ⟨0, Finset.mem_range.mpr hnpos⟩), sup_comm]
        rw [heq]
        exact (ih (Nat.le_of_succ_le hn) hnpos).sup
          ((hX_meas (s (n + 1)) (dyadic_pt_le_end u hn)).sub
            (hX_meas (s n) (dyadic_pt_le_end u (Nat.le_of_succ_le hn)))).norm.measurable
  exact hrec (2 ^ m) le_rfl (by positivity)

private lemma smoothed_ito_rpow_le_of_bounded
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T u : ℝ≥0}
    (hu : u ≤ T) {p ε R : ℝ} (hp : 2 < p) (hε : 0 < ε) (hR : 0 < R)
    {Ψ : ℝ≥0 → Ω → (U →L[ℝ] H)} {X : ℝ≥0 → Ω → H}
    (hX : IsCylindricalHSWienerIntegral ℱ P β e T Ψ X)
    (hX_bd : ∀ r ≤ u, ∀ ω, ‖X r ω‖ ≤ R) :
    ∫ ω, ((‖X u ω‖ ^ 2 + ε) ^ (p / 2) - ε ^ (p / 2)) ∂P ≤
      (p * (p - 1) / 2) *
        ∫ ω, (∫ r in Icc (0 : ℝ) u,
          (‖X r.toNNReal ω‖ ^ 2 + ε) ^ (p / 2 - 1) *
            (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let s : ℕ → ℕ → ℝ≥0 := fun m k ↦ (k : ℝ≥0) / (2 ^ m : ℝ≥0) * u
  let g : ℝ → ℝ := fun t ↦ (t + ε) ^ (p / 2)
  let g' : ℝ → ℝ := fun t ↦ (p / 2) * (t + ε) ^ (p / 2 - 1)
  let g'' : ℝ → ℝ := fun t ↦ (p / 2) * (p / 2 - 1) * (t + ε) ^ (p / 2 - 2)
  let M₂ : ℝ := (p / 2) * (p / 2 - 1) * max (ε ^ (p / 2 - 2)) ((R ^ 2 + ε) ^ (p / 2 - 2))
  let M₃ : ℝ := |(p / 2) * (p / 2 - 1) * (p / 2 - 2)| *
    max (ε ^ (p / 2 - 3)) ((R ^ 2 + ε) ^ (p / 2 - 3))
  let C_rem : ℝ := 32 * M₃ * R ^ 3 + 3 * M₂ * R
  have hM₂_nn : 0 ≤ M₂ :=
    mul_nonneg (by nlinarith) ((Real.rpow_nonneg hε.le _).trans (le_max_left _ _))
  have hM₃_nn : 0 ≤ M₃ :=
    mul_nonneg (abs_nonneg _) ((Real.rpow_nonneg hε.le _).trans (le_max_left _ _))
  have hC_nn : 0 ≤ C_rem := by positivity
  let δm : ℕ → Ω → ℝ := fun m ω ↦ (Finset.range (2 ^ m)).sup'
    ⟨0, Finset.mem_range.mpr (by positivity)⟩ (fun k ↦ ‖X (s m (k + 1)) ω - X (s m k) ω‖)
  let Qm : ℕ → Ω → ℝ := fun m ω ↦ ∑ k ∈ Finset.range (2 ^ m), ‖X (s m (k + 1)) ω - X (s m k) ω‖ ^ 2
  let Q : Ω → ℝ := fun ω ↦ ∫ r in Icc (0 : ℝ) u, (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2
  let Rm : ℕ → Ω → ℝ := fun m ω ↦ ∑ k ∈ Finset.range (2 ^ m),
    (‖X (s m k) ω‖ ^ 2 + ε) ^ (p / 2 - 1) *
      (∫ r in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2)
  have hQ_int : Integrable Q P := integrable_setIntegral_Icc_hs_le hu hX
  have hX_meas (r : ℝ≥0) (hr : r ≤ u) : StronglyMeasurable (X r) :=
    (hX.hasContinuousSupMoment.stronglyAdapted (hr.trans hu)).mono (ℱ.le r)
  have hcont_add : Continuous (fun v : H ↦ ‖v‖ ^ 2 + ε) :=
    (continuous_norm.pow 2).add continuous_const
  have hcont_g : Continuous (fun v : H ↦ g (‖v‖ ^ 2)) := hcont_add.rpow_const
    fun _ ↦ Or.inl (by positivity)
  have hcont_g' : Continuous (fun v : H ↦ g' (‖v‖ ^ 2)) :=
    continuous_const.mul (hcont_add.rpow_const fun _ ↦ Or.inl (by positivity))
  have hcont_g'' : Continuous (fun v : H ↦ g'' (‖v‖ ^ 2)) :=
    continuous_const.mul (hcont_add.rpow_const fun _ ↦ Or.inl (by positivity))
  have hcont_w : Continuous (fun v : H ↦ (‖v‖ ^ 2 + ε) ^ (p / 2 - 1)) :=
    hcont_add.rpow_const fun _ ↦ Or.inl (by positivity)
  have hδm_nn (m : ℕ) (ω : Ω) : 0 ≤ δm m ω :=
    (norm_nonneg _).trans (Finset.le_sup' (f := fun k ↦ ‖X (s m (k + 1)) ω - X (s m k) ω‖)
      (Finset.mem_range.mpr (by positivity)))
  have hδm_bd (m : ℕ) (ω : Ω) : δm m ω ≤ 2 * R := Finset.sup'_le _ _ fun k hk ↦ by
    have hk_lt : k < 2 ^ m := Finset.mem_range.mp hk
    have h1 := hX_bd (s m (k + 1)) (dyadic_pt_le_end u (Nat.succ_le_of_lt hk_lt)) ω
    have h2 := hX_bd (s m k) (dyadic_pt_le_end u hk_lt.le) ω
    linarith [norm_sub_le (X (s m (k + 1)) ω) (X (s m k) ω)]
  have hδm_meas (m : ℕ) : Measurable (δm m) := measurable_dyadic_sup_inc hX_meas m
  have hQm_int (m : ℕ) : Integrable (Qm m) P := integrable_finsetSum _ fun k hk ↦ by
    have hk_lt := Finset.mem_range.mp hk
    have hm1 := hX.hasContinuousSupMoment.memLp_eval
      ((dyadic_pt_le_end u (Nat.succ_le_of_lt hk_lt)).trans hu)
    have hm2 := hX.hasContinuousSupMoment.memLp_eval
      ((dyadic_pt_le_end u hk_lt.le).trans hu)
    exact (hm1.sub hm2).norm.integrable_sq
  have hstep_m (m : ℕ) :
      ∫ ω, ((‖X u ω‖ ^ 2 + ε) ^ (p / 2) - ε ^ (p / 2)) ∂P ≤
        (p * (p - 1) / 2) * (∫ ω, Rm m ω ∂P) + C_rem * ∫ ω, δm m ω * Qm m ω ∂P := by
    have hsm_lhs : StronglyMeasurable (fun ω ↦ g (‖X u ω‖ ^ 2) - g 0) :=
      (hcont_g.comp_stronglyMeasurable (hX_meas u le_rfl)).sub stronglyMeasurable_const
    have hlhs_int : Integrable (fun ω ↦ g (‖X u ω‖ ^ 2) - g 0) P :=
      Integrable.of_bound hsm_lhs.aestronglyMeasurable
        ((R ^ 2 + ε) ^ (p / 2) + ε ^ (p / 2)) (Eventually.of_forall fun ω ↦ by
          have h1 : 0 ≤ g (‖X u ω‖ ^ 2) := Real.rpow_nonneg (by positivity) _
          have h2 : g (‖X u ω‖ ^ 2) ≤ (R ^ 2 + ε) ^ (p / 2) := Real.rpow_le_rpow (by positivity)
            (by linarith [pow_le_pow_left₀ (norm_nonneg _) (hX_bd u le_rfl ω) 2]) (by linarith)
          have h3 : g 0 = ε ^ (p / 2) := by simp [g]
          have h4 : 0 ≤ ε ^ (p / 2) := Real.rpow_nonneg hε.le _
          rw [Real.norm_eq_abs, h3, abs_le]; constructor <;> linarith)
    let M₁ : ℝ := (p / 2) * max (ε ^ (p / 2 - 1)) ((R ^ 2 + ε) ^ (p / 2 - 1))
    have ht1_int (k : ℕ) (hk : k < 2 ^ m) : Integrable (fun ω ↦
        2 * g' (‖X (s m k) ω‖ ^ 2) * ⟪X (s m k) ω, X (s m (k + 1)) ω - X (s m k) ω⟫_ℝ) P := by
      have hsm : StronglyMeasurable (fun ω ↦ 2 * g' (‖X (s m k) ω‖ ^ 2) *
          ⟪X (s m k) ω, X (s m (k + 1)) ω - X (s m k) ω⟫_ℝ) :=
        (stronglyMeasurable_const.mul (hcont_g'.comp_stronglyMeasurable
          (hX_meas (s m k) (dyadic_pt_le_end u hk.le)))).mul
          ((hX_meas (s m k) (dyadic_pt_le_end u hk.le)).inner
            ((hX_meas (s m (k + 1)) (dyadic_pt_le_end u (Nat.succ_le_of_lt hk))).sub
              (hX_meas (s m k) (dyadic_pt_le_end u hk.le))))
      refine Integrable.of_bound hsm.aestronglyMeasurable (2 * M₁ * (R * (2 * R)))
        (Eventually.of_forall fun ω ↦ ?_)
      have h1 := hX_bd (s m k) (dyadic_pt_le_end u hk.le) ω
      have h2 := hX_bd (s m (k + 1)) (dyadic_pt_le_end u (Nat.succ_le_of_lt hk)) ω
      have hg'_nn : 0 ≤ g' (‖X (s m k) ω‖ ^ 2) :=
        mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _)
      have hg'_le : g' (‖X (s m k) ω‖ ^ 2) ≤ M₁ := mul_le_mul_of_nonneg_left
        (rpow_add_le_max hε (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) h1 2)) (by linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul (by linarith) ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul h1 ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _) hR.le))
        (abs_nonneg _) (by linarith)
    have ht2_int (k : ℕ) (hk : k < 2 ^ m) : Integrable (fun ω ↦
        g' (‖X (s m k) ω‖ ^ 2) * ‖X (s m (k + 1)) ω - X (s m k) ω‖ ^ 2) P := by
      have hsm := (hcont_g'.comp_stronglyMeasurable
          (hX_meas (s m k) (dyadic_pt_le_end u hk.le))).mul
        (((hX_meas (s m (k + 1)) (dyadic_pt_le_end u (Nat.succ_le_of_lt hk))).sub
          (hX_meas (s m k) (dyadic_pt_le_end u hk.le))).norm.pow 2)
      refine Integrable.of_bound hsm.aestronglyMeasurable (M₁ * (2 * R) ^ 2)
        (Eventually.of_forall fun ω ↦ ?_)
      have h1 := hX_bd (s m k) (dyadic_pt_le_end u hk.le) ω
      have h2 := hX_bd (s m (k + 1)) (dyadic_pt_le_end u (Nat.succ_le_of_lt hk)) ω
      have hg'_nn : 0 ≤ g' (‖X (s m k) ω‖ ^ 2) :=
        mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _)
      have hg'_le : g' (‖X (s m k) ω‖ ^ 2) ≤ M₁ := mul_le_mul_of_nonneg_left
        (rpow_add_le_max hε (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) h1 2)) (by linarith)
      rw [Real.norm_of_nonneg (mul_nonneg hg'_nn (sq_nonneg _))]
      have hdiff_sq : ‖X (s m (k + 1)) ω - X (s m k) ω‖ ^ 2 ≤ (2 * R) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2
      exact mul_le_mul hg'_le hdiff_sq (sq_nonneg _) (hg'_nn.trans hg'_le)
    have ht3_int (k : ℕ) (hk : k < 2 ^ m) : Integrable (fun ω ↦
        2 * g'' (‖X (s m k) ω‖ ^ 2) * ⟪X (s m k) ω, X (s m (k + 1)) ω - X (s m k) ω⟫_ℝ ^ 2) P := by
      have hsm : StronglyMeasurable (fun ω ↦ 2 * g'' (‖X (s m k) ω‖ ^ 2) *
          ⟪X (s m k) ω, X (s m (k + 1)) ω - X (s m k) ω⟫_ℝ ^ 2) :=
        (stronglyMeasurable_const.mul (hcont_g''.comp_stronglyMeasurable
          (hX_meas (s m k) (dyadic_pt_le_end u hk.le)))).mul
          (((hX_meas (s m k) (dyadic_pt_le_end u hk.le)).inner
            ((hX_meas (s m (k + 1)) (dyadic_pt_le_end u (Nat.succ_le_of_lt hk))).sub
              (hX_meas (s m k) (dyadic_pt_le_end u hk.le)))).pow 2)
      refine Integrable.of_bound hsm.aestronglyMeasurable (2 * M₂ * (R * (2 * R)) ^ 2)
        (Eventually.of_forall fun ω ↦ ?_)
      have h1 := hX_bd (s m k) (dyadic_pt_le_end u hk.le) ω
      have h2 := hX_bd (s m (k + 1)) (dyadic_pt_le_end u (Nat.succ_le_of_lt hk)) ω
      have hg''_nn : 0 ≤ g'' (‖X (s m k) ω‖ ^ 2) :=
        mul_nonneg (by nlinarith) (Real.rpow_nonneg (by positivity) _)
      have hg''_le : g'' (‖X (s m k) ω‖ ^ 2) ≤ M₂ := mul_le_mul_of_nonneg_left
        (rpow_add_le_max hε (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) h1 2)) (by nlinarith)
      rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (sq_nonneg _))]
      have hin : |⟪X (s m k) ω, X (s m (k + 1)) ω - X (s m k) ω⟫_ℝ| ≤ R * (2 * R) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul h1 ((norm_sub_le _ _).trans (by linarith))
          (norm_nonneg _) hR.le)
      exact mul_le_mul (by linarith) (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hin 2)
        (sq_nonneg _) (by linarith)
    have hδQm_int : Integrable (fun ω ↦ δm m ω * Qm m ω) P :=
      ((hQm_int m).const_mul (2 * R)).mono'
        ((hδm_meas m).aestronglyMeasurable.mul (hQm_int m).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by
          have hq : 0 ≤ Qm m ω := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          rw [Real.norm_of_nonneg (mul_nonneg (hδm_nn m ω) hq)]
          exact mul_le_mul_of_nonneg_right (hδm_bd m ω) hq)
    have hRm_k_int (k : ℕ) (hk : k < 2 ^ m) : Integrable (fun ω ↦
        (‖X (s m k) ω‖ ^ 2 + ε) ^ (p / 2 - 1) *
          (∫ r in Ioc (s m k : ℝ) (s m (k + 1) : ℝ),
            (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2)) P := by
      have hqk := integrable_setIntegral_Ioc_hs_le (dyadic_pt_le u (Nat.le_succ k))
        ((dyadic_pt_le_end u (Nat.succ_le_of_lt hk)).trans hu) hX
      refine (hqk.const_mul ((R ^ 2 + ε) ^ (p / 2 - 1))).mono'
        ((hcont_w.comp_stronglyMeasurable
          (hX_meas (s m k) (dyadic_pt_le_end u hk.le))).aestronglyMeasurable.mul
            hqk.aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
      have hqnn := setIntegral_nonneg (μ := volume) (s := Ioc (s m k : ℝ) (s m (k + 1) : ℝ))
        measurableSet_Ioc fun r _ ↦ sq_nonneg (Ψ r.toNNReal ω).hilbertSchmidtNorm
      have hwnn : 0 ≤ (‖X (s m k) ω‖ ^ 2 + ε) ^ (p / 2 - 1) := Real.rpow_nonneg (by positivity) _
      have hwle : (‖X (s m k) ω‖ ^ 2 + ε) ^ (p / 2 - 1) ≤ (R ^ 2 + ε) ^ (p / 2 - 1) :=
        Real.rpow_le_rpow (by positivity)
          (by have hsq := pow_le_pow_left₀ (norm_nonneg _)
                (hX_bd (s m k) (dyadic_pt_le_end u hk.le) ω) 2
              linarith [hsq]) (by linarith)
      rw [Real.norm_of_nonneg (mul_nonneg hwnn hqnn)]
      exact mul_le_mul_of_nonneg_right hwle hqnn
    have hpt (ω : Ω) : g (‖X u ω‖ ^ 2) - g 0 ≤
        (∑ k ∈ Finset.range (2 ^ m), 2 * g' (‖X (s m k) ω‖ ^ 2) *
          ⟪X (s m k) ω, X (s m (k + 1)) ω - X (s m k) ω⟫_ℝ) +
        (∑ k ∈ Finset.range (2 ^ m), g' (‖X (s m k) ω‖ ^ 2) *
          ‖X (s m (k + 1)) ω - X (s m k) ω‖ ^ 2) +
        (∑ k ∈ Finset.range (2 ^ m), 2 * g'' (‖X (s m k) ω‖ ^ 2) *
          ⟪X (s m k) ω, X (s m (k + 1)) ω - X (s m k) ω⟫_ℝ ^ 2) +
        C_rem * (δm m ω * Qm m ω) := by
      have htele : g (‖X u ω‖ ^ 2) - g 0 =
          ∑ k ∈ Finset.range (2 ^ m), (g (‖X (s m (k + 1)) ω‖ ^ 2) - g (‖X (s m k) ω‖ ^ 2)) := by
        rw [Finset.sum_range_sub (fun k ↦ g (‖X (s m k) ω‖ ^ 2)) (2 ^ m)]
        have hs0 : s m 0 = 0 := by simp [s]
        rw [hs0]; dsimp only [s]; rw [dyadic_pt_end u m, hX.eval_zero ω, norm_zero,
          zero_pow two_ne_zero]
      rw [htele, show C_rem * (δm m ω * Qm m ω) = ∑ k ∈ Finset.range (2 ^ m),
            C_rem * δm m ω * ‖X (s m (k + 1)) ω - X (s m k) ω‖ ^ 2 by
          simp only [Qm, Finset.mul_sum, mul_assoc]]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_lt : k < 2 ^ m := Finset.mem_range.mp hk
      have hstep := norm_sq_add_rpow_step_le hp hε hR
        (hX_bd (s m k) (dyadic_pt_le_end u hk_lt.le) ω)
        (hX_bd (s m (k + 1)) (dyadic_pt_le_end u (Nat.succ_le_of_lt hk_lt)) ω)
      have hδle : ‖X (s m (k + 1)) ω - X (s m k) ω‖ ≤ δm m ω :=
        Finset.le_sup' (f := fun j ↦ ‖X (s m (j + 1)) ω - X (s m j) ω‖) hk
      have hrem_le : C_rem * ‖X (s m (k + 1)) ω - X (s m k) ω‖ *
            ‖X (s m (k + 1)) ω - X (s m k) ω‖ ^ 2 ≤
          C_rem * δm m ω * ‖X (s m (k + 1)) ω - X (s m k) ω‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδle hC_nn) (sq_nonneg _)
      dsimp only [g, g', g'', M₂, M₃, C_rem] at hstep hrem_le ⊢; exact hstep.trans (by linarith)
    have hint_s1 := integrable_finsetSum _ fun k hk ↦ ht1_int k (Finset.mem_range.mp hk)
    have hint_s2 := integrable_finsetSum _ fun k hk ↦ ht2_int k (Finset.mem_range.mp hk)
    have hint_s3 := integrable_finsetSum _ fun k hk ↦ ht3_int k (Finset.mem_range.mp hk)
    have hmon := integral_mono hlhs_int (((hint_s1.fun_add hint_s2).fun_add hint_s3).fun_add
      (hδQm_int.const_mul C_rem)) hpt
    rw [integral_add ((hint_s1.fun_add hint_s2).fun_add hint_s3) (hδQm_int.const_mul C_rem),
      integral_add (hint_s1.fun_add hint_s2) hint_s3, integral_add hint_s1 hint_s2,
        integral_const_mul,
      integral_finsetSum _ fun k hk ↦ ht1_int k (Finset.mem_range.mp hk),
      integral_finsetSum _ fun k hk ↦ ht2_int k (Finset.mem_range.mp hk),
      integral_finsetSum _ fun k hk ↦ ht3_int k (Finset.mem_range.mp hk)] at hmon
    have h1_zero : ∑ k ∈ Finset.range (2 ^ m), ∫ ω, 2 * g' (‖X (s m k) ω‖ ^ 2) *
        ⟪X (s m k) ω, X (s m (k + 1)) ω - X (s m k) ω⟫_ℝ ∂P = 0 := Finset.sum_eq_zero fun k hk ↦
      (dyadic_step_expectations_le hβ (dyadic_pt_le u (Nat.le_succ k))
        ((dyadic_pt_le_end u (Nat.succ_le_of_lt (Finset.mem_range.mp hk))).trans hu)
        hp hε hR hX (hX_bd (s m k) (dyadic_pt_le_end u (Finset.mem_range.mp hk).le))).1
    have h23_le : (∑ k ∈ Finset.range (2 ^ m),
          ∫ ω, g' (‖X (s m k) ω‖ ^ 2) * ‖X (s m (k + 1)) ω - X (s m k) ω‖ ^ 2 ∂P) +
        (∑ k ∈ Finset.range (2 ^ m), ∫ ω, 2 * g'' (‖X (s m k) ω‖ ^ 2) *
          ⟪X (s m k) ω, X (s m (k + 1)) ω - X (s m k) ω⟫_ℝ ^ 2 ∂P) ≤
        (p * (p - 1) / 2) * ∫ ω, Rm m ω ∂P := by
      rw [← Finset.sum_add_distrib,
        integral_finsetSum _ fun k hk ↦ hRm_k_int k (Finset.mem_range.mp hk), Finset.mul_sum]
      exact Finset.sum_le_sum
        fun k hk ↦ (dyadic_step_expectations_le hβ (dyadic_pt_le u (Nat.le_succ k))
        ((dyadic_pt_le_end u (Nat.succ_le_of_lt (Finset.mem_range.mp hk))).trans hu)
        hp hε hR hX (hX_bd (s m k) (dyadic_pt_le_end u (Finset.mem_range.mp hk).le))).2
    have hlhs_eq : (fun ω ↦ g (‖X u ω‖ ^ 2) - g 0) =
        fun ω ↦ (‖X u ω‖ ^ 2 + ε) ^ (p / 2) - ε ^ (p / 2) := by funext ω; simp [g]
    rw [hlhs_eq, h1_zero, zero_add] at hmon
    linarith
  have hrem_lim : Tendsto (fun m ↦ ∫ ω, δm m ω * Qm m ω ∂P) atTop (𝓝 0) := by
    have hδQ_lim : Tendsto (fun m ↦ ∫ ω, δm m ω * Q ω ∂P) atTop (𝓝 0) := by
      suffices h : Tendsto (fun m ↦ ∫ ω, δm m ω * Q ω ∂P) atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) by
        simpa only [integral_zero] using h
      refine tendsto_integral_of_dominated_convergence (fun ω ↦ (2 * R) * Q ω)
        (fun m ↦ (hδm_meas m).aestronglyMeasurable.mul hQ_int.aestronglyMeasurable)
        (hQ_int.const_mul (2 * R)) (fun m ↦ Eventually.of_forall fun ω ↦ ?_)
        (Eventually.of_forall fun ω ↦ ?_)
      · have hqnn : 0 ≤ Q ω := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
        rw [Real.norm_of_nonneg (mul_nonneg (hδm_nn m ω) hqnn)]
        exact mul_le_mul_of_nonneg_right (hδm_bd m ω) hqnn
      · have hcont_u : ContinuousOn (fun t ↦ X t ω) (Set.Iic u) :=
          (hX.hasContinuousSupMoment.continuousOn_path ω).mono (Iic_subset_Iic.mpr hu)
        simpa only [zero_mul] using (tendsto_dyadic_sup_inc_zero hcont_u).mul_const (Q ω)
    have hrhs_lim : Tendsto (fun m ↦ (2 * R) * (∫ ω, |Qm m ω - Q ω| ∂P) +
        ∫ ω, δm m ω * Q ω ∂P) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using ((hX.tendsto_dyadic_quadVar hβ hu).const_mul (2 *
        R)).add hδQ_lim
    refine squeeze_zero (fun m ↦ integral_nonneg fun ω ↦ mul_nonneg (hδm_nn m ω)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (fun m ↦ ?_) hrhs_lim
    have hδQm_int : Integrable (fun ω ↦ δm m ω * Qm m ω) P :=
      ((hQm_int m).const_mul (2 * R)).mono'
        ((hδm_meas m).aestronglyMeasurable.mul (hQm_int m).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by
          have hq : 0 ≤ Qm m ω := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          rw [Real.norm_of_nonneg (mul_nonneg (hδm_nn m ω) hq)]
          exact mul_le_mul_of_nonneg_right (hδm_bd m ω) hq)
    have hδQ_int : Integrable (fun ω ↦ δm m ω * Q ω) P :=
      (hQ_int.const_mul (2 * R)).mono'
        ((hδm_meas m).aestronglyMeasurable.mul hQ_int.aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by
          have hq : 0 ≤ Q ω := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
          rw [Real.norm_of_nonneg (mul_nonneg (hδm_nn m ω) hq)]
          exact mul_le_mul_of_nonneg_right (hδm_bd m ω) hq)
    have habs_int : Integrable (fun ω ↦ 2 * R * |Qm m ω - Q ω|) P :=
      ((hQm_int m).sub hQ_int).abs.const_mul (2 * R)
    rw [← integral_const_mul, ← integral_add habs_int hδQ_int]
    refine integral_mono hδQm_int (habs_int.fun_add hδQ_int)
      fun ω ↦ ?_
    have hdiff : Qm m ω ≤ |Qm m ω - Q ω| + Q ω := by linarith [le_abs_self (Qm m ω - Q ω)]
    have h1 : δm m ω * Qm m ω ≤ δm m ω * |Qm m ω - Q ω| + δm m ω * Q ω := by
      have := mul_le_mul_of_nonneg_left hdiff (hδm_nn m ω); linarith
    have h2 : δm m ω * |Qm m ω - Q ω| ≤ (2 * R) * |Qm m ω - Q ω| :=
      mul_le_mul_of_nonneg_right (hδm_bd m ω) (abs_nonneg _)
    linarith
  have hRm_lim : Tendsto (fun m ↦ ∫ ω, Rm m ω ∂P) atTop
      (𝓝 (∫ ω, (∫ r in Icc (0 : ℝ) u,
        (‖X r.toNNReal ω‖ ^ 2 + ε) ^ (p / 2 - 1) *
          (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ (R ^ 2 + ε) ^ (p / 2 - 1) * Q ω) (fun m ↦ ?_)
      (hQ_int.const_mul _) (fun m ↦ ?_) ?_
    · refine Finset.aestronglyMeasurable_fun_sum _ fun k hk ↦ ?_
      have hk_lt := Finset.mem_range.mp hk
      exact (hcont_w.comp_stronglyMeasurable
        (hX_meas (s m k) (dyadic_pt_le_end u hk_lt.le))).aestronglyMeasurable.mul
        (integrable_setIntegral_Ioc_hs_le (dyadic_pt_le u (Nat.le_succ k))
          ((dyadic_pt_le_end u (Nat.succ_le_of_lt hk_lt)).trans hu) hX).aestronglyMeasurable
    · filter_upwards [hX.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg
        (Real.rpow_nonneg (by positivity) _)
        (setIntegral_nonneg (μ := volume) (s := Ioc (s m k : ℝ) (s m (k + 1) : ℝ))
          measurableSet_Ioc fun r _ ↦ sq_nonneg (Ψ r.toNNReal ω).hilbertSchmidtNorm))]
      have hle : Rm m ω ≤ ∑ k ∈ Finset.range (2 ^ m), (R ^ 2 + ε) ^ (p / 2 - 1) *
          ∫ r in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2 :=
        Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (by positivity)
            (by have hsq := pow_le_pow_left₀ (norm_nonneg _)
                  (hX_bd (s m k) (dyadic_pt_le_end u (Finset.mem_range.mp hk).le) ω) 2
                linarith [hsq])
            (by linarith))
          (setIntegral_nonneg (μ := volume) (s := Ioc (s m k : ℝ) (s m (k + 1) : ℝ))
            measurableSet_Ioc fun r _ ↦ sq_nonneg (Ψ r.toNNReal ω).hilbertSchmidtNorm)
      rwa [← Finset.mul_sum, ← setIntegral_Icc_eq_sum_dyadic_Ioc
        (hω.mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hu))) m] at hle
    · filter_upwards [hX.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
      exact tendsto_dyadic_riemann_weight
        (hcont_w.comp_continuousOn
          ((hX.hasContinuousSupMoment.continuousOn_path ω).mono (Iic_subset_Iic.mpr hu)))
        (hω.mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hu)))
        (fun _ ↦ sq_nonneg _)
  have hrhs_lim : Tendsto (fun m ↦ (p * (p - 1) / 2) * (∫ ω, Rm m ω ∂P) +
      C_rem * ∫ ω, δm m ω * Qm m ω ∂P) atTop
      (𝓝 ((p * (p - 1) / 2) * ∫ ω, (∫ r in Icc (0 : ℝ) u,
        (‖X r.toNNReal ω‖ ^ 2 + ε) ^ (p / 2 - 1) *
          (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P)) := by
    simpa only [mul_zero, add_zero] using
      (hRm_lim.const_mul (p * (p - 1) / 2)).add (hrem_lim.const_mul C_rem)
  exact ge_of_tendsto hrhs_lim (Eventually.of_forall hstep_m)

/-- **$L^p$ ($p > 2$) Itô moment inequality** for uniformly bounded cylindrical Hilbert–Schmidt
Wiener integrals on `[0, u] ⊆ [0, T]`. -/
theorem integral_norm_rpow_le_setIntegral_of_bounded
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T u : ℝ≥0}
    (hu : u ≤ T) {p R : ℝ} (hp : 2 < p) (hR : 0 < R)
    {Ψ : ℝ≥0 → Ω → (U →L[ℝ] H)} {X : ℝ≥0 → Ω → H}
    (hX : IsCylindricalHSWienerIntegral ℱ P β e T Ψ X)
    (hX_bd : ∀ r ≤ u, ∀ ω, ‖X r ω‖ ≤ R) :
    ∫ ω, ‖X u ω‖ ^ p ∂P ≤
      (p * (p - 1) / 2) *
        ∫ ω, (∫ r in Icc (0 : ℝ) u,
          ‖X r.toNNReal ω‖ ^ (p - 2) *
            (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε_pos (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hε_le (n : ℕ) : ε n ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hX_meas : StronglyMeasurable (X u) :=
    (hX.hasContinuousSupMoment.stronglyAdapted hu).mono (ℱ.le u)
  have hQ_int := integrable_setIntegral_Icc_hs_le hu hX
  have hX_prog := hX.hasContinuousSupMoment.isStronglyProgressiveOn
  have hΨ_prog := isStronglyProgressiveOn_hilbertSchmidtNorm_sq e
    hX.isStronglyProgressiveOn (fun _ ht ↦ hX.isHilbertSchmidt ht)
  have hlhs_lim : Tendsto (fun n ↦ ∫ ω, ((‖X u ω‖ ^ 2 + ε n) ^ (p / 2) - (ε n) ^ (p / 2)) ∂P)
      atTop (𝓝 (∫ ω, ‖X u ω‖ ^ p ∂P)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ (R ^ 2 + 1) ^ (p / 2) + 1) (fun n ↦ ?_) (integrable_const _) (fun n ↦ ?_) ?_
    · have hc : Continuous (fun v : H ↦ (‖v‖ ^ 2 + ε n) ^ (p / 2) - (ε n) ^ (p / 2)) :=
        (((continuous_norm.pow 2).add continuous_const).rpow_const
          fun v ↦ Or.inl (by
            simp only [Pi.add_apply, Pi.pow_apply]; linarith [sq_nonneg ‖v‖,
              hε_pos n])).sub continuous_const
      exact (hc.comp_stronglyMeasurable hX_meas).aestronglyMeasurable
    · refine Eventually.of_forall fun ω ↦ ?_
      have h1 : 0 ≤ (‖X u ω‖ ^ 2 + ε n) ^ (p / 2) := Real.rpow_nonneg (by positivity) _
      have h2 : (‖X u ω‖ ^ 2 + ε n) ^ (p / 2) ≤ (R ^ 2 + 1) ^ (p / 2) :=
        Real.rpow_le_rpow (by positivity)
          (by linarith [pow_le_pow_left₀ (norm_nonneg _) (hX_bd u le_rfl ω) 2, hε_le n])
          (by linarith)
      have h3 : 0 ≤ (ε n) ^ (p / 2) := Real.rpow_nonneg (hε_pos n).le _
      have h4 : (ε n) ^ (p / 2) ≤ 1 := by
        simpa using Real.rpow_le_rpow (hε_pos n).le (hε_le n) (by linarith : 0 ≤ p / 2)
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
    · refine Eventually.of_forall fun ω ↦ ?_
      have hc1 : Continuous (fun t : ℝ ↦ t ^ (p / 2)) :=
        continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)
      have hlim1 : Tendsto (fun n ↦ (‖X u ω‖ ^ 2 + ε n) ^ (p / 2)) atTop
          (𝓝 ((‖X u ω‖ ^ 2 + 0) ^ (p / 2))) :=
        (hc1.tendsto _).comp (tendsto_const_nhds.add hε_lim)
      have hlim2 : Tendsto (fun n ↦ (ε n) ^ (p / 2)) atTop (𝓝 ((0 : ℝ) ^ (p / 2))) :=
        (hc1.tendsto 0).comp hε_lim
      have heq : (‖X u ω‖ ^ 2 + 0) ^ (p / 2) - (0 : ℝ) ^ (p / 2) = ‖X u ω‖ ^ p := by
        rw [add_zero, Real.zero_rpow (by linarith : p / 2 ≠ 0), sub_zero,
          ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; ring
      simpa only [heq] using hlim1.sub hlim2
  have hrhs_lim : Tendsto (fun n ↦ ∫ ω, (∫ r in Icc (0 : ℝ) u,
        (‖X r.toNNReal ω‖ ^ 2 + ε n) ^ (p / 2 - 1) *
          (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) atTop
      (𝓝 (∫ ω, (∫ r in Icc (0 : ℝ) u,
        ‖X r.toNNReal ω‖ ^ (p - 2) * (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ (R ^ 2 + 1) ^ (p / 2 - 1) * ∫ r in Icc (0 : ℝ) u,
        (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2) (fun n ↦ ?_)
      (hQ_int.const_mul _) (fun n ↦ ?_) ?_
    · have hprog_n : IsStronglyProgressiveOn ℱ T
          (fun t ω ↦ (‖X t ω‖ ^ 2 + ε n) ^ (p / 2 - 1) * (Ψ t ω).hilbertSchmidtNorm ^ 2) := by
        intro t ht
        have hc : Continuous (fun v : H ↦ (‖v‖ ^ 2 + ε n) ^ (p / 2 - 1)) :=
          (((continuous_norm (E := H)).pow 2).add continuous_const).rpow_const
            fun v ↦ Or.inl (by
            simp only [Pi.add_apply, Pi.pow_apply]; linarith [sq_nonneg ‖v‖, hε_pos n])
        exact (hc.comp_stronglyMeasurable (hX_prog t ht)).mul (hΨ_prog t ht)
      exact ((hprog_n.stronglyMeasurable_setIntegral_Icc hu).mono (ℱ.le u)).aestronglyMeasurable
    · filter_upwards [hX.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
      have hω_u := hω.mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hu))
      have hnn : 0 ≤ ∫ r in Icc (0 : ℝ) u,
          (‖X r.toNNReal ω‖ ^ 2 + ε n) ^ (p / 2 - 1) * (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2 :=
        setIntegral_nonneg measurableSet_Icc fun r _ ↦
          mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
      rw [Real.norm_of_nonneg hnn, ← integral_const_mul]
      have hc : Continuous (fun v : H ↦ (‖v‖ ^ 2 + ε n) ^ (p / 2 - 1)) :=
        ((continuous_norm.pow 2).add continuous_const).rpow_const
          fun v ↦ Or.inl (by
            simp only [Pi.add_apply, Pi.pow_apply]; linarith [sq_nonneg ‖v‖, hε_pos n])
      have hsm_r : AEStronglyMeasurable (fun r : ℝ ↦
          (‖X r.toNNReal ω‖ ^ 2 + ε n) ^ (p / 2 - 1)) (volume.restrict (Icc (0 : ℝ) u)) :=
        (hc.comp_continuousOn
          (((hX.hasContinuousSupMoment.continuousOn_path ω).mono
            (Iic_subset_Iic.mpr hu)).comp continuous_real_toNNReal.continuousOn
              fun r (hr : r ∈ Icc (0 : ℝ) u) ↦ Real.toNNReal_le_iff_le_coe.mpr hr.2)
          ).aestronglyMeasurable measurableSet_Icc
      have hint_n : IntegrableOn (fun r : ℝ ↦
          (‖X r.toNNReal ω‖ ^ 2 + ε n) ^ (p / 2 - 1) *
            (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) u) := by
        refine (hω_u.const_mul ((R ^ 2 + 1) ^ (p / 2 - 1))).mono'
          (hsm_r.mul hω_u.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (by positivity)
            (by have hsq := pow_le_pow_left₀ (norm_nonneg _)
                  (hX_bd r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2) ω) 2
                linarith [hsq, hε_le n])
            (by linarith)) (sq_nonneg _)
      exact setIntegral_mono_on hint_n (hω_u.const_mul _) measurableSet_Icc fun r hr ↦
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
          (by have hsq := pow_le_pow_left₀ (norm_nonneg _)
                (hX_bd r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2) ω) 2
              linarith [hsq, hε_le n])
          (by linarith)) (sq_nonneg _)
    · filter_upwards [hX.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
      have hω_u := hω.mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hu))
      refine tendsto_integral_of_dominated_convergence
        (fun r : ℝ ↦ (R ^ 2 + 1) ^ (p / 2 - 1) * (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (fun n ↦ ?_) (hω_u.const_mul _) (fun n ↦ ?_) ?_
      · have hc : Continuous (fun v : H ↦ (‖v‖ ^ 2 + ε n) ^ (p / 2 - 1)) :=
          ((continuous_norm.pow 2).add continuous_const).rpow_const
            fun v ↦ Or.inl (by
            simp only [Pi.add_apply, Pi.pow_apply]; linarith [sq_nonneg ‖v‖, hε_pos n])
        exact ((hc.comp_continuousOn
          (((hX.hasContinuousSupMoment.continuousOn_path ω).mono
            (Iic_subset_Iic.mpr hu)).comp continuous_real_toNNReal.continuousOn
              fun r (hr : r ∈ Icc (0 : ℝ) u) ↦ Real.toNNReal_le_iff_le_coe.mpr hr.2)
          ).aestronglyMeasurable measurableSet_Icc).mul hω_u.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
          (by have hsq := pow_le_pow_left₀ (norm_nonneg _)
                (hX_bd r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2) ω) 2
              linarith [hsq, hε_le n])
          (by linarith)) (sq_nonneg _)
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with r _
        have hc : Continuous (fun t : ℝ ↦ t ^ (p / 2 - 1)) :=
          continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)
        have hlim := ((hc.tendsto (‖X r.toNNReal ω‖ ^ 2 + 0)).comp
          (tendsto_const_nhds.add hε_lim)).mul_const ((Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2)
        have heq : (‖X r.toNNReal ω‖ ^ 2 + 0) ^ (p / 2 - 1) = ‖X r.toNNReal ω‖ ^ (p - 2) := by
          rw [add_zero, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
          congr 1; ring
        simpa only [Function.comp_def, heq] using hlim
  exact le_of_tendsto_of_tendsto hlhs_lim (hrhs_lim.const_mul (p * (p - 1) / 2))
    (Eventually.of_forall fun n ↦
      smoothed_ito_rpow_le_of_bounded hβ hu hp (hε_pos n) hR hX hX_bd)

end BoundedItoMoment

end ProbabilityTheory
