module

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Transform
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Modular Transformations of Gauss's Ordinary Hypergeometric Function

This module establishes classical modular and higher-degree algebraic transformations for Gauss's
ordinary hypergeometric function `₂F₁(a, b; c; z)` via analytic ODE pullback and regular-singular
uniqueness at the origin (`Complex.eq_zero_of_analytic_ode_zero`) together with the complex
open-rectangle tube lemma (`Complex.exists_complexRect_subset_of_isOpen`):

1. **Cubic Legendre (`(1/2, 1/2; 1)`)** on open preconnected complex domains and `[0, 1)`.
2. **Degree-2 (`(1/4, 3/4; 1) ↔ (1/2, 1/2; 1)`)** on `‖z‖ < 1` and `[0, 1)`.
3. **Degree-2 (`(1/3, 2/3; 1)`)** on open preconnected complex domains and `[0, 1)`.
4. **Quartic (`(1/6, 1/2; 2/3) ↔ (1/2, 1/3; 5/6)`)** on complex domains and `[0, 1)`.
5. **Klein–Ramanujan degree-6 (`(1/12, 5/12; 1) ↔ (1/2, 1/2; 1)`)** on complex domains (`[0, 1/2)`).
6. **Concrete sanity witnesses** at `0`, interior rational points, and `I / 2`.

## Main declarations

* `Complex.ordinaryHypergeometric_half_half_one_cubic_legendre`,
  `Real.ordinaryHypergeometric_half_half_one_cubic_legendre`.
* `Complex.ordinaryHypergeometric_quarter_three_quarters_one_eq_half_half`,
  `Real.ordinaryHypergeometric_quarter_three_quarters_one_eq_half_half`.
* `Complex.ordinaryHypergeometric_one_third_two_thirds_one_deg2`,
  `Real.ordinaryHypergeometric_one_third_two_thirds_one_deg2`.
* `Complex.ordinaryHypergeometric_one_sixth_half_two_thirds_quartic`,
  `Real.ordinaryHypergeometric_one_sixth_half_two_thirds_quartic`.
* `Complex.ordinaryHypergeometric_one_twelfth_five_twelfths_one_deg6`,
  `Real.ordinaryHypergeometric_one_twelfth_five_twelfths_one_deg6`.
* `Real.ordinaryHypergeometric_modular_zero_witnesses`,
  `Real.ordinaryHypergeometric_modular_rational_witnesses`,
  `Complex.ordinaryHypergeometric_quarter_three_quarters_I_div_two_witness`.

## References

* Cetin Hakimoglu-Brown, *On a $_2F_1\big(\frac{1}{4}\big)$-identity due to Gosper*,
  arXiv:2604.04799 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped Topology

section Helpers

open Complex

private lemma analyticOnNhd_of_hasDerivAt {U : Set ℂ} (hUo : IsOpen U) {f f' : ℂ → ℂ}
    (hf : ∀ w ∈ U, HasDerivAt f (f' w) w) : AnalyticOnNhd ℂ f U := by
  have hdiff : DifferentiableOn ℂ f U :=
    fun w hw ↦ (hf w hw).differentiableAt.differentiableWithinAt
  exact hdiff.analyticOnNhd hUo

private lemma analyticAt_deriv_of_hasDerivAt {U : Set ℂ} (hUo : IsOpen U) {f f' : ℂ → ℂ}
    (hf : ∀ w ∈ U, HasDerivAt f (f' w) w) {z : ℂ} (hz : z ∈ U) : AnalyticAt ℂ f' z :=
  ((analyticOnNhd_of_hasDerivAt hUo hf z hz).deriv).congr
    (Filter.eventuallyEq_of_mem (hUo.mem_nhds hz) fun w hw ↦ (hf w hw).deriv)

/-- Shared ODE pullback identity for `₂F₁ a₁ b₁ c₁ (r₁ z) = M z * ₂F₁ a₂ b₂ c₂ (r₂ z)` via
analytic continuation and `Complex.eq_zero_of_analytic_ode_zero`. -/
private lemma ordinaryHypergeometric_comp_eq_mul_comp_of_ode {U : Set ℂ} (hUo : IsOpen U)
    (hUc : IsPreconnected U) (h0 : (0 : ℂ) ∈ U)
    {a₁ b₁ c₁ a₂ b₂ c₂ : ℂ} (hc₁ : ∀ n : ℕ, c₁ + n ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + n ≠ 0)
    {r₁ r₁' r₁'' r₂ r₂' r₂'' M M' M'' : ℂ → ℂ}
    (hr₁_d1 : ∀ w ∈ U, HasDerivAt r₁ (r₁' w) w) (hr₁_d2 : ∀ w ∈ U, HasDerivAt r₁' (r₁'' w) w)
    (hr₂_d1 : ∀ w ∈ U, HasDerivAt r₂ (r₂' w) w) (hr₂_d2 : ∀ w ∈ U, HasDerivAt r₂' (r₂'' w) w)
    (hM_d1 : ∀ w ∈ U, HasDerivAt M (M' w) w) (hM_d2 : ∀ w ∈ U, HasDerivAt M' (M'' w) w)
    (hr₁0 : r₁ 0 = 0) (hr₂0 : r₂ 0 = 0) (hM0 : M 0 = 1) (hr₁'0 : r₁' 0 ≠ 0)
    (hr₁_norm : ∀ z ∈ U, ‖r₁ z‖ < 1) (hr₂_norm : ∀ z ∈ U, ‖r₂ z‖ < 1)
    (hode : ∀ z ∈ U, ∃ κ : ℂ,
      let P := r₁ z * (1 - r₁ z) * r₁' z
      let Q := (c₁ - (a₁ + b₁ + 1) * r₁ z) * r₁' z ^ 2 - r₁ z * (1 - r₁ z) * r₁'' z
      let R := -(a₁ * b₁) * r₁' z ^ 3
      P * M z * r₂' z ^ 2 = κ * (r₂ z * (1 - r₂ z)) ∧
      P * (2 * M' z * r₂' z + M z * r₂'' z) + Q * M z * r₂' z =
        κ * (c₂ - (a₂ + b₂ + 1) * r₂ z) ∧
      P * M'' z + Q * M' z + R * M z = κ * -(a₂ * b₂)) :
    ∀ z ∈ U, ₂F₁ a₁ b₁ c₁ (r₁ z) = M z * ₂F₁ a₂ b₂ c₂ (r₂ z) := by
  let f : ℂ → ℂ := ₂F₁ a₁ b₁ c₁
  let g : ℂ → ℂ := ₂F₁ a₂ b₂ c₂
  let y₁ : ℂ → ℂ := fun z ↦ f (r₁ z)
  let y₂ : ℂ → ℂ := fun z ↦ M z * g (r₂ z)
  let y : ℂ → ℂ := fun z ↦ y₁ z - y₂ z
  have hf_ball := TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a₁ b₁ c₁
  have hg_ball := TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a₂ b₂ c₂
  have hr₁_an := analyticOnNhd_of_hasDerivAt hUo hr₁_d1
  have hr₂_an := analyticOnNhd_of_hasDerivAt hUo hr₂_d1
  have hM_an := analyticOnNhd_of_hasDerivAt hUo hM_d1
  have hr₁'_an := analyticOnNhd_of_hasDerivAt hUo hr₁_d2
  have hy₁_an : AnalyticOnNhd ℂ y₁ U := fun z hz ↦
    (hf_ball (r₁ z) (by simpa [Metric.mem_ball, dist_zero_right] using hr₁_norm z hz)).comp
      (hr₁_an z hz)
  have hy₂_an : AnalyticOnNhd ℂ y₂ U := hM_an.mul fun z hz ↦
    (hg_ball (r₂ z) (by simpa [Metric.mem_ball, dist_zero_right] using hr₂_norm z hz)).comp
      (hr₂_an z hz)
  have hy_an : AnalyticOnNhd ℂ y U := hy₁_an.sub hy₂_an
  let P : ℂ → ℂ := fun z ↦ r₁ z * (1 - r₁ z) * r₁' z
  let Q : ℂ → ℂ := fun z ↦
    (c₁ - (a₁ + b₁ + 1) * r₁ z) * r₁' z ^ 2 - r₁ z * (1 - r₁ z) * r₁'' z
  let R : ℂ → ℂ := fun z ↦ -(a₁ * b₁) * r₁' z ^ 3
  have hy₁_d1 : ∀ w ∈ U, HasDerivAt y₁ (deriv f (r₁ w) * r₁' w) w := fun w hw ↦
    (hf_ball (r₁ w) (by simpa [Metric.mem_ball, dist_zero_right] using hr₁_norm w hw)
      ).differentiableAt.hasDerivAt.comp w (hr₁_d1 w hw)
  have hy₂_d1 : ∀ w ∈ U, HasDerivAt y₂
      (M' w * g (r₂ w) + M w * (deriv g (r₂ w) * r₂' w)) w := fun w hw ↦
    (hM_d1 w hw).fun_mul
      ((hg_ball (r₂ w) (by simpa [Metric.mem_ball, dist_zero_right] using hr₂_norm w hw)
        ).differentiableAt.hasDerivAt.comp w (hr₂_d1 w hw))
  have hy_ode : ∀ᶠ z in 𝓝 (0 : ℂ),
      P z * deriv (deriv y) z + Q z * deriv y z + R z * y z = 0 := by
    filter_upwards [hUo.mem_nhds h0] with z hz
    have hf_at : AnalyticAt ℂ f (r₁ z) :=
      hf_ball (r₁ z) (by simpa [Metric.mem_ball, dist_zero_right] using hr₁_norm z hz)
    have hg_at : AnalyticAt ℂ g (r₂ z) :=
      hg_ball (r₂ z) (by simpa [Metric.mem_ball, dist_zero_right] using hr₂_norm z hz)
    have hf1_d : HasDerivAt (fun w ↦ deriv f (r₁ w)) (deriv (deriv f) (r₁ z) * r₁' z) z :=
      hf_at.deriv.differentiableAt.hasDerivAt.comp z (hr₁_d1 z hz)
    have hg1_d : HasDerivAt (fun w ↦ deriv g (r₂ w)) (deriv (deriv g) (r₂ z) * r₂' z) z :=
      hg_at.deriv.differentiableAt.hasDerivAt.comp z (hr₂_d1 z hz)
    have hg0_d : HasDerivAt (fun w ↦ g (r₂ w)) (deriv g (r₂ z) * r₂' z) z :=
      hg_at.differentiableAt.hasDerivAt.comp z (hr₂_d1 z hz)
    have hy₁_ev : deriv y₁ =ᶠ[𝓝 z] fun w ↦ deriv f (r₁ w) * r₁' w :=
      Filter.eventuallyEq_of_mem (hUo.mem_nhds hz) fun w hw ↦ (hy₁_d1 w hw).deriv
    have hy₂_ev : deriv y₂ =ᶠ[𝓝 z]
        fun w ↦ M' w * g (r₂ w) + M w * (deriv g (r₂ w) * r₂' w) :=
      Filter.eventuallyEq_of_mem (hUo.mem_nhds hz) fun w hw ↦ (hy₂_d1 w hw).deriv
    have hy_ev : deriv y =ᶠ[𝓝 z] fun w ↦ deriv y₁ w - deriv y₂ w :=
      Filter.eventuallyEq_of_mem (hUo.mem_nhds hz) fun w hw ↦
        ((hy₁_an w hw).differentiableAt.hasDerivAt.sub
          (hy₂_an w hw).differentiableAt.hasDerivAt).deriv
    have hy₁_dd : deriv (deriv y₁) z =
        deriv (deriv f) (r₁ z) * r₁' z ^ 2 + deriv f (r₁ z) * r₁'' z := by
      rw [hy₁_ev.deriv_eq, (hf1_d.fun_mul (hr₁_d2 z hz)).deriv]; ring
    have hy₂_dd : deriv (deriv y₂) z = M'' z * g (r₂ z) +
        (2 * M' z * r₂' z + M z * r₂'' z) * deriv g (r₂ z) +
        M z * r₂' z ^ 2 * deriv (deriv g) (r₂ z) := by
      rw [hy₂_ev.deriv_eq, (((hM_d2 z hz).fun_mul hg0_d).fun_add
        ((hM_d1 z hz).fun_mul (hg1_d.fun_mul (hr₂_d2 z hz)))).deriv]; ring
    have hy_d1 : deriv y z = deriv y₁ z - deriv y₂ z :=
      ((hy₁_an z hz).differentiableAt.hasDerivAt.sub
        (hy₂_an z hz).differentiableAt.hasDerivAt).deriv
    have hy_d2 : deriv (deriv y) z = deriv (deriv y₁) z - deriv (deriv y₂) z := by
      rw [hy_ev.deriv_eq]
      exact ((hy₁_an z hz).deriv.differentiableAt.hasDerivAt.sub
        (hy₂_an z hz).deriv.differentiableAt.hasDerivAt).deriv
    have hf_ode := ordinaryHypergeometric_ode a₁ b₁ hc₁ (hr₁_norm z hz)
    have hg_ode := ordinaryHypergeometric_ode a₂ b₂ hc₂ (hr₂_norm z hz)
    change r₁ z * (1 - r₁ z) * deriv (deriv f) (r₁ z) +
        (c₁ - (a₁ + b₁ + 1) * r₁ z) * deriv f (r₁ z) - a₁ * b₁ * f (r₁ z) = 0 at hf_ode
    change r₂ z * (1 - r₂ z) * deriv (deriv g) (r₂ z) +
        (c₂ - (a₂ + b₂ + 1) * r₂ z) * deriv g (r₂ z) - a₂ * b₂ * g (r₂ z) = 0 at hg_ode
    obtain ⟨κ, hκ₁, hκ₂, hκ₃⟩ := hode z hz
    have hy₁_ode : P z * deriv (deriv y₁) z + Q z * deriv y₁ z + R z * y₁ z = 0 := by
      rw [hy₁_dd, (hy₁_d1 z hz).deriv]; dsimp only [P, Q, R, y₁]
      linear_combination r₁' z ^ 3 * hf_ode
    have hy₂_ode : P z * deriv (deriv y₂) z + Q z * deriv y₂ z + R z * y₂ z = 0 := by
      rw [hy₂_dd, (hy₂_d1 z hz).deriv]; dsimp only [P, Q, R, y₂]
      linear_combination deriv (deriv g) (r₂ z) * hκ₁ + deriv g (r₂ z) * hκ₂ +
        g (r₂ z) * hκ₃ + κ * hg_ode
    rw [hy_d2, hy_d1]; dsimp only [y]; linear_combination hy₁_ode - hy₂_ode
  have hP_an : AnalyticAt ℂ P 0 :=
    ((hr₁_an 0 h0).mul (analyticAt_const.sub (hr₁_an 0 h0))).mul (hr₁'_an 0 h0)
  have hQ_an : AnalyticAt ℂ Q 0 :=
    ((analyticAt_const.sub (analyticAt_const.mul (hr₁_an 0 h0))).mul
      ((hr₁'_an 0 h0).pow 2)).sub (((hr₁_an 0 h0).mul (analyticAt_const.sub (hr₁_an 0 h0))).mul
      (analyticAt_deriv_of_hasDerivAt hUo hr₁_d2 h0))
  have hR_an : AnalyticAt ℂ R 0 := analyticAt_const.mul ((hr₁'_an 0 h0).pow 3)
  have hP0_d : HasDerivAt P
      ((r₁' 0 * (1 - r₁ 0) + r₁ 0 * -r₁' 0) * r₁' 0 + r₁ 0 * (1 - r₁ 0) * r₁'' 0) 0 :=
    (((hr₁_d1 0 h0).fun_mul ((hr₁_d1 0 h0).const_sub 1)).fun_mul (hr₁_d2 0 h0))
  have hP0' : deriv P 0 = r₁' 0 ^ 2 := by rw [hP0_d.deriv, hr₁0]; ring
  have hQ0 : Q 0 = c₁ * r₁' 0 ^ 2 := by simp [Q, hr₁0]
  have hy_ev0 : ∀ᶠ z in 𝓝 (0 : ℂ), y z = 0 := by
    refine eq_zero_of_analytic_ode_zero hP_an hQ_an hR_an (hy_an 0 h0) ?_ ?_ ?_ hy_ode
    · simp [P, hr₁0]
    · intro n
      rw [hP0', hQ0, show (n : ℂ) * r₁' 0 ^ 2 + c₁ * r₁' 0 ^ 2 = (c₁ + n) * r₁' 0 ^ 2 by ring]
      exact mul_ne_zero (hc₁ n) (pow_ne_zero 2 hr₁'0)
    · simp only [y, y₁, y₂, f, g, hr₁0, hr₂0, hM0, ordinaryHypergeometric_zero, one_mul, sub_self]
  exact hy₁_an.eqOn_of_preconnected_of_frequently_eq hy₂_an hUc h0
    ((hy_ev0.filter_mono nhdsWithin_le_nhds).frequently.mono fun z hz ↦ sub_eq_zero.mp hz)

/-- Specialization of `ordinaryHypergeometric_comp_eq_mul_comp_of_ode` for a principal power
multiplier `M z = B z ^ p` with `B z ∈ slitPlane` on `U` and `B 0 = 1`. -/
private lemma ordinaryHypergeometric_comp_eq_cpow_mul_comp_of_ode {U : Set ℂ} (hUo : IsOpen U)
    (hUc : IsPreconnected U) (h0 : (0 : ℂ) ∈ U)
    {a₁ b₁ c₁ a₂ b₂ c₂ p : ℂ} (hc₁ : ∀ n : ℕ, c₁ + n ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + n ≠ 0)
    {r₁ r₁' r₁'' r₂ r₂' r₂'' B B' B'' : ℂ → ℂ}
    (hr₁_d1 : ∀ w ∈ U, HasDerivAt r₁ (r₁' w) w) (hr₁_d2 : ∀ w ∈ U, HasDerivAt r₁' (r₁'' w) w)
    (hr₂_d1 : ∀ w ∈ U, HasDerivAt r₂ (r₂' w) w) (hr₂_d2 : ∀ w ∈ U, HasDerivAt r₂' (r₂'' w) w)
    (hB_d1 : ∀ w ∈ U, HasDerivAt B (B' w) w) (hB_d2 : ∀ w ∈ U, HasDerivAt B' (B'' w) w)
    (hB_slit : ∀ w ∈ U, B w ∈ slitPlane)
    (hr₁0 : r₁ 0 = 0) (hr₂0 : r₂ 0 = 0) (hB0 : B 0 = 1) (hr₁'0 : r₁' 0 ≠ 0)
    (hr₁_norm : ∀ z ∈ U, ‖r₁ z‖ < 1) (hr₂_norm : ∀ z ∈ U, ‖r₂ z‖ < 1)
    (hode : ∀ z ∈ U, ∃ κ₀ : ℂ,
      let P := r₁ z * (1 - r₁ z) * r₁' z
      let Q := (c₁ - (a₁ + b₁ + 1) * r₁ z) * r₁' z ^ 2 - r₁ z * (1 - r₁ z) * r₁'' z
      let R := -(a₁ * b₁) * r₁' z ^ 3
      let m₁ := p * B' z / B z
      let m₂ := p * (p - 1) * B' z ^ 2 / B z ^ 2 + p * B'' z / B z
      P * r₂' z ^ 2 = κ₀ * (r₂ z * (1 - r₂ z)) ∧
      P * (2 * m₁ * r₂' z + r₂'' z) + Q * r₂' z =
        κ₀ * (c₂ - (a₂ + b₂ + 1) * r₂ z) ∧
      P * m₂ + Q * m₁ + R = κ₀ * -(a₂ * b₂)) :
    ∀ z ∈ U, ₂F₁ a₁ b₁ c₁ (r₁ z) = B z ^ p * ₂F₁ a₂ b₂ c₂ (r₂ z) := by
  let M : ℂ → ℂ := fun w ↦ B w ^ p
  let M' : ℂ → ℂ := fun w ↦ (p * B' w / B w) * B w ^ p
  let M'' : ℂ → ℂ := fun w ↦ (p * (p - 1) * B' w ^ 2 / B w ^ 2 + p * B'' w / B w) * B w ^ p
  have hM_d1 : ∀ w ∈ U, HasDerivAt M (M' w) w := fun w hw ↦ by
    have hBw : B w ≠ 0 := slitPlane_ne_zero (hB_slit w hw)
    refine ((hB_d1 w hw).cpow_const (hB_slit w hw)).congr_deriv ?_
    rw [cpow_sub _ _ hBw, cpow_one]; dsimp only [M']; field_simp [hBw]
  have hM_d2 : ∀ w ∈ U, HasDerivAt M' (M'' w) w := fun w hw ↦ by
    have hBw : B w ≠ 0 := slitPlane_ne_zero (hB_slit w hw)
    have hlog : HasDerivAt (fun t ↦ p * B' t / B t)
        ((p * B'' w * B w - p * B' w * B' w) / B w ^ 2) w :=
      (((hB_d2 w hw).const_mul p).fun_div (hB_d1 w hw) hBw).congr_deriv (by ring)
    refine (hlog.fun_mul (hM_d1 w hw)).congr_deriv ?_
    dsimp only [M, M', M'']; field_simp [hBw]; ring
  refine ordinaryHypergeometric_comp_eq_mul_comp_of_ode hUo hUc h0 hc₁ hc₂ hr₁_d1 hr₁_d2
    hr₂_d1 hr₂_d2 hM_d1 hM_d2 hr₁0 hr₂0 (by simp [hB0]) hr₁'0 hr₁_norm hr₂_norm
    fun z hz ↦ ?_
  obtain ⟨κ₀, h1, h2, h3⟩ := hode z hz
  exact ⟨κ₀ * B z ^ p, by linear_combination B z ^ p * h1,
    by linear_combination B z ^ p * h2, by linear_combination B z ^ p * h3⟩

private lemma ofReal_ascPochhammer_eval (a : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (a : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ascPochhammer_succ_eval, ih]

private lemma ofReal_ordinaryHypergeometric (a b c x : ℝ) :
    ((₂F₁ a b c x : ℝ) : ℂ) = ₂F₁ (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) := by
  rw [ordinaryHypergeometric_eq_tsum, ordinaryHypergeometric_eq_tsum, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_pow, ofReal_ascPochhammer_eval]

private lemma ofReal_pos_add_natCast_ne_zero {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (r : ℂ) + n ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma isOpen_cond_and_two_norm_lt_one {P : ℂ → Prop} (hP : IsOpen {z : ℂ | P z})
    {f₁ f₂ : ℂ → ℂ} (hf₁ : ContinuousOn f₁ {z : ℂ | P z})
    (hf₂ : ContinuousOn f₂ {z : ℂ | P z}) :
    IsOpen {z : ℂ | P z ∧ ‖f₁ z‖ < 1 ∧ ‖f₂ z‖ < 1} := by
  have h1 : IsOpen {z : ℂ | P z ∧ ‖f₁ z‖ < 1} := by
    rw [show {z : ℂ | P z ∧ ‖f₁ z‖ < 1} = {z : ℂ | P z} ∩ f₁ ⁻¹' {w : ℂ | ‖w‖ < 1} by ext z; simp]
    exact hf₁.isOpen_inter_preimage hP (isOpen_lt continuous_norm continuous_const)
  rw [show {z : ℂ | P z ∧ ‖f₁ z‖ < 1 ∧ ‖f₂ z‖ < 1} =
      {z : ℂ | P z ∧ ‖f₁ z‖ < 1} ∩ f₂ ⁻¹' {w : ℂ | ‖w‖ < 1} by ext z; simp [and_assoc]]
  have hsub1 : {z : ℂ | P z ∧ ‖f₁ z‖ < 1} ⊆ {z : ℂ | P z} := fun _ h ↦ h.1
  exact (hf₂.mono hsub1).isOpen_inter_preimage h1 (isOpen_lt continuous_norm continuous_const)

private lemma complex_eq_of_Icc_subset {x : ℝ} (hx0 : 0 ≤ x) {S : Set ℂ} (hS : IsOpen S)
    (hsub : ∀ t ∈ Icc (0 : ℝ) x, (t : ℂ) ∈ S) {LHS RHS : ℂ → ℂ}
    (hU : ∀ ⦃U : Set ℂ⦄, IsOpen U → IsPreconnected U → (0 : ℂ) ∈ U → U ⊆ S →
      ∀ z ∈ U, LHS z = RHS z) :
    LHS (x : ℂ) = RHS (x : ℂ) := by
  obtain ⟨δ, hδ, hrect⟩ := Complex.exists_complexRect_subset_of_isOpen hx0 hS hsub
  have h0U : (0 : ℂ) ∈ Complex.complexRect (0 - δ) (x + δ) δ := by
    simp only [Complex.mem_complexRect_iff, zero_re, zero_im]
    exact ⟨by linarith, by linarith, by linarith, hδ⟩
  have hxU : (x : ℂ) ∈ Complex.complexRect (0 - δ) (x + δ) δ := by
    simp only [Complex.mem_complexRect_iff, ofReal_re, ofReal_im]
    exact ⟨by linarith, by linarith, by linarith, hδ⟩
  exact hU (Complex.isOpen_complexRect _ _ _) (Complex.isPreconnected_complexRect _ _ _)
    h0U hrect (x : ℂ) hxU

private lemma ofReal_sqrt_eq_cpow {y : ℝ} (hy : 0 ≤ y) :
    ((Real.sqrt y : ℝ) : ℂ) = (y : ℂ) ^ (1 / 2 : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hy]; push_cast; rfl

private lemma cpow_half_re_pos {w : ℂ} (hw : w ∈ slitPlane) : 0 < (w ^ (1 / 2 : ℂ)).re := by
  rw [cpow_def_of_ne_zero (slitPlane_ne_zero hw), exp_re]
  have him : (log w * (1 / 2 : ℂ)).im = w.arg / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, mul_im, ofReal_re, ofReal_im,
      log_im]; ring
  have harg_lt : w.arg < Real.pi := lt_of_le_of_ne (arg_le_pi w) (slitPlane_arg_ne_pi hw)
  have harg_gt : -Real.pi < w.arg := neg_pi_lt_arg w
  rw [him]; exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

private lemma hasDerivAt_cubic_legendre_left {z : ℂ} (hz : 1 + 2 * z ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ w * (2 + w) ^ 3 / (1 + 2 * w) ^ 3)
      (2 * (2 + z) ^ 2 * (1 - z) ^ 2 / (1 + 2 * z) ^ 4) z := by
  let hnum := (hasDerivAt_id' z).fun_mul (((hasDerivAt_id' z).const_add 2).fun_pow 3)
  let hden := (((hasDerivAt_id' z).const_mul 2).const_add 1).fun_pow 3
  refine (hnum.fun_div hden (pow_ne_zero 3 hz)).congr_deriv ?_
  simp only [Nat.cast_ofNat]; field_simp [hz]; ring

private lemma hasDerivAt_cubic_legendre_left_deriv {z : ℂ} (hz : 1 + 2 * z ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ 2 * (2 + w) ^ 2 * (1 - w) ^ 2 / (1 + 2 * w) ^ 4)
      (-36 * (2 + z) * (1 - z) / (1 + 2 * z) ^ 5) z := by
  let h1 := (((hasDerivAt_id' z).const_add 2).fun_pow 2).const_mul 2
  let h2 := ((hasDerivAt_id' z).const_sub 1).fun_pow 2
  let hden := (((hasDerivAt_id' z).const_mul 2).const_add 1).fun_pow 4
  refine ((h1.fun_mul h2).fun_div hden (pow_ne_zero 4 hz)).congr_deriv ?_
  simp only [Nat.cast_ofNat]; field_simp [hz]; ring

private lemma complex_norm_ofReal_div_lt_one {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (hxy : 0 < y - x) : ‖((x : ℂ) / (y : ℂ))‖ < 1 := by
  rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  exact ⟨by linarith [div_nonneg hx hy.le], (div_lt_one hy).mpr (by linarith)⟩

private lemma real_cubic_legendre_left_norm_lt_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ‖(t : ℂ) * (2 + (t : ℂ)) ^ 3 / (1 + 2 * (t : ℂ)) ^ 3‖ < 1 := by
  have hdiff : 0 < (1 + 2 * t) ^ 3 - t * (2 + t) ^ 3 := by
    rw [show (1 + 2 * t) ^ 3 - t * (2 + t) ^ 3 = (1 - t) ^ 3 * (1 + t) by ring]
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    positivity
  simpa [mul_div_assoc] using complex_norm_ofReal_div_lt_one (by positivity) (by positivity) hdiff

private lemma one_add_natCast_ne_zero (n : ℕ) : (1 : ℂ) + n ≠ 0 := by
  simpa using ofReal_pos_add_natCast_ne_zero zero_lt_one n

end Helpers

/-! ### 1. Ramanujan–Borwein Cubic Legendre Transformation -/

namespace Complex

/-- **Complex cubic Legendre modular transformation**: on any open preconnected `U ⊆ ℂ` with
`0 ∈ U` on which `1 + 2 * w ≠ 0`, `‖w * (2 + w) ^ 3 / (1 + 2 * w) ^ 3‖ < 1`, and
`‖w ^ 3 * (2 + w) / (1 + 2 * w)‖ < 1`,
`₂F₁(1/2, 1/2; 1; z(2 + z)^3 / (1 + 2z)^3) = (1 + 2z) * ₂F₁(1/2, 1/2; 1; z^3(2 + z) / (1 + 2z))`.
-/
theorem ordinaryHypergeometric_half_half_one_cubic_legendre {U : Set ℂ} {z : ℂ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (h0 : (0 : ℂ) ∈ U)
    (hdom : ∀ w ∈ U, 1 + 2 * w ≠ 0 ∧
      ‖w * (2 + w) ^ 3 / (1 + 2 * w) ^ 3‖ < 1 ∧ ‖w ^ 3 * (2 + w) / (1 + 2 * w)‖ < 1)
    (hz : z ∈ U) :
    ₂F₁ (1 / 2 : ℂ) (1 / 2) 1 (z * (2 + z) ^ 3 / (1 + 2 * z) ^ 3) =
      (1 + 2 * z) * ₂F₁ (1 / 2 : ℂ) (1 / 2) 1 (z ^ 3 * (2 + z) / (1 + 2 * z)) := by
  refine ordinaryHypergeometric_comp_eq_mul_comp_of_ode hUo hUc h0
    one_add_natCast_ne_zero one_add_natCast_ne_zero
    (r₁ := fun w ↦ w * (2 + w) ^ 3 / (1 + 2 * w) ^ 3)
    (r₁' := fun w ↦ 2 * (2 + w) ^ 2 * (1 - w) ^ 2 / (1 + 2 * w) ^ 4)
    (r₁'' := fun w ↦ -36 * (2 + w) * (1 - w) / (1 + 2 * w) ^ 5)
    (r₂ := fun w ↦ w ^ 3 * (2 + w) / (1 + 2 * w))
    (r₂' := fun w ↦ 6 * w ^ 2 * (1 + w) ^ 2 / (1 + 2 * w) ^ 2)
    (r₂'' := fun w ↦ 12 * w * (1 + w) * (1 + 2 * w + 2 * w ^ 2) / (1 + 2 * w) ^ 3)
    (M := fun w ↦ 1 + 2 * w) (M' := fun _ ↦ 2) (M'' := fun _ ↦ 0)
    (fun w hw ↦ hasDerivAt_cubic_legendre_left (hdom w hw).1)
    (fun w hw ↦ hasDerivAt_cubic_legendre_left_deriv (hdom w hw).1)
    (fun w hw ↦ by
      let hnum := (hasDerivAt_pow 3 w).fun_mul ((hasDerivAt_id' w).const_add 2)
      let hden := ((hasDerivAt_id' w).const_mul 2).const_add 1
      refine (hnum.fun_div hden (hdom w hw).1).congr_deriv ?_
      simp only [Nat.cast_ofNat]; field_simp [(hdom w hw).1]; ring)
    (fun w hw ↦ by
      let hnum := ((hasDerivAt_pow 2 w).const_mul 6).fun_mul
        (((hasDerivAt_id' w).const_add 1).fun_pow 2)
      let hden := (((hasDerivAt_id' w).const_mul 2).const_add 1).fun_pow 2
      refine (hnum.fun_div hden (pow_ne_zero 2 (hdom w hw).1)).congr_deriv ?_
      simp only [Nat.cast_ofNat]; field_simp [(hdom w hw).1]; ring)
    (fun w _ ↦ by simpa using ((hasDerivAt_id' w).const_mul 2).const_add 1)
    (fun w _ ↦ hasDerivAt_const w 2) (by simp) (by simp) (by simp) (by norm_num)
    (fun w hw ↦ (hdom w hw).2.1) (fun w hw ↦ (hdom w hw).2.2) (fun w hw ↦ ?_) z hz
  let s : ℂ := 1 + 2 * w
  have hs_eq : 1 + 2 * w = s := rfl
  have hs : s ≠ 0 := (hdom w hw).1
  refine ⟨s * (72 * w ^ 2 * (2 + w) ^ 4 * (1 - w) ^ 4 * (1 + w) ^ 2 / s ^ 12), ?_, ?_, ?_⟩
  · simp only [hs_eq]; field_simp [hs]; dsimp only [s]; ring
  · simp only [hs_eq]; field_simp [hs]; dsimp only [s]; ring
  · simp only [hs_eq]; field_simp [hs]; dsimp only [s]; ring

end Complex

namespace Real

/-- **Real Ramanujan–Borwein cubic Legendre modular transformation**: for `p ∈ [0, 1)`,
`₂F₁(1/2, 1/2; 1; p(2 + p)^3 / (1 + 2p)^3) = (1 + 2p) * ₂F₁(1/2, 1/2; 1; p^3(2 + p) / (1 + 2p))`.
-/
theorem ordinaryHypergeometric_half_half_one_cubic_legendre {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 (p * (2 + p) ^ 3 / (1 + 2 * p) ^ 3) =
      (1 + 2 * p) * ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 (p ^ 3 * (2 + p) / (1 + 2 * p)) := by
  have hS_open : IsOpen {z : ℂ | 1 + 2 * z ≠ 0 ∧
      ‖z * (2 + z) ^ 3 / (1 + 2 * z) ^ 3‖ < 1 ∧ ‖z ^ 3 * (2 + z) / (1 + 2 * z)‖ < 1} :=
    isOpen_cond_and_two_norm_lt_one
      (isOpen_ne.preimage (continuous_const.add (continuous_const.mul continuous_id)))
      ((continuous_id.mul ((continuous_const.add continuous_id).pow 3)).continuousOn.div
        (((continuous_const.add (continuous_const.mul continuous_id)).pow 3).continuousOn)
        fun w hw ↦ pow_ne_zero 3 hw)
      (((continuous_id.pow 3).mul (continuous_const.add continuous_id)).continuousOn.div
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn fun _ hw ↦ hw)
  have hsub : ∀ t ∈ Icc (0 : ℝ) p, 1 + 2 * (t : ℂ) ≠ 0 ∧
      ‖(t : ℂ) * (2 + (t : ℂ)) ^ 3 / (1 + 2 * (t : ℂ)) ^ 3‖ < 1 ∧
      ‖(t : ℂ) ^ 3 * (2 + (t : ℂ)) / (1 + 2 * (t : ℂ))‖ < 1 := fun t ht ↦ by
    have ht1 : t < 1 := ht.2.trans_lt hp.2
    have h12t : 0 < 1 + 2 * t := by linarith [ht.1]
    have hdiff : 0 < (1 + 2 * t) - t ^ 3 * (2 + t) := by
      rw [show (1 + 2 * t) - t ^ 3 * (2 + t) = (1 - t) * (1 + t) ^ 3 by ring]
      have h1t : 0 < 1 - t := sub_pos.mpr ht1
      have ht0 : 0 ≤ t := ht.1
      positivity
    exact ⟨by exact_mod_cast h12t.ne', real_cubic_legendre_left_norm_lt_one ht.1 ht1, by
      simpa [mul_div_assoc] using complex_norm_ofReal_div_lt_one
        (by have := ht.1; positivity) h12t hdiff⟩
  have hC := complex_eq_of_Icc_subset hp.1 hS_open hsub fun _ hUo hUc h0U hUS _ hzU ↦
    Complex.ordinaryHypergeometric_half_half_one_cubic_legendre hUo hUc h0U (fun _ hw ↦ hUS hw) hzU
  rw [← Complex.ofReal_inj]; push_cast [ofReal_ordinaryHypergeometric]; exact hC

end Real

/-! ### 2. Degree-2 Transformation Between `(1/4, 3/4; 1)` and `(1/2, 1/2; 1)` -/

namespace Complex

/-- **Complex `(1/4, 3/4; 1)` to `(1/2, 1/2; 1)` modular transformation**: for all `z : ℂ` with
`‖z‖ < 1`,
`₂F₁(1/4, 3/4; 1; z) =`
`(2 / (1 + (1 - z) ^ (1 / 2))) ^ (1 / 2) *`
`₂F₁(1/2, 1/2; 1; (1 - (1 - z) ^ (1 / 2)) / (1 + (1 - z) ^ (1 / 2)))`.
-/
theorem ordinaryHypergeometric_quarter_three_quarters_one_eq_half_half {z : ℂ} (hz : ‖z‖ < 1) :
    ₂F₁ (1 / 4 : ℂ) (3 / 4) 1 z =
      (2 / (1 + (1 - z) ^ (1 / 2 : ℂ))) ^ (1 / 2 : ℂ) *
        ₂F₁ (1 / 2 : ℂ) (1 / 2) 1
          ((1 - (1 - z) ^ (1 / 2 : ℂ)) / (1 + (1 - z) ^ (1 / 2 : ℂ))) := by
  let v : ℂ → ℂ := fun w ↦ (1 - w) ^ (1 / 2 : ℂ)
  have hv_slit : ∀ w ∈ Metric.ball (0 : ℂ) 1, 1 - w ∈ slitPlane := fun w hw ↦ by
    simpa [sub_eq_add_neg] using mem_slitPlane_of_norm_lt_one (z := -w)
      (by simpa [Metric.mem_ball, dist_zero_right] using hw)
  have hv_re : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 < (v w).re := fun w hw ↦
    cpow_half_re_pos (hv_slit w hw)
  have h1v_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, 1 + v w ≠ 0 := fun w hw h ↦ by
    have hre := congrArg Complex.re h
    simp only [add_re, one_re, zero_re] at hre; linarith [hv_re w hw]
  have hv_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, v w ≠ 0 := fun w hw h ↦ by
    have := hv_re w hw; rw [h, zero_re] at this; exact lt_irrefl 0 this
  have hB_slit : ∀ w ∈ Metric.ball (0 : ℂ) 1, 2 / (1 + v w) ∈ slitPlane := fun w hw ↦ by
    refine Or.inl ?_
    rw [div_re, show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num,
      zero_mul, zero_div, add_zero]
    have hre_pos : 0 < (1 + v w).re := by simp only [add_re, one_re]; linarith [hv_re w hw]
    exact div_pos (by linarith) (normSq_pos.mpr (h1v_ne w hw))
  have hr2_norm : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖(1 - v w) / (1 + v w)‖ < 1 := fun w hw ↦ by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (h1v_ne w hw)),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
      normSq_apply, normSq_apply]
    simp only [sub_re, one_re, sub_im, one_im, zero_sub, add_re, add_im, zero_add]
    nlinarith [hv_re w hw]
  have hv_sq : ∀ w : ℂ, v w ^ 2 = 1 - w := fun w ↦ by simp [v, one_div]
  have hv_d1 : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasDerivAt v (-(1 / (2 * v w))) w := fun w hw ↦ by
    refine (((hasDerivAt_id' w).const_sub 1).cpow_const (c := 1 / 2)
      (hv_slit w hw)).congr_deriv ?_
    rw [show (1 - w) ^ ((1 / 2 : ℂ) - 1) = (v w)⁻¹ by
      rw [show (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) by ring, cpow_neg]]
    ring
  have hB_d1 : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun t ↦ 2 / (1 + v t)) (1 / (v w * (1 + v w) ^ 2)) w := fun w hw ↦ by
    refine ((hasDerivAt_const w (2 : ℂ)).div ((hv_d1 w hw).const_add 1)
      (h1v_ne w hw)).congr_deriv ?_
    field_simp [hv_ne w hw, h1v_ne w hw]; ring
  have hB_d2 : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun t ↦ 1 / (v t * (1 + v t) ^ 2))
        ((1 + 3 * v w) / (2 * v w ^ 3 * (1 + v w) ^ 3)) w := fun w hw ↦ by
    let hprod := (hv_d1 w hw).fun_mul (((hv_d1 w hw).const_add 1).fun_pow 2)
    refine ((hasDerivAt_const w (1 : ℂ)).div hprod
      (mul_ne_zero (hv_ne w hw) (pow_ne_zero 2 (h1v_ne w hw)))).congr_deriv ?_
    simp only [Nat.cast_ofNat]; field_simp [hv_ne w hw, h1v_ne w hw]; ring
  have hr2_d1 : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun t ↦ (1 - v t) / (1 + v t)) (1 / (v w * (1 + v w) ^ 2)) w := fun w hw ↦ by
    refine (((hasDerivAt_const w (1 : ℂ)).fun_sub (hv_d1 w hw)).fun_div
      ((hasDerivAt_const w (1 : ℂ)).fun_add (hv_d1 w hw)) (h1v_ne w hw)).congr_deriv ?_
    field_simp [hv_ne w hw, h1v_ne w hw]; ring
  refine ordinaryHypergeometric_comp_eq_cpow_mul_comp_of_ode (U := Metric.ball (0 : ℂ) 1)
    Metric.isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
    (Metric.mem_ball_self zero_lt_one) one_add_natCast_ne_zero one_add_natCast_ne_zero
    (r₁ := id) (r₁' := fun _ ↦ 1) (r₁'' := fun _ ↦ 0)
    (r₂ := fun t ↦ (1 - v t) / (1 + v t)) (r₂' := fun t ↦ 1 / (v t * (1 + v t) ^ 2))
    (r₂'' := fun t ↦ (1 + 3 * v t) / (2 * v t ^ 3 * (1 + v t) ^ 3))
    (B := fun t ↦ 2 / (1 + v t)) (B' := fun t ↦ 1 / (v t * (1 + v t) ^ 2))
    (B'' := fun t ↦ (1 + 3 * v t) / (2 * v t ^ 3 * (1 + v t) ^ 3))
    (fun w _ ↦ hasDerivAt_id w) (fun w _ ↦ hasDerivAt_const w 1)
    hr2_d1 hB_d2 hB_d1 hB_d2 hB_slit rfl (by simp [v]) (by norm_num [v]) one_ne_zero
    (fun w hw ↦ by simpa [Metric.mem_ball, dist_zero_right] using hw)
    hr2_norm (fun w hw ↦ ?_) z (by simpa [Metric.mem_ball, dist_zero_right] using hz)
  have hvw_ne : v w ≠ 0 := hv_ne w hw
  have h1vw_ne : 1 + v w ≠ 0 := h1v_ne w hw
  set u : ℂ := v w
  have hw_eq : w = 1 - u ^ 2 := by rw [show u = v w from rfl, hv_sq]; ring
  refine ⟨1 / (2 * u * (1 + u)), ?_, ?_, ?_⟩
  · dsimp only [id_eq]; rw [hw_eq]; field_simp [hvw_ne, h1vw_ne]; ring
  · dsimp only [id_eq]; rw [hw_eq]; field_simp [hvw_ne, h1vw_ne]; ring
  · dsimp only [id_eq]; rw [hw_eq]; field_simp [hvw_ne, h1vw_ne]; ring

end Complex

namespace Real

/-- **Real `(1/4, 3/4; 1)` to `(1/2, 1/2; 1)` modular transformation**: for `u ∈ [0, 1)`,
`₂F₁(1/4, 3/4; 1; u) =`
`√(2 / (1 + √(1 - u))) * ₂F₁(1/2, 1/2; 1; (1 - √(1 - u)) / (1 + √(1 - u)))`. -/
theorem ordinaryHypergeometric_quarter_three_quarters_one_eq_half_half {u : ℝ}
    (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    ₂F₁ (1 / 4 : ℝ) (3 / 4) 1 u =
      Real.sqrt (2 / (1 + Real.sqrt (1 - u))) *
        ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 ((1 - Real.sqrt (1 - u)) / (1 + Real.sqrt (1 - u))) := by
  have hu_norm : ‖(u : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1]; exact hu.2
  have hC := Complex.ordinaryHypergeometric_quarter_three_quarters_one_eq_half_half hu_norm
  have h1u : 0 ≤ 1 - u := by linarith [hu.2]
  have hsqrt_nonneg : 0 ≤ Real.sqrt (1 - u) := Real.sqrt_nonneg _
  have hquot_nonneg : 0 ≤ 2 / (1 + Real.sqrt (1 - u)) := by positivity
  rw [← Complex.ofReal_inj]; push_cast [ofReal_ordinaryHypergeometric]
  rw [ofReal_sqrt_eq_cpow hquot_nonneg]; push_cast [ofReal_sqrt_eq_cpow h1u]; exact hC

end Real

/-! ### 3. Degree-2 Transformation for `(1/3, 2/3; 1)` -/

namespace Complex

/-- **Complex degree-2 transformation for `(1/3, 2/3; 1)`**: on any open preconnected `U ⊆ ℂ`
with `0 ∈ U` on which `2 - w ≠ 0`, `‖w * (3 - w) ^ 2 / 4‖ < 1`, and
`‖w ^ 2 * (3 - w) / (2 * (2 - w) ^ 3)‖ < 1`,
`₂F₁(1/3, 2/3; 1; z(3 - z)^2 / 4) = (2 / (2 - z)) * ₂F₁(1/3, 2/3; 1; z^2(3 - z) / (2(2 - z)^3))`.
-/
theorem ordinaryHypergeometric_one_third_two_thirds_one_deg2 {U : Set ℂ} {z : ℂ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (h0 : (0 : ℂ) ∈ U)
    (hdom : ∀ w ∈ U, 2 - w ≠ 0 ∧
      ‖w * (3 - w) ^ 2 / 4‖ < 1 ∧ ‖w ^ 2 * (3 - w) / (2 * (2 - w) ^ 3)‖ < 1)
    (hz : z ∈ U) :
    ₂F₁ (1 / 3 : ℂ) (2 / 3) 1 (z * (3 - z) ^ 2 / 4) =
      (2 / (2 - z)) * ₂F₁ (1 / 3 : ℂ) (2 / 3) 1 (z ^ 2 * (3 - z) / (2 * (2 - z) ^ 3)) := by
  refine ordinaryHypergeometric_comp_eq_mul_comp_of_ode hUo hUc h0
    one_add_natCast_ne_zero one_add_natCast_ne_zero
    (r₁ := fun w ↦ w * (3 - w) ^ 2 / 4) (r₁' := fun w ↦ 3 * (1 - w) * (3 - w) / 4)
    (r₁'' := fun w ↦ 3 * (2 * w - 4) / 4)
    (r₂ := fun w ↦ w ^ 2 * (3 - w) / (2 * (2 - w) ^ 3))
    (r₂' := fun w ↦ 3 * w * (4 - w) / (2 * (2 - w) ^ 4))
    (r₂'' := fun w ↦ 3 * (4 + 4 * w - w ^ 2) / (2 - w) ^ 5)
    (M := fun w ↦ 2 / (2 - w)) (M' := fun w ↦ 2 / (2 - w) ^ 2) (M'' := fun w ↦ 4 / (2 - w) ^ 3)
    (fun w _ ↦ by
      let hnum := (hasDerivAt_id' w).fun_mul (((hasDerivAt_id' w).const_sub 3).fun_pow 2)
      refine (hnum.div_const 4).congr_deriv ?_; simp only [Nat.cast_ofNat]; ring)
    (fun w _ ↦ by
      let hnum := (((hasDerivAt_id' w).const_sub 1).const_mul 3).fun_mul
        ((hasDerivAt_id' w).const_sub 3)
      refine (hnum.div_const 4).congr_deriv ?_; ring)
    (fun w hw ↦ by
      let hnum := (hasDerivAt_pow 2 w).fun_mul ((hasDerivAt_id' w).const_sub 3)
      let hden := (((hasDerivAt_id' w).const_sub 2).fun_pow 3).const_mul 2
      refine (hnum.fun_div hden
        (mul_ne_zero two_ne_zero (pow_ne_zero 3 (hdom w hw).1))).congr_deriv ?_
      simp only [Nat.cast_ofNat]; field_simp [(hdom w hw).1]; ring)
    (fun w hw ↦ by
      let hnum := ((hasDerivAt_id' w).const_mul 3).fun_mul ((hasDerivAt_id' w).const_sub 4)
      let hden := (((hasDerivAt_id' w).const_sub 2).fun_pow 4).const_mul 2
      refine (hnum.fun_div hden
        (mul_ne_zero two_ne_zero (pow_ne_zero 4 (hdom w hw).1))).congr_deriv ?_
      simp only [Nat.cast_ofNat]; field_simp [(hdom w hw).1]; ring)
    (fun w hw ↦ by
      let hden := (hasDerivAt_id' w).const_sub 2
      refine ((hasDerivAt_const w (2 : ℂ)).div hden (hdom w hw).1).congr_deriv ?_
      field_simp [(hdom w hw).1]; ring)
    (fun w hw ↦ by
      let hden := ((hasDerivAt_id' w).const_sub 2).fun_pow 2
      refine ((hasDerivAt_const w (2 : ℂ)).div hden (pow_ne_zero 2 (hdom w hw).1)).congr_deriv ?_
      simp only [Nat.cast_ofNat]; field_simp [(hdom w hw).1]; ring)
    (by norm_num) (by simp) (by norm_num) (by norm_num)
    (fun w hw ↦ (hdom w hw).2.1) (fun w hw ↦ (hdom w hw).2.2) (fun w hw ↦ ?_) z hz
  let s : ℂ := 2 - w
  have hs_eq : 2 - w = s := rfl
  have hs : s ≠ 0 := (hdom w hw).1
  refine ⟨(2 / s) * (27 * w * (1 - w) ^ 2 * (3 - w) ^ 2 * (4 - w) / (64 * s ^ 2)), ?_, ?_, ?_⟩
  · simp only [hs_eq]; field_simp [hs]; dsimp only [s]; ring
  · simp only [hs_eq]; field_simp [hs]; dsimp only [s]; ring
  · simp only [hs_eq]; field_simp [hs]; dsimp only [s]; ring

end Complex

namespace Real

/-- **Real degree-2 transformation for `(1/3, 2/3; 1)`**: for `q ∈ [0, 1)`,
`₂F₁(1/3, 2/3; 1; q(3 - q)^2 / 4) = (2 / (2 - q)) * ₂F₁(1/3, 2/3; 1; q^2(3 - q) / (2(2 - q)^3))`.
-/
theorem ordinaryHypergeometric_one_third_two_thirds_one_deg2 {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) :
    ₂F₁ (1 / 3 : ℝ) (2 / 3) 1 (q * (3 - q) ^ 2 / 4) =
      (2 / (2 - q)) *
        ₂F₁ (1 / 3 : ℝ) (2 / 3) 1 (q ^ 2 * (3 - q) / (2 * (2 - q) ^ 3)) := by
  have hS_open : IsOpen {z : ℂ | 2 - z ≠ 0 ∧
      ‖z * (3 - z) ^ 2 / 4‖ < 1 ∧ ‖z ^ 2 * (3 - z) / (2 * (2 - z) ^ 3)‖ < 1} :=
    isOpen_cond_and_two_norm_lt_one (isOpen_ne.preimage (continuous_const.sub continuous_id))
      ((continuous_id.mul ((continuous_const.sub continuous_id).pow 2)).div_const 4).continuousOn
      (((continuous_id.pow 2).mul (continuous_const.sub continuous_id)).continuousOn.div
        (continuous_const.mul ((continuous_const.sub continuous_id).pow 3)).continuousOn
        fun _ hw ↦ mul_ne_zero two_ne_zero (pow_ne_zero 3 hw))
  have hsub : ∀ t ∈ Icc (0 : ℝ) q, 2 - (t : ℂ) ≠ 0 ∧
      ‖(t : ℂ) * (3 - (t : ℂ)) ^ 2 / 4‖ < 1 ∧
      ‖(t : ℂ) ^ 2 * (3 - (t : ℂ)) / (2 * (2 - (t : ℂ)) ^ 3)‖ < 1 := fun t ht ↦ by
    have ht1 : t < 1 := ht.2.trans_lt hq.2
    have h2t : 0 < 2 - t := by linarith
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have h4t : 0 < 4 - t := by linarith
    have hdiff1 : 0 < 4 - t * (3 - t) ^ 2 := by
      rw [show 4 - t * (3 - t) ^ 2 = (1 - t) ^ 2 * (4 - t) by ring]; positivity
    have h3t : 0 ≤ 3 - t := by linarith
    have hdiff2 : 0 < 2 * (2 - t) ^ 3 - t ^ 2 * (3 - t) := by
      rw [show 2 * (2 - t) ^ 3 - t ^ 2 * (3 - t) = (1 - t) * (4 - t) ^ 2 by ring]; positivity
    have ht0 : 0 ≤ t := ht.1
    have hnorm1 : ‖(t : ℂ) * (3 - (t : ℂ)) ^ 2 / 4‖ < 1 := by
      simpa [mul_div_assoc] using complex_norm_ofReal_div_lt_one (by positivity) (by norm_num)
        hdiff1
    have hnorm2 : ‖(t : ℂ) ^ 2 * (3 - (t : ℂ)) / (2 * (2 - (t : ℂ)) ^ 3)‖ < 1 := by
      simpa [mul_div_assoc] using complex_norm_ofReal_div_lt_one (by positivity) (by positivity)
        hdiff2
    exact ⟨by exact_mod_cast h2t.ne', hnorm1, hnorm2⟩
  have hC := complex_eq_of_Icc_subset hq.1 hS_open hsub fun _ hUo hUc h0U hUS _ hzU ↦
    Complex.ordinaryHypergeometric_one_third_two_thirds_one_deg2 hUo hUc h0U
      (fun _ hw ↦ hUS hw) hzU
  rw [← Complex.ofReal_inj]; push_cast [ofReal_ordinaryHypergeometric]; exact hC

end Real

/-! ### 4. Quartic Transformation `(1/6, 1/2; 2/3)` to `(1/2, 1/3; 5/6)` -/

namespace Complex

/-- **Complex quartic transformation**: on any open preconnected `U ⊆ ℂ` with `0 ∈ U` on which
`1 + 2 * w ∈ slitPlane`, `‖w * (2 + w) ^ 3 / (1 + 2 * w) ^ 3‖ < 1`, and `‖w ^ 2‖ < 1`,
`₂F₁(1/6, 1/2; 2/3; z(2 + z)^3 / (1 + 2z)^3) = (1 + 2z) ^ (1 / 2) * ₂F₁(1/2, 1/3; 5/6; z^2)`. -/
theorem ordinaryHypergeometric_one_sixth_half_two_thirds_quartic {U : Set ℂ} {z : ℂ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (h0 : (0 : ℂ) ∈ U)
    (hdom : ∀ w ∈ U, 1 + 2 * w ∈ slitPlane ∧
      ‖w * (2 + w) ^ 3 / (1 + 2 * w) ^ 3‖ < 1 ∧ ‖w ^ 2‖ < 1)
    (hz : z ∈ U) :
    ₂F₁ (1 / 6 : ℂ) (1 / 2) (2 / 3) (z * (2 + z) ^ 3 / (1 + 2 * z) ^ 3) =
      (1 + 2 * z) ^ (1 / 2 : ℂ) * ₂F₁ (1 / 2 : ℂ) (1 / 3) (5 / 6) (z ^ 2) := by
  have hc1 : ∀ n : ℕ, (2 / 3 : ℂ) + n ≠ 0 := fun n ↦ by
    simpa using ofReal_pos_add_natCast_ne_zero (by norm_num : (0 : ℝ) < 2 / 3) n
  have hc2 : ∀ n : ℕ, (5 / 6 : ℂ) + n ≠ 0 := fun n ↦ by
    simpa using ofReal_pos_add_natCast_ne_zero (by norm_num : (0 : ℝ) < 5 / 6) n
  refine ordinaryHypergeometric_comp_eq_cpow_mul_comp_of_ode hUo hUc h0 hc1 hc2
    (r₁ := fun w ↦ w * (2 + w) ^ 3 / (1 + 2 * w) ^ 3)
    (r₁' := fun w ↦ 2 * (2 + w) ^ 2 * (1 - w) ^ 2 / (1 + 2 * w) ^ 4)
    (r₁'' := fun w ↦ -36 * (2 + w) * (1 - w) / (1 + 2 * w) ^ 5)
    (r₂ := fun w ↦ w ^ 2) (r₂' := fun w ↦ 2 * w) (r₂'' := fun _ ↦ 2)
    (B := fun w ↦ 1 + 2 * w) (B' := fun _ ↦ 2) (B'' := fun _ ↦ 0)
    (fun w hw ↦ hasDerivAt_cubic_legendre_left (slitPlane_ne_zero (hdom w hw).1))
    (fun w hw ↦ hasDerivAt_cubic_legendre_left_deriv (slitPlane_ne_zero (hdom w hw).1))
    (fun w _ ↦ by simpa using hasDerivAt_pow 2 w)
    (fun w _ ↦ by simpa using (hasDerivAt_id w).const_mul 2)
    (fun w _ ↦ by simpa using ((hasDerivAt_id w).const_mul 2).const_add 1)
    (fun w _ ↦ hasDerivAt_const w 2) (fun w hw ↦ (hdom w hw).1)
    (by simp) (by simp) (by simp) (by norm_num)
    (fun w hw ↦ (hdom w hw).2.1) (fun w hw ↦ (hdom w hw).2.2) (fun w hw ↦ ?_) z hz
  let s : ℂ := 1 + 2 * w
  have hs_eq : 1 + 2 * w = s := rfl
  have hs : s ≠ 0 := slitPlane_ne_zero (hdom w hw).1
  refine ⟨8 * w * (2 + w) ^ 5 * (1 - w) ^ 4 / s ^ 10, ?_, ?_, ?_⟩
  · simp only [hs_eq]; field_simp [hs]; dsimp only [s]; ring
  · simp only [hs_eq]; field_simp [hs]; dsimp only [s]; ring
  · simp only [hs_eq]; field_simp [hs]; dsimp only [s]; ring

end Complex

namespace Real

/-- **Real quartic transformation**: for `p ∈ [0, 1)`,
`₂F₁(1/6, 1/2; 2/3; p(2 + p)^3 / (1 + 2p)^3) = √(1 + 2p) * ₂F₁(1/2, 1/3; 5/6; p^2)`. -/
theorem ordinaryHypergeometric_one_sixth_half_two_thirds_quartic {p : ℝ}
    (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    ₂F₁ (1 / 6 : ℝ) (1 / 2) (2 / 3) (p * (2 + p) ^ 3 / (1 + 2 * p) ^ 3) =
      Real.sqrt (1 + 2 * p) * ₂F₁ (1 / 2 : ℝ) (1 / 3) (5 / 6) (p ^ 2) := by
  have hS_open : IsOpen {z : ℂ | 1 + 2 * z ∈ Complex.slitPlane ∧
      ‖z * (2 + z) ^ 3 / (1 + 2 * z) ^ 3‖ < 1 ∧ ‖z ^ 2‖ < 1} :=
    isOpen_cond_and_two_norm_lt_one
      (Complex.isOpen_slitPlane.preimage
        (continuous_const.add (continuous_const.mul continuous_id)))
      ((continuous_id.mul ((continuous_const.add continuous_id).pow 3)).continuousOn.div
        (((continuous_const.add (continuous_const.mul continuous_id)).pow 3).continuousOn)
        fun _ hw ↦ pow_ne_zero 3 (Complex.slitPlane_ne_zero hw))
      (continuous_id.pow 2).continuousOn
  have hsub : ∀ t ∈ Icc (0 : ℝ) p, 1 + 2 * (t : ℂ) ∈ Complex.slitPlane ∧
      ‖(t : ℂ) * (2 + (t : ℂ)) ^ 3 / (1 + 2 * (t : ℂ)) ^ 3‖ < 1 ∧
      ‖(t : ℂ) ^ 2‖ < 1 := fun t ht ↦ by
    have ht1 : t < 1 := ht.2.trans_lt hp.2
    have hslit : 1 + 2 * (t : ℂ) ∈ Complex.slitPlane := by
      rw [show 1 + 2 * (t : ℂ) = ((1 + 2 * t : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.ofReal_mem_slitPlane.mpr (by linarith [ht.1])
    have hnorm2 : ‖(t : ℂ) ^ 2‖ < 1 := by
      rw [show (t : ℂ) ^ 2 = (((t ^ 2 : ℝ) : ℂ)) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
      nlinarith [ht.1]
    exact ⟨hslit, real_cubic_legendre_left_norm_lt_one ht.1 ht1, hnorm2⟩
  have hC := complex_eq_of_Icc_subset hp.1 hS_open hsub fun _ hUo hUc h0U hUS _ hzU ↦
    Complex.ordinaryHypergeometric_one_sixth_half_two_thirds_quartic hUo hUc h0U
      (fun _ hw ↦ hUS hw) hzU
  rw [← Complex.ofReal_inj]; push_cast [ofReal_ordinaryHypergeometric]
  rw [ofReal_sqrt_eq_cpow (by linarith [hp.1] : 0 ≤ 1 + 2 * p)]; push_cast; exact hC

end Real

/-! ### 5. Klein–Ramanujan Degree-6 Transformation `(1/12, 5/12; 1)` to `(1/2, 1/2; 1)` -/

namespace Complex

/-- **Complex Klein–Ramanujan degree-6 transformation**: on any open preconnected `U ⊆ ℂ` with
`0 ∈ U` on which `1 - w + w ^ 2 ∈ slitPlane`, `‖w‖ < 1`, and
`‖27 * w ^ 2 * (1 - w) ^ 2 / (4 * (1 - w + w ^ 2) ^ 3)‖ < 1`,
`₂F₁(1/12, 5/12; 1; 27 z^2 (1 - z)^2 / (4 (1 - z + z^2)^3)) =`
`(1 - z + z^2) ^ (1 / 4) * ₂F₁(1/2, 1/2; 1; z)`.
-/
theorem ordinaryHypergeometric_one_twelfth_five_twelfths_one_deg6 {U : Set ℂ} {z : ℂ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (h0 : (0 : ℂ) ∈ U)
    (hdom : ∀ w ∈ U, 1 - w + w ^ 2 ∈ slitPlane ∧ ‖w‖ < 1 ∧
      ‖27 * w ^ 2 * (1 - w) ^ 2 / (4 * (1 - w + w ^ 2) ^ 3)‖ < 1)
    (hz : z ∈ U) :
    ₂F₁ (1 / 12 : ℂ) (5 / 12) 1
        (27 * z ^ 2 * (1 - z) ^ 2 / (4 * (1 - z + z ^ 2) ^ 3)) =
      (1 - z + z ^ 2) ^ (1 / 4 : ℂ) * ₂F₁ (1 / 2 : ℂ) (1 / 2) 1 z := by
  have hinv := ordinaryHypergeometric_comp_eq_cpow_mul_comp_of_ode hUo hUc h0
    one_add_natCast_ne_zero one_add_natCast_ne_zero
    (a₁ := 1 / 2) (b₁ := 1 / 2) (c₁ := 1) (a₂ := 1 / 12) (b₂ := 5 / 12) (c₂ := 1)
    (p := -(1 / 4 : ℂ)) (r₁ := id) (r₁' := fun _ ↦ 1) (r₁'' := fun _ ↦ 0)
    (r₂ := fun w ↦ 27 * w ^ 2 * (1 - w) ^ 2 / (4 * (1 - w + w ^ 2) ^ 3))
    (r₂' := fun w ↦ 27 * w * (1 - w) * (1 - 2 * w) * (2 + w - w ^ 2) /
      (4 * (1 - w + w ^ 2) ^ 4))
    (r₂'' := fun w ↦ 27 * (2 - 4 * w - 24 * w ^ 2 + 50 * w ^ 3 - 10 * w ^ 4 -
      18 * w ^ 5 + 6 * w ^ 6) / (4 * (1 - w + w ^ 2) ^ 5))
    (B := fun w ↦ 1 - w + w ^ 2) (B' := fun w ↦ -1 + 2 * w) (B'' := fun _ ↦ 2)
    (fun w _ ↦ hasDerivAt_id w) (fun w _ ↦ hasDerivAt_const w 1)
    (fun w hw ↦ by
      have hbw : 1 - w + w ^ 2 ≠ 0 := slitPlane_ne_zero (hdom w hw).1
      let hnum := ((hasDerivAt_pow 2 w).const_mul 27).fun_mul
        (((hasDerivAt_id' w).const_sub 1).fun_pow 2)
      let hden := ((((hasDerivAt_id' w).const_sub 1).fun_add
        (hasDerivAt_pow 2 w)).fun_pow 3).const_mul 4
      refine (hnum.fun_div hden (mul_ne_zero (by norm_num) (pow_ne_zero 3 hbw))).congr_deriv ?_
      simp only [Nat.cast_ofNat]; field_simp [hbw]; ring)
    (fun w hw ↦ by
      have hbw : 1 - w + w ^ 2 ≠ 0 := slitPlane_ne_zero (hdom w hw).1
      let h1 := ((hasDerivAt_id' w).const_mul 27).fun_mul ((hasDerivAt_id' w).const_sub 1)
      let h2 := ((hasDerivAt_id' w).const_mul 2).const_sub 1
      let h3 := ((hasDerivAt_id' w).const_add 2).fun_sub (hasDerivAt_pow 2 w)
      let hden := ((((hasDerivAt_id' w).const_sub 1).fun_add
        (hasDerivAt_pow 2 w)).fun_pow 4).const_mul 4
      refine (((h1.fun_mul h2).fun_mul h3).fun_div hden
        (mul_ne_zero (by norm_num) (pow_ne_zero 4 hbw))).congr_deriv ?_
      simp only [Nat.cast_ofNat]; field_simp [hbw]; ring)
    (fun w _ ↦ by
      simpa using ((hasDerivAt_id' w).const_sub 1).fun_add (hasDerivAt_pow 2 w))
    (fun w _ ↦ by simpa using ((hasDerivAt_id' w).const_mul 2).const_add (-1))
    (fun w hw ↦ (hdom w hw).1) rfl (by simp) (by simp) one_ne_zero
    (fun w hw ↦ (hdom w hw).2.1) (fun w hw ↦ (hdom w hw).2.2) (fun w hw ↦ ?_) z hz
  · have hbz_ne : 1 - z + z ^ 2 ≠ 0 := slitPlane_ne_zero (hdom z hz).1
    have hmul := congrArg ((1 - z + z ^ 2) ^ (1 / 4 : ℂ) * ·) hinv
    have hcpow_one : (1 - z + z ^ 2) ^ (1 / 4 : ℂ) * (1 - z + z ^ 2) ^ (-(1 / 4 : ℂ)) = 1 := by
      rw [← cpow_add _ _ hbz_ne, add_neg_cancel, cpow_zero]
    rw [← mul_assoc, hcpow_one, one_mul] at hmul; exact hmul.symm
  · let s : ℂ := 1 - w + w ^ 2
    have hs_eq : 1 - w + w ^ 2 = s := rfl
    have hs : s ≠ 0 := slitPlane_ne_zero (hdom w hw).1
    refine ⟨27 * w * (1 - w) / s ^ 2, ?_, ?_, ?_⟩
    · dsimp only [id_eq]; simp only [hs_eq]; field_simp [hs]; dsimp only [s]; ring
    · dsimp only [id_eq]; simp only [hs_eq]; field_simp [hs]; dsimp only [s]; ring
    · dsimp only [id_eq]; simp only [hs_eq]; field_simp [hs]; dsimp only [s]; ring

end Complex

namespace Real

/-- **Real Klein–Ramanujan degree-6 transformation**: for `lam ∈ [0, 1 / 2)`,
`₂F₁(1/12, 5/12; 1; 27 * lam^2 * (1 - lam)^2 / (4 * (1 - lam + lam^2)^3)) =`
`(1 - lam + lam^2) ^ (1 / 4 : ℝ) * ₂F₁(1/2, 1/2; 1; lam)`. -/
theorem ordinaryHypergeometric_one_twelfth_five_twelfths_one_deg6 {lam : ℝ}
    (hlam : lam ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    ₂F₁ (1 / 12 : ℝ) (5 / 12) 1
        (27 * lam ^ 2 * (1 - lam) ^ 2 / (4 * (1 - lam + lam ^ 2) ^ 3)) =
      (1 - lam + lam ^ 2) ^ (1 / 4 : ℝ) * ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 lam := by
  have hS_open : IsOpen {z : ℂ | 1 - z + z ^ 2 ∈ Complex.slitPlane ∧ ‖z‖ < 1 ∧
      ‖27 * z ^ 2 * (1 - z) ^ 2 / (4 * (1 - z + z ^ 2) ^ 3)‖ < 1} :=
    isOpen_cond_and_two_norm_lt_one
      (Complex.isOpen_slitPlane.preimage
        ((continuous_const.sub continuous_id).add (continuous_id.pow 2)))
      continuous_id.continuousOn
      (((continuous_const.mul (continuous_id.pow 2)).mul
        ((continuous_const.sub continuous_id).pow 2)).continuousOn.div
        (continuous_const.mul
          (((continuous_const.sub continuous_id).add (continuous_id.pow 2)).pow 3)).continuousOn
        fun _ hw ↦ mul_ne_zero (by norm_num) (pow_ne_zero 3 (Complex.slitPlane_ne_zero hw)))
  have hsub : ∀ t ∈ Icc (0 : ℝ) lam,
      1 - (t : ℂ) + (t : ℂ) ^ 2 ∈ Complex.slitPlane ∧ ‖(t : ℂ)‖ < 1 ∧
      ‖27 * (t : ℂ) ^ 2 * (1 - (t : ℂ)) ^ 2 /
        (4 * (1 - (t : ℂ) + (t : ℂ) ^ 2) ^ 3)‖ < 1 := fun t ht ↦ by
    have ht_half : t < 1 / 2 := ht.2.trans_lt hlam.2
    have hpoly : 0 < 1 - t + t ^ 2 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have hdiff : 0 < 4 * (1 - t + t ^ 2) ^ 3 - 27 * t ^ 2 * (1 - t) ^ 2 := by
      rw [show 4 * (1 - t + t ^ 2) ^ 3 - 27 * t ^ 2 * (1 - t) ^ 2 =
        ((1 - 2 * t) * (2 + t - t ^ 2)) ^ 2 by ring]
      have h12t : 0 < 1 - 2 * t := by linarith
      have h2t : 0 < 2 + t - t ^ 2 := by nlinarith [ht.1]
      exact sq_pos_of_pos (mul_pos h12t h2t)
    have ht0 : 0 ≤ t := ht.1
    have hnorm2 : ‖27 * (t : ℂ) ^ 2 * (1 - (t : ℂ)) ^ 2 /
        (4 * (1 - (t : ℂ) + (t : ℂ) ^ 2) ^ 3)‖ < 1 := by
      simpa [mul_div_assoc] using complex_norm_ofReal_div_lt_one (by positivity) (by positivity)
        hdiff
    exact ⟨by
        rw [show 1 - (t : ℂ) + (t : ℂ) ^ 2 = ((1 - t + t ^ 2 : ℝ) : ℂ) by push_cast; rfl]
        exact Complex.ofReal_mem_slitPlane.mpr hpoly,
      by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]; linarith,
      hnorm2⟩
  have hC := complex_eq_of_Icc_subset hlam.1 hS_open hsub fun _ hUo hUc h0U hUS _ hzU ↦
    Complex.ordinaryHypergeometric_one_twelfth_five_twelfths_one_deg6 hUo hUc h0U
      (fun _ hw ↦ hUS hw) hzU
  rw [← Complex.ofReal_inj]
  have hpoly_nonneg : 0 ≤ 1 - lam + lam ^ 2 := by nlinarith [sq_nonneg (lam - 1 / 2)]
  push_cast [ofReal_ordinaryHypergeometric, Complex.ofReal_cpow hpoly_nonneg]; exact hC

end Real

/-! ### 6. Concrete Sanity Witnesses -/

namespace Real

/-- Base-point sanity witness at `0` for all five real modular hypergeometric identities, confirming
joint domain membership and evaluation to `1` on both sides. -/
theorem ordinaryHypergeometric_modular_zero_witnesses :
    (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧ (0 : ℝ) ∈ Set.Ico (0 : ℝ) (1 / 2) ∧
      ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 (0 : ℝ) = 1 ∧ ₂F₁ (1 / 4 : ℝ) (3 / 4) 1 (0 : ℝ) = 1 ∧
      ₂F₁ (1 / 3 : ℝ) (2 / 3) 1 (0 : ℝ) = 1 ∧ ₂F₁ (1 / 6 : ℝ) (1 / 2) (2 / 3) (0 : ℝ) = 1 ∧
      ₂F₁ (1 / 12 : ℝ) (5 / 12) 1 (0 : ℝ) = 1 := by
  refine ⟨⟨le_rfl, zero_lt_one⟩, ⟨le_rfl, by norm_num⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

/-- Nontrivial interior rational instantiations of all five real modular transformations. -/
theorem ordinaryHypergeometric_modular_rational_witnesses :
    ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 (125 / 128 : ℝ) =
      2 * ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 (5 / 32 : ℝ) ∧
    ₂F₁ (1 / 4 : ℝ) (3 / 4) 1 (3 / 4 : ℝ) =
      (2 / Real.sqrt 3) * ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 (1 / 3 : ℝ) ∧
    ₂F₁ (1 / 3 : ℝ) (2 / 3) 1 (25 / 32 : ℝ) =
      (4 / 3) * ₂F₁ (1 / 3 : ℝ) (2 / 3) 1 (5 / 54 : ℝ) ∧
    ₂F₁ (1 / 6 : ℝ) (1 / 2) (2 / 3) (125 / 128 : ℝ) =
      Real.sqrt 2 * ₂F₁ (1 / 2 : ℝ) (1 / 3) (5 / 6) (1 / 4 : ℝ) ∧
    ₂F₁ (1 / 12 : ℝ) (5 / 12) 1 (972 / 2197 : ℝ) =
      (13 / 16 : ℝ) ^ (1 / 4 : ℝ) * ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 (1 / 4 : ℝ) := by
  have h1 := ordinaryHypergeometric_half_half_one_cubic_legendre (p := (1 / 2 : ℝ)) (by norm_num)
  have h2 := ordinaryHypergeometric_quarter_three_quarters_one_eq_half_half (u := (3 / 4 : ℝ))
    (by norm_num)
  have h3 := ordinaryHypergeometric_one_third_two_thirds_one_deg2 (q := (1 / 2 : ℝ)) (by norm_num)
  have h4 := ordinaryHypergeometric_one_sixth_half_two_thirds_quartic (p := (1 / 2 : ℝ))
    (by norm_num)
  have h5 := ordinaryHypergeometric_one_twelfth_five_twelfths_one_deg6 (lam := (1 / 4 : ℝ))
    (by norm_num)
  have hsqrt : Real.sqrt (1 - (3 / 4 : ℝ)) = 1 / 2 := by
    rw [show (1 - (3 / 4 : ℝ)) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt] at h2
  norm_num at h1 h2 h3 h4 h5
  rw [hsqrt4] at h2
  exact ⟨h1, h2, h3, h4, h5⟩

end Real

namespace Complex

/-- Non-real complex witness for
`Complex.ordinaryHypergeometric_quarter_three_quarters_one_eq_half_half` at `z = I / 2`. -/
theorem ordinaryHypergeometric_quarter_three_quarters_I_div_two_witness :
    ‖Complex.I / 2‖ < 1 ∧
      ₂F₁ (1 / 4 : ℂ) (3 / 4) 1 (Complex.I / 2) =
        (2 / (1 + (1 - Complex.I / 2) ^ (1 / 2 : ℂ))) ^ (1 / 2 : ℂ) *
          ₂F₁ (1 / 2 : ℂ) (1 / 2) 1
            ((1 - (1 - Complex.I / 2) ^ (1 / 2 : ℂ)) /
              (1 + (1 - Complex.I / 2) ^ (1 / 2 : ℂ))) := by
  have hz : ‖Complex.I / 2‖ < 1 := by simp; norm_num
  exact ⟨hz, ordinaryHypergeometric_quarter_three_quarters_one_eq_half_half hz⟩

end Complex

end
