module

public import PaperLib.Probability.MarkovChain.LyapunovLocalization
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Lamperti's Recurrence Criterion for Nonnegative Stochastic Processes

This module formalizes J. Lamperti's recurrence criterion for discrete-time nonnegative
stochastic processes with diminishing $O(1/x)$ drift
(J. Lamperti, "Criteria for the recurrence or transience of stochastic process. I",
*J. Math. Anal. Appl.* 1(3) (1960), 314–330, Theorem 3.2(i)), built on the adapted Lyapunov
localization framework of `PaperLib.Probability.MarkovChain.LyapunovLocalization`:

1. **Truncated $(2 + \delta)$-moment and second-order Taylor expectation bounds**:
   Markov tail bounds on $\{|\xi_0| > x/4\}$, truncated linear and quadratic moment estimates for
   $f(x) + \xi_0$, and a second-order Taylor upper bound on $\int_{\{|\xi_0| \le x/4\}} (g(x + d_0
   + \xi_0) - g(x))\,d\mu$ in terms of $x^{1-\delta}$.
2. **Lamperti's recurrence criterion (Theorem 3.2(i))**:
   for measurable bounded $f$, i.i.d.\ innovations $\xi_n$ independent of $x_0$ with
   $\mathbb{E}[\xi_0] = 0$, $\sigma^2 = \mathbb{E}[\xi_0^2] > 0$, and
   $\mathbb{E}[|\xi_0|^{2+\varepsilon}] < \infty$ ($\varepsilon > 0$), if
   $f(x) \le \sigma^2 / (2x)$ for all sufficiently large $x$, then there exists a finite threshold
   $C \ge 0$ (uniform over all $x_0$ independent of $\xi$) visited infinitely often almost surely,
   yielding $\liminf_{n \to \infty} X_n \le C$ almost surely and $\mathbb{P}(X_n \to \infty) = 0$.
3. **Non-vacuity witness**:
   an explicit critical-boundary ($\theta = 1$) realization on the infinite i.i.d.\ Rademacher
   product space satisfying all recurrence hypotheses jointly.

## Main declarations

* `ProbabilityTheory.integrable_abs_rpow_of_le`,
  `ProbabilityTheory.integrable_of_abs_rpow`,
  `ProbabilityTheory.truncated_tail_bounds`,
  `ProbabilityTheory.setIntegral_linear_and_quad_bounds`,
  `ProbabilityTheory.setIntegral_taylor2_le`.
* `ProbabilityTheory.ae_frequently_lampertiDriftProcess_le`,
  `ProbabilityTheory.ae_liminf_lampertiDriftProcess_le`,
  `ProbabilityTheory.measureReal_tendsto_lampertiDriftProcess_atTop_eq_zero`,
  `ProbabilityTheory.ae_frequently_lampertiDriftProcess_const_le`.
* `ProbabilityTheory.exists_recurrent_lampertiDriftProcess`.

## References

* Kyriakos Lotidis, Panayotis Mertikopoulos, Nicholas Bambos, Jose Blanchet, *Robust equilibria
  in continuous games: From strategic to dynamic robustness*, arXiv:2512.08138 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

open Filter MeasureTheory Set

/-! ### 1. Truncated moments and second-order Taylor expectation helpers -/

section TaylorMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- On a finite measure space, `|ξ₀|^q ∈ L¹(μ)` implies `|ξ₀|^p ∈ L¹(μ)` for `0 < p ≤ q`. -/
theorem integrable_abs_rpow_of_le [IsFiniteMeasure μ] {ξ₀ : Ω → ℝ} (hξ₀ : Measurable ξ₀)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : Integrable (fun ω ↦ |ξ₀ ω| ^ q) μ) :
    Integrable (fun ω ↦ |ξ₀ ω| ^ p) μ := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hq)
    ((Real.continuous_rpow_const hp.le).measurable.comp hξ₀.norm).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have habs : 0 ≤ |ξ₀ ω| := abs_nonneg _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg habs p)]
  simp only [Pi.add_apply]
  rcases le_total |ξ₀ ω| 1 with hle | hge
  · linarith [Real.rpow_le_one habs hle hp.le, Real.rpow_nonneg habs q]
  · linarith [Real.rpow_le_rpow_of_exponent_le hge hpq]

/-- On a finite measure space, `|ξ₀|^(2 + δ) ∈ L¹(μ)` with `δ > 0` implies `ξ₀ ∈ L¹(μ)`. -/
theorem integrable_of_abs_rpow [IsFiniteMeasure μ] {ξ₀ : Ω → ℝ} (hξ₀ : Measurable ξ₀)
    {δ : ℝ} (hδ : 0 < δ) (hq : Integrable (fun ω ↦ |ξ₀ ω| ^ (2 + δ)) μ) :
    Integrable ξ₀ μ :=
  Integrable.mono' (integrable_abs_rpow_of_le hξ₀ zero_lt_one (by linarith) hq)
    hξ₀.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by simp [Real.rpow_one])

private lemma integrable_sq_of_abs_rpow [IsFiniteMeasure μ] {ξ₀ : Ω → ℝ} (hξ₀ : Measurable ξ₀)
    {δ : ℝ} (hδ : 0 < δ) (hq : Integrable (fun ω ↦ |ξ₀ ω| ^ (2 + δ)) μ) :
    Integrable (fun ω ↦ ξ₀ ω ^ 2) μ := by
  simpa only [Real.rpow_two, sq_abs] using
    integrable_abs_rpow_of_le hξ₀ zero_lt_two (by linarith) hq

private lemma abs_taylor2_sub_le {g g' g'' g''' : ℝ → ℝ}
    (hg : ∀ u > 0, HasDerivAt g (g' u) u ∧ HasDerivAt g' (g'' u) u ∧ HasDerivAt g'' (g''' u) u)
    {x d M₃ : ℝ} (hx : 0 < x) (hd : |d| ≤ x / 2) (hM₃_nn : 0 ≤ M₃)
    (hM₃ : ∀ u ∈ Icc (x / 2) (3 * x / 2), |g''' u| ≤ M₃) :
    |g (x + d) - g x - g' x * d - (1 / 2) * g'' x * d ^ 2| ≤ M₃ * |d| ^ 3 := by
  set s : Set ℝ := Icc (-|d|) |d|
  have hs_cvx : Convex ℝ s := convex_Icc _ _
  have h0s : (0 : ℝ) ∈ s := ⟨neg_nonpos.mpr (abs_nonneg d), abs_nonneg d⟩
  have hds : d ∈ s := ⟨neg_abs_le d, le_abs_self d⟩
  have hmem : ∀ t ∈ s, x + t ∈ Icc (x / 2) (3 * x / 2) := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpos : ∀ t ∈ s, 0 < x + t := fun t ht ↦ by linarith [(hmem t ht).1]
  have hstep_mv : ∀ {r r' : ℝ → ℝ} {C : ℝ}, 0 ≤ C → r 0 = 0 →
      (∀ t ∈ s, HasDerivWithinAt r (r' t) s t) → (∀ t ∈ s, ‖r' t‖ ≤ C) →
      ∀ t ∈ s, ‖r t‖ ≤ C * |d| := by
    intro r r' C hC hr0 hrd hrb t ht
    have ht_le : ‖t - 0‖ ≤ |d| := by simpa only [sub_zero, Real.norm_eq_abs] using abs_le.mpr ht
    calc ‖r t‖ = ‖r t - r 0‖ := by rw [hr0, sub_zero]
      _ ≤ C * ‖t - 0‖ := hs_cvx.norm_image_sub_le_of_norm_hasDerivWithin_le hrd hrb h0s ht
      _ ≤ C * |d| := mul_le_mul_of_nonneg_left ht_le hC
  set r₂ : ℝ → ℝ := fun t ↦ g'' (x + t) - g'' x
  have hr₂_bdd : ∀ t ∈ s, ‖r₂ t‖ ≤ M₃ * |d| :=
    hstep_mv hM₃_nn (by simp [r₂])
      (fun t ht ↦ by
        have h1 : HasDerivAt (fun u ↦ g'' (x + u)) (g''' (x + t)) t := by
          simpa only [Function.comp_def, mul_one] using
            (hg (x + t) (hpos t ht)).2.2.comp t ((hasDerivAt_id' t).const_add x)
        have hsub := h1.sub (hasDerivAt_const t (g'' x))
        rw [sub_zero] at hsub
        exact hsub.hasDerivWithinAt)
      (fun u hu ↦ by simpa only [Real.norm_eq_abs] using hM₃ (x + u) (hmem u hu))
  set r₁ : ℝ → ℝ := fun t ↦ g' (x + t) - g' x - g'' x * t
  have hr₁_0 : r₁ 0 = 0 := by simp [r₁]
  have hr₁_bdd : ∀ t ∈ s, ‖r₁ t‖ ≤ M₃ * |d| ^ 2 := fun t ht ↦ by
    have h := hstep_mv (by positivity) hr₁_0
      (fun t ht ↦ by
        have h1 : HasDerivAt (fun u ↦ g' (x + u)) (g'' (x + t)) t := by
          simpa only [Function.comp_def, mul_one] using
            (hg (x + t) (hpos t ht)).2.1.comp t ((hasDerivAt_id' t).const_add x)
        have h2 : HasDerivAt (fun u ↦ g'' x * u) (g'' x) t := by
          simpa only [mul_one] using (hasDerivAt_id' t).const_mul (g'' x)
        have hsub := (h1.sub (hasDerivAt_const t (g' x))).sub h2
        rw [sub_zero] at hsub
        exact hsub.hasDerivWithinAt)
      hr₂_bdd t ht
    calc ‖r₁ t‖ ≤ M₃ * |d| * |d| := h
      _ = M₃ * |d| ^ 2 := by ring
  set r₀ : ℝ → ℝ := fun t ↦ g (x + t) - g x - g' x * t - (1 / 2) * g'' x * t ^ 2
  have hr₀_0 : r₀ 0 = 0 := by simp [r₀]
  have hr₀_d : ‖r₀ d‖ ≤ M₃ * |d| ^ 2 * |d| :=
    hstep_mv (by positivity) hr₀_0
      (fun t ht ↦ by
        have h1 : HasDerivAt (fun u ↦ g (x + u)) (g' (x + t)) t := by
          simpa only [Function.comp_def, mul_one] using
            (hg (x + t) (hpos t ht)).1.comp t ((hasDerivAt_id' t).const_add x)
        have h2 : HasDerivAt (fun u ↦ g' x * u) (g' x) t := by
          simpa only [mul_one] using (hasDerivAt_id' t).const_mul (g' x)
        have h3 : HasDerivAt (fun u ↦ (1 / 2) * g'' x * u ^ 2) (g'' x * t) t := by
          convert (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul ((1 / 2) * g'' x))
            using 1
          · ext u; simp [pow_two]
          · ring
        have hsub := ((h1.sub (hasDerivAt_const t (g x))).sub h2).sub h3
        rw [sub_zero] at hsub
        exact hsub.hasDerivWithinAt)
      hr₁_bdd d hds
  calc |g (x + d) - g x - g' x * d - (1 / 2) * g'' x * d ^ 2|
      = ‖r₀ d‖ := (Real.norm_eq_abs _).symm
    _ ≤ M₃ * |d| ^ 2 * |d| := hr₀_d
    _ = M₃ * |d| ^ 3 := by ring

/-- Markov tail estimates on `{ω | |ξ₀ ω| ≤ x / 4}ᶜ` for the measure, absolute first moment, and
second moment of `ξ₀` in terms of `∫ ω, |ξ₀ ω| ^ (2 + δ) ∂μ`. -/
theorem truncated_tail_bounds [IsProbabilityMeasure μ] {ξ₀ : Ω → ℝ} (hξ₀ : Measurable ξ₀)
    {δ : ℝ} (hδ0 : 0 < δ) (hint : Integrable (fun ω ↦ |ξ₀ ω| ^ (2 + δ)) μ)
    {x : ℝ} (hx : 0 < x) :
    μ.real {ω | |ξ₀ ω| ≤ x / 4}ᶜ ≤ (4 / x) ^ (2 + δ) * ∫ ω, |ξ₀ ω| ^ (2 + δ) ∂μ ∧
      ∫ ω in {ω | |ξ₀ ω| ≤ x / 4}ᶜ, |ξ₀ ω| ∂μ ≤
        (4 / x) ^ (1 + δ) * ∫ ω, |ξ₀ ω| ^ (2 + δ) ∂μ ∧
      ∫ ω in {ω | |ξ₀ ω| ≤ x / 4}ᶜ, ξ₀ ω ^ 2 ∂μ ≤
        (4 / x) ^ δ * ∫ ω, |ξ₀ ω| ^ (2 + δ) ∂μ := by
  set S : Set Ω := {ω | |ξ₀ ω| ≤ x / 4}
  set M_mom : ℝ := ∫ ω, |ξ₀ ω| ^ (2 + δ) ∂μ
  have hSc : MeasurableSet Sᶜ := (hξ₀.norm measurableSet_Iic).compl
  have hint1 : Integrable (fun ω ↦ |ξ₀ ω|) μ := by
    simpa only [Real.rpow_one] using integrable_abs_rpow_of_le hξ₀ zero_lt_one (by linarith) hint
  have hint2 : Integrable (fun ω ↦ ξ₀ ω ^ 2) μ := integrable_sq_of_abs_rpow hξ₀ hδ0 hint
  have hbound : ∀ (p q : ℝ) (f : Ω → ℝ), 0 ≤ p → p + q = 2 + δ → Integrable f μ →
      (∀ ω ∈ Sᶜ, f ω ≤ |ξ₀ ω| ^ q) → ∫ ω in Sᶜ, f ω ∂μ ≤ (4 / x) ^ p * M_mom := by
    intro p q f hp hpq hf hfg
    calc ∫ ω in Sᶜ, f ω ∂μ
        ≤ ∫ ω in Sᶜ, (4 / x) ^ p * |ξ₀ ω| ^ (2 + δ) ∂μ :=
          setIntegral_mono_on hf.integrableOn (hint.const_mul _).integrableOn hSc fun ω hω ↦ by
            have hgt : x / 4 < |ξ₀ ω| := not_le.mp hω
            have habs_pos : 0 < |ξ₀ ω| := lt_trans (by positivity) hgt
            have h1 : 1 ≤ 4 / x * |ξ₀ ω| := by rw [div_mul_eq_mul_div, one_le_div hx]; linarith
            calc f ω ≤ 1 ^ p * |ξ₀ ω| ^ q := by simpa only [Real.one_rpow, one_mul] using hfg ω hω
              _ ≤ (4 / x * |ξ₀ ω|) ^ p * |ξ₀ ω| ^ q :=
                  mul_le_mul_of_nonneg_right (Real.rpow_le_rpow zero_le_one h1 hp) (by positivity)
              _ = (4 / x) ^ p * (|ξ₀ ω| ^ p * |ξ₀ ω| ^ q) := by
                  rw [Real.mul_rpow (by positivity) habs_pos.le, mul_assoc]
              _ = (4 / x) ^ p * |ξ₀ ω| ^ (2 + δ) := by rw [← Real.rpow_add habs_pos, hpq]
      _ ≤ ∫ ω, (4 / x) ^ p * |ξ₀ ω| ^ (2 + δ) ∂μ :=
          setIntegral_le_integral (hint.const_mul _) (Eventually.of_forall fun _ ↦ by positivity)
      _ = (4 / x) ^ p * M_mom := integral_const_mul _ _
  refine ⟨?_, ?_, ?_⟩
  · have h := hbound (2 + δ) 0 (fun _ ↦ 1) (by positivity) (by ring) (integrable_const 1)
      (fun _ _ ↦ by simp)
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using h
  · exact hbound (1 + δ) 1 (fun ω ↦ |ξ₀ ω|) (by positivity) (by ring) hint1
      (fun _ _ ↦ by rw [Real.rpow_one])
  · exact hbound δ 2 (fun ω ↦ ξ₀ ω ^ 2) hδ0.le (by ring) hint2
      (fun _ _ ↦ by rw [Real.rpow_two, sq_abs])

/-- Truncated first- and second-moment bounds for `fx + ξ₀` on `{ω | |ξ₀ ω| ≤ x / 4}` under
`∫ ξ₀ = 0` and `|fx| ≤ B`. -/
theorem setIntegral_linear_and_quad_bounds [IsProbabilityMeasure μ]
    {ξ₀ : Ω → ℝ} (hξ₀ : Measurable ξ₀) {δ B fx x : ℝ} (hδ0 : 0 < δ) (hB0 : 0 ≤ B)
    (hfx : |fx| ≤ B) (hmean : ∫ ω, ξ₀ ω ∂μ = 0)
    (hint : Integrable (fun ω ↦ |ξ₀ ω| ^ (2 + δ)) μ) (hx : 0 < x) :
    |(∫ ω in {ω | |ξ₀ ω| ≤ x / 4}, (fx + ξ₀ ω) ∂μ) - fx| ≤
        B * ((4 / x) ^ (2 + δ) * ∫ ω, |ξ₀ ω| ^ (2 + δ) ∂μ) +
          (4 / x) ^ (1 + δ) * ∫ ω, |ξ₀ ω| ^ (2 + δ) ∂μ ∧
      (∫ ω, ξ₀ ω ^ 2 ∂μ) - (4 / x) ^ δ * ∫ ω, |ξ₀ ω| ^ (2 + δ) ∂μ -
          2 * B * ((4 / x) ^ (1 + δ) * ∫ ω, |ξ₀ ω| ^ (2 + δ) ∂μ) ≤
        ∫ ω in {ω | |ξ₀ ω| ≤ x / 4}, (fx + ξ₀ ω) ^ 2 ∂μ ∧
      ∫ ω in {ω | |ξ₀ ω| ≤ x / 4}, (fx + ξ₀ ω) ^ 2 ∂μ ≤
        (∫ ω, ξ₀ ω ^ 2 ∂μ) + B ^ 2 +
          2 * B * ((4 / x) ^ (1 + δ) * ∫ ω, |ξ₀ ω| ^ (2 + δ) ∂μ) := by
  set S : Set Ω := {ω | |ξ₀ ω| ≤ x / 4}
  set M_mom : ℝ := ∫ ω, |ξ₀ ω| ^ (2 + δ) ∂μ
  set σ2 : ℝ := ∫ ω, ξ₀ ω ^ 2 ∂μ
  have hS : MeasurableSet S := hξ₀.norm measurableSet_Iic
  have hint1 : Integrable ξ₀ μ := integrable_of_abs_rpow hξ₀ hδ0 hint
  have hint2 : Integrable (fun ω ↦ ξ₀ ω ^ 2) μ := integrable_sq_of_abs_rpow hξ₀ hδ0 hint
  obtain ⟨htail0, htail1, htail2⟩ := truncated_tail_bounds hξ₀ hδ0 hint hx
  have hint_xi : |∫ ω in S, ξ₀ ω ∂μ| ≤ (4 / x) ^ (1 + δ) * M_mom := by
    have hsum := integral_add_compl hS hint1
    rw [hmean] at hsum
    have heq : ∫ ω in S, ξ₀ ω ∂μ = -∫ ω in Sᶜ, ξ₀ ω ∂μ := by linarith
    rw [heq, abs_neg]
    exact abs_integral_le_integral_abs.trans htail1
  have hprob : μ.real S + μ.real Sᶜ = 1 := by
    have hu := measureReal_union_add_inter (μ := μ) (s := S) (t := Sᶜ) hS.compl
    simp only [Set.union_compl_self, Set.inter_compl_self, measureReal_empty, add_zero,
      probReal_univ] at hu
    exact hu.symm
  have hlin_eq : ∫ ω in S, (fx + ξ₀ ω) ∂μ = μ.real S * fx + ∫ ω in S, ξ₀ ω ∂μ := by
    rw [integral_add (integrable_const _).integrableOn hint1.integrableOn, setIntegral_const,
      smul_eq_mul]
  have hquad_eq : ∫ ω in S, (fx + ξ₀ ω) ^ 2 ∂μ =
      μ.real S * fx ^ 2 + 2 * fx * (∫ ω in S, ξ₀ ω ∂μ) + ∫ ω in S, ξ₀ ω ^ 2 ∂μ := by
    have hexp : (fun ω ↦ (fx + ξ₀ ω) ^ 2) = fun ω ↦ (fx ^ 2 + 2 * fx * ξ₀ ω) + ξ₀ ω ^ 2 := by
      ext ω; ring
    have h1i : IntegrableOn (fun ω ↦ fx ^ 2 + 2 * fx * ξ₀ ω) S μ :=
      ((integrable_const _).add (hint1.const_mul _)).integrableOn
    rw [hexp, integral_add h1i hint2.integrableOn,
      integral_add (integrable_const _).integrableOn (hint1.const_mul _).integrableOn,
      setIntegral_const, smul_eq_mul, integral_const_mul]
  have hcross : |2 * fx * ∫ ω in S, ξ₀ ω ∂μ| ≤ 2 * B * ((4 / x) ^ (1 + δ) * M_mom) := by
    rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hfx zero_le_two) hint_xi (abs_nonneg _)
      (by positivity)
  have hsq_sum := integral_add_compl hS hint2
  have hsq_nn : 0 ≤ ∫ ω in Sᶜ, ξ₀ ω ^ 2 ∂μ := setIntegral_nonneg hS.compl fun _ _ ↦ sq_nonneg _
  have hμS_nn : 0 ≤ μ.real S := measureReal_nonneg
  have hμS_le1 : μ.real S ≤ 1 := by linarith [measureReal_nonneg (μ := μ) (s := Sᶜ)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hlin_eq]
    have hrew : μ.real S * fx + (∫ ω in S, ξ₀ ω ∂μ) - fx =
        -(μ.real Sᶜ * fx) + ∫ ω in S, ξ₀ ω ∂μ := by
      have : μ.real S * fx - fx = -(μ.real Sᶜ * fx) := by
        calc μ.real S * fx - fx = (μ.real S - 1) * fx := by ring
          _ = (-μ.real Sᶜ) * fx := by rw [show μ.real S - 1 = -μ.real Sᶜ by linarith]
          _ = -(μ.real Sᶜ * fx) := by ring
      linarith
    rw [hrew]
    calc |-(μ.real Sᶜ * fx) + ∫ ω in S, ξ₀ ω ∂μ|
        ≤ |-(μ.real Sᶜ * fx)| + |∫ ω in S, ξ₀ ω ∂μ| := abs_add_le _ _
      _ = μ.real Sᶜ * |fx| + |∫ ω in S, ξ₀ ω ∂μ| := by
          rw [abs_neg, abs_mul, abs_of_nonneg measureReal_nonneg]
      _ ≤ B * ((4 / x) ^ (2 + δ) * M_mom) + (4 / x) ^ (1 + δ) * M_mom := by
          have h1 : μ.real Sᶜ * |fx| ≤ ((4 / x) ^ (2 + δ) * M_mom) * B :=
            mul_le_mul htail0 hfx (abs_nonneg _) (by positivity)
          linarith
  · rw [hquad_eq]; linarith [mul_nonneg hμS_nn (sq_nonneg fx), (abs_le.mp hcross).1]
  · rw [hquad_eq]
    have hfx2 : fx ^ 2 ≤ B ^ 2 := by have := sq_abs fx; nlinarith [abs_nonneg fx]
    have h1 : μ.real S * fx ^ 2 ≤ B ^ 2 := by nlinarith
    linarith [(abs_le.mp hcross).2]

/-- Second-order Taylor expectation upper bound on `{ω | |ξ₀ ω| ≤ x / 4}` with remainder
controlled via `x ^ (1 - δ)` and `∫ ω, |ξ₀ ω| ^ (2 + δ) ∂μ` (`0 < δ ≤ 1`). -/
theorem setIntegral_taylor2_le [IsProbabilityMeasure μ] {ξ₀ : Ω → ℝ} (hξ₀ : Measurable ξ₀)
    {g g' g'' g''' : ℝ → ℝ}
    (hg : ∀ u > 0, HasDerivAt g (g' u) u ∧ HasDerivAt g' (g'' u) u ∧ HasDerivAt g'' (g''' u) u)
    {δ B d₀ x M₃ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hB0 : 0 ≤ B)
    (hint : Integrable (fun ω ↦ |ξ₀ ω| ^ (2 + δ)) μ)
    (hd₀ : |d₀| ≤ B) (hx : max (4 * B) 1 ≤ x) (hM₃_nn : 0 ≤ M₃)
    (hM₃ : ∀ u ∈ Icc (x / 2) (3 * x / 2), |g''' u| ≤ M₃)
    {F : Ω → ℝ} (hF_int : Integrable F μ)
    (hF_eq : ∀ ω, |ξ₀ ω| ≤ x / 4 → F ω = g (x + (d₀ + ξ₀ ω)) - g x) :
    ∫ ω in {ω | |ξ₀ ω| ≤ x / 4}, F ω ∂μ ≤
      g' x * (∫ ω in {ω | |ξ₀ ω| ≤ x / 4}, (d₀ + ξ₀ ω) ∂μ) +
        (1 / 2) * g'' x * (∫ ω in {ω | |ξ₀ ω| ≤ x / 4}, (d₀ + ξ₀ ω) ^ 2 ∂μ) +
        M₃ * (x ^ (1 - δ) * (8 * (B ^ (2 + δ) + ∫ ω, |ξ₀ ω| ^ (2 + δ) ∂μ))) := by
  set S : Set Ω := {ω | |ξ₀ ω| ≤ x / 4}
  have hS : MeasurableSet S := hξ₀.norm measurableSet_Iic
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hx)
  have hx4B : 4 * B ≤ x := (le_max_left _ _).trans hx
  have hint1 : Integrable ξ₀ μ := integrable_of_abs_rpow hξ₀ hδ0 hint
  have hint2 : Integrable (fun ω ↦ ξ₀ ω ^ 2) μ := integrable_sq_of_abs_rpow hξ₀ hδ0 hint
  have h1_int : IntegrableOn (fun ω ↦ d₀ + ξ₀ ω) S μ :=
    ((integrable_const d₀).add hint1).integrableOn
  have h2_int : IntegrableOn (fun ω ↦ (d₀ + ξ₀ ω) ^ 2) S μ := by
    have hexp : (fun ω ↦ (d₀ + ξ₀ ω) ^ 2) = fun ω ↦ d₀ ^ 2 + 2 * d₀ * ξ₀ ω + ξ₀ ω ^ 2 := by
      ext ω; ring
    rw [hexp]
    exact (((integrable_const _).add (hint1.const_mul _)).add hint2).integrableOn
  have h3_int : IntegrableOn (fun ω ↦ |d₀ + ξ₀ ω| ^ 3) S μ := by
    refine Integrable.mono' (integrable_const (x ^ 3))
      ((continuous_pow 3).measurable.comp (hξ₀.const_add d₀).norm).aestronglyMeasurable ?_
    rw [ae_restrict_iff' hS]
    refine Eventually.of_forall fun ω hω ↦ ?_
    have hω' : |ξ₀ ω| ≤ x / 4 := hω
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_add_le d₀ (ξ₀ ω)]) 3
  have h12_int :
      IntegrableOn (fun ω ↦ g' x * (d₀ + ξ₀ ω) + (1 / 2) * g'' x * (d₀ + ξ₀ ω) ^ 2) S μ :=
    (h1_int.const_mul _).add (h2_int.const_mul _)
  have hrpow_le : ∀ ω, |d₀ + ξ₀ ω| ^ (2 + δ) ≤ 8 * (B ^ (2 + δ) + |ξ₀ ω| ^ (2 + δ)) := fun ω ↦ by
    set m := max B |ξ₀ ω|
    have hm_nn : 0 ≤ m := hB0.trans (le_max_left _ _)
    have hsum : |d₀ + ξ₀ ω| ≤ 2 * m := by
      linarith [abs_add_le d₀ (ξ₀ ω), le_max_left B |ξ₀ ω|, le_max_right B |ξ₀ ω|]
    have h2 : (2 : ℝ) ^ (2 + δ) ≤ 8 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : 2 + δ ≤ (3 : ℝ))).trans
        (by norm_num)
    have hm_rpow : m ^ (2 + δ) ≤ B ^ (2 + δ) + |ξ₀ ω| ^ (2 + δ) := by
      rcases le_total |ξ₀ ω| B with h | h
      · have hm : m = B := max_eq_left h
        rw [hm]; linarith [Real.rpow_nonneg (abs_nonneg (ξ₀ ω)) (2 + δ)]
      · have hm : m = |ξ₀ ω| := max_eq_right h
        rw [hm]; linarith [Real.rpow_nonneg hB0 (2 + δ)]
    calc |d₀ + ξ₀ ω| ^ (2 + δ)
        ≤ (2 * m) ^ (2 + δ) := Real.rpow_le_rpow (abs_nonneg _) hsum (by positivity)
      _ = (2 : ℝ) ^ (2 + δ) * m ^ (2 + δ) := Real.mul_rpow zero_le_two hm_nn
      _ ≤ 8 * (B ^ (2 + δ) + |ξ₀ ω| ^ (2 + δ)) :=
          mul_le_mul h2 hm_rpow (Real.rpow_nonneg hm_nn _) (by norm_num)
  have hrhs_int :
      Integrable (fun ω ↦ x ^ (1 - δ) * (8 * (B ^ (2 + δ) + |ξ₀ ω| ^ (2 + δ)))) μ :=
    (((integrable_const _).add hint).const_mul 8).const_mul _
  have hcube_le : ∫ ω in S, |d₀ + ξ₀ ω| ^ 3 ∂μ ≤
      x ^ (1 - δ) * (8 * (B ^ (2 + δ) + ∫ ω, |ξ₀ ω| ^ (2 + δ) ∂μ)) := by
    calc ∫ ω in S, |d₀ + ξ₀ ω| ^ 3 ∂μ
        ≤ ∫ ω in S, x ^ (1 - δ) * (8 * (B ^ (2 + δ) + |ξ₀ ω| ^ (2 + δ))) ∂μ :=
          setIntegral_mono_on h3_int hrhs_int.integrableOn hS fun ω hω ↦ by
            have hω' : |ξ₀ ω| ≤ x / 4 := hω
            have habs_le : |d₀ + ξ₀ ω| ≤ x := by linarith [abs_add_le d₀ (ξ₀ ω)]
            by_cases h0 : |d₀ + ξ₀ ω| = 0
            · rw [h0, zero_pow (by positivity)]; positivity
            · have hpos : 0 < |d₀ + ξ₀ ω| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
              have hsplit : |d₀ + ξ₀ ω| ^ 3 = |d₀ + ξ₀ ω| ^ (1 - δ) * |d₀ + ξ₀ ω| ^ (2 + δ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_add hpos]; congr 1; push_cast; ring
              rw [hsplit]
              exact mul_le_mul (Real.rpow_le_rpow hpos.le habs_le (by linarith)) (hrpow_le ω)
                (by positivity) (by positivity)
      _ ≤ ∫ ω, x ^ (1 - δ) * (8 * (B ^ (2 + δ) + |ξ₀ ω| ^ (2 + δ))) ∂μ :=
          setIntegral_le_integral hrhs_int (Eventually.of_forall fun _ ↦ by positivity)
      _ = x ^ (1 - δ) * (8 * (B ^ (2 + δ) + ∫ ω, |ξ₀ ω| ^ (2 + δ) ∂μ)) := by
          rw [integral_const_mul, integral_const_mul, integral_add (integrable_const _) hint,
            integral_const, probReal_univ, one_smul]
  calc ∫ ω in S, F ω ∂μ
      ≤ ∫ ω in S,
          ((g' x * (d₀ + ξ₀ ω) + (1 / 2) * g'' x * (d₀ + ξ₀ ω) ^ 2) +
            M₃ * |d₀ + ξ₀ ω| ^ 3) ∂μ :=
        setIntegral_mono_on hF_int.integrableOn (h12_int.add (h3_int.const_mul _)) hS
          fun ω hω ↦ by
            have hω' : |ξ₀ ω| ≤ x / 4 := hω
            have hd : |d₀ + ξ₀ ω| ≤ x / 2 := by linarith [abs_add_le d₀ (ξ₀ ω)]
            have ht := (abs_le.mp (abs_taylor2_sub_le hg hx0 hd hM₃_nn hM₃)).2
            linarith [hF_eq ω hω']
    _ = g' x * (∫ ω in S, (d₀ + ξ₀ ω) ∂μ) + (1 / 2) * g'' x * (∫ ω in S, (d₀ + ξ₀ ω) ^ 2 ∂μ) +
          M₃ * (∫ ω in S, |d₀ + ξ₀ ω| ^ 3 ∂μ) := by
        rw [integral_add h12_int (h3_int.const_mul _),
          integral_add (h1_int.const_mul _) (h2_int.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul]
    _ ≤ g' x * (∫ ω in S, (d₀ + ξ₀ ω) ∂μ) + (1 / 2) * g'' x * (∫ ω in S, (d₀ + ξ₀ ω) ^ 2 ∂μ) +
          M₃ * (x ^ (1 - δ) * (8 * (B ^ (2 + δ) + ∫ ω, |ξ₀ ω| ^ (2 + δ) ∂μ))) := by
        gcongr

end TaylorMoments

/-! ### 2. Lamperti's recurrence criterion (Lamperti 1960, Theorem 3.2(i)) -/

section LampertiRecurrence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private lemma rpow_inv_mul_le {x a b c : ℝ} (hx : 1 ≤ x) (h : -a + b ≤ c) :
    x ^ (-a) * x ^ b ≤ x ^ c := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rw [← Real.rpow_add hx0]
  exact Real.rpow_le_rpow_of_exponent_le hx h

private lemma rpow_neg_mul_four_div_le {x a p q : ℝ} (hx : 1 ≤ x) (h : -a - p ≤ q) :
    x ^ (-a) * (4 / x) ^ p ≤ 4 ^ p * x ^ q := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rw [Real.div_rpow zero_le_four hx0.le]
  have hr : x ^ (-a) * (4 ^ p / x ^ p) = 4 ^ p * (x ^ (-a) * x ^ (-p)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hx0.le]
    ring
  rw [hr]
  exact mul_le_mul_of_nonneg_left (rpow_inv_mul_le hx (by linarith)) (by positivity)

private lemma mul_rpow_neg_four_div_le {c x a p q : ℝ} (hc : 0 ≤ c) (hx : 1 ≤ x)
    (h : -a - p ≤ q) :
    c * (x ^ (-a) * (4 / x) ^ p) ≤ (c * 4 ^ p) * x ^ q :=
  (mul_le_mul_of_nonneg_left (rpow_neg_mul_four_div_le hx h) hc).trans_eq (by ring)

private lemma one_div_pow_nat_eq_rpow_neg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    1 / x ^ n = x ^ (-(n : ℝ)) := by
  rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hx]

private def recV0 (u : ℝ) : ℝ := Real.log (Real.log (u + Real.exp 2))

private def recV (x : ℝ) : ℝ := recV0 (max x 0)

private def recV1 (u : ℝ) : ℝ := ((u + Real.exp 2) * Real.log (u + Real.exp 2))⁻¹

private def recV2 (u : ℝ) : ℝ :=
  -((u + Real.exp 2) ^ 2 * Real.log (u + Real.exp 2))⁻¹ -
    ((u + Real.exp 2) ^ 2 * Real.log (u + Real.exp 2) ^ 2)⁻¹

private def recV3 (u : ℝ) : ℝ :=
  2 * ((u + Real.exp 2) ^ 3 * Real.log (u + Real.exp 2))⁻¹ +
    3 * ((u + Real.exp 2) ^ 3 * Real.log (u + Real.exp 2) ^ 2)⁻¹ +
    2 * ((u + Real.exp 2) ^ 3 * Real.log (u + Real.exp 2) ^ 3)⁻¹

private lemma two_le_log_add_exp_two {u : ℝ} (hu : 0 ≤ u) : 2 ≤ Real.log (u + Real.exp 2) := by
  calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
    _ ≤ Real.log (u + Real.exp 2) := Real.log_le_log (Real.exp_pos 2) (by linarith)

private lemma recV0_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : recV0 u ≤ recV0 v :=
  Real.log_le_log (lt_of_lt_of_le zero_lt_two (two_le_log_add_exp_two hu))
    (Real.log_le_log (by linarith [Real.exp_pos 2]) (by linarith))

private lemma hasDerivAt_inv_pow_mul_log_pow (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m)
    {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun t ↦ ((t + Real.exp 2) ^ k * Real.log (t + Real.exp 2) ^ m)⁻¹)
      (-(k : ℝ) * ((u + Real.exp 2) ^ (k + 1) * Real.log (u + Real.exp 2) ^ m)⁻¹ -
        (m : ℝ) * ((u + Real.exp 2) ^ (k + 1) * Real.log (u + Real.exp 2) ^ (m + 1))⁻¹) u := by
  set a := Real.exp 2
  have hua : 0 < u + a := by linarith [Real.exp_pos 2]
  have hL : 0 < Real.log (u + a) := lt_of_lt_of_le zero_lt_two (two_le_log_add_exp_two hu)
  have hshift : HasDerivAt (fun t ↦ t + a) 1 u := (hasDerivAt_id' u).add_const a
  have hd1 : HasDerivAt (fun t ↦ (t + a) ^ k) ((k : ℝ) * (u + a) ^ (k - 1)) u := by
    simpa only [Function.comp_def, mul_one] using (hasDerivAt_pow k (u + a)).comp u hshift
  have hdlog : HasDerivAt (fun t ↦ Real.log (t + a)) (u + a)⁻¹ u := by
    simpa only [Function.comp_def, mul_one] using (Real.hasDerivAt_log hua.ne').comp u hshift
  have hd2 : HasDerivAt (fun t ↦ Real.log (t + a) ^ m)
      ((m : ℝ) * Real.log (u + a) ^ (m - 1) * (u + a)⁻¹) u := by
    simpa only [Function.comp_def, mul_assoc] using
      (hasDerivAt_pow m (Real.log (u + a))).comp u hdlog
  have hne : (u + a) ^ k * Real.log (u + a) ^ m ≠ 0 :=
    mul_ne_zero (pow_ne_zero k hua.ne') (pow_ne_zero m hL.ne')
  convert (hd1.mul hd2).inv hne using 1
  simp only [Pi.mul_apply]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  simp only [Nat.add_sub_cancel]
  have hua_ne : u + a ≠ 0 := hua.ne'
  have hL_ne : Real.log (u + a) ≠ 0 := hL.ne'
  field_simp; ring

private lemma hasDerivAt_recV0_chain {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt recV0 (recV1 u) u ∧ HasDerivAt recV1 (recV2 u) u ∧
      HasDerivAt recV2 (recV3 u) u := by
  have hua : 0 < u + Real.exp 2 := by linarith [Real.exp_pos 2]
  have hL : 0 < Real.log (u + Real.exp 2) :=
    lt_of_lt_of_le zero_lt_two (two_le_log_add_exp_two hu)
  refine ⟨?_, ?_, ?_⟩
  · have hd1 : HasDerivAt (fun t ↦ Real.log (t + Real.exp 2)) (u + Real.exp 2)⁻¹ u := by
      simpa only [Function.comp_def, mul_one] using
        (Real.hasDerivAt_log hua.ne').comp u ((hasDerivAt_id' u).add_const (Real.exp 2))
    convert (Real.hasDerivAt_log hL.ne').comp u hd1 using 1
    · rfl
    · simp only [recV1]; rw [mul_inv_rev, mul_comm]
  · convert hasDerivAt_inv_pow_mul_log_pow 1 1 le_rfl le_rfl hu using 1
    · ext t; simp [recV1]
    · simp [recV2]
  · have hd1 := (hasDerivAt_inv_pow_mul_log_pow 2 1 (by omega) le_rfl hu).neg
    have hd2 := (hasDerivAt_inv_pow_mul_log_pow 2 2 (by omega) (by omega) hu).neg
    convert hd1.add hd2 using 1
    · ext t; simp [recV2, sub_eq_add_neg]
    · simp [recV3]; ring

private lemma recV0_sub_le_deriv_mul {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    recV0 y - recV0 x ≤ recV1 x * (y - x) := by
  set s := Icc x y
  set g : ℝ → ℝ := fun t ↦ recV0 t - recV1 x * t
  have hg_deriv : ∀ t ∈ s, HasDerivWithinAt g (recV1 t - recV1 x) s t := fun t ht ↦ by
    have h2 : HasDerivAt (fun u ↦ recV1 x * u) (recV1 x) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (recV1 x)
    exact ((hasDerivAt_recV0_chain (hx.trans ht.1)).1.sub h2).hasDerivWithinAt
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x y)
    (fun t ht ↦ (hg_deriv t ht).continuousWithinAt)
    (fun t ht ↦ (hg_deriv t (interior_subset ht)).mono interior_subset) fun t ht ↦ by
      have ht_s := interior_subset ht
      have hx_pos : 0 < (x + Real.exp 2) * Real.log (x + Real.exp 2) :=
        mul_pos (by linarith [Real.exp_pos 2])
          (lt_of_lt_of_le zero_lt_two (two_le_log_add_exp_two hx))
      have hle : (x + Real.exp 2) * Real.log (x + Real.exp 2) ≤
          (t + Real.exp 2) * Real.log (t + Real.exp 2) :=
        mul_le_mul (by linarith [ht_s.1])
          (Real.log_le_log (by linarith [Real.exp_pos 2]) (by linarith [ht_s.1]))
          (lt_of_lt_of_le zero_lt_two (two_le_log_add_exp_two hx)).le
          (by linarith [Real.exp_pos 2, ht_s.1])
      have hinv : recV1 t ≤ recV1 x := inv_anti₀ hx_pos hle
      linarith
  have hle := hanti ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
  dsimp only [g] at hle
  linarith

private lemma abs_recV_lampertiStep_sub_le {f : ℝ → ℝ} {B : ℝ} (hB : ∀ x, |f x| ≤ B) (x y : ℝ) :
    |recV (lampertiStep f x y) - recV x| ≤ B + |y| := by
  have hlip : ∀ u ≥ 0, ∀ v ≥ 0, |recV0 u - recV0 v| ≤ |u - v| := by
    intro u hu v hv
    have hr1 : ∀ t ≥ 0, recV1 t ≤ 1 := fun t ht ↦ by
      have hlog := two_le_log_add_exp_two ht
      have hexp : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by positivity)
      exact inv_le_one_of_one_le₀ (by nlinarith)
    rcases le_total u v with huv | hvu
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (recV0_mono hu huv)), abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr huv)]
      exact (recV0_sub_le_deriv_mul hu huv).trans
        (mul_le_of_le_one_left (sub_nonneg.mpr huv) (hr1 u hu))
    · rw [abs_of_nonneg (sub_nonneg.mpr (recV0_mono hv hvu)), abs_of_nonneg (sub_nonneg.mpr hvu)]
      exact (recV0_sub_le_deriv_mul hv hvu).trans
        (mul_le_of_le_one_left (sub_nonneg.mpr hvu) (hr1 v hv))
  have hstep_nn := lampertiStep_nonneg f x y
  have h1 : |recV (lampertiStep f x y) - recV x| ≤ |lampertiStep f x y - max x 0| := by
    simpa only [recV, max_eq_left hstep_nn] using hlip _ hstep_nn _ (le_max_right x 0)
  refine h1.trans ?_
  have hB0 : 0 ≤ B := (abs_nonneg (f 0)).trans (hB 0)
  have hfx := abs_le.mp (hB x)
  have hy := le_abs_self y
  have hny := neg_abs_le y
  rw [lampertiStep_apply]
  rcases le_total 0 x with hx0 | hx0
  · rw [max_eq_left hx0]
    rcases le_total 0 (x + f x + y) with hpos | hneg
    · rw [max_eq_left hpos]
      calc |x + f x + y - x| = |f x + y| := by ring_nf
        _ ≤ |f x| + |y| := abs_add_le _ _
        _ ≤ B + |y| := add_le_add_left (hB x) _
    · rw [max_eq_right hneg, abs_of_nonpos (by linarith)]; linarith
  · rw [max_eq_right hx0, sub_zero, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) (by positivity)

private lemma neg_recV2_le {x : ℝ} (hx : 0 < x) : -recV2 x ≤ 2 / x ^ 2 := by
  have hL : 2 ≤ Real.log (x + Real.exp 2) := two_le_log_add_exp_two hx.le
  have hexp : 0 < Real.exp 2 := Real.exp_pos 2
  have hsqL : 4 ≤ Real.log (x + Real.exp 2) ^ 2 := by nlinarith
  have ht1 : ((x + Real.exp 2) ^ 2 * Real.log (x + Real.exp 2))⁻¹ ≤ 1 / x ^ 2 := by
    rw [one_div]; exact inv_anti₀ (by positivity) (by nlinarith)
  have ht2 : ((x + Real.exp 2) ^ 2 * Real.log (x + Real.exp 2) ^ 2)⁻¹ ≤ 1 / x ^ 2 := by
    rw [one_div]; exact inv_anti₀ (by positivity) (by nlinarith)
  dsimp only [recV2]
  linarith [show 1 / x ^ 2 + 1 / x ^ 2 = 2 / x ^ 2 by ring]

private lemma abs_recV3_le {x u : ℝ} (hx : 0 < x) (hu : u ∈ Icc (x / 2) (3 * x / 2)) :
    |recV3 u| ≤ 56 / x ^ 3 := by
  have hu0 : 0 ≤ u := by linarith [hu.1]
  have hexp : 0 < Real.exp 2 := Real.exp_pos 2
  have hLu : 2 ≤ Real.log (u + Real.exp 2) := two_le_log_add_exp_two hu0
  have hterm : ∀ m : ℕ, ((u + Real.exp 2) ^ 3 * Real.log (u + Real.exp 2) ^ m)⁻¹ ≤ 8 / x ^ 3 :=
    fun m ↦ by
      have hprod : x ^ 3 / 8 ≤ (u + Real.exp 2) ^ 3 * Real.log (u + Real.exp 2) ^ m := by
        calc x ^ 3 / 8 = (x / 2) ^ 3 * 1 := by ring
          _ ≤ (u + Real.exp 2) ^ 3 * Real.log (u + Real.exp 2) ^ m := mul_le_mul
              (pow_le_pow_left₀ (by positivity) (by linarith [hu.1]) 3)
              (one_le_pow₀ (by linarith)) zero_le_one (by positivity)
      calc ((u + Real.exp 2) ^ 3 * Real.log (u + Real.exp 2) ^ m)⁻¹
          ≤ (x ^ 3 / 8)⁻¹ := inv_anti₀ (by positivity) hprod
        _ = 8 / x ^ 3 := by ring
  have hr3_nn : 0 ≤ recV3 u := by
    have h1 : 0 < u + Real.exp 2 := by linarith
    have h2 : 0 < Real.log (u + Real.exp 2) := by linarith
    dsimp only [recV3]; positivity
  rw [abs_of_nonneg hr3_nn]
  have ht1 : ((u + Real.exp 2) ^ 3 * Real.log (u + Real.exp 2))⁻¹ ≤ 8 / x ^ 3 := by
    simpa only [pow_one] using hterm 1
  have ht2 := hterm 2
  have ht3 := hterm 3
  dsimp only [recV3]
  linarith [show 2 * (8 / x ^ 3) + 3 * (8 / x ^ 3) + 2 * (8 / x ^ 3) = 56 / x ^ 3 by ring]

private lemma recV_drift_main_cancel {x σ2 : ℝ} (hx : 0 < x) (hσ2 : 0 ≤ σ2) :
    recV1 x * (σ2 / (2 * x)) + (1 / 2) * recV2 x * σ2 ≤
      -σ2 / (2 * (x + Real.exp 2) ^ 2 * Real.log (x + Real.exp 2) ^ 2) +
        Real.exp 2 * σ2 / (2 * x ^ 3) := by
  have hexp : 0 < Real.exp 2 := Real.exp_pos 2
  have hxa : 0 < x + Real.exp 2 := by linarith
  have hL : 2 ≤ Real.log (x + Real.exp 2) := two_le_log_add_exp_two hx.le
  have hid : recV1 x * (σ2 / (2 * x)) + (1 / 2) * recV2 x * σ2 =
      -σ2 / (2 * (x + Real.exp 2) ^ 2 * Real.log (x + Real.exp 2) ^ 2) +
        Real.exp 2 * σ2 / (2 * x * (x + Real.exp 2) ^ 2 * Real.log (x + Real.exp 2)) := by
    dsimp only [recV1, recV2]
    have hx_ne : x ≠ 0 := hx.ne'
    have hxa_ne : x + Real.exp 2 ≠ 0 := hxa.ne'
    have hL_ne : Real.log (x + Real.exp 2) ≠ 0 := by linarith
    field_simp; ring
  rw [hid]
  have hden : 2 * x ^ 3 ≤ 2 * x * (x + Real.exp 2) ^ 2 * Real.log (x + Real.exp 2) := by
    have h1 : x ^ 2 ≤ (x + Real.exp 2) ^ 2 := by nlinarith
    calc 2 * x ^ 3 = 2 * x * x ^ 2 * 1 := by ring
      _ ≤ 2 * x * (x + Real.exp 2) ^ 2 * Real.log (x + Real.exp 2) := by
          gcongr; linarith
  have hrem : Real.exp 2 * σ2 / (2 * x * (x + Real.exp 2) ^ 2 * Real.log (x + Real.exp 2)) ≤
      Real.exp 2 * σ2 / (2 * x ^ 3) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  linarith

private lemma recV_err_combine {x σ2 M_mom B δ δ' C_cube : ℝ}
    (hx1 : 1 ≤ x) (hxa : Real.exp 2 ≤ x) (hσ2 : 0 ≤ σ2) (hM_mom : 0 ≤ M_mom)
    (hB0 : 0 ≤ B) (hC_cube : 0 ≤ C_cube) (hδ0 : 0 < δ) (hδ'0 : 0 < δ') (hδ'le : δ' ≤ δ)
    (hδ'half : δ' ≤ 1 / 2)
    (h_small : (36 * (2 : ℝ) ^ (2 * δ' / 3) / δ' ^ 2) *
      (2 * 4 ^ (1 + δ) * M_mom + B * 4 ^ (2 + δ) * M_mom + 4 ^ (1 + δ) * M_mom +
        2 * B * 4 ^ (1 + δ) * M_mom + 4 ^ δ * M_mom + 56 * C_cube + Real.exp 2 * σ2 / 2) *
      x ^ (-δ' / 3) < σ2 / 2) :
    (2 / x) * ((4 / x) ^ (1 + δ) * M_mom) +
      recV1 x * (B * ((4 / x) ^ (2 + δ) * M_mom) + (4 / x) ^ (1 + δ) * M_mom) +
      (1 / 2) * (-recV2 x) * ((4 / x) ^ δ * M_mom + 2 * B * ((4 / x) ^ (1 + δ) * M_mom)) +
      (56 / x ^ 3) * (x ^ (1 - δ) * C_cube) +
      Real.exp 2 * σ2 / (2 * x ^ 3) ≤
        σ2 / (2 * (x + Real.exp 2) ^ 2 * Real.log (x + Real.exp 2) ^ 2) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hexp : 0 < Real.exp 2 := Real.exp_pos 2
  have hL : 2 ≤ Real.log (x + Real.exp 2) := two_le_log_add_exp_two hx0.le
  have hr1_le : recV1 x ≤ 1 / x := by
    rw [recV1, one_div]; exact inv_anti₀ hx0 (by nlinarith)
  have hr2 : (1 / 2) * (-recV2 x) ≤ 1 / x ^ 2 := by
    calc (1 / 2) * (-recV2 x) ≤ (1 / 2) * (2 / x ^ 2) := by gcongr; exact neg_recV2_le hx0
      _ = 1 / x ^ 2 := by ring
  have hx1_pow := one_div_pow_nat_eq_rpow_neg hx0.le 1
  have hx2_pow := one_div_pow_nat_eq_rpow_neg hx0.le 2
  have hx3_pow := one_div_pow_nat_eq_rpow_neg hx0.le 3
  simp only [Nat.cast_one, pow_one, Nat.cast_ofNat] at hx1_pow hx2_pow hx3_pow
  have hb1 : (2 / x) * ((4 / x) ^ (1 + δ) * M_mom) ≤
      (2 * 4 ^ (1 + δ) * M_mom) * x ^ (-2 - δ') := by
    have h := mul_rpow_neg_four_div_le (c := 2 * M_mom) (a := 1) (p := 1 + δ) (q := -2 - δ')
      (by positivity) hx1 (by linarith)
    rw [← hx1_pow] at h
    calc (2 / x) * ((4 / x) ^ (1 + δ) * M_mom)
        = 2 * M_mom * ((1 / x) * (4 / x) ^ (1 + δ)) := by ring
      _ ≤ 2 * M_mom * 4 ^ (1 + δ) * x ^ (-2 - δ') := h
      _ = (2 * 4 ^ (1 + δ) * M_mom) * x ^ (-2 - δ') := by ring
  have hb2 : recV1 x * (B * ((4 / x) ^ (2 + δ) * M_mom) + (4 / x) ^ (1 + δ) * M_mom) ≤
      (B * 4 ^ (2 + δ) * M_mom + 4 ^ (1 + δ) * M_mom) * x ^ (-2 - δ') := by
    have ha' := mul_rpow_neg_four_div_le (c := B * M_mom) (a := 1) (p := 2 + δ) (q := -2 - δ')
      (by positivity) hx1 (by linarith)
    have hb' := mul_rpow_neg_four_div_le (c := M_mom) (a := 1) (p := 1 + δ) (q := -2 - δ')
      hM_mom hx1 (by linarith)
    rw [← hx1_pow] at ha' hb'
    calc recV1 x * (B * ((4 / x) ^ (2 + δ) * M_mom) + (4 / x) ^ (1 + δ) * M_mom)
        ≤ (1 / x) * (B * ((4 / x) ^ (2 + δ) * M_mom) + (4 / x) ^ (1 + δ) * M_mom) :=
          mul_le_mul_of_nonneg_right hr1_le (by positivity)
      _ = B * M_mom * ((1 / x) * (4 / x) ^ (2 + δ)) + M_mom * ((1 / x) * (4 / x) ^ (1 + δ)) := by
          ring
      _ ≤ B * M_mom * 4 ^ (2 + δ) * x ^ (-2 - δ') + M_mom * 4 ^ (1 + δ) * x ^ (-2 - δ') :=
          add_le_add ha' hb'
      _ = (B * 4 ^ (2 + δ) * M_mom + 4 ^ (1 + δ) * M_mom) * x ^ (-2 - δ') := by ring
  have hb3 : (1 / 2) * (-recV2 x) *
        ((4 / x) ^ δ * M_mom + 2 * B * ((4 / x) ^ (1 + δ) * M_mom)) ≤
      (4 ^ δ * M_mom + 2 * B * 4 ^ (1 + δ) * M_mom) * x ^ (-2 - δ') := by
    have ha' := mul_rpow_neg_four_div_le (c := M_mom) (a := 2) (p := δ) (q := -2 - δ')
      hM_mom hx1 (by linarith)
    have hb' := mul_rpow_neg_four_div_le (c := 2 * B * M_mom) (a := 2) (p := 1 + δ)
      (q := -2 - δ') (by positivity) hx1 (by linarith)
    rw [← hx2_pow] at ha' hb'
    calc (1 / 2) * (-recV2 x) * ((4 / x) ^ δ * M_mom + 2 * B * ((4 / x) ^ (1 + δ) * M_mom))
        ≤ (1 / x ^ 2) * ((4 / x) ^ δ * M_mom + 2 * B * ((4 / x) ^ (1 + δ) * M_mom)) :=
          mul_le_mul_of_nonneg_right hr2 (by positivity)
      _ = M_mom * ((1 / x ^ 2) * (4 / x) ^ δ) +
            2 * B * M_mom * ((1 / x ^ 2) * (4 / x) ^ (1 + δ)) := by ring
      _ ≤ M_mom * 4 ^ δ * x ^ (-2 - δ') + 2 * B * M_mom * 4 ^ (1 + δ) * x ^ (-2 - δ') :=
          add_le_add ha' hb'
      _ = (4 ^ δ * M_mom + 2 * B * 4 ^ (1 + δ) * M_mom) * x ^ (-2 - δ') := by ring
  have hb4 : (56 / x ^ 3) * (x ^ (1 - δ) * C_cube) ≤ (56 * C_cube) * x ^ (-2 - δ') := by
    rw [show (56 / x ^ 3) * (x ^ (1 - δ) * C_cube) = (56 * C_cube) * (x ^ (-3 : ℝ) * x ^ (1 - δ))
      by rw [← hx3_pow]; ring]
    exact mul_le_mul_of_nonneg_left (rpow_inv_mul_le hx1 (by linarith)) (by positivity)
  have hb5 : Real.exp 2 * σ2 / (2 * x ^ 3) ≤ (Real.exp 2 * σ2 / 2) * x ^ (-2 - δ') := by
    rw [show Real.exp 2 * σ2 / (2 * x ^ 3) = (Real.exp 2 * σ2 / 2) * x ^ (-3 : ℝ) by
      rw [← hx3_pow]; ring]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
      (by positivity)
  have hprod_le : (x + Real.exp 2) ^ 2 * Real.log (x + Real.exp 2) ^ 2 * x ^ (-2 - δ') ≤
      (36 * (2 : ℝ) ^ (2 * δ' / 3) / δ' ^ 2) * x ^ (-δ' / 3) := by
    have hlog_sq : Real.log (x + Real.exp 2) ^ 2 ≤
        (9 / δ' ^ 2) * (2 : ℝ) ^ (2 * δ' / 3) * x ^ (2 * δ' / 3) := by
      have hlog_le : Real.log (x + Real.exp 2) ≤ (2 * x) ^ (δ' / 3) / (δ' / 3) :=
        (Real.log_le_log (by linarith) (by linarith)).trans
          (Real.log_le_rpow_div (by positivity) (by positivity))
      refine (pow_le_pow_left₀ (by linarith) hlog_le 2).trans (le_of_eq ?_)
      rw [div_pow, Real.mul_rpow zero_le_two hx0.le, mul_pow,
        ← Real.rpow_natCast ((2 : ℝ) ^ (δ' / 3)), ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast (x ^ (δ' / 3)), ← Real.rpow_mul hx0.le]
      push_cast; field_simp; ring_nf
    calc (x + Real.exp 2) ^ 2 * Real.log (x + Real.exp 2) ^ 2 * x ^ (-2 - δ')
        ≤ (4 * x ^ 2) * ((9 / δ' ^ 2) * (2 : ℝ) ^ (2 * δ' / 3) * x ^ (2 * δ' / 3)) *
            x ^ (-2 - δ') := by gcongr; nlinarith
      _ = (36 * (2 : ℝ) ^ (2 * δ' / 3) / δ' ^ 2) *
            (x ^ (2 : ℝ) * x ^ (2 * δ' / 3) * x ^ (-2 - δ')) := by
          rw [Real.rpow_two]; ring
      _ = (36 * (2 : ℝ) ^ (2 * δ' / 3) / δ' ^ 2) * x ^ (-δ' / 3) := by
          rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 2; ring
  have herr_sum : (2 / x) * ((4 / x) ^ (1 + δ) * M_mom) +
      recV1 x * (B * ((4 / x) ^ (2 + δ) * M_mom) + (4 / x) ^ (1 + δ) * M_mom) +
      (1 / 2) * (-recV2 x) * ((4 / x) ^ δ * M_mom + 2 * B * ((4 / x) ^ (1 + δ) * M_mom)) +
      (56 / x ^ 3) * (x ^ (1 - δ) * C_cube) + Real.exp 2 * σ2 / (2 * x ^ 3) ≤
      (2 * 4 ^ (1 + δ) * M_mom + B * 4 ^ (2 + δ) * M_mom + 4 ^ (1 + δ) * M_mom +
        2 * B * 4 ^ (1 + δ) * M_mom + 4 ^ δ * M_mom + 56 * C_cube + Real.exp 2 * σ2 / 2) *
        x ^ (-2 - δ') := by
    linarith
  have hdenom_pos : 0 < 2 * (x + Real.exp 2) ^ 2 * Real.log (x + Real.exp 2) ^ 2 := by positivity
  set C_err := 2 * 4 ^ (1 + δ) * M_mom + B * 4 ^ (2 + δ) * M_mom + 4 ^ (1 + δ) * M_mom +
    2 * B * 4 ^ (1 + δ) * M_mom + 4 ^ δ * M_mom + 56 * C_cube + Real.exp 2 * σ2 / 2
  rw [le_div_iff₀ hdenom_pos]
  calc ((2 / x) * ((4 / x) ^ (1 + δ) * M_mom) +
          recV1 x * (B * ((4 / x) ^ (2 + δ) * M_mom) + (4 / x) ^ (1 + δ) * M_mom) +
          (1 / 2) * (-recV2 x) * ((4 / x) ^ δ * M_mom + 2 * B * ((4 / x) ^ (1 + δ) * M_mom)) +
          (56 / x ^ 3) * (x ^ (1 - δ) * C_cube) + Real.exp 2 * σ2 / (2 * x ^ 3)) *
        (2 * (x + Real.exp 2) ^ 2 * Real.log (x + Real.exp 2) ^ 2)
      ≤ (C_err * x ^ (-2 - δ')) * (2 * (x + Real.exp 2) ^ 2 * Real.log (x + Real.exp 2) ^ 2) := by
        gcongr
    _ = 2 * ((x + Real.exp 2) ^ 2 * Real.log (x + Real.exp 2) ^ 2 * x ^ (-2 - δ')) * C_err := by
        ring
    _ ≤ 2 * ((36 * (2 : ℝ) ^ (2 * δ' / 3) / δ' ^ 2) * x ^ (-δ' / 3)) * C_err := by
        gcongr
    _ = 2 * ((36 * (2 : ℝ) ^ (2 * δ' / 3) / δ' ^ 2) * C_err * x ^ (-δ' / 3)) := by ring
    _ ≤ σ2 := by linarith

private lemma exists_recV_drift_threshold [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, |f x| ≤ B)
    {ξ₀ : Ω → ℝ} (hξ₀ : Measurable ξ₀)
    (hmean : ∫ ω, ξ₀ ω ∂μ = 0) (hvar : 0 < ∫ ω, ξ₀ ω ^ 2 ∂μ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hint : Integrable (fun ω ↦ |ξ₀ ω| ^ (2 + δ)) μ)
    {x_max : ℝ} (hxmax : 0 < x_max)
    (hf_upper : ∀ x ≥ x_max, f x ≤ (∫ ω, ξ₀ ω ^ 2 ∂μ) / (2 * x)) :
    ∃ M₀ ≥ max x_max 1, ∀ x ≥ M₀,
      ∫ ω, (recV (lampertiStep f x (ξ₀ ω)) - recV x) ∂μ ≤ 0 := by
  set σ2 := ∫ ω, ξ₀ ω ^ 2 ∂μ
  set M_mom := ∫ ω, |ξ₀ ω| ^ (2 + δ) ∂μ
  have hM_mom_nn : 0 ≤ M_mom := integral_nonneg fun _ ↦ by positivity
  have hint1 : Integrable ξ₀ μ := integrable_of_abs_rpow hξ₀ hδ0 hint
  set C_cube := 8 * (B ^ (2 + δ) + M_mom)
  set δ' := min δ (1 / 2)
  have hδ'0 : 0 < δ' := lt_min hδ0 (by norm_num)
  set C_err := 2 * 4 ^ (1 + δ) * M_mom + B * 4 ^ (2 + δ) * M_mom + 4 ^ (1 + δ) * M_mom +
    2 * B * 4 ^ (1 + δ) * M_mom + 4 ^ δ * M_mom + 56 * C_cube + Real.exp 2 * σ2 / 2
  set K_log := 36 * (2 : ℝ) ^ (2 * δ' / 3) / (δ' ^ 2)
  have htend : Tendsto (fun x : ℝ ↦ K_log * C_err * x ^ (-δ' / 3)) atTop (𝓝 0) := by
    simpa only [neg_div, mul_zero] using
      (tendsto_rpow_neg_atTop (by positivity : 0 < δ' / 3)).const_mul (K_log * C_err)
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds (half_pos hvar)))
  set M₀ := max (max x_max 1) (max (max (4 * B) 4) (max (Real.exp 2) X₁))
  refine ⟨M₀, le_max_left _ _, fun x hx ↦ ?_⟩
  have hx_max : x_max ≤ x := le_trans (by grind) hx
  have hx1 : 1 ≤ x := le_trans (by grind) hx
  have hx4B : 4 * B ≤ x := le_trans (by grind) hx
  have hxa : Real.exp 2 ≤ x := le_trans (by grind) hx
  have hxX₁ : X₁ ≤ x := le_trans (by grind) hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  set S : Set Ω := {ω | |ξ₀ ω| ≤ x / 4}
  have hS : MeasurableSet S := hξ₀.norm measurableSet_Iic
  set g : Ω → ℝ := fun ω ↦ recV (lampertiStep f x (ξ₀ ω)) - recV x
  have hg_int : Integrable g μ :=
    Integrable.mono' ((integrable_const B).add hint1.norm)
      (((Real.measurable_log.comp (Real.measurable_log.comp
        ((measurable_id.max measurable_const).add measurable_const))).comp
          ((measurable_lampertiStep hf).comp (measurable_const.prodMk hξ₀))).sub
        measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_recV_lampertiStep_sub_le hB x _)
  obtain ⟨_, htail1, _⟩ := truncated_tail_bounds hξ₀ hδ0 hint hx0
  obtain ⟨hlin_abs, hquad_lb, _⟩ :=
    setIntegral_linear_and_quad_bounds hξ₀ hδ0 hB0 (hB x) hmean hint hx0
  have hr1_nn : 0 ≤ recV1 x :=
    inv_nonneg.mpr (mul_nonneg (by linarith [Real.exp_pos 2])
      (by linarith [two_le_log_add_exp_two hx0.le]))
  have hr1_le : recV1 x ≤ 1 / x := by
    rw [recV1, one_div]
    exact inv_anti₀ hx0 (by nlinarith [Real.exp_pos 2, two_le_log_add_exp_two hx0.le])
  have hSc_le : ∫ ω in Sᶜ, g ω ∂μ ≤ (2 / x) * ((4 / x) ^ (1 + δ) * M_mom) := by
    calc ∫ ω in Sᶜ, g ω ∂μ
        ≤ ∫ ω in Sᶜ, (2 / x) * |ξ₀ ω| ∂μ :=
          setIntegral_mono_on hg_int.integrableOn (hint1.norm.const_mul _).integrableOn hS.compl
            fun ω hω ↦ by
              have hgt : x / 4 < |ξ₀ ω| := not_le.mp hω
              have hstep_nn := lampertiStep_nonneg f x (ξ₀ ω)
              rcases le_total (lampertiStep f x (ξ₀ ω)) x with hle | hge
              · have hmono := recV0_mono hstep_nn hle
                have hg_np : g ω ≤ 0 := by
                  dsimp only [g, recV]; rw [max_eq_left hstep_nn, max_eq_left hx0.le]; linarith
                exact hg_np.trans (by positivity)
              · have hpos_add : 0 ≤ x + f x + ξ₀ ω := by
                  by_contra hneg; push Not at hneg
                  have : lampertiStep f x (ξ₀ ω) = 0 := lampertiStep_eq_zero hneg.le
                  linarith
                have hstep_eq : lampertiStep f x (ξ₀ ω) = x + f x + ξ₀ ω :=
                  lampertiStep_eq_add_of_nonneg hpos_add
                have hstep_ub : lampertiStep f x (ξ₀ ω) - x ≤ 2 * |ξ₀ ω| := by
                  rw [hstep_eq]
                  linarith [(abs_le.mp (hB x)).2, le_abs_self (ξ₀ ω)]
                dsimp only [g, recV]; rw [max_eq_left hstep_nn, max_eq_left hx0.le]
                calc recV0 (lampertiStep f x (ξ₀ ω)) - recV0 x
                    ≤ recV1 x * (lampertiStep f x (ξ₀ ω) - x) := recV0_sub_le_deriv_mul hx0.le hge
                  _ ≤ (1 / x) * (2 * |ξ₀ ω|) :=
                      mul_le_mul hr1_le hstep_ub (sub_nonneg.mpr hge) (by positivity)
                  _ = (2 / x) * |ξ₀ ω| := by ring
      _ = (2 / x) * ∫ ω in Sᶜ, |ξ₀ ω| ∂μ := integral_const_mul _ _
      _ ≤ (2 / x) * ((4 / x) ^ (1 + δ) * M_mom) :=
          mul_le_mul_of_nonneg_left htail1 (by positivity)
  have hS_le : ∫ ω in S, g ω ∂μ ≤
      recV1 x * (∫ ω in S, (f x + ξ₀ ω) ∂μ) +
        (1 / 2) * recV2 x * (∫ ω in S, (f x + ξ₀ ω) ^ 2 ∂μ) +
        (56 / x ^ 3) * (x ^ (1 - δ) * C_cube) :=
    setIntegral_taylor2_le hξ₀ (fun u hu ↦ hasDerivAt_recV0_chain hu.le) hδ0 hδ1 hB0 hint (hB x)
      (max_le hx4B hx1) (by positivity) (fun u hu ↦ abs_recV3_le hx0 hu) hg_int fun ω hω ↦ by
        have hd : |f x + ξ₀ ω| ≤ x / 2 := by linarith [abs_add_le (f x) (ξ₀ ω), hB x]
        have hpos_step : 0 ≤ x + (f x + ξ₀ ω) := by linarith [(abs_le.mp hd).1]
        have hstep_eq : lampertiStep f x (ξ₀ ω) = x + (f x + ξ₀ ω) := by
          rw [← add_assoc]; exact lampertiStep_eq_add_of_nonneg (by linarith)
        dsimp only [g, recV]; rw [hstep_eq, max_eq_left hpos_step, max_eq_left hx0.le]
  have hlin_mul : recV1 x * (∫ ω in S, (f x + ξ₀ ω) ∂μ) ≤
      recV1 x * (σ2 / (2 * x)) +
        recV1 x * (B * ((4 / x) ^ (2 + δ) * M_mom) + (4 / x) ^ (1 + δ) * M_mom) := by
    have hlin_ub : ∫ ω in S, (f x + ξ₀ ω) ∂μ ≤
        σ2 / (2 * x) + B * ((4 / x) ^ (2 + δ) * M_mom) + (4 / x) ^ (1 + δ) * M_mom := by
      linarith [(abs_le.mp hlin_abs).2, hf_upper x hx_max]
    linarith [mul_le_mul_of_nonneg_left hlin_ub hr1_nn]
  have hquad_mul : (1 / 2) * recV2 x * (∫ ω in S, (f x + ξ₀ ω) ^ 2 ∂μ) ≤
      (1 / 2) * recV2 x * σ2 +
        (1 / 2) * (-recV2 x) * ((4 / x) ^ δ * M_mom + 2 * B * ((4 / x) ^ (1 + δ) * M_mom)) := by
    have hr2_np : recV2 x ≤ 0 := by
      have h1' : 0 < x + Real.exp 2 := by linarith [Real.exp_pos 2]
      have h2' : 0 < Real.log (x + Real.exp 2) :=
        lt_of_lt_of_le zero_lt_two (two_le_log_add_exp_two hx0.le)
      have hi1 : 0 ≤ ((x + Real.exp 2) ^ 2 * Real.log (x + Real.exp 2))⁻¹ := by positivity
      have hi2 : 0 ≤ ((x + Real.exp 2) ^ 2 * Real.log (x + Real.exp 2) ^ 2)⁻¹ := by positivity
      dsimp only [recV2]
      linarith
    nlinarith
  have hsplit_g := (integral_add_compl hS hg_int).symm
  have hmain := recV_drift_main_cancel hx0 hvar.le
  rw [neg_div] at hmain
  have herr := recV_err_combine hx1 hxa hvar.le hM_mom_nn hB0 (by positivity) hδ0 hδ'0
    (min_le_left _ _) (min_le_right _ _) (Set.mem_Iio.mp (hX₁ x hxX₁))
  linarith

/-- **Lamperti's recurrence criterion (Lamperti 1960, Theorem 3.2(i))**: let `f : ℝ → ℝ` be a
bounded measurable drift function and let `ξ : ℕ → Ω → ℝ` be an i.i.d. sequence with
`∫ ξ₀ = 0`, `σ² := ∫ ξ₀² > 0`, and `∫ |ξ₀|^(2 + ε) < ∞` for some `ε > 0`. If `f x ≤ σ² / (2 * x)`
for all `x ≥ x_max` (`x_max > 0`), then there exists a finite threshold `C ≥ 0` depending only on
`f` and the law of `ξ 0` (uniform over all measurable `x₀` independent of `ξ`) such that almost
surely `X_n ≤ C` infinitely often, `liminf_{n → ∞} X_n ≤ C` (with `X_n` cobounded under `≥`), and
`μ.real {X_n → +∞} = 0`. -/
theorem ae_frequently_lampertiDriftProcess_le [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Measurable f) (hf_bdd : ∃ B ≥ 0, ∀ x, |f x| ≤ B)
    {ξ : ℕ → Ω → ℝ} (hξ_meas : ∀ n, Measurable (ξ n)) (hξ_indep : iIndepFun ξ μ)
    (hξ_id : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ)
    (hmean : ∫ ω, ξ 0 ω ∂μ = 0) (hvar : 0 < ∫ ω, ξ 0 ω ^ 2 ∂μ)
    {ε : ℝ} (hε : 0 < ε) (hmom : Integrable (fun ω ↦ |ξ 0 ω| ^ (2 + ε)) μ)
    {x_max : ℝ} (hxmax : 0 < x_max)
    (hf_upper : ∀ x ≥ x_max, f x ≤ (∫ ω, ξ 0 ω ^ 2 ∂μ) / (2 * x)) :
    ∃ C ≥ 0, ∀ {x₀ : Ω → ℝ}, Measurable x₀ → IndepFun x₀ (fun ω n ↦ ξ n ω) μ →
      (∀ᵐ ω ∂μ, ∃ᶠ n in atTop, lampertiDriftProcess f x₀ ξ n ω ≤ C) ∧
        (∀ᵐ ω ∂μ, IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ lampertiDriftProcess f x₀ ξ n ω) ∧
          liminf (fun n ↦ lampertiDriftProcess f x₀ ξ n ω) atTop ≤ C) ∧
        μ.real {ω | Tendsto (fun n ↦ lampertiDriftProcess f x₀ ξ n ω) atTop atTop} = 0 := by
  obtain ⟨B, hB0, hB⟩ := hf_bdd
  set δ := min ε 1
  have hδ0 : 0 < δ := lt_min hε zero_lt_one
  have hint_δ : Integrable (fun ω ↦ |ξ 0 ω| ^ (2 + δ)) μ :=
    integrable_abs_rpow_of_le (hξ_meas 0) (by positivity)
      (add_le_add_right (min_le_left _ _) 2) hmom
  have hint1 : Integrable (ξ 0) μ := integrable_of_abs_rpow (hξ_meas 0) hδ0 hint_δ
  obtain ⟨M₀, _, hM₀_drift⟩ := exists_recV_drift_threshold hf hB0 hB (hξ_meas 0) hmean hvar
    hδ0 (min_le_right _ _) hint_δ hxmax hf_upper
  obtain ⟨c, hc, p₀, hp₀, hanti⟩ :=
    exists_lampertiStep_anticoncentration (f := f) hint1 hmean hvar
  set C := max M₀ c
  have hC_pos : 0 < C := lt_of_lt_of_le hc (le_max_right _ _)
  refine ⟨C, hC_pos.le, fun {x₀} hx₀ hx₀_indep ↦ ?_⟩
  set ℱ := lampertiFiltration hx₀ hξ_meas
  set X := lampertiDriftProcess f x₀ ξ
  have hV_meas : Measurable recV := Real.measurable_log.comp (Real.measurable_log.comp
    ((measurable_id.max measurable_const).add measurable_const))
  have hV_nn : ∀ x, 0 ≤ recV x := fun x ↦ Real.log_nonneg
    ((by norm_num : (1 : ℝ) ≤ 2).trans (two_le_log_add_exp_two (le_max_right x 0)))
  have hV_eq_on : EqOn recV recV0 (Ici C) := fun x hx ↦ by
    simp only [recV, max_eq_left (hC_pos.le.trans hx)]
  have hV_cont : ContinuousOn recV (Ici C) :=
    ContinuousOn.congr
      (fun x hx ↦ (hasDerivAt_recV0_chain (hC_pos.le.trans hx)).1.continuousAt.continuousWithinAt)
      hV_eq_on
  have hV_strict : StrictMonoOn recV (Ici C) := fun x hx y hy hxy ↦ by
    rw [hV_eq_on hx, hV_eq_on hy]
    exact Real.log_lt_log
      (lt_of_lt_of_le zero_lt_two (two_le_log_add_exp_two (hC_pos.le.trans hx)))
      (Real.log_lt_log (by linarith [hC_pos.le.trans hx, Real.exp_pos 2]) (by linarith))
  have hV_top : Tendsto recV atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right atTop (Real.exp 2)
        (tendsto_atTop_mono (fun x ↦ le_max_left x 0) tendsto_id)))
  have hV_diff_int : ∀ n, Integrable (fun ω ↦ recV (X (n + 1) ω) - recV (X n ω)) μ := fun n ↦ by
    have hint1_n : Integrable (fun ω ↦ |ξ n ω|) μ :=
      ((hξ_id n).symm.comp continuous_abs.measurable).integrable_iff.mp hint1.norm
    have hm1 : Measurable (X (n + 1)) :=
      measurable_lampertiDriftProcess hf hx₀ hξ_meas (n + 1)
    have hm0 : Measurable (X n) := measurable_lampertiDriftProcess hf hx₀ hξ_meas n
    refine Integrable.mono' ((integrable_const B).add hint1_n)
      ((hV_meas.comp hm1).sub (hV_meas.comp hm0)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    dsimp only [X]
    rw [lampertiDriftProcess_succ]
    exact abs_recV_lampertiStep_sub_le hB (lampertiDriftProcess f x₀ ξ n ω) (ξ n ω)
  have hV_drift : ∀ n, ∀ᵐ ω ∂μ,
      C ≤ X n ω → μ[fun ω' ↦ recV (X (n + 1) ω') - recV (X n ω') | ℱ n] ω ≤ 0 := fun n ↦ by
    have hΦ : Measurable fun p : ℝ × ℝ ↦ recV (lampertiStep f p.1 p.2) - recV p.1 :=
      (hV_meas.comp (measurable_lampertiStep hf)).sub (hV_meas.comp measurable_fst)
    have hint_step : Integrable (fun ω ↦ recV (lampertiStep f (X n ω) (ξ n ω)) - recV (X n ω))
        μ := by
      simpa only [X, lampertiDriftProcess_succ] using hV_diff_int n
    have hce := condExp_comp_lampertiDriftProcess_ae_eq hf hx₀ hξ_meas hx₀_indep hξ_indep hξ_id
      hΦ n hint_step
    have heq : (fun ω' ↦ recV (X (n + 1) ω') - recV (X n ω')) =
        fun ω' ↦ recV (lampertiStep f (X n ω') (ξ n ω')) - recV (X n ω') := by
      ext ω'; dsimp only [X]; rw [lampertiDriftProcess_succ]
    filter_upwards [hce] with ω hω hCω
    rw [heq, hω]
    exact hM₀_drift (X n ω) ((le_max_left M₀ c).trans hCω)
  have hjump : ∀ n, ∀ᵐ ω ∂μ, C ≤ X n ω →
      p₀ ≤ μ[{ω' | C ≤ X n ω' ∧ c ≤ |X (n + 1) ω' - X n ω'|}.indicator (1 : Ω → ℝ) | ℱ n] ω := by
    intro n
    set E : Set (ℝ × ℝ) := {p | C ≤ p.1 ∧ c ≤ |lampertiStep f p.1 p.2 - p.1|}
    have hE_meas : MeasurableSet E := (measurable_fst measurableSet_Ici).inter
      ((continuous_abs.measurable.comp ((measurable_lampertiStep hf).sub measurable_fst))
        measurableSet_Ici)
    set Φ : ℝ × ℝ → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
    have hΦ_meas : Measurable Φ := measurable_const.indicator hE_meas
    have hΦ_eq : (fun ω ↦ Φ (X n ω, ξ n ω)) =
        {ω' | C ≤ X n ω' ∧ c ≤ |X (n + 1) ω' - X n ω'|}.indicator (1 : Ω → ℝ) := by
      ext ω; dsimp only [Φ, X]
      simp_rw [lampertiDriftProcess_succ]
      by_cases h : C ≤ lampertiDriftProcess f x₀ ξ n ω ∧
          c ≤ |lampertiStep f (lampertiDriftProcess f x₀ ξ n ω) (ξ n ω) -
            lampertiDriftProcess f x₀ ξ n ω|
      · have hm : (lampertiDriftProcess f x₀ ξ n ω, ξ n ω) ∈ E := h
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem h]; rfl
      · have hm : (lampertiDriftProcess f x₀ ξ n ω, ξ n ω) ∉ E := h
        rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem h]
    have hΦ_int : Integrable (fun ω ↦ Φ (X n ω, ξ n ω)) μ :=
      Integrable.mono' (integrable_const (1 : ℝ))
        (hΦ_meas.comp ((measurable_lampertiDriftProcess hf hx₀ hξ_meas n).prodMk
          (hξ_meas n))).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by by_cases h : (X n ω, ξ n ω) ∈ E <;> simp [Φ, h])
    have hce := condExp_comp_lampertiDriftProcess_ae_eq hf hx₀ hξ_meas hx₀_indep hξ_indep hξ_id
      hΦ_meas n hΦ_int
    filter_upwards [hce] with ω hω hCω
    rw [← hΦ_eq, hω]
    set S₀ : Set Ω := {ω' | c ≤ |lampertiStep f (X n ω) (ξ 0 ω') - X n ω|}
    have hslice : (fun ω' ↦ Φ (X n ω, ξ 0 ω')) = S₀.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω'; dsimp only [Φ]
      by_cases h : ω' ∈ S₀
      · have hm : (X n ω, ξ 0 ω') ∈ E := ⟨hCω, h⟩
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem h]
      · have hm : (X n ω, ξ 0 ω') ∉ E := fun hE ↦ h hE.2
        rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem h]
    have hS_meas : MeasurableSet S₀ := (continuous_abs.measurable.comp
      (((measurable_lampertiStep hf).comp (measurable_const.prodMk (hξ_meas 0))).sub
        measurable_const)) measurableSet_Ici
    rw [hslice, integral_indicator_const _ hS_meas, smul_eq_mul, mul_one]
    exact hanti (X n ω) ((le_max_right M₀ c).trans hCω)
  have hfreq : ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, X n ω ≤ C :=
    ae_frequently_le_of_lyapunov_drift
      (stronglyAdapted_lampertiDriftProcess hf hx₀ hξ_meas)
      hV_meas hV_nn hV_cont hV_strict hV_top hV_diff_int hV_drift hc hp₀ hjump
  refine ⟨hfreq, ?_, ?_⟩
  · filter_upwards [hfreq] with ω hω
    have hcob : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ X n ω) :=
      ⟨C, fun b hb ↦ by
        obtain ⟨n, hbn, hnC⟩ := ((Filter.eventually_map.mp hb).and_frequently hω).exists
        exact le_trans hbn hnC⟩
    have hbdd : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ X n ω) :=
      ⟨0, eventually_atTop.mpr ⟨1, fun n hn ↦ by
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        exact lampertiDriftProcess_succ_nonneg f x₀ ξ k ω⟩⟩
    refine ⟨hcob, ?_⟩
    rw [liminf_eq]
    exact csSup_le hbdd fun b hb ↦ by
      obtain ⟨n, hbn, hnC⟩ := ((Filter.eventually_map.mp hb).and_frequently hω).exists
      exact le_trans hbn hnC
  · have hsub : {ω | Tendsto (fun n ↦ X n ω) atTop atTop} ⊆
        {ω | ¬ ∃ᶠ n in atTop, X n ω ≤ C} := fun ω hω hfreqω ↦
      hfreqω ((tendsto_atTop.mp hω (C + 1)).mono fun _ hn ↦ not_le.mpr (by linarith))
    simp [Measure.real, measure_mono_null hsub (ae_iff.mp hfreq)]

/-- Almost-sure `liminf` bound for `ProbabilityTheory.lampertiDriftProcess` under Lamperti's
recurrence hypothesis (Theorem 3.2(i)), including explicit coboundedness
`IsCoboundedUnder (· ≥ ·)` ruling out totalization artifacts on `ℝ`. -/
theorem ae_liminf_lampertiDriftProcess_le [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Measurable f) (hf_bdd : ∃ B ≥ 0, ∀ x, |f x| ≤ B)
    {x₀ : Ω → ℝ} (hx₀ : Measurable x₀)
    {ξ : ℕ → Ω → ℝ} (hξ_meas : ∀ n, Measurable (ξ n))
    (hx₀_indep : IndepFun x₀ (fun ω n ↦ ξ n ω) μ) (hξ_indep : iIndepFun ξ μ)
    (hξ_id : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ)
    (hmean : ∫ ω, ξ 0 ω ∂μ = 0) (hvar : 0 < ∫ ω, ξ 0 ω ^ 2 ∂μ)
    {ε : ℝ} (hε : 0 < ε) (hmom : Integrable (fun ω ↦ |ξ 0 ω| ^ (2 + ε)) μ)
    {x_max : ℝ} (hxmax : 0 < x_max)
    (hf_upper : ∀ x ≥ x_max, f x ≤ (∫ ω, ξ 0 ω ^ 2 ∂μ) / (2 * x)) :
    ∃ C ≥ 0, ∀ᵐ ω ∂μ,
      IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ lampertiDriftProcess f x₀ ξ n ω) ∧
        liminf (fun n ↦ lampertiDriftProcess f x₀ ξ n ω) atTop ≤ C := by
  obtain ⟨C, hC0, hC⟩ := ae_frequently_lampertiDriftProcess_le hf hf_bdd hξ_meas hξ_indep hξ_id
    hmean hvar hε hmom hxmax hf_upper
  exact ⟨C, hC0, (hC hx₀ hx₀_indep).2.1⟩

/-- Zero probability of divergence to `+∞` for `ProbabilityTheory.lampertiDriftProcess` under
Lamperti's recurrence hypothesis (Theorem 3.2(i)). -/
theorem measureReal_tendsto_lampertiDriftProcess_atTop_eq_zero [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Measurable f) (hf_bdd : ∃ B ≥ 0, ∀ x, |f x| ≤ B)
    {x₀ : Ω → ℝ} (hx₀ : Measurable x₀)
    {ξ : ℕ → Ω → ℝ} (hξ_meas : ∀ n, Measurable (ξ n))
    (hx₀_indep : IndepFun x₀ (fun ω n ↦ ξ n ω) μ) (hξ_indep : iIndepFun ξ μ)
    (hξ_id : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ)
    (hmean : ∫ ω, ξ 0 ω ∂μ = 0) (hvar : 0 < ∫ ω, ξ 0 ω ^ 2 ∂μ)
    {ε : ℝ} (hε : 0 < ε) (hmom : Integrable (fun ω ↦ |ξ 0 ω| ^ (2 + ε)) μ)
    {x_max : ℝ} (hxmax : 0 < x_max)
    (hf_upper : ∀ x ≥ x_max, f x ≤ (∫ ω, ξ 0 ω ^ 2 ∂μ) / (2 * x)) :
    μ.real {ω | Tendsto (fun n ↦ lampertiDriftProcess f x₀ ξ n ω) atTop atTop} = 0 := by
  obtain ⟨_, _, hC⟩ := ae_frequently_lampertiDriftProcess_le hf hf_bdd hξ_meas hξ_indep hξ_id
    hmean hvar hε hmom hxmax hf_upper
  exact (hC hx₀ hx₀_indep).2.2

/-- Deterministic-initial-state form of Lamperti's recurrence criterion (Theorem 3.2(i)), with a
single threshold `C ≥ 0` uniform over all initial points `z₀ : ℝ`. -/
theorem ae_frequently_lampertiDriftProcess_const_le [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Measurable f) (hf_bdd : ∃ B ≥ 0, ∀ x, |f x| ≤ B)
    {ξ : ℕ → Ω → ℝ} (hξ_meas : ∀ n, Measurable (ξ n)) (hξ_indep : iIndepFun ξ μ)
    (hξ_id : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ)
    (hmean : ∫ ω, ξ 0 ω ∂μ = 0) (hvar : 0 < ∫ ω, ξ 0 ω ^ 2 ∂μ)
    {ε : ℝ} (hε : 0 < ε) (hmom : Integrable (fun ω ↦ |ξ 0 ω| ^ (2 + ε)) μ)
    {x_max : ℝ} (hxmax : 0 < x_max)
    (hf_upper : ∀ x ≥ x_max, f x ≤ (∫ ω, ξ 0 ω ^ 2 ∂μ) / (2 * x)) :
    ∃ C ≥ 0, ∀ z₀ : ℝ,
      (∀ᵐ ω ∂μ, ∃ᶠ n in atTop, lampertiDriftProcess f (fun _ ↦ z₀) ξ n ω ≤ C) ∧
        μ.real {ω | Tendsto (fun n ↦ lampertiDriftProcess f (fun _ ↦ z₀) ξ n ω)
          atTop atTop} = 0 := by
  obtain ⟨C, hC0, hC⟩ := ae_frequently_lampertiDriftProcess_le hf hf_bdd hξ_meas hξ_indep hξ_id
    hmean hvar hε hmom hxmax hf_upper
  exact ⟨C, hC0, fun z₀ ↦
    let h := hC measurable_const (indepFun_const_left z₀ (fun ω n ↦ ξ n ω)); ⟨h.1, h.2.2⟩⟩

end LampertiRecurrence

/-! ### 3. Non-vacuity witness on the infinite Rademacher product space -/

section Witnesses

/-- **Non-vacuity witness for Lamperti's recurrence criterion**: on the infinite i.i.d. Rademacher
product space `(ℕ → ℝ, ⨂ rademacherMeasure)` (where `σ² = 1`), the critical-boundary drift
`f x = (2 * max x 1)⁻¹` (`θ = 1`) jointly satisfies every hypothesis of
`ProbabilityTheory.ae_frequently_lampertiDriftProcess_le`, yielding a uniform threshold `C ≥ 0`
visited infinitely often a.s., `liminf_{n → ∞} X_n ≤ C` a.s., and `μ.real {X_n → +∞} = 0`. -/
theorem exists_recurrent_lampertiDriftProcess :
    ∃ (μ : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure μ) (f : ℝ → ℝ) (ξ : ℕ → (ℕ → ℝ) → ℝ),
      Measurable f ∧ (∃ B ≥ 0, ∀ x, |f x| ≤ B) ∧
      (∀ n, Measurable (ξ n)) ∧ iIndepFun ξ μ ∧ (∀ n, IdentDistrib (ξ n) (ξ 0) μ μ) ∧
      (∫ ω, ξ 0 ω ∂μ = 0) ∧ (0 < ∫ ω, ξ 0 ω ^ 2 ∂μ) ∧
      Integrable (fun ω ↦ |ξ 0 ω| ^ (2 + (1 : ℝ))) μ ∧
      (∀ x ≥ (1 : ℝ), f x ≤ (∫ ω, ξ 0 ω ^ 2 ∂μ) / (2 * x)) ∧
      (∃ C ≥ 0, ∀ z₀ : ℝ,
        (∀ᵐ ω ∂μ, ∃ᶠ n in atTop, lampertiDriftProcess f (fun _ ↦ z₀) ξ n ω ≤ C) ∧
          (∀ᵐ ω ∂μ, IsCoboundedUnder (· ≥ ·) atTop
              (fun n ↦ lampertiDriftProcess f (fun _ ↦ z₀) ξ n ω) ∧
            liminf (fun n ↦ lampertiDriftProcess f (fun _ ↦ z₀) ξ n ω) atTop ≤ C) ∧
          μ.real {ω | Tendsto (fun n ↦ lampertiDriftProcess f (fun _ ↦ z₀) ξ n ω)
            atTop atTop} = 0) := by
  set μ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  set ξ : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hmeas : ∀ n, Measurable (ξ n) := fun n ↦ measurable_pi_apply n
  have hindep : iIndepFun ξ μ := iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hmap : ∀ n, μ.map (ξ n) = TauCeti.Probability.rademacherMeasure := fun n ↦
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) n
  have hid : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ := fun n ↦
    ⟨(hmeas n).aemeasurable, (hmeas 0).aemeasurable, by rw [hmap n, hmap 0]⟩
  have hmean : ∫ ω, ξ 0 ω ∂μ = 0 := by
    have h := integral_map (μ := μ) (hmeas 0).aemeasurable (f := fun x : ℝ ↦ x)
      measurable_id.stronglyMeasurable.aestronglyMeasurable
    rw [hmap 0, TauCeti.Probability.integral_id_rademacherMeasure] at h
    exact h.symm
  have hvar : ∫ ω, ξ 0 ω ^ 2 ∂μ = 1 := by
    have h := integral_map (μ := μ) (hmeas 0).aemeasurable (f := fun x : ℝ ↦ x ^ 2)
      (continuous_pow 2).measurable.stronglyMeasurable.aestronglyMeasurable
    rw [hmap 0, TauCeti.Probability.integral_pow_rademacherMeasure 2] at h
    simpa only [even_two, ↓reduceIte] using h.symm
  have hmom : Integrable (fun ω ↦ |ξ 0 ω| ^ (2 + (1 : ℝ))) μ := by
    have hrpow : Measurable fun ω ↦ |ξ 0 ω| ^ (2 + (1 : ℝ)) :=
      (Real.continuous_rpow_const (by norm_num)).measurable.comp (hmeas 0).norm
    refine Integrable.mono' (integrable_const (1 : ℝ)) hrpow.aestronglyMeasurable
      ((TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hmap 0)).mono
        fun ω hω ↦ by rw [Real.norm_of_nonneg (by positivity)]; rcases hω with h | h <;> simp [h])
  set f : ℝ → ℝ := fun x ↦ (2 * max x 1)⁻¹
  have hf_m : Measurable f := ((measurable_id.max measurable_const).const_mul 2).inv
  have hf_bdd : ∃ B ≥ 0, ∀ x, |f x| ≤ B := ⟨1, zero_le_one, fun x ↦ by
    rw [abs_of_nonneg (inv_nonneg.mpr (by linarith [le_max_right x 1]))]
    exact inv_le_one_of_one_le₀ (by linarith [le_max_right x 1])⟩
  have hf_upper : ∀ x ≥ (1 : ℝ), f x ≤ (∫ ω, ξ 0 ω ^ 2 ∂μ) / (2 * x) := fun x hx ↦ by
    dsimp only [f]; rw [max_eq_left hx, hvar, one_div]
  obtain ⟨C, hC0, hC⟩ := ae_frequently_lampertiDriftProcess_le hf_m hf_bdd hmeas hindep hid hmean
    (by linarith) zero_lt_one hmom zero_lt_one hf_upper
  exact ⟨μ, hprob, f, ξ, hf_m, hf_bdd, hmeas, hindep, hid, hmean, by linarith, hmom, hf_upper,
    C, hC0, fun z₀ ↦ hC measurable_const (indepFun_const_left z₀ (fun ω n ↦ ξ n ω))⟩

end Witnesses

end ProbabilityTheory
