module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Landau–Pringsheim Theorem for Laplace Integrals and Power Series

Establishes the continuous and discrete Landau–Pringsheim abscissa-continuation theorems for
nonnegative Laplace integrals and power series with eventually nonnegative coefficients:
if a nonnegative Laplace integral (respectively power series) extends analytically across its
real abscissa (respectively radius) along the positive real ray, then integrability (respectively
summability) and the analytic representation persist across the entire real domain of analyticity.

## Main declarations

- `LaplaceTransform.integrableOn_exp_neg_mul_of_analyticOnNhd`: continuous Landau–Pringsheim
  theorem on `(0, ∞)` for nonnegative Laplace integrals on `[t₀, ∞)`.
- `LaplaceTransform.integrableOn_exp_neg_mul_of_analyticOnNhd_Ioi`: shifted-abscissa version on
  `(σ₀, ∞)`.
- `LaplaceTransform.integrableOn_complex_exp_neg_mul_of_analyticOnNhd`: complex Laplace
  integrability on `{z : ℂ | 0 < z.re}` deduced from analyticity on a neighborhood of `(0, ∞)`.
- `LaplaceTransform.integral_exp_neg_complex_eq_of_analyticOnNhd`,
  `LaplaceTransform.integral_exp_neg_complex_eq_of_analyticOnNhd_Ioi`: complex half-plane
  Laplace integral identities when `F` is analytic on `{z : ℂ | 0 < z.re}` (or
  `{z : ℂ | σ₀ < z.re}`).
- `LaplaceTransform.summable_mul_pow_of_analyticOnNhd`,
  `LaplaceTransform.summable_mul_pow_of_analyticOnNhd_of_pos`: discrete Landau–Pringsheim theorem
  for eventually nonnegative real power series on `[0, 1)` and `[0, R)`.
- `LaplaceTransform.tsum_mul_cpow_eq_of_analyticOnNhd`: open-unit-disc complex power series
  representation from analyticity on `Metric.ball 0 1`.

## References

* L. Arnold, C. Coine, *Growth rate of eventually positive Kreiss bounded $C_0$-semigroups on
  $L^p$ and $\mathcal{C}(K)$*, arXiv:2207.08443 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace LaplaceTransform

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Nat

section Helpers

private lemma frequently_eq_nhdsNE_ofReal_Ioo {f g : ℂ → ℂ} {a b : ℝ}
    (heq : ∀ r ∈ Set.Ioo a b, f r = g r) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b) :
    ∃ᶠ z in 𝓝[≠] (x₀ : ℂ), f z = g z := by
  let seq : ℕ → ℂ := fun n ↦ ((x₀ + (b - x₀) / ((n : ℝ) + 2) : ℝ) : ℂ)
  have hmem : ∀ n : ℕ, x₀ + (b - x₀) / ((n : ℝ) + 2) ∈ Set.Ioo a b := fun n ↦ by
    have hpos : 0 < (b - x₀) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hx₀.2) (by positivity)
    have hlt : (b - x₀) / ((n : ℝ) + 2) < b - x₀ :=
      div_lt_self (sub_pos.mpr hx₀.2) (by linarith)
    exact ⟨lt_trans hx₀.1 (lt_add_of_pos_right _ hpos), by linarith⟩
  have hne : ∀ n : ℕ, seq n ≠ (x₀ : ℂ) := fun n h ↦ by
    have hreal : x₀ + (b - x₀) / ((n : ℝ) + 2) = x₀ := Complex.ofReal_injective h
    have hpos : 0 < (b - x₀) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hx₀.2) (by positivity)
    linarith
  have htend : Tendsto seq atTop (𝓝 (x₀ : ℂ)) := by
    have h0 : Tendsto (fun n : ℕ ↦ (b - x₀) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := b - x₀)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hadd : Tendsto (fun n : ℕ ↦ x₀ + (b - x₀) / ((n : ℝ) + 2)) atTop (𝓝 (x₀ + 0)) :=
      tendsto_const_nhds.add h0
    rw [add_zero] at hadd
    exact (Complex.continuous_ofReal.tendsto x₀).comp hadd
  have htend_ne : Tendsto seq atTop (𝓝[≠] (x₀ : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq htend (Eventually.of_forall hne)
  have hfreq_seq : ∀ᶠ n : ℕ in atTop, f (seq n) = g (seq n) :=
    Eventually.of_forall fun n ↦ heq _ (hmem n)
  exact htend_ne.frequently hfreq_seq.frequently

private lemma frequently_eq_nhdsNE_ofReal_Ioc {f g : ℂ → ℂ} {a x₀ : ℝ} (hax : a < x₀)
    (heq : ∀ r ∈ Set.Ioc a x₀, f r = g r) :
    ∃ᶠ z in 𝓝[≠] (x₀ : ℂ), f z = g z := by
  let seq : ℕ → ℂ := fun n ↦ ((x₀ - (x₀ - a) / ((n : ℝ) + 2) : ℝ) : ℂ)
  have hmem : ∀ n : ℕ, x₀ - (x₀ - a) / ((n : ℝ) + 2) ∈ Set.Ioc a x₀ := fun n ↦ by
    have hpos : 0 < (x₀ - a) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hax) (by positivity)
    have hlt : (x₀ - a) / ((n : ℝ) + 2) < x₀ - a :=
      div_lt_self (sub_pos.mpr hax) (by linarith)
    exact ⟨by linarith, by linarith⟩
  have hne : ∀ n : ℕ, seq n ≠ (x₀ : ℂ) := fun n h ↦ by
    have hreal : x₀ - (x₀ - a) / ((n : ℝ) + 2) = x₀ := Complex.ofReal_injective h
    have hpos : 0 < (x₀ - a) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hax) (by positivity)
    linarith
  have htend : Tendsto seq atTop (𝓝 (x₀ : ℂ)) := by
    have h0 : Tendsto (fun n : ℕ ↦ (x₀ - a) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := x₀ - a)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsub : Tendsto (fun n : ℕ ↦ x₀ - (x₀ - a) / ((n : ℝ) + 2)) atTop (𝓝 (x₀ - 0)) :=
      tendsto_const_nhds.sub h0
    rw [sub_zero] at hsub
    exact (Complex.continuous_ofReal.tendsto x₀).comp hsub
  have htend_ne : Tendsto seq atTop (𝓝[≠] (x₀ : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq htend (Eventually.of_forall hne)
  have hfreq_seq : ∀ᶠ n : ℕ in atTop, f (seq n) = g (seq n) :=
    Eventually.of_forall fun n ↦ heq _ (hmem n)
  exact htend_ne.frequently hfreq_seq.frequently

private lemma summable_of_tsum_ofReal_lt_top {f : ℕ → ℝ} (hf_nonneg : ∀ n, 0 ≤ f n)
    (htop : ∑' n : ℕ, ENNReal.ofReal (f n) < ⊤) : Summable f := by
  lift f to ℕ → ℝ≥0 using hf_nonneg
  have hne : (∑' n : ℕ, ((f n : ℝ≥0) : ℝ≥0∞)) ≠ ⊤ := by
    simpa [ENNReal.ofReal_coe_nnreal] using htop.ne
  exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hne)

private lemma integrableOn_of_lintegral_ofReal_lt_top {f : ℝ → ℝ} {s : Set ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict s))
    (hf_nonneg : ∀ᵐ t ∂(volume.restrict s), 0 ≤ f t)
    (htop : ∫⁻ t in s, ENNReal.ofReal (f t) < ⊤) : IntegrableOn f s := by
  refine ⟨hf_meas, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  have hcongr : (fun t ↦ ‖f t‖ₑ) =ᵐ[volume.restrict s] fun t ↦ ENNReal.ofReal (f t) := by
    filter_upwards [hf_nonneg] with t ht
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ht]
  rwa [lintegral_congr_ae hcongr]

private lemma integral_ofReal_complex (μ : Measure ℝ) (f : ℝ → ℝ) :
    ∫ t, (f t : ℂ) ∂μ = ((∫ t, f t ∂μ : ℝ) : ℂ) :=
  integral_ofReal

private lemma integral_complex_exp_neg_ofReal (g : ℝ → ℝ) (s : Set ℝ) (r : ℝ) :
    ∫ t in s, Complex.exp (-(r : ℂ) * (t : ℂ)) * (g t : ℂ) =
      ((∫ t in s, Real.exp (-r * t) * g t : ℝ) : ℂ) := by
  have h : (fun t : ℝ ↦ Complex.exp (-(r : ℂ) * (t : ℂ)) * (g t : ℂ)) =
      fun t : ℝ ↦ ((Real.exp (-r * t) * g t : ℝ) : ℂ) := by
    ext t
    rw [show -(r : ℂ) * (t : ℂ) = ((-r * t : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  rw [h, integral_ofReal_complex]

private lemma disjoint_Ico_Ici (a b : ℝ) : Disjoint (Set.Ico a b) (Set.Ici b) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ absurd h2 (not_le_of_gt h1.2)

end Helpers

section ContinuousLandauPringsheim

private lemma pow_mul_exp_neg_mul_le {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ) (k : ℕ) :
    t ^ k * Real.exp (-δ * t) ≤ (k ! : ℝ) / δ ^ k := by
  have hpow := Real.pow_div_factorial_le_exp (δ * t) (mul_nonneg hδ.le ht) k
  have hexp : Real.exp (δ * t) * Real.exp (-δ * t) = 1 := by
    rw [← Real.exp_add]
    simp
  have hk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hδk : δ ^ k ≠ 0 := pow_ne_zero k hδ.ne'
  calc
    t ^ k * Real.exp (-δ * t)
        = (k ! : ℝ) / δ ^ k * ((δ * t) ^ k / (k ! : ℝ)) * Real.exp (-δ * t) := by
          rw [mul_pow]; field_simp
    _ ≤ (k ! : ℝ) / δ ^ k * Real.exp (δ * t) * Real.exp (-δ * t) := by gcongr
    _ = (k ! : ℝ) / δ ^ k := by rw [mul_assoc, hexp, mul_one]

private lemma integrableOn_complex_exp_neg_mul_Ico {t₀ t₁ lam₀ : ℝ} {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ico t₀ t₁)))
    (hlam₀ : IntegrableOn (fun t : ℝ ↦ Real.exp (-lam₀ * t) * g t) (Set.Ico t₀ t₁))
    (z : ℂ) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (g t : ℂ)) (Set.Ico t₀ t₁) := by
  let M : ℝ := max |t₀| |t₁|
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (g t : ℂ)) (volume.restrict (Set.Ico t₀ t₁)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hg_meas)
  refine (hlam₀.norm.const_mul (Real.exp (|lam₀ - z.re| * M))).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  have htM : |t| ≤ M := abs_le.mpr ⟨by
    linarith [neg_abs_le t₀, le_max_left |t₀| |t₁|, ht.1],
    by linarith [le_abs_self t₁, le_max_right |t₀| |t₁|, ht.2.le]⟩
  have hnorm : ‖Complex.exp (-z * (t : ℂ)) * (g t : ℂ)‖ = Real.exp (-z.re * t) * |g t| := by
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]; simp
  have hexp : Real.exp (-z.re * t) = Real.exp ((lam₀ - z.re) * t) * Real.exp (-lam₀ * t) := by
    rw [← Real.exp_add]; ring_nf
  have hbound : Real.exp ((lam₀ - z.re) * t) ≤ Real.exp (|lam₀ - z.re| * M) :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans <| by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left htM (abs_nonneg _))
  rw [hnorm, hexp, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
  exact mul_le_mul_of_nonneg_right hbound (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))

private lemma differentiable_integral_exp_neg_mul_Ico {t₀ t₁ lam₀ : ℝ} {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ico t₀ t₁)))
    (hlam₀ : IntegrableOn (fun t : ℝ ↦ Real.exp (-lam₀ * t) * g t) (Set.Ico t₀ t₁)) :
    Differentiable ℂ
      (fun z : ℂ ↦ ∫ t in Set.Ico t₀ t₁, Complex.exp (-z * (t : ℂ)) * (g t : ℂ)) := by
  intro z₀
  let M : ℝ := max |t₀| |t₁|
  let C : ℝ := M * Real.exp ((|lam₀ - z₀.re| + 1) * M)
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable
      (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (g t : ℂ)) (volume.restrict (Set.Ico t₀ t₁)) :=
    Eventually.of_forall fun z ↦ (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hg_meas)
  have hF_int := integrableOn_complex_exp_neg_mul_Ico hg_meas hlam₀ z₀
  have hF'_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ -(t : ℂ) * Complex.exp (-z₀ * (t : ℂ)) * (g t : ℂ))
      (volume.restrict (Set.Ico t₀ t₁)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hg_meas)
  have h_bound : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ico t₀ t₁)), ∀ z ∈ Metric.ball z₀ 1,
      ‖-(t : ℂ) * Complex.exp (-z * (t : ℂ)) * (g t : ℂ)‖ ≤
        C * ‖Real.exp (-lam₀ * t) * g t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht z hz
    have htM : |t| ≤ M := abs_le.mpr ⟨by
      linarith [neg_abs_le t₀, le_max_left |t₀| |t₁|, ht.1],
      by linarith [le_abs_self t₁, le_max_right |t₀| |t₁|, ht.2.le]⟩
    have hzre : |lam₀ - z.re| ≤ |lam₀ - z₀.re| + 1 := by
      have hdist : |z₀.re - z.re| ≤ 1 := by
        have h1 := Complex.abs_re_le_norm (z₀ - z)
        have h2 : ‖z₀ - z‖ < 1 := by simpa [dist_eq_norm, norm_sub_rev] using mem_ball.mp hz
        simpa using h1.trans h2.le
      calc |lam₀ - z.re| = |(lam₀ - z₀.re) + (z₀.re - z.re)| := by ring_nf
        _ ≤ |lam₀ - z₀.re| + |z₀.re - z.re| := abs_add_le _ _
        _ ≤ |lam₀ - z₀.re| + 1 := by linarith
    have hnorm : ‖-(t : ℂ) * Complex.exp (-z * (t : ℂ)) * (g t : ℂ)‖ =
        |t| * Real.exp (-z.re * t) * |g t| := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_exp, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]; simp
    have hexp : Real.exp (-z.re * t) = Real.exp ((lam₀ - z.re) * t) * Real.exp (-lam₀ * t) := by
      rw [← Real.exp_add]; ring_nf
    have hexp_le : Real.exp ((lam₀ - z.re) * t) ≤ Real.exp ((|lam₀ - z₀.re| + 1) * M) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans <| by
        rw [abs_mul]; exact mul_le_mul hzre htM (abs_nonneg _) (by positivity))
    rw [hnorm, hexp, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |t| * (Real.exp ((lam₀ - z.re) * t) * Real.exp (-lam₀ * t)) * |g t|
        = (|t| * Real.exp ((lam₀ - z.re) * t)) * (Real.exp (-lam₀ * t) * |g t|) := by ring
      _ ≤ C * (Real.exp (-lam₀ * t) * |g t|) := by dsimp [C]; gcongr
  have h_diff : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ico t₀ t₁)), ∀ z ∈ Metric.ball z₀ 1,
      HasDerivAt (fun w : ℂ ↦ Complex.exp (-w * (t : ℂ)) * (g t : ℂ))
        (-(t : ℂ) * Complex.exp (-z * (t : ℂ)) * (g t : ℂ)) z :=
    ae_of_all _ fun t z _ ↦ by
      have hd : HasDerivAt (fun w : ℂ ↦ -w * (t : ℂ)) (-(t : ℂ)) z := by
        simpa using ((hasDerivAt_id z).neg.mul_const (t : ℂ))
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hd.cexp.mul_const (g t : ℂ))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds z₀ one_pos)
    (F' := fun z t ↦ -(t : ℂ) * Complex.exp (-z * (t : ℂ)) * (g t : ℂ))
    hF_meas hF_int hF'_meas h_bound (hlam₀.norm.const_mul C) h_diff).2.differentiableAt

private lemma integrableOn_pow_mul_exp_neg_mul_Ici {t₀ μ : ℝ} {g : ℝ → ℝ}
    (ht₀ : 0 ≤ t₀) (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ici t₀)))
    (hμ : IntegrableOn (fun t : ℝ ↦ Real.exp (-μ * t) * g t) (Set.Ici t₀))
    {z : ℂ} (hz : μ < z.re) (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (-(t : ℂ)) ^ k * Complex.exp (-z * (t : ℂ)) * (g t : ℂ))
      (Set.Ici t₀) := by
  let δ : ℝ := z.re - μ
  have hδ : 0 < δ := sub_pos.mpr hz
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (-(t : ℂ)) ^ k * Complex.exp (-z * (t : ℂ)) * (g t : ℂ))
      (volume.restrict (Set.Ici t₀)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hg_meas)
  refine (hμ.norm.const_mul ((k ! : ℝ) / δ ^ k)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have ht0 : 0 ≤ t := ht₀.trans ht
  have hnorm : ‖(-(t : ℂ)) ^ k * Complex.exp (-z * (t : ℂ)) * (g t : ℂ)‖ =
      t ^ k * Real.exp (-z.re * t) * |g t| := by
    rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_real, Complex.norm_exp,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0, Real.norm_eq_abs]; simp
  have hexp : Real.exp (-z.re * t) = Real.exp (-δ * t) * Real.exp (-μ * t) := by
    rw [← Real.exp_add]; dsimp [δ]; ring_nf
  have hle := pow_mul_exp_neg_mul_le ht0 hδ k
  rw [hnorm, hexp, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc t ^ k * (Real.exp (-δ * t) * Real.exp (-μ * t)) * |g t|
      = (t ^ k * Real.exp (-δ * t)) * (Real.exp (-μ * t) * |g t|) := by ring
    _ ≤ ((k ! : ℝ) / δ ^ k) * (Real.exp (-μ * t) * |g t|) := by gcongr

private lemma integrableOn_pow_mul_exp_neg_mul_Ici_real {t₀ μ r : ℝ} {g : ℝ → ℝ}
    (ht₀ : 0 ≤ t₀) (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ici t₀)))
    (hμ : IntegrableOn (fun t : ℝ ↦ Real.exp (-μ * t) * g t) (Set.Ici t₀))
    (hr : μ < r) (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ k * Real.exp (-r * t) * g t) (Set.Ici t₀) := by
  have hc := integrableOn_pow_mul_exp_neg_mul_Ici ht₀ hg_meas hμ (z := (r : ℂ))
    (by simpa using hr) k
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ k * Real.exp (-r * t) * g t)
      (volume.restrict (Set.Ici t₀)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hg_meas
  refine hc.norm.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have ht0 : 0 ≤ t := ht₀.trans ht
  simp [norm_mul, norm_pow, norm_neg, Complex.norm_exp, abs_of_nonneg ht0]

private lemma hasDerivAt_integral_pow_mul_exp_neg_Ici {t₀ μ : ℝ} {g : ℝ → ℝ}
    (ht₀ : 0 ≤ t₀) (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ici t₀)))
    (hμ : IntegrableOn (fun t : ℝ ↦ Real.exp (-μ * t) * g t) (Set.Ici t₀))
    {z₀ : ℂ} (hz₀ : μ < z₀.re) (k : ℕ) :
    HasDerivAt (fun z : ℂ ↦ ∫ t in Set.Ici t₀,
        (-(t : ℂ)) ^ k * Complex.exp (-z * (t : ℂ)) * (g t : ℂ))
      (∫ t in Set.Ici t₀,
        (-(t : ℂ)) ^ (k + 1) * Complex.exp (-z₀ * (t : ℂ)) * (g t : ℂ)) z₀ := by
  let δ : ℝ := (z₀.re - μ) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hz₀)
  let C : ℝ := ((k + 1)! : ℝ) / δ ^ (k + 1)
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable
      (fun t : ℝ ↦ (-(t : ℂ)) ^ k * Complex.exp (-z * (t : ℂ)) * (g t : ℂ))
      (volume.restrict (Set.Ici t₀)) :=
    Eventually.of_forall fun z ↦ (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hg_meas)
  have hF_int := integrableOn_pow_mul_exp_neg_mul_Ici ht₀ hg_meas hμ hz₀ k
  have hF'_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ (-(t : ℂ)) ^ (k + 1) * Complex.exp (-z₀ * (t : ℂ)) * (g t : ℂ))
      (volume.restrict (Set.Ici t₀)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hg_meas)
  have h_bound : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ici t₀)), ∀ z ∈ Metric.ball z₀ δ,
      ‖(-(t : ℂ)) ^ (k + 1) * Complex.exp (-z * (t : ℂ)) * (g t : ℂ)‖ ≤
        C * ‖Real.exp (-μ * t) * g t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht z hz
    have ht0 : 0 ≤ t := ht₀.trans ht
    have hzre : μ + δ ≤ z.re := by
      have h1 := Complex.abs_re_le_norm (z₀ - z)
      have h2 : ‖z₀ - z‖ < δ := by simpa [dist_eq_norm, norm_sub_rev] using mem_ball.mp hz
      have h3 : z₀.re - z.re ≤ δ := (le_abs_self _).trans (h1.trans h2.le)
      dsimp [δ] at h3 ⊢; linarith
    have hnorm : ‖(-(t : ℂ)) ^ (k + 1) * Complex.exp (-z * (t : ℂ)) * (g t : ℂ)‖ =
        t ^ (k + 1) * Real.exp (-z.re * t) * |g t| := by
      rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_real, Complex.norm_exp,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0, Real.norm_eq_abs]; simp
    have hexp : Real.exp (-z.re * t) ≤ Real.exp (-δ * t) * Real.exp (-μ * t) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hle := pow_mul_exp_neg_mul_le ht0 hδ (k + 1)
    rw [hnorm, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc t ^ (k + 1) * Real.exp (-z.re * t) * |g t|
        ≤ t ^ (k + 1) * (Real.exp (-δ * t) * Real.exp (-μ * t)) * |g t| := by gcongr
      _ = (t ^ (k + 1) * Real.exp (-δ * t)) * (Real.exp (-μ * t) * |g t|) := by ring
      _ ≤ C * (Real.exp (-μ * t) * |g t|) := by gcongr
  have h_diff : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ici t₀)), ∀ z ∈ Metric.ball z₀ δ,
      HasDerivAt (fun w : ℂ ↦ (-(t : ℂ)) ^ k * Complex.exp (-w * (t : ℂ)) * (g t : ℂ))
        ((-(t : ℂ)) ^ (k + 1) * Complex.exp (-z * (t : ℂ)) * (g t : ℂ)) z :=
    ae_of_all _ fun t z _ ↦ by
      have hd : HasDerivAt (fun w : ℂ ↦ -w * (t : ℂ)) (-(t : ℂ)) z := by
        simpa using ((hasDerivAt_id z).neg.mul_const (t : ℂ))
      simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using
        (hd.cexp.const_mul ((-(t : ℂ)) ^ k)).mul_const (g t : ℂ)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds z₀ hδ)
    (F' := fun z t ↦ (-(t : ℂ)) ^ (k + 1) * Complex.exp (-z * (t : ℂ)) * (g t : ℂ))
    hF_meas hF_int hF'_meas h_bound (hμ.norm.const_mul C) h_diff).2

private lemma analyticOnNhd_integral_exp_neg_Ici {t₀ μ : ℝ} {g : ℝ → ℝ}
    (ht₀ : 0 ≤ t₀) (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ici t₀)))
    (hμ : IntegrableOn (fun t : ℝ ↦ Real.exp (-μ * t) * g t) (Set.Ici t₀)) :
    AnalyticOnNhd ℂ
      (fun z : ℂ ↦ ∫ t in Set.Ici t₀, Complex.exp (-z * (t : ℂ)) * (g t : ℂ))
      {z : ℂ | μ < z.re} := by
  refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_)
    (isOpen_lt continuous_const Complex.continuous_re)
  simpa using (hasDerivAt_integral_pow_mul_exp_neg_Ici ht₀ hg_meas hμ hz 0).differentiableAt
    |>.differentiableWithinAt

private lemma iteratedDeriv_integral_exp_neg_Ici {t₀ μ : ℝ} {g : ℝ → ℝ}
    (ht₀ : 0 ≤ t₀) (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ici t₀)))
    (hμ : IntegrableOn (fun t : ℝ ↦ Real.exp (-μ * t) * g t) (Set.Ici t₀))
    (k : ℕ) {z : ℂ} (hz : μ < z.re) :
    iteratedDeriv k
        (fun w : ℂ ↦ ∫ t in Set.Ici t₀, Complex.exp (-w * (t : ℂ)) * (g t : ℂ)) z =
      ∫ t in Set.Ici t₀, (-(t : ℂ)) ^ k * Complex.exp (-z * (t : ℂ)) * (g t : ℂ) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hopen : IsOpen {w : ℂ | μ < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hev : iteratedDeriv k
        (fun w : ℂ ↦ ∫ t in Set.Ici t₀, Complex.exp (-w * (t : ℂ)) * (g t : ℂ)) =ᶠ[𝓝 z]
        fun w : ℂ ↦ ∫ t in Set.Ici t₀,
          (-(t : ℂ)) ^ k * Complex.exp (-w * (t : ℂ)) * (g t : ℂ) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hz) fun _ hw ↦ ih hw
    rw [hev.deriv_eq]
    exact (hasDerivAt_integral_pow_mul_exp_neg_Ici ht₀ hg_meas hμ hz k).deriv

private lemma eq_of_analyticOnNhd_Ioi {U : Set ℂ}
    (hIoi : ∀ r : ℝ, 0 < r → (r : ℂ) ∈ U) {F L : ℂ → ℂ} {μ ω₀ : ℝ}
    (hμ : 0 ≤ μ) (hF : AnalyticOnNhd ℂ F U) (hL : AnalyticOnNhd ℂ L {z : ℂ | μ < z.re})
    (heq : ∀ lam : ℝ, max ω₀ 0 < lam → L lam = F lam) :
    ∀ ν : ℝ, μ < ν → L ν = F ν := by
  let Ω : Set ℂ := U ∩ {z : ℂ | μ < z.re}
  let lam₀ : ℝ := max ω₀ μ + 1
  have hlam₀_gt : μ < lam₀ := lt_of_le_of_lt (le_max_right ω₀ μ) (lt_add_one _)
  let W : Set ℂ := connectedComponentIn Ω (lam₀ : ℂ)
  have hW_pre : IsPreconnected W := isPreconnected_connectedComponentIn
  have hW_sub : W ⊆ Ω := connectedComponentIn_subset Ω (lam₀ : ℂ)
  have hray_sub : ((↑) : ℝ → ℂ) '' Set.Ioi μ ⊆ Ω := by
    rintro z ⟨r, hr, rfl⟩
    exact ⟨hIoi r (hμ.trans_lt hr), by simpa using hr⟩
  have hray_W : ((↑) : ℝ → ℂ) '' Set.Ioi μ ⊆ W :=
    (isPreconnected_Ioi.image _ Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn
      ⟨lam₀, hlam₀_gt, rfl⟩ hray_sub
  have hfreq : ∃ᶠ z in 𝓝[≠] (lam₀ : ℂ), L z = F z := by
    have hmax : max ω₀ 0 ≤ max ω₀ μ := max_le_max_left ω₀ hμ
    exact frequently_eq_nhdsNE_ofReal_Ioo (a := max ω₀ 0) (b := lam₀ + 1)
      (fun r hr ↦ heq r hr.1) ⟨by dsimp [lam₀]; linarith, by linarith⟩
  have heqW : Set.EqOn L F W :=
    (hL.mono (hW_sub.trans inter_subset_right)).eqOn_of_preconnected_of_frequently_eq
      (hF.mono (hW_sub.trans inter_subset_left)) hW_pre (hray_W ⟨lam₀, hlam₀_gt, rfl⟩) hfreq
  intro ν hν
  exact heqW (hray_W ⟨ν, hν, rfl⟩)

private lemma continuous_step_contradiction {t₀ : ℝ} {g : ℝ → ℝ}
    (ht₀ : 0 ≤ t₀) (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ici t₀)))
    (hg_nonneg : ∀ᵐ t ∂(volume.restrict (Set.Ici t₀)), 0 ≤ g t)
    {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F U)
    {μ₁ : ℝ} (hμ₁_pos : 0 < μ₁) (hμ₁_mem : (μ₁ : ℂ) ∈ U)
    (habove : ∀ lam : ℝ, μ₁ < lam →
      IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) * g t) (Set.Ici t₀) ∧
        ((∫ t in Set.Ici t₀, Real.exp (-lam * t) * g t : ℝ) : ℂ) = F lam) :
    ∃ μ₃ : ℝ, 0 < μ₃ ∧ μ₃ < μ₁ ∧
      IntegrableOn (fun t : ℝ ↦ Real.exp (-μ₃ * t) * g t) (Set.Ici t₀) ∧
        ((∫ t in Set.Ici t₀, Real.exp (-μ₃ * t) * g t : ℝ) : ℂ) = F μ₃ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU (μ₁ : ℂ) hμ₁_mem
  let δ : ℝ := min (r / 4) (μ₁ / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδr : δ ≤ r / 4 := min_le_left _ _
  have hδμ : δ ≤ μ₁ / 2 := min_le_right _ _
  let μ₂ : ℝ := μ₁ + δ
  let μ₃ : ℝ := μ₁ - δ
  have hmid := habove (μ₁ + δ / 2) (by linarith)
  have hμ₂ := habove μ₂ (by dsimp [μ₂]; linarith)
  let L : ℂ → ℂ := fun z ↦ ∫ t in Set.Ici t₀, Complex.exp (-z * (t : ℂ)) * (g t : ℂ)
  have hL_anal : AnalyticOnNhd ℂ L {z : ℂ | μ₁ + δ / 2 < z.re} :=
    analyticOnNhd_integral_exp_neg_Ici ht₀ hg_meas hmid.1
  have hdist21 : dist (μ₂ : ℂ) (μ₁ : ℂ) = δ := by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    dsimp [μ₂]; simpa using abs_of_pos hδ_pos
  have hball_mid : Metric.ball (μ₂ : ℂ) (δ / 2) ⊆ U ∩ {z : ℂ | μ₁ + δ / 2 < z.re} := by
    intro z hz
    rw [Metric.mem_ball] at hz
    have h1 : |z.re - μ₂| ≤ dist z (μ₂ : ℂ) := by
      simpa [dist_eq_norm] using Complex.abs_re_le_norm (z - (μ₂ : ℂ))
    have h2 := (abs_lt.mp (h1.trans_lt hz)).1
    refine ⟨hball (Metric.mem_ball.mpr (by linarith [dist_triangle z (μ₂ : ℂ) (μ₁ : ℂ)])), ?_⟩
    change μ₁ + δ / 2 < z.re
    dsimp [μ₂] at h2; linarith
  have hLF_mid : Set.EqOn L F (Metric.ball (μ₂ : ℂ) (δ / 2)) := by
    refine (hL_anal.mono (hball_mid.trans inter_subset_right)).eqOn_of_preconnected_of_frequently_eq
      (hF.mono (hball_mid.trans inter_subset_left)) (convex_ball _ _).isPreconnected
      (Metric.mem_ball_self (half_pos hδ_pos)) ?_
    refine frequently_eq_nhdsNE_ofReal_Ioo (a := μ₂ - δ / 2) (b := μ₂ + δ / 2)
      (fun s hs ↦ ?_) ⟨by linarith, by linarith⟩
    rw [show L (s : ℂ) = ((∫ t in Set.Ici t₀, Real.exp (-s * t) * g t : ℝ) : ℂ) from
      integral_complex_exp_neg_ofReal g (Set.Ici t₀) s]
    have hs1 := hs.1
    dsimp [μ₂] at hs1
    exact (habove s (by linarith)).2
  have hF_ball : DifferentiableOn ℂ F (Metric.ball (μ₂ : ℂ) (3 * δ)) :=
    (hF.mono fun z hz ↦ hball (Metric.mem_ball.mpr (by
      rw [Metric.mem_ball] at hz
      linarith [dist_triangle z (μ₂ : ℂ) (μ₁ : ℂ)]))).differentiableOn
  have hμ₃_ball : (μ₃ : ℂ) ∈ Metric.ball (μ₂ : ℂ) (3 * δ) := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show μ₃ - μ₂ = -(2 * δ) by dsimp [μ₃, μ₂]; ring, abs_neg, abs_of_pos (by linarith)]
    linarith
  let y : ℝ := 2 * δ
  let c : ℕ → ℝ := fun k ↦ y ^ k / (k ! : ℝ) *
    ∫ t in Set.Ici t₀, t ^ k * Real.exp (-μ₂ * t) * g t
  have hterm : ∀ k : ℕ, (k ! : ℂ)⁻¹ • ((μ₃ : ℂ) - (μ₂ : ℂ)) ^ k •
      iteratedDeriv k F (μ₂ : ℂ) = (c k : ℂ) := by
    intro k
    have hev : F =ᶠ[𝓝 (μ₂ : ℂ)] L :=
      Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds _ (half_pos hδ_pos))
        fun _ hz ↦ (hLF_mid hz).symm
    have hid := iteratedDeriv_integral_exp_neg_Ici ht₀ hg_meas hmid.1 k
      (z := (μ₂ : ℂ)) (by change μ₁ + δ / 2 < μ₂; dsimp [μ₂]; linarith)
    have hfn :
        (fun t : ℝ ↦ (-(t : ℂ)) ^ k * Complex.exp (-(μ₂ : ℂ) * (t : ℂ)) * (g t : ℂ)) =
        fun t : ℝ ↦ (-1 : ℂ) ^ k * ((t ^ k * Real.exp (-μ₂ * t) * g t : ℝ) : ℂ) := by
      ext t
      rw [show -(t : ℂ) = (-1 : ℂ) * (t : ℂ) by ring, mul_pow,
        show -(μ₂ : ℂ) * (t : ℂ) = ((-μ₂ * t : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp]
      push_cast
      ring
    rw [hev.iteratedDeriv_eq, hid, hfn, integral_const_mul, integral_ofReal_complex]
    rw [show (μ₃ : ℂ) - (μ₂ : ℂ) = -(y : ℂ) by dsimp [μ₃, μ₂, y]; push_cast; ring,
      smul_eq_mul, smul_eq_mul, neg_pow]
    have h1 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; simp
    dsimp [c]; push_cast
    calc (k ! : ℂ)⁻¹ * (((-1 : ℂ) ^ k * (y : ℂ) ^ k) *
          ((-1 : ℂ) ^ k * ((∫ t in Set.Ici t₀, t ^ k * Real.exp (-μ₂ * t) * g t : ℝ) : ℂ)))
        = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * ((k ! : ℂ)⁻¹ * (y : ℂ) ^ k *
            ((∫ t in Set.Ici t₀, t ^ k * Real.exp (-μ₂ * t) * g t : ℝ) : ℂ)) := by ring
      _ = (y : ℂ) ^ k / (k ! : ℂ) *
            ((∫ t in Set.Ici t₀, t ^ k * Real.exp (-μ₂ * t) * g t : ℝ) : ℂ) := by
          rw [h1, one_mul, div_eq_mul_inv, mul_comm ((y : ℂ) ^ k) (k ! : ℂ)⁻¹]
  have hsum_c_c :=
    (Complex.hasSum_taylorSeries_on_ball hF_ball hμ₃_ball).congr_fun fun k ↦ (hterm k).symm
  have hsum_c : Summable c := Complex.summable_ofReal.mp hsum_c_c.summable
  have hFμ₃_eq : F (μ₃ : ℂ) = ((∑' k : ℕ, c k : ℝ) : ℂ) :=
    hsum_c_c.tsum_eq.symm.trans (Complex.hasSum_ofReal.mpr hsum_c.hasSum).tsum_eq
  have hc_nn : ∀ k : ℕ, 0 ≤ c k := fun k ↦
    mul_nonneg (div_nonneg (pow_nonneg (by positivity) k) (Nat.cast_nonneg _))
      (integral_nonneg_of_ae (by
        filter_upwards [hg_nonneg, ae_restrict_mem measurableSet_Ici] with t hg ht
        exact mul_nonneg (mul_nonneg (pow_nonneg (ht₀.trans ht) k) (Real.exp_pos _).le) hg))
  have htsum_lt : ∑' k : ℕ, ENNReal.ofReal (c k) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hc_nn hsum_c]; exact ENNReal.ofReal_lt_top
  have hck_lint : ∀ k : ℕ, ENNReal.ofReal (c k) = ∫⁻ t in Set.Ici t₀,
      ENNReal.ofReal (y ^ k / (k ! : ℝ) * t ^ k * Real.exp (-μ₂ * t) * g t) := fun k ↦ by
    have hint_k : IntegrableOn
        (fun t : ℝ ↦ y ^ k / (k ! : ℝ) * (t ^ k * Real.exp (-μ₂ * t) * g t)) (Set.Ici t₀) :=
      (integrableOn_pow_mul_exp_neg_mul_Ici_real ht₀ hg_meas hmid.1
        (by dsimp [μ₂]; linarith) k).const_mul (y ^ k / (k ! : ℝ))
    have hnn_k : 0 ≤ᵐ[volume.restrict (Set.Ici t₀)]
        fun t : ℝ ↦ y ^ k / (k ! : ℝ) * (t ^ k * Real.exp (-μ₂ * t) * g t) := by
      filter_upwards [hg_nonneg, ae_restrict_mem measurableSet_Ici] with t hg ht
      exact mul_nonneg (div_nonneg (pow_nonneg (by positivity) k) (Nat.cast_nonneg _))
        (mul_nonneg (mul_nonneg (pow_nonneg (ht₀.trans ht) k) (Real.exp_pos _).le) hg)
    have h1 := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_k hnn_k
    rw [integral_const_mul] at h1
    have hmul :
        (fun t : ℝ ↦ ENNReal.ofReal (y ^ k / (k ! : ℝ) * (t ^ k * Real.exp (-μ₂ * t) * g t))) =
        fun t : ℝ ↦ ENNReal.ofReal (y ^ k / (k ! : ℝ) * t ^ k * Real.exp (-μ₂ * t) * g t) := by
      ext t; ring_nf
    rw [hmul] at h1
    exact h1
  have hmeas_enn : ∀ k : ℕ, AEMeasurable
      (fun t : ℝ ↦ ENNReal.ofReal (y ^ k / (k ! : ℝ) * t ^ k * Real.exp (-μ₂ * t) * g t))
      (volume.restrict (Set.Ici t₀)) := fun k ↦
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul hg_meas).aemeasurable
  have hlint_eq : ∫⁻ t in Set.Ici t₀, ENNReal.ofReal (Real.exp (-μ₃ * t) * g t) =
      ∑' k : ℕ, ENNReal.ofReal (c k) := by
    have htsum_pt : (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-μ₃ * t) * g t)) =ᵐ[
        volume.restrict (Set.Ici t₀)]
        fun t : ℝ ↦ ∑' k : ℕ,
          ENNReal.ofReal (y ^ k / (k ! : ℝ) * t ^ k * Real.exp (-μ₂ * t) * g t) := by
      filter_upwards [hg_nonneg, ae_restrict_mem measurableSet_Ici] with t hg ht
      have hexp_s : HasSum (fun k : ℕ ↦ (y * t) ^ k / (k ! : ℝ)) (Real.exp (y * t)) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        exact (Real.summable_pow_div_factorial (y * t)).hasSum
      have hexp_s2 : HasSum
          (fun k : ℕ ↦ y ^ k / (k ! : ℝ) * t ^ k * Real.exp (-μ₂ * t) * g t)
          (Real.exp (-μ₃ * t) * g t) := by
        have hmul := hexp_s.mul_right (Real.exp (-μ₂ * t) * g t)
        rw [show Real.exp (y * t) * (Real.exp (-μ₂ * t) * g t) = Real.exp (-μ₃ * t) * g t by
          rw [← mul_assoc, ← Real.exp_add]; congr 1; dsimp [y, μ₂, μ₃]; ring_nf] at hmul
        exact hmul.congr_fun fun k ↦ by rw [mul_pow]; ring
      rw [← hexp_s2.tsum_eq]
      exact ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (mul_nonneg (mul_nonneg
        (div_nonneg (pow_nonneg (by positivity) k) (Nat.cast_nonneg _))
        (pow_nonneg (ht₀.trans ht) k)) (Real.exp_pos _).le) hg) hexp_s2.summable
    rw [lintegral_congr_ae htsum_pt, lintegral_tsum hmeas_enn]
    exact tsum_congr fun k ↦ (hck_lint k).symm
  have hμ₃_nn : ∀ᵐ t ∂(volume.restrict (Set.Ici t₀)), 0 ≤ Real.exp (-μ₃ * t) * g t := by
    filter_upwards [hg_nonneg] with t hg; exact mul_nonneg (Real.exp_pos _).le hg
  have hμ₃_int := integrableOn_of_lintegral_ofReal_lt_top
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul hg_meas) hμ₃_nn (hlint_eq ▸ htsum_lt)
  have hμ₃_eq : ∫ t in Set.Ici t₀, Real.exp (-μ₃ * t) * g t = ∑' k : ℕ, c k := by
    have h1 := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hμ₃_int hμ₃_nn
    dsimp only [Pi.mul_apply] at h1
    rw [hlint_eq, ← ENNReal.ofReal_tsum_of_nonneg hc_nn hsum_c] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg_of_ae hμ₃_nn) (tsum_nonneg hc_nn)).mp h1
  exact ⟨μ₃, by dsimp [μ₃]; linarith, by dsimp [μ₃]; linarith, hμ₃_int, by rw [hμ₃_eq, hFμ₃_eq]⟩

private lemma integrableOn_exp_neg_mul_Ici_nonneg {t₀ ω₀ : ℝ} {g : ℝ → ℝ}
    (ht₀ : 0 ≤ t₀) (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ici t₀)))
    (hg_nonneg : ∀ᵐ t ∂(volume.restrict (Set.Ici t₀)), 0 ≤ g t)
    {U : Set ℂ} (hU : IsOpen U) (hIoi : ∀ r : ℝ, 0 < r → (r : ℂ) ∈ U)
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F U)
    (hconv : ∀ lam : ℝ, max ω₀ 0 < lam →
      IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) * g t) (Set.Ici t₀))
    (heq : ∀ lam : ℝ, max ω₀ 0 < lam →
      ((∫ t in Set.Ici t₀, Real.exp (-lam * t) * g t : ℝ) : ℂ) = F lam) :
    ∀ μ : ℝ, 0 < μ →
      IntegrableOn (fun t : ℝ ↦ Real.exp (-μ * t) * g t) (Set.Ici t₀) ∧
        ((∫ t in Set.Ici t₀, Real.exp (-μ * t) * g t : ℝ) : ℂ) = F μ := by
  let A : Set ℝ := {μ : ℝ | 0 < μ ∧
    IntegrableOn (fun t : ℝ ↦ Real.exp (-μ * t) * g t) (Set.Ici t₀) ∧
    ((∫ t in Set.Ici t₀, Real.exp (-μ * t) * g t : ℝ) : ℂ) = F μ}
  have hup : ∀ {μ ν : ℝ}, μ ∈ A → μ ≤ ν → ν ∈ A := by
    intro μ ν hμ hμν
    refine ⟨hμ.1.trans_le hμν, ?_, ?_⟩
    · have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-ν * t) * g t)
          (volume.restrict (Set.Ici t₀)) :=
        (Continuous.aestronglyMeasurable (by fun_prop)).mul hg_meas
      refine hμ.2.1.norm.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith [ht₀.trans ht])) (abs_nonneg _)
    · rcases eq_or_lt_of_le hμν with rfl | hlt
      · exact hμ.2.2
      let L : ℂ → ℂ := fun z ↦ ∫ t in Set.Ici t₀, Complex.exp (-z * (t : ℂ)) * (g t : ℂ)
      have hLF : ∀ lam : ℝ, max ω₀ 0 < lam → L lam = F lam := fun lam hlam ↦ by
        dsimp [L]
        rw [integral_complex_exp_neg_ofReal g (Set.Ici t₀) lam, heq lam hlam]
      have hLν := eq_of_analyticOnNhd_Ioi hIoi hμ.1.le hF
        (analyticOnNhd_integral_exp_neg_Ici ht₀ hg_meas hμ.2.1) hLF ν hlt
      rwa [integral_complex_exp_neg_ofReal g (Set.Ici t₀) ν] at hLν
  have hA_ne : A.Nonempty :=
    ⟨max ω₀ 0 + 1, by linarith [le_max_right ω₀ 0], hconv _ (lt_add_one _), heq _ (lt_add_one _)⟩
  have hA_bdd : BddBelow A := ⟨0, fun _ h ↦ h.1.le⟩
  have hsInf_zero : sInf A = 0 := by
    by_contra hne
    have hμ₁_pos : 0 < sInf A := lt_of_le_of_ne (le_csInf hA_ne fun _ h ↦ h.1.le) (Ne.symm hne)
    have habove : ∀ lam : ℝ, sInf A < lam →
        IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) * g t) (Set.Ici t₀) ∧
          ((∫ t in Set.Ici t₀, Real.exp (-lam * t) * g t : ℝ) : ℂ) = F lam := by
      intro lam hlam
      obtain ⟨μ, hμ_A, hμ_lt⟩ := exists_lt_of_csInf_lt hA_ne hlam
      exact (hup hμ_A hμ_lt.le).2
    obtain ⟨μ₃, hμ₃_pos, hμ₃_lt, hμ₃_int, hμ₃_eq⟩ := continuous_step_contradiction ht₀ hg_meas
      hg_nonneg hU hF hμ₁_pos (hIoi (sInf A) hμ₁_pos) habove
    exact absurd (csInf_le hA_bdd ⟨hμ₃_pos, hμ₃_int, hμ₃_eq⟩) (not_le_of_gt hμ₃_lt)
  intro μ hμ
  obtain ⟨lam, hlam_A, hlam_lt⟩ :=
    exists_lt_of_csInf_lt hA_ne (by linarith [hsInf_zero] : sInf A < μ)
  exact (hup hlam_A hlam_lt.le).2

/-- **Continuous Landau–Pringsheim theorem for nonnegative Laplace integrals**: if
$g \ge 0$ a.e. on $[t_0, \infty)$ has Laplace transform $F(\lambda) = \int_{t_0}^\infty
e^{-\lambda t} g(t)\,dt$ converging for $\lambda > \max(\omega_0, 0)$ and $F$ is analytic on an
open neighborhood $U \supseteq (0, \infty)$, then the integral converges and equals $F(\mu)$ for
every $\mu > 0$. -/
theorem integrableOn_exp_neg_mul_of_analyticOnNhd {t₀ ω₀ : ℝ} {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ici t₀)))
    (hg_nonneg : ∀ᵐ t ∂(volume.restrict (Set.Ici t₀)), 0 ≤ g t)
    {U : Set ℂ} (hU : IsOpen U) (hIoi : ∀ r : ℝ, 0 < r → (r : ℂ) ∈ U)
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F U)
    (hconv : ∀ lam : ℝ, max ω₀ 0 < lam →
      IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) * g t) (Set.Ici t₀))
    (heq : ∀ lam : ℝ, max ω₀ 0 < lam →
      ((∫ t in Set.Ici t₀, Real.exp (-lam * t) * g t : ℝ) : ℂ) = F lam)
    {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-μ * t) * g t) (Set.Ici t₀) ∧
      ((∫ t in Set.Ici t₀, Real.exp (-μ * t) * g t : ℝ) : ℂ) = F μ := by
  let t₁ : ℝ := max t₀ 0
  have ht₁_ge : t₀ ≤ t₁ := le_max_left t₀ 0
  have ht₁_nn : 0 ≤ t₁ := le_max_right t₀ 0
  let lam₀ : ℝ := max ω₀ 0 + 1
  have hIco_sub : Set.Ico t₀ t₁ ⊆ Set.Ici t₀ := Set.Ico_subset_Ici_self
  have hIci_sub : Set.Ici t₁ ⊆ Set.Ici t₀ := Set.Ici_subset_Ici.mpr ht₁_ge
  have hg_meas_Ico : AEStronglyMeasurable g (volume.restrict (Set.Ico t₀ t₁)) :=
    hg_meas.mono_measure (Measure.restrict_mono hIco_sub le_rfl)
  have hg_meas_Ici : AEStronglyMeasurable g (volume.restrict (Set.Ici t₁)) :=
    hg_meas.mono_measure (Measure.restrict_mono hIci_sub le_rfl)
  have hg_nn_Ici : ∀ᵐ t ∂(volume.restrict (Set.Ici t₁)), 0 ≤ g t :=
    ae_mono (Measure.restrict_mono hIci_sub le_rfl) hg_nonneg
  have hlam₀_Ico : IntegrableOn (fun t : ℝ ↦ Real.exp (-lam₀ * t) * g t) (Set.Ico t₀ t₁) :=
    (hconv lam₀ (lt_add_one _)).mono_set hIco_sub
  let F_left : ℂ → ℂ := fun z ↦
    ∫ t in Set.Ico t₀ t₁, Complex.exp (-z * (t : ℂ)) * (g t : ℂ)
  have hF_left_anal : AnalyticOnNhd ℂ F_left U :=
    ((differentiable_integral_exp_neg_mul_Ico hg_meas_Ico
      hlam₀_Ico).differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ U)
  let F_right : ℂ → ℂ := fun z ↦ F z - F_left z
  have hIco_int_real : ∀ r : ℝ,
      IntegrableOn (fun t : ℝ ↦ Real.exp (-r * t) * g t) (Set.Ico t₀ t₁) := fun r ↦ by
    have hc := integrableOn_complex_exp_neg_mul_Ico hg_meas_Ico hlam₀_Ico (r : ℂ)
    refine hc.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hg_meas_Ico) ?_
    filter_upwards with t
    simp [Real.norm_eq_abs, norm_mul, Complex.norm_exp]
  have hunion : Set.Ico t₀ t₁ ∪ Set.Ici t₁ = Set.Ici t₀ := Set.Ico_union_Ici_eq_Ici ht₁_ge
  have hdisj : Disjoint (Set.Ico t₀ t₁) (Set.Ici t₁) := disjoint_Ico_Ici t₀ t₁
  have hconv_right : ∀ lam : ℝ, max ω₀ 0 < lam →
      IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) * g t) (Set.Ici t₁) := fun lam hlam ↦
    (hconv lam hlam).mono_set hIci_sub
  have heq_right : ∀ lam : ℝ, max ω₀ 0 < lam →
      ((∫ t in Set.Ici t₁, Real.exp (-lam * t) * g t : ℝ) : ℂ) = F_right lam := fun lam hlam ↦ by
    have hsplit : ∫ t in Set.Ici t₀, Real.exp (-lam * t) * g t =
        (∫ t in Set.Ico t₀ t₁, Real.exp (-lam * t) * g t) +
          (∫ t in Set.Ici t₁, Real.exp (-lam * t) * g t) := by
      rw [← hunion, setIntegral_union hdisj measurableSet_Ici (hIco_int_real lam)
        (hconv_right lam hlam)]
    have heq_lam := heq lam hlam
    rw [hsplit] at heq_lam
    push_cast at heq_lam
    rw [← integral_complex_exp_neg_ofReal g (Set.Ico t₀ t₁) lam] at heq_lam
    dsimp [F_right, F_left]
    linear_combination heq_lam
  obtain ⟨hμ_right_int, hμ_right_eq⟩ := integrableOn_exp_neg_mul_Ici_nonneg ht₁_nn hg_meas_Ici
    hg_nn_Ici hU hIoi (hF.sub hF_left_anal) hconv_right heq_right μ hμ
  refine ⟨by rw [← hunion]; exact (hIco_int_real μ).union hμ_right_int, ?_⟩
  rw [← hunion, setIntegral_union hdisj measurableSet_Ici (hIco_int_real μ) hμ_right_int]
  push_cast
  rw [← integral_complex_exp_neg_ofReal g (Set.Ico t₀ t₁) μ, hμ_right_eq]
  dsimp [F_right, F_left]
  ring

/-- Shifted-abscissa version of `LaplaceTransform.integrableOn_exp_neg_mul_of_analyticOnNhd`:
if $F$ is analytic on an open neighborhood $U \supseteq (\sigma_0, \infty)$ and agrees with
$\int_{t_0}^\infty e^{-\lambda t} g(t)\,dt$ for $\lambda > \max(\omega_0, \sigma_0)$, then the
integral converges and equals $F(\mu)$ for every $\mu > \sigma_0$. -/
theorem integrableOn_exp_neg_mul_of_analyticOnNhd_Ioi {t₀ σ₀ ω₀ : ℝ} {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ici t₀)))
    (hg_nonneg : ∀ᵐ t ∂(volume.restrict (Set.Ici t₀)), 0 ≤ g t)
    {U : Set ℂ} (hU : IsOpen U) (hIoi : ∀ r : ℝ, σ₀ < r → (r : ℂ) ∈ U)
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F U)
    (hconv : ∀ lam : ℝ, max ω₀ σ₀ < lam →
      IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) * g t) (Set.Ici t₀))
    (heq : ∀ lam : ℝ, max ω₀ σ₀ < lam →
      ((∫ t in Set.Ici t₀, Real.exp (-lam * t) * g t : ℝ) : ℂ) = F lam)
    {μ : ℝ} (hμ : σ₀ < μ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-μ * t) * g t) (Set.Ici t₀) ∧
      ((∫ t in Set.Ici t₀, Real.exp (-μ * t) * g t : ℝ) : ℂ) = F μ := by
  let g' : ℝ → ℝ := fun t ↦ Real.exp (-σ₀ * t) * g t
  let U' : Set ℂ := (fun z : ℂ ↦ z + (σ₀ : ℂ)) ⁻¹' U
  let F' : ℂ → ℂ := fun z ↦ F (z + (σ₀ : ℂ))
  have hg'_meas : AEStronglyMeasurable g' (volume.restrict (Set.Ici t₀)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hg_meas
  have hg'_nn : ∀ᵐ t ∂(volume.restrict (Set.Ici t₀)), 0 ≤ g' t := by
    filter_upwards [hg_nonneg] with t hg; exact mul_nonneg (Real.exp_pos _).le hg
  have hU' : IsOpen U' := hU.preimage (continuous_id.add continuous_const)
  have hIoi' : ∀ r : ℝ, 0 < r → (r : ℂ) ∈ U' := fun r hr ↦ by
    change ((r : ℂ) + (σ₀ : ℂ)) ∈ U
    rw [← Complex.ofReal_add]
    exact hIoi (r + σ₀) (by linarith)
  have hF' : AnalyticOnNhd ℂ F' U' := fun z hz ↦
    AnalyticAt.comp (hF (z + (σ₀ : ℂ)) hz) (analyticAt_id.add analyticAt_const)
  have hprod : ∀ s t : ℝ, Real.exp (-s * t) * g' t = Real.exp (-(s + σ₀) * t) * g t := by
    intro s t; dsimp [g']; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hconv' : ∀ lam : ℝ, max (ω₀ - σ₀) 0 < lam →
      IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) * g' t) (Set.Ici t₀) := fun lam hlam ↦ by
    simp_rw [hprod]
    rcases max_lt_iff.mp hlam with ⟨h1, h2⟩
    exact hconv (lam + σ₀) (max_lt (by linarith) (by linarith))
  have heq' : ∀ lam : ℝ, max (ω₀ - σ₀) 0 < lam →
      ((∫ t in Set.Ici t₀, Real.exp (-lam * t) * g' t : ℝ) : ℂ) = F' lam := fun lam hlam ↦ by
    simp_rw [hprod]
    rcases max_lt_iff.mp hlam with ⟨h1, h2⟩
    simpa [F', Complex.ofReal_add] using heq (lam + σ₀) (max_lt (by linarith) (by linarith))
  obtain ⟨hint, heq_res⟩ := integrableOn_exp_neg_mul_of_analyticOnNhd hg'_meas hg'_nn
    hU' hIoi' hF' hconv' heq' (μ := μ - σ₀) (sub_pos.mpr hμ)
  have hfn : (fun t : ℝ ↦ Real.exp (-(μ - σ₀) * t) * g' t) =
      fun t : ℝ ↦ Real.exp (-μ * t) * g t := by ext t; rw [hprod]; simp
  rw [hfn] at hint heq_res
  exact ⟨hint, by simpa [F', Complex.ofReal_sub] using heq_res⟩

/-- Under the hypotheses of `LaplaceTransform.integrableOn_exp_neg_mul_of_analyticOnNhd`, the
complex Laplace integrand $t \mapsto e^{-z t} g(t)$ is integrable on $[t_0, \infty)$ for every
$z \in \mathbb{C}$ with $\mathrm{Re}\,z > 0$. -/
theorem integrableOn_complex_exp_neg_mul_of_analyticOnNhd {t₀ ω₀ : ℝ} {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ici t₀)))
    (hg_nonneg : ∀ᵐ t ∂(volume.restrict (Set.Ici t₀)), 0 ≤ g t)
    {U : Set ℂ} (hU : IsOpen U) (hIoi : ∀ r : ℝ, 0 < r → (r : ℂ) ∈ U)
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F U)
    (hconv : ∀ lam : ℝ, max ω₀ 0 < lam →
      IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) * g t) (Set.Ici t₀))
    (heq : ∀ lam : ℝ, max ω₀ 0 < lam →
      ((∫ t in Set.Ici t₀, Real.exp (-lam * t) * g t : ℝ) : ℂ) = F lam)
    {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (g t : ℂ)) (Set.Ici t₀) := by
  have hint_re := (integrableOn_exp_neg_mul_of_analyticOnNhd hg_meas hg_nonneg hU hIoi hF
    hconv heq hz).1
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (g t : ℂ))
      (volume.restrict (Set.Ici t₀)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hg_meas)
  refine hint_re.norm.mono' hmeas ?_
  filter_upwards with t
  simp [Real.norm_eq_abs, norm_mul, Complex.norm_exp]

/-- If $F$ is analytic on the full right half-plane $\{z \in \mathbb{C} : \mathrm{Re}\,z > 0\}
\subseteq U$ and agrees with the nonnegative Laplace integral $\int_{t_0}^\infty e^{-\lambda t}
g(t)\,dt$ for $\lambda > \max(\omega_0, 0)$, then $\int_{t_0}^\infty e^{-z t} g(t)\,dt = F(z)$
for every $z \in \mathbb{C}$ with $\mathrm{Re}\,z > 0$. -/
theorem integral_exp_neg_complex_eq_of_analyticOnNhd {t₀ ω₀ : ℝ} {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ici t₀)))
    (hg_nonneg : ∀ᵐ t ∂(volume.restrict (Set.Ici t₀)), 0 ≤ g t)
    {U : Set ℂ} (hU : IsOpen U) (hHP : {z : ℂ | 0 < z.re} ⊆ U)
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F U)
    (hconv : ∀ lam : ℝ, max ω₀ 0 < lam →
      IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) * g t) (Set.Ici t₀))
    (heq : ∀ lam : ℝ, max ω₀ 0 < lam →
      ((∫ t in Set.Ici t₀, Real.exp (-lam * t) * g t : ℝ) : ℂ) = F lam)
    {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Set.Ici t₀, Complex.exp (-z * (t : ℂ)) * (g t : ℂ) = F z := by
  have hIoi : ∀ r : ℝ, 0 < r → (r : ℂ) ∈ U := fun r hr ↦ hHP (by simpa using hr)
  let t₁ : ℝ := max t₀ 0
  have ht₁_ge : t₀ ≤ t₁ := le_max_left t₀ 0
  have ht₁_nn : 0 ≤ t₁ := le_max_right t₀ 0
  have hIco_sub : Set.Ico t₀ t₁ ⊆ Set.Ici t₀ := Set.Ico_subset_Ici_self
  have hIci_sub : Set.Ici t₁ ⊆ Set.Ici t₀ := Set.Ici_subset_Ici.mpr ht₁_ge
  have hg_meas_Ico := hg_meas.mono_measure (Measure.restrict_mono hIco_sub le_rfl)
  have hg_meas_Ici := hg_meas.mono_measure (Measure.restrict_mono hIci_sub le_rfl)
  have hlam₀_Ico := (hconv (max ω₀ 0 + 1) (lt_add_one _)).mono_set hIco_sub
  let L_left : ℂ → ℂ := fun w ↦ ∫ t in Set.Ico t₀ t₁, Complex.exp (-w * (t : ℂ)) * (g t : ℂ)
  let L_right : ℂ → ℂ := fun w ↦ ∫ t in Set.Ici t₁, Complex.exp (-w * (t : ℂ)) * (g t : ℂ)
  let L : ℂ → ℂ := fun w ↦ ∫ t in Set.Ici t₀, Complex.exp (-w * (t : ℂ)) * (g t : ℂ)
  have hL_left_anal : AnalyticOnNhd ℂ L_left {w : ℂ | 0 < w.re} :=
    ((differentiable_integral_exp_neg_mul_Ico hg_meas_Ico
      hlam₀_Ico).differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _)
  have hL_right_anal : AnalyticOnNhd ℂ L_right {w : ℂ | 0 < w.re} := fun w hw ↦ by
    have hw0 : 0 < w.re := hw
    have hμ := (integrableOn_exp_neg_mul_of_analyticOnNhd hg_meas hg_nonneg hU hIoi hF hconv
      heq (half_pos hw0)).1.mono_set hIci_sub
    exact (analyticOnNhd_integral_exp_neg_Ici ht₁_nn hg_meas_Ici hμ) w (by
      change w.re / 2 < w.re; linarith)
  have hL_eq_add : Set.EqOn L (fun w ↦ L_left w + L_right w) {w : ℂ | 0 < w.re} := fun w hw ↦ by
    have hw_int := integrableOn_complex_exp_neg_mul_of_analyticOnNhd hg_meas hg_nonneg hU hIoi hF
      hconv heq hw
    dsimp [L, L_left, L_right]
    rw [← Set.Ico_union_Ici_eq_Ici ht₁_ge, setIntegral_union (disjoint_Ico_Ici t₀ t₁)
      measurableSet_Ici (integrableOn_complex_exp_neg_mul_Ico hg_meas_Ico hlam₀_Ico w)
      (hw_int.mono_set hIci_sub)]
  have hL_anal : AnalyticOnNhd ℂ L {w : ℂ | 0 < w.re} := by
    have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    intro w hw
    have hev : (fun u ↦ L_left u + L_right u) =ᶠ[𝓝 w] L :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hw) fun _ hu ↦ (hL_eq_add hu).symm
    exact ((hL_left_anal w hw).add (hL_right_anal w hw)).congr hev
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), L w = F w := by
    refine frequently_eq_nhdsNE_ofReal_Ioo (a := 0) (b := 2) (fun r hr ↦ ?_) ⟨one_pos, by norm_num⟩
    rw [show L (r : ℂ) = ((∫ t in Set.Ici t₀, Real.exp (-r * t) * g t : ℝ) : ℂ) from
      integral_complex_exp_neg_ofReal g (Set.Ici t₀) r]
    exact (integrableOn_exp_neg_mul_of_analyticOnNhd hg_meas hg_nonneg hU hIoi hF hconv heq hr.1).2
  exact hL_anal.eqOn_of_preconnected_of_frequently_eq (hF.mono hHP)
    (convex_halfSpace_re_gt (0 : ℝ)).isPreconnected (by simp) hfreq hz

/-- Shifted half-plane version of `LaplaceTransform.integral_exp_neg_complex_eq_of_analyticOnNhd`
on $\{z \in \mathbb{C} : \mathrm{Re}\,z > \sigma_0\} \subseteq U$. -/
theorem integral_exp_neg_complex_eq_of_analyticOnNhd_Ioi {t₀ σ₀ ω₀ : ℝ} {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ici t₀)))
    (hg_nonneg : ∀ᵐ t ∂(volume.restrict (Set.Ici t₀)), 0 ≤ g t)
    {U : Set ℂ} (hU : IsOpen U) (hHP : {z : ℂ | σ₀ < z.re} ⊆ U)
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F U)
    (hconv : ∀ lam : ℝ, max ω₀ σ₀ < lam →
      IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) * g t) (Set.Ici t₀))
    (heq : ∀ lam : ℝ, max ω₀ σ₀ < lam →
      ((∫ t in Set.Ici t₀, Real.exp (-lam * t) * g t : ℝ) : ℂ) = F lam)
    {z : ℂ} (hz : σ₀ < z.re) :
    ∫ t in Set.Ici t₀, Complex.exp (-z * (t : ℂ)) * (g t : ℂ) = F z := by
  let g' : ℝ → ℝ := fun t ↦ Real.exp (-σ₀ * t) * g t
  let U' : Set ℂ := (fun w : ℂ ↦ w + (σ₀ : ℂ)) ⁻¹' U
  let F' : ℂ → ℂ := fun w ↦ F (w + (σ₀ : ℂ))
  have hg'_meas : AEStronglyMeasurable g' (volume.restrict (Set.Ici t₀)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hg_meas
  have hg'_nn : ∀ᵐ t ∂(volume.restrict (Set.Ici t₀)), 0 ≤ g' t := by
    filter_upwards [hg_nonneg] with t hg; exact mul_nonneg (Real.exp_pos _).le hg
  have hU' : IsOpen U' := hU.preimage (continuous_id.add continuous_const)
  have hHP' : {w : ℂ | 0 < w.re} ⊆ U' := fun w hw ↦ by
    change w + (σ₀ : ℂ) ∈ U
    exact hHP (by change σ₀ < (w + (σ₀ : ℂ)).re; simpa using hw)
  have hF' : AnalyticOnNhd ℂ F' U' := fun w hw ↦
    AnalyticAt.comp (hF (w + (σ₀ : ℂ)) hw) (analyticAt_id.add analyticAt_const)
  have hprod : ∀ s t : ℝ, Real.exp (-s * t) * g' t = Real.exp (-(s + σ₀) * t) * g t := by
    intro s t; dsimp [g']; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hconv' : ∀ lam : ℝ, max (ω₀ - σ₀) 0 < lam →
      IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) * g' t) (Set.Ici t₀) := fun lam hlam ↦ by
    simp_rw [hprod]
    rcases max_lt_iff.mp hlam with ⟨h1, h2⟩
    exact hconv (lam + σ₀) (max_lt (by linarith) (by linarith))
  have heq' : ∀ lam : ℝ, max (ω₀ - σ₀) 0 < lam →
      ((∫ t in Set.Ici t₀, Real.exp (-lam * t) * g' t : ℝ) : ℂ) = F' lam := fun lam hlam ↦ by
    simp_rw [hprod]
    rcases max_lt_iff.mp hlam with ⟨h1, h2⟩
    simpa [F', Complex.ofReal_add] using heq (lam + σ₀) (max_lt (by linarith) (by linarith))
  have hres := integral_exp_neg_complex_eq_of_analyticOnNhd hg'_meas hg'_nn hU' hHP'
    hF' hconv' heq' (z := z - (σ₀ : ℂ)) (by simpa using sub_pos.mpr hz)
  have hfn : (fun t : ℝ ↦ Complex.exp (-(z - (σ₀ : ℂ)) * (t : ℂ)) * (g' t : ℂ)) =
      fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (g t : ℂ) := by
    ext t; dsimp [g']; push_cast
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; ring
  rw [hfn] at hres
  simpa [F'] using hres

end ContinuousLandauPringsheim

section DiscreteLandauPringsheim

private lemma summable_descFactorial_mul_pow_of_lt {a : ℕ → ℝ} {r₁ r_mid : ℝ}
    (hr_mid : 0 < r_mid) (hr : r_mid < r₁)
    (hsum : Summable (fun k : ℕ ↦ |a k| * r₁ ^ k)) (m : ℕ) :
    Summable (fun k : ℕ ↦ |a k| * (k.descFactorial m : ℝ) * r_mid ^ (k - m)) := by
  let q : ℝ := r_mid / r₁
  have hq0 : 0 ≤ q := div_nonneg hr_mid.le (hr_mid.trans hr).le
  have hq1 : q < 1 := (div_lt_one (hr_mid.trans hr)).mpr hr
  obtain ⟨M, hM⟩ := (tendsto_pow_const_mul_const_pow_of_lt_one m hq0 hq1).bddAbove_range
  let C : ℝ := max M 0 / r_mid ^ m
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) (hsum.mul_left C)
  by_cases hkm : k < m
  · simp only [Nat.descFactorial_eq_zero_iff_lt.mpr hkm, Nat.cast_zero, mul_zero, zero_mul]
    exact mul_nonneg (div_nonneg (le_max_right M 0) (pow_nonneg hr_mid.le m))
      (mul_nonneg (abs_nonneg _) (pow_nonneg (hr_mid.trans hr).le k))
  · have hmk : m ≤ k := not_lt.mp hkm
    have hdesc : (k.descFactorial m : ℝ) ≤ (k : ℝ) ^ m := by
      exact_mod_cast Nat.descFactorial_le_pow k m
    have hM_k : (k : ℝ) ^ m * q ^ k ≤ max M 0 := le_trans (hM ⟨k, rfl⟩) (le_max_left M 0)
    have hr1 : r₁ ≠ 0 := (hr_mid.trans hr).ne'
    have hrpow : r_mid ^ (k - m) = r_mid ^ k / r_mid ^ m := by
      rw [eq_div_iff (pow_ne_zero m hr_mid.ne'), ← pow_add, tsub_add_cancel_of_le hmk]
    have hqpow : q ^ k * r₁ ^ k = r_mid ^ k := by
      dsimp [q]; rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero k hr1)]
    have hr1_nn : 0 ≤ r₁ ^ k := pow_nonneg (hr_mid.trans hr).le k
    calc |a k| * (k.descFactorial m : ℝ) * r_mid ^ (k - m)
        ≤ |a k| * (k : ℝ) ^ m * (r_mid ^ k / r_mid ^ m) := by rw [hrpow]; gcongr
      _ = |a k| * ((k : ℝ) ^ m * q ^ k) * r₁ ^ k / r_mid ^ m := by rw [← hqpow]; ring
      _ ≤ |a k| * max M 0 * r₁ ^ k / r_mid ^ m := by gcongr
      _ = C * (|a k| * r₁ ^ k) := by dsimp [C]; ring

private lemma hasDerivAt_tsum_descFactorial_on_ball {a : ℕ → ℝ} {r₁ r_mid : ℝ}
    (hr_mid : 0 < r_mid) (hr : r_mid < r₁)
    (hsum : Summable (fun k : ℕ ↦ |a k| * r₁ ^ k)) (m : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) r_mid) :
    HasDerivAt
      (fun w : ℂ ↦ ∑' k : ℕ, (a k : ℂ) * (k.descFactorial m : ℂ) * w ^ (k - m))
      (∑' k : ℕ, (a k : ℂ) * (k.descFactorial (m + 1) : ℂ) * z ^ (k - (m + 1))) z := by
  have hu := summable_descFactorial_mul_pow_of_lt hr_mid hr hsum (m + 1)
  have hg : ∀ (k : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) r_mid →
      HasDerivAt (fun u : ℂ ↦ (a k : ℂ) * (k.descFactorial m : ℂ) * u ^ (k - m))
        ((a k : ℂ) * (k.descFactorial (m + 1) : ℂ) * w ^ (k - (m + 1))) w := fun k w _ ↦ by
    by_cases hk : k ≤ m
    · simp only [Nat.sub_eq_zero_of_le hk, pow_zero, mul_one,
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_of_le hk), Nat.cast_zero, mul_zero,
        zero_mul]
      exact hasDerivAt_const w _
    · have hmk : m < k := not_le.mp hk
      have hsub : k - m = (k - (m + 1)) + 1 := by omega
      have hhd :
          HasDerivAt (fun u : ℂ ↦ u ^ (k - m)) (((k - m : ℕ) : ℂ) * w ^ (k - (m + 1))) w := by
        simpa [hsub, Nat.cast_sub hmk.le] using hasDerivAt_pow (k - m) w
      convert hhd.const_mul ((a k : ℂ) * (k.descFactorial m : ℂ)) using 1
      rw [Nat.descFactorial_succ, Nat.cast_mul]; ring
  have hg' : ∀ (k : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) r_mid →
      ‖(a k : ℂ) * (k.descFactorial (m + 1) : ℂ) * w ^ (k - (m + 1))‖ ≤
        |a k| * (k.descFactorial (m + 1) : ℝ) * r_mid ^ (k - (m + 1)) := fun k w hw ↦ by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs]
    have hw_lt : ‖w‖ ≤ r_mid := (by simpa [mem_ball, dist_zero_right] using hw : ‖w‖ < r_mid).le
    gcongr
  have hg0 : Summable (fun k : ℕ ↦ (a k : ℂ) * (k.descFactorial m : ℂ) * (0 : ℂ) ^ (k - m)) := by
    refine Summable.of_norm <| Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
      (summable_descFactorial_mul_pow_of_lt hr_mid hr hsum m)
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
      norm_zero]
    gcongr
  exact hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) r_mid).isPreconnected hg hg' (Metric.mem_ball_self hr_mid) hg0 hz

private lemma analyticOnNhd_tsum_pow_on_ball {a : ℕ → ℝ} {r₁ r_mid : ℝ}
    (hr_mid : 0 < r_mid) (hr : r_mid < r₁)
    (hsum : Summable (fun k : ℕ ↦ |a k| * r₁ ^ k)) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ ∑' k : ℕ, (a k : ℂ) * z ^ k) (Metric.ball 0 r_mid) := by
  refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) Metric.isOpen_ball
  simpa using (hasDerivAt_tsum_descFactorial_on_ball hr_mid hr hsum 0 hz).differentiableAt
    |>.differentiableWithinAt

private lemma iteratedDeriv_tsum_pow_on_ball {a : ℕ → ℝ} {r₁ r_mid : ℝ}
    (hr_mid : 0 < r_mid) (hr : r_mid < r₁)
    (hsum : Summable (fun k : ℕ ↦ |a k| * r₁ ^ k)) (m : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) r_mid) :
    iteratedDeriv m (fun w : ℂ ↦ ∑' k : ℕ, (a k : ℂ) * w ^ k) z =
      ∑' k : ℕ, (a k : ℂ) * (k.descFactorial m : ℂ) * z ^ (k - m) := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (fun w : ℂ ↦ ∑' k : ℕ, (a k : ℂ) * w ^ k) =ᶠ[𝓝 z]
        fun w : ℂ ↦ ∑' k : ℕ, (a k : ℂ) * (k.descFactorial m : ℂ) * w ^ (k - m) :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz) fun _ hw ↦ ih hw
    rw [hev.deriv_eq]
    exact (hasDerivAt_tsum_descFactorial_on_ball hr_mid hr hsum m hz).deriv

private lemma discrete_step_extension {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F U)
    {R : ℝ} (hR_pos : 0 < R) (hR_lt : R < 1) (hR_mem : (R : ℂ) ∈ U)
    (hbelow : ∀ r : ℝ, 0 ≤ r → r < R →
      Summable (fun k : ℕ ↦ a k * r ^ k) ∧ ((∑' k : ℕ, a k * r ^ k : ℝ) : ℂ) = F r) :
    ∃ r₃ : ℝ, R < r₃ ∧ r₃ < 1 ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ r₃ →
        Summable (fun k : ℕ ↦ a k * s ^ k) ∧ ((∑' k : ℕ, a k * s ^ k : ℝ) : ℂ) = F s := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU (R : ℂ) hR_mem
  let δ : ℝ := min (ρ / 4) (min (R / 2) ((1 - R) / 2))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδρ : δ ≤ ρ / 4 := min_le_left _ _
  have hδR : δ ≤ R / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ (1 - R) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let r₂ : ℝ := R - δ
  let r₃ : ℝ := R + δ
  let r₁ : ℝ := R - δ / 2
  let r_mid : ℝ := (r₂ + r₁) / 2
  have hr₂_pos : 0 < r₂ := by dsimp [r₂]; linarith
  have hr₂_lt : r₂ < r₁ := by dsimp [r₂, r₁]; linarith
  have hr₁_lt : r₁ < R := by dsimp [r₁]; linarith
  have hr_mid_gt : r₂ < r_mid := by dsimp [r_mid]; linarith
  have hr_mid_lt : r_mid < r₁ := by dsimp [r_mid]; linarith
  have hr_mid_pos : 0 < r_mid := hr₂_pos.trans hr_mid_gt
  have hr₁_pos : 0 < r₁ := hr_mid_pos.trans hr_mid_lt
  have hsum_r1 : Summable (fun k : ℕ ↦ |a k| * r₁ ^ k) := by
    simpa [abs_of_nonneg (ha _)] using (hbelow r₁ hr₁_pos.le hr₁_lt).1
  let G : ℂ → ℂ := fun z ↦ ∑' k : ℕ, (a k : ℂ) * z ^ k
  have hG_anal := analyticOnNhd_tsum_pow_on_ball hr_mid_pos hr_mid_lt hsum_r1
  let η : ℝ := min (r_mid - r₂) (ρ / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (by positivity)
  have hdist2R : dist (r₂ : ℂ) (R : ℂ) = δ := by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show r₂ - R = -δ by dsimp [r₂]; ring, abs_neg, abs_of_pos hδ_pos]
  have hball_sub : Metric.ball (r₂ : ℂ) η ⊆ Metric.ball (0 : ℂ) r_mid ∩ U := by
    intro z hz
    rw [Metric.mem_ball] at hz
    refine ⟨?_, hball (Metric.mem_ball.mpr (by
      have hη2 : η ≤ ρ / 2 := min_le_right _ _
      linarith [dist_triangle z (r₂ : ℂ) (R : ℂ)]))⟩
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖z‖ ≤ ‖z - (r₂ : ℂ)‖ + ‖(r₂ : ℂ)‖ := by
      calc ‖z‖ = ‖(z - (r₂ : ℂ)) + (r₂ : ℂ)‖ := by ring_nf
        _ ≤ ‖z - (r₂ : ℂ)‖ + ‖(r₂ : ℂ)‖ := norm_add_le _ _
    have hr₂_norm : ‖(r₂ : ℂ)‖ = r₂ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₂_pos]
    have h2 : ‖z - (r₂ : ℂ)‖ < η := by simpa [dist_eq_norm] using hz
    have hη1 : η ≤ r_mid - r₂ := min_le_left _ _
    linarith
  have hGF_eq : Set.EqOn G F (Metric.ball (r₂ : ℂ) η) := by
    refine (hG_anal.mono (hball_sub.trans inter_subset_left)).eqOn_of_preconnected_of_frequently_eq
      (hF.mono (hball_sub.trans inter_subset_right)) (convex_ball _ _).isPreconnected
      (Metric.mem_ball_self hη_pos) ?_
    refine frequently_eq_nhdsNE_ofReal_Ioc (max_lt hr₂_pos (sub_lt_self r₂ hη_pos)) fun s hs ↦ ?_
    have hs0 : 0 ≤ s := (le_max_left _ _).trans hs.1.le
    have hsR : s < R := hs.2.trans_lt (hr₂_lt.trans hr₁_lt)
    have hs_res := hbelow s hs0 hsR
    have hcast : G (s : ℂ) = ((∑' k : ℕ, a k * s ^ k : ℝ) : ℂ) := by
      dsimp [G]
      rw [show (fun k : ℕ ↦ (a k : ℂ) * (s : ℂ) ^ k) = fun k : ℕ ↦ ((a k * s ^ k : ℝ) : ℂ) by
        ext k; push_cast; rfl]
      exact (Complex.hasSum_ofReal.mpr hs_res.1.hasSum).tsum_eq
    dsimp [G] at hcast ⊢
    rw [hcast, hs_res.2]
  have hF_ball : DifferentiableOn ℂ F (Metric.ball (r₂ : ℂ) (3 * δ)) :=
    (hF.mono fun z hz ↦ hball (Metric.mem_ball.mpr (by
      rw [Metric.mem_ball] at hz; linarith [dist_triangle z (r₂ : ℂ) (R : ℂ)]))).differentiableOn
  have hderiv_F : ∀ m : ℕ, (m ! : ℂ)⁻¹ * iteratedDeriv m F (r₂ : ℂ) =
      ∑' k : ℕ, ((a k * (k.choose m : ℝ) * r₂ ^ (k - m) : ℝ) : ℂ) := fun m ↦ by
    have hev : F =ᶠ[𝓝 (r₂ : ℂ)] G :=
      Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds _ hη_pos) fun _ hz ↦ (hGF_eq hz).symm
    have hid := iteratedDeriv_tsum_pow_on_ball hr_mid_pos hr_mid_lt hsum_r1 m
      (z := (r₂ : ℂ)) (by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr₂_pos]
        exact hr_mid_gt)
    rw [hev.iteratedDeriv_eq, hid]
    have hsum_m : Summable
        (fun k : ℕ ↦ (a k : ℂ) * (k.descFactorial m : ℂ) * (r₂ : ℂ) ^ (k - m)) := by
      refine Summable.of_norm <| Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
        (summable_descFactorial_mul_pow_of_lt hr_mid_pos hr_mid_lt hsum_r1 m)
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_natCast,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr₂_pos]
      gcongr
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hdiv : (m ! : ℂ)⁻¹ * (k.descFactorial m : ℂ) = (k.choose m : ℂ) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), one_mul]
    push_cast
    calc (m ! : ℂ)⁻¹ * ((a k : ℂ) * (k.descFactorial m : ℂ) * (r₂ : ℂ) ^ (k - m))
        = (a k : ℂ) * ((m ! : ℂ)⁻¹ * (k.descFactorial m : ℂ)) * (r₂ : ℂ) ^ (k - m) := by ring
      _ = (a k : ℂ) * (k.choose m : ℂ) * (r₂ : ℂ) ^ (k - m) := by rw [hdiv]
  refine ⟨r₃, by dsimp [r₃]; linarith, by dsimp [r₃]; linarith, fun s hs0 hsr₃ ↦ ?_⟩
  by_cases hs_lt : s < r₂
  · exact hbelow s hs0 (hs_lt.trans (hr₂_lt.trans hr₁_lt))
  have hs_ge : r₂ ≤ s := le_of_not_gt hs_lt
  have hs_ball : (s : ℂ) ∈ Metric.ball (r₂ : ℂ) (3 * δ) := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs_ge)]
    dsimp [r₃, r₂] at hsr₃ ⊢; linarith
  let y : ℝ := s - r₂
  have hy0 : 0 ≤ y := sub_nonneg.mpr hs_ge
  have hterm_sum : ∀ m : ℕ, Summable (fun k : ℕ ↦ a k * (k.choose m : ℝ) * r₂ ^ (k - m)) :=
    fun m ↦ Summable.of_nonneg_of_le (fun k ↦ by have hk_nn := ha k; positivity) (fun k ↦ by
      have hch : (k.choose m : ℝ) ≤ (k.descFactorial m : ℝ) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
        exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast Nat.factorial_pos m)
      have hr_le : r₂ ^ (k - m) ≤ r_mid ^ (k - m) := pow_le_pow_left₀ hr₂_pos.le hr_mid_gt.le _
      rw [abs_of_nonneg (ha k)]
      have hk_nn := ha k
      gcongr) (summable_descFactorial_mul_pow_of_lt hr_mid_pos hr_mid_lt hsum_r1 m)
  let c : ℕ → ℝ := fun m ↦ y ^ m * ∑' k : ℕ, a k * (k.choose m : ℝ) * r₂ ^ (k - m)
  have hterm : ∀ m : ℕ, (m ! : ℂ)⁻¹ • ((s : ℂ) - (r₂ : ℂ)) ^ m •
      iteratedDeriv m F (r₂ : ℂ) = (c m : ℂ) := fun m ↦ by
    rw [smul_eq_mul, smul_eq_mul, mul_left_comm, hderiv_F m,
      (Complex.hasSum_ofReal.mpr (hterm_sum m).hasSum).tsum_eq]
    dsimp [c, y]; push_cast; rfl
  have hsum_c_c :=
    (Complex.hasSum_taylorSeries_on_ball hF_ball hs_ball).congr_fun fun m ↦ (hterm m).symm
  have hsum_c : Summable c := Complex.summable_ofReal.mp hsum_c_c.summable
  have hFs_eq : F (s : ℂ) = ((∑' m : ℕ, c m : ℝ) : ℂ) :=
    hsum_c_c.tsum_eq.symm.trans (Complex.hasSum_ofReal.mpr hsum_c.hasSum).tsum_eq
  have hc_nn : ∀ m : ℕ, 0 ≤ c m := fun m ↦
    mul_nonneg (pow_nonneg hy0 m) (tsum_nonneg fun k ↦ by have hk_nn := ha k; positivity)
  have htsum_lt : ∑' m : ℕ, ENNReal.ofReal (c m) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hc_nn hsum_c]; exact ENNReal.ofReal_lt_top
  have hcm_eq : ∀ m : ℕ, ENNReal.ofReal (c m) =
      ∑' k : ℕ, ENNReal.ofReal (a k * (k.choose m : ℝ) * y ^ m * r₂ ^ (k - m)) := fun m ↦ by
    dsimp [c]
    rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by have hk_nn := ha k; positivity)
      ((hterm_sum m).mul_left (y ^ m))]
    exact tsum_congr fun k ↦ by ring_nf
  have hbinom : ∀ k : ℕ,
      ∑' m : ℕ, ENNReal.ofReal (a k * (k.choose m : ℝ) * y ^ m * r₂ ^ (k - m)) =
        ENNReal.ofReal (a k * s ^ k) := fun k ↦ by
    have h0 : ∀ m ∉ Finset.range (k + 1), a k * (k.choose m : ℝ) * y ^ m * r₂ ^ (k - m) = 0 :=
      fun m hm ↦ by
        simp only [Finset.mem_range, not_lt] at hm
        simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le hm)]
    have hfin : ∑ m ∈ Finset.range (k + 1),
        a k * (k.choose m : ℝ) * y ^ m * r₂ ^ (k - m) = a k * s ^ k := by
      have hadd := add_pow y r₂ k
      rw [show y + r₂ = s by dsimp [y]; ring] at hadd
      calc ∑ m ∈ Finset.range (k + 1), a k * (k.choose m : ℝ) * y ^ m * r₂ ^ (k - m)
          = a k * ∑ m ∈ Finset.range (k + 1), y ^ m * r₂ ^ (k - m) * (k.choose m : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
        _ = a k * s ^ k := by rw [← hadd]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by have hk_nn := ha k; positivity)
      (summable_of_ne_finset_zero h0), tsum_eq_sum h0, hfin]
  have hcomm : ∑' k : ℕ, ENNReal.ofReal (a k * s ^ k) = ∑' m : ℕ, ENNReal.ofReal (c m) := by
    calc ∑' k : ℕ, ENNReal.ofReal (a k * s ^ k)
        = ∑' k : ℕ, ∑' m : ℕ, ENNReal.ofReal (a k * (k.choose m : ℝ) * y ^ m * r₂ ^ (k - m)) :=
          tsum_congr fun k ↦ (hbinom k).symm
      _ = ∑' m : ℕ, ∑' k : ℕ, ENNReal.ofReal (a k * (k.choose m : ℝ) * y ^ m * r₂ ^ (k - m)) :=
          _root_.tsum_comm
      _ = ∑' m : ℕ, ENNReal.ofReal (c m) := tsum_congr fun m ↦ (hcm_eq m).symm
  have hs_sum := summable_of_tsum_ofReal_lt_top (fun k ↦ mul_nonneg (ha k) (pow_nonneg hs0 k))
    (hcomm ▸ htsum_lt)
  have hs_val : ∑' k : ℕ, a k * s ^ k = ∑' m : ℕ, c m := by
    have h1 := ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (ha k) (pow_nonneg hs0 k)) hs_sum
    rw [hcomm, ← ENNReal.ofReal_tsum_of_nonneg hc_nn hsum_c] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun k ↦ by have hk_nn := ha k; positivity)
      (tsum_nonneg hc_nn)).mp h1
  exact ⟨hs_sum, by rw [hs_val, hFs_eq]⟩

private lemma summable_mul_pow_of_analyticOnNhd_nonneg {a : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) {U : Set ℂ} (hU : IsOpen U)
    (hIco : ∀ r : ℝ, 0 ≤ r → r < 1 → (r : ℂ) ∈ U)
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F U)
    {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ ≤ 1)
    (hconv : ∀ r : ℝ, 0 ≤ r → r < r₀ → Summable (fun k : ℕ ↦ a k * r ^ k))
    (heq : ∀ r : ℝ, 0 ≤ r → r < r₀ → ((∑' k : ℕ, a k * r ^ k : ℝ) : ℂ) = F r) :
    ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun k : ℕ ↦ a k * r ^ k) ∧ ((∑' k : ℕ, a k * r ^ k : ℝ) : ℂ) = F r := by
  let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ r < 1 ∧
    ∀ s : ℝ, 0 ≤ s → s ≤ r →
      Summable (fun k : ℕ ↦ a k * s ^ k) ∧ ((∑' k : ℕ, a k * s ^ k : ℝ) : ℂ) = F s}
  have hhalf : r₀ / 2 ∈ S := ⟨by positivity, by linarith, fun s hs0 hsr ↦
    ⟨hconv s hs0 (by linarith), heq s hs0 (by linarith)⟩⟩
  have hS_ne : S.Nonempty := ⟨r₀ / 2, hhalf⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ h ↦ h.2.1.le⟩
  let R : ℝ := sSup S
  have hR_pos : 0 < R := lt_of_lt_of_le (half_pos hr₀_pos) (le_csSup hS_bdd hhalf)
  have hR_le : R ≤ 1 := csSup_le hS_ne fun _ h ↦ h.2.1.le
  have hR_eq_one : R = 1 := by
    by_contra hne
    have hR_lt : R < 1 := lt_of_le_of_ne hR_le hne
    have hbelow : ∀ r : ℝ, 0 ≤ r → r < R →
        Summable (fun k : ℕ ↦ a k * r ^ k) ∧ ((∑' k : ℕ, a k * r ^ k : ℝ) : ℂ) = F r := by
      intro r hr0 hrR
      obtain ⟨r₁, hr₁_S, hr₁_gt⟩ := exists_lt_of_lt_csSup hS_ne hrR
      exact hr₁_S.2.2 r hr0 hr₁_gt.le
    obtain ⟨r₃, hr₃_gt, hr₃_lt, hr₃_S⟩ :=
      discrete_step_extension ha hU hF hR_pos hR_lt (hIco R hR_pos.le hR_lt) hbelow
    have hle : r₃ ≤ R := le_csSup hS_bdd ⟨by linarith, hr₃_lt, hr₃_S⟩
    linarith
  intro r hr0 hr1
  obtain ⟨r₁, hr₁_S, hr₁_gt⟩ := exists_lt_of_lt_csSup hS_ne (by linarith [hR_eq_one] : r < R)
  exact hr₁_S.2.2 r hr0 hr₁_gt.le

/-- **Discrete Landau–Pringsheim theorem for eventually nonnegative power series**: if $a_k \ge 0$
for all $k \ge n_0$, the series $\sum_{k=0}^\infty a_k r^k$ converges on $[0, r_0)$ ($0 < r_0
\le 1$) and agrees there with a function $F$ analytic on an open neighborhood $U \supseteq [0, 1)$,
then $\sum_{k=0}^\infty a_k r^k$ converges and equals $F(r)$ for every $r \in [0, 1)$. -/
theorem summable_mul_pow_of_analyticOnNhd {a : ℕ → ℝ} {n₀ : ℕ}
    (ha : ∀ k, n₀ ≤ k → 0 ≤ a k) {U : Set ℂ} (hU : IsOpen U)
    (hIco : ∀ r : ℝ, 0 ≤ r → r < 1 → (r : ℂ) ∈ U)
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F U)
    {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ ≤ 1)
    (hconv : ∀ r : ℝ, 0 ≤ r → r < r₀ → Summable (fun k : ℕ ↦ a k * r ^ k))
    (heq : ∀ r : ℝ, 0 ≤ r → r < r₀ → ((∑' k : ℕ, a k * r ^ k : ℝ) : ℂ) = F r)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ a k * r ^ k) ∧ ((∑' k : ℕ, a k * r ^ k : ℝ) : ℂ) = F r := by
  let a' : ℕ → ℝ := fun k ↦ if n₀ ≤ k then a k else 0
  let P : ℂ → ℂ := fun z ↦ ∑ k ∈ Finset.range n₀, (a k : ℂ) * z ^ k
  let F' : ℂ → ℂ := fun z ↦ F z - P z
  have ha' : ∀ k, 0 ≤ a' k := fun k ↦ by dsimp [a']; split_ifs with h; exacts [ha k h, le_rfl]
  have hP_anal : AnalyticOnNhd ℂ P U := by
    have hdiff : Differentiable ℂ P := fun z ↦
      DifferentiableAt.fun_sum fun k _ ↦ ((differentiableAt_id.pow k).const_mul (a k : ℂ))
    exact (hdiff.differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ U)
  have hsplit : ∀ s : ℝ, Summable (fun k : ℕ ↦ a k * s ^ k) ↔
      Summable (fun k : ℕ ↦ a' k * s ^ k) := fun s ↦ by
    rw [← summable_nat_add_iff n₀ (f := fun k ↦ a k * s ^ k),
      ← summable_nat_add_iff n₀ (f := fun k ↦ a' k * s ^ k)]
    refine summable_congr fun k ↦ ?_
    simp [a']
  have hsum_eq : ∀ s : ℝ, Summable (fun k : ℕ ↦ a' k * s ^ k) →
      ((∑' k : ℕ, a k * s ^ k : ℝ) : ℂ) - P s = ((∑' k : ℕ, a' k * s ^ k : ℝ) : ℂ) := by
    intro s hs'
    have hs := (hsplit s).mpr hs'
    have hdiff_sum : (∑' k : ℕ, a k * s ^ k) - (∑' k : ℕ, a' k * s ^ k) =
        ∑ k ∈ Finset.range n₀, a k * s ^ k := by
      rw [← hs.tsum_sub hs']
      have h0 : ∀ k ∉ Finset.range n₀, a k * s ^ k - a' k * s ^ k = 0 := fun k hk ↦ by
        have hk' : n₀ ≤ k := by simpa [Finset.mem_range] using hk
        simp [a', hk']
      rw [tsum_eq_sum h0]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : ¬ n₀ ≤ k := by simpa [Finset.mem_range] using hk
      simp [a', hk']
    have hsub := congrArg ((↑) : ℝ → ℂ) hdiff_sum
    rw [Complex.ofReal_sub, Complex.ofReal_sum] at hsub
    simp only [Complex.ofReal_mul, Complex.ofReal_pow] at hsub
    have hPs : P (s : ℂ) = ∑ k ∈ Finset.range n₀, (a k : ℂ) * (s : ℂ) ^ k := rfl
    rw [← hPs] at hsub
    linear_combination hsub
  have hconv' : ∀ s : ℝ, 0 ≤ s → s < r₀ → Summable (fun k : ℕ ↦ a' k * s ^ k) :=
    fun s hs0 hs1 ↦ (hsplit s).mp (hconv s hs0 hs1)
  have heq' : ∀ s : ℝ, 0 ≤ s → s < r₀ → ((∑' k : ℕ, a' k * s ^ k : ℝ) : ℂ) = F' s :=
    fun s hs0 hs1 ↦ by rw [← hsum_eq s (hconv' s hs0 hs1), heq s hs0 hs1]
  obtain ⟨hr_sum', hr_eq'⟩ := summable_mul_pow_of_analyticOnNhd_nonneg ha' hU hIco
    (hF.sub hP_anal) hr₀_pos hr₀_lt hconv' heq' r hr0 hr1
  refine ⟨(hsplit r).mpr hr_sum', ?_⟩
  have h1 := hsum_eq r hr_sum'
  rw [hr_eq'] at h1
  dsimp [F'] at h1
  linear_combination h1

/-- Arbitrary-radius version of `LaplaceTransform.summable_mul_pow_of_analyticOnNhd` for
power series analytic on a neighborhood of $[0, R)$ ($R > 0$). -/
theorem summable_mul_pow_of_analyticOnNhd_of_pos {a : ℕ → ℝ} {n₀ : ℕ}
    (ha : ∀ k, n₀ ≤ k → 0 ≤ a k) {R : ℝ} (hR : 0 < R)
    {U : Set ℂ} (hU : IsOpen U) (hIco : ∀ r : ℝ, 0 ≤ r → r < R → (r : ℂ) ∈ U)
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F U)
    {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ ≤ R)
    (hconv : ∀ r : ℝ, 0 ≤ r → r < r₀ → Summable (fun k : ℕ ↦ a k * r ^ k))
    (heq : ∀ r : ℝ, 0 ≤ r → r < r₀ → ((∑' k : ℕ, a k * r ^ k : ℝ) : ℂ) = F r)
    {r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R) :
    Summable (fun k : ℕ ↦ a k * r ^ k) ∧ ((∑' k : ℕ, a k * r ^ k : ℝ) : ℂ) = F r := by
  let b : ℕ → ℝ := fun k ↦ a k * R ^ k
  let U' : Set ℂ := (fun z : ℂ ↦ (R : ℂ) * z) ⁻¹' U
  let F' : ℂ → ℂ := fun z ↦ F ((R : ℂ) * z)
  have hb : ∀ k, n₀ ≤ k → 0 ≤ b k := fun k hk ↦ mul_nonneg (ha k hk) (pow_nonneg hR.le k)
  have hU' : IsOpen U' := hU.preimage (continuous_const.mul continuous_id)
  have hIco' : ∀ s : ℝ, 0 ≤ s → s < 1 → (s : ℂ) ∈ U' := fun s hs0 hs1 ↦ by
    change (R : ℂ) * (s : ℂ) ∈ U
    rw [← Complex.ofReal_mul]
    exact hIco (R * s) (mul_nonneg hR.le hs0) (mul_lt_of_lt_one_right hR hs1)
  have hF' : AnalyticOnNhd ℂ F' U' := fun z hz ↦
    AnalyticAt.comp (hF ((R : ℂ) * z) hz) (analyticAt_const.mul analyticAt_id)
  have hterm : ∀ s : ℝ, ∀ k : ℕ, b k * s ^ k = a k * (R * s) ^ k := fun s k ↦ by
    dsimp [b]; rw [mul_pow]; ring
  have hconv' : ∀ s : ℝ, 0 ≤ s → s < r₀ / R → Summable (fun k : ℕ ↦ b k * s ^ k) :=
    fun s hs0 hs1 ↦ by
      simp_rw [hterm]
      exact hconv (R * s) (mul_nonneg hR.le hs0) ((lt_div_iff₀' hR).mp hs1)
  have heq' : ∀ s : ℝ, 0 ≤ s → s < r₀ / R →
      ((∑' k : ℕ, b k * s ^ k : ℝ) : ℂ) = F' s := fun s hs0 hs1 ↦ by
    simp_rw [hterm]
    simpa [F', Complex.ofReal_mul] using
      heq (R * s) (mul_nonneg hR.le hs0) ((lt_div_iff₀' hR).mp hs1)
  obtain ⟨hsum', heq_s'⟩ := summable_mul_pow_of_analyticOnNhd hb hU' hIco' hF'
    (div_pos hr₀_pos hR) ((div_le_one hR).mpr hr₀_lt) hconv' heq'
    (r := r / R) (div_nonneg hr0 hR.le) ((div_lt_one hR).mpr hrR)
  have hR_ne : R ≠ 0 := hR.ne'
  have hterm_r : (fun k : ℕ ↦ b k * (r / R) ^ k) = fun k : ℕ ↦ a k * r ^ k := by
    ext k; rw [hterm, mul_div_cancel₀ _ hR_ne]
  rw [hterm_r] at hsum' heq_s'
  exact ⟨hsum', by simpa [F', Complex.ofReal_div,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR_ne)] using heq_s'⟩

/-- If $F$ is analytic on the full open unit disc $D(0, 1) \subseteq U$ and agrees on $[0, r_0)$
($0 < r_0 \le 1$) with an eventually nonnegative power series $\sum_{k=0}^\infty a_k r^k$, then
the series converges absolutely on $D(0, 1)$ and $\sum_{k=0}^\infty a_k z^k = F(z)$ for all
$z \in \mathbb{C}$ with $\|z\| < 1$. -/
theorem tsum_mul_cpow_eq_of_analyticOnNhd {a : ℕ → ℝ} {n₀ : ℕ}
    (ha : ∀ k, n₀ ≤ k → 0 ≤ a k) {U : Set ℂ} (hU : IsOpen U)
    (hball : Metric.ball (0 : ℂ) 1 ⊆ U) {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F U)
    {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ ≤ 1)
    (hconv : ∀ r : ℝ, 0 ≤ r → r < r₀ → Summable (fun k : ℕ ↦ a k * r ^ k))
    (heq : ∀ r : ℝ, 0 ≤ r → r < r₀ → ((∑' k : ℕ, a k * r ^ k : ℝ) : ℂ) = F r)
    {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ ↦ (a k : ℂ) * z ^ k) ∧ (∑' k : ℕ, (a k : ℂ) * z ^ k) = F z := by
  have hIco : ∀ r : ℝ, 0 ≤ r → r < 1 → (r : ℂ) ∈ U := fun r hr0 hr1 ↦ hball (by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
    exact hr1)
  have hreal : ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun k : ℕ ↦ a k * r ^ k) ∧ ((∑' k : ℕ, a k * r ^ k : ℝ) : ℂ) = F r :=
    fun r hr0 hr1 ↦ summable_mul_pow_of_analyticOnNhd ha hU hIco hF hr₀_pos hr₀_lt hconv heq hr0 hr1
  have hnorm_sum : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun k : ℕ ↦ |a k| * r ^ k) := by
    intro r hr0 hr1
    rw [← summable_nat_add_iff n₀ (f := fun k ↦ |a k| * r ^ k)]
    have hsum_tail := (hreal r hr0 hr1).1
    rw [← summable_nat_add_iff n₀ (f := fun k ↦ a k * r ^ k)] at hsum_tail
    refine hsum_tail.congr fun k ↦ ?_
    rw [abs_of_nonneg (ha (k + n₀) (Nat.le_add_left n₀ k))]
  have hsum_z : Summable (fun k : ℕ ↦ (a k : ℂ) * z ^ k) :=
    Summable.of_norm <| (hnorm_sum ‖z‖ (norm_nonneg z) hz).congr fun k ↦ by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨hsum_z, ?_⟩
  let r_mid : ℝ := (1 + ‖z‖) / 2
  let r₁ : ℝ := (1 + r_mid) / 2
  have hr_mid_gt : ‖z‖ < r_mid := by dsimp [r_mid]; linarith
  have hr_mid_pos : 0 < r_mid := lt_of_le_of_lt (norm_nonneg z) hr_mid_gt
  have hr_mid_lt1 : r_mid < 1 := by dsimp [r_mid]; linarith
  have hr₁_gt : r_mid < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt1 : r₁ < 1 := by dsimp [r₁]; linarith
  have hr₁_pos : 0 < r₁ := hr_mid_pos.trans hr₁_gt
  let G : ℂ → ℂ := fun w ↦ ∑' k : ℕ, (a k : ℂ) * w ^ k
  have hG_anal := analyticOnNhd_tsum_pow_on_ball hr_mid_pos hr₁_gt (hnorm_sum r₁ hr₁_pos.le hr₁_lt1)
  have hball_sub : Metric.ball (0 : ℂ) r_mid ⊆ U :=
    (Metric.ball_subset_ball hr_mid_lt1.le).trans hball
  let w₀ : ℝ := r_mid / 2
  have hw₀_ball : (w₀ : ℂ) ∈ Metric.ball (0 : ℂ) r_mid := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hr_mid_pos)]
    linarith
  have hfreq : ∃ᶠ w in 𝓝[≠] (w₀ : ℂ), G w = F w := by
    refine frequently_eq_nhdsNE_ofReal_Ioo (a := 0) (b := r_mid) (fun r hr ↦ ?_)
      ⟨half_pos hr_mid_pos, by dsimp [w₀]; linarith⟩
    have hcast : G (r : ℂ) = ((∑' k : ℕ, a k * r ^ k : ℝ) : ℂ) := by
      dsimp [G]
      rw [show (fun k : ℕ ↦ (a k : ℂ) * (r : ℂ) ^ k) = fun k : ℕ ↦ ((a k * r ^ k : ℝ) : ℂ) by
        ext k; push_cast; rfl]
      exact (Complex.hasSum_ofReal.mpr ((hreal r hr.1.le (hr.2.trans hr_mid_lt1)).1.hasSum)).tsum_eq
    rw [hcast, (hreal r hr.1.le (hr.2.trans hr_mid_lt1)).2]
  have hGF := hG_anal.eqOn_of_preconnected_of_frequently_eq (hF.mono hball_sub)
    (convex_ball (0 : ℂ) r_mid).isPreconnected hw₀_ball hfreq
  exact hGF (by simpa [Metric.mem_ball, dist_zero_right] using hr_mid_gt)

end DiscreteLandauPringsheim

end LaplaceTransform
