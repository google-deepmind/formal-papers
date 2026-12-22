module

public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.ZetaValues

/-!
# Complex Dilogarithm and the Bloch–Wigner Function

This module develops the analytic theory of the principal complex dilogarithm
`TauCeti.Polylog.polylog 2` and the real-valued Bloch–Wigner dilogarithm
`TauCeti.Polylog.blochWigner`:
* closed-disk power series $\mathrm{Li}_2(z) = \sum_{n=0}^{\infty} z^{n+1}/(n+1)^2$ for
  $\|z\| \le 1$, Basel values at $\pm 1$, Catalan's constant at $i$, continuity on the closed unit
  disk, and the sharp tail bound $\|z\|^{N+1}/N$;
* holomorphy and derivative $\mathrm{Li}_2'(z) = -\log(1 - z)/z$ on
  $\{z \in \mathbb{C} : 1 - z \in \mathbb{C} \setminus (-\infty, 0]\}$, $\mathrm{Li}_2'(0) = 1$,
  $z\,\mathrm{Li}_2'(z) = -\log(1 - z)$, and Schwarz reflection;
* Euler's inversion and reflection identities, the branch-cut imaginary part $-\pi\log x$ on
  $(1, \infty)$, and additive monodromy characterization on open preconnected subdomains of the
  doubly slit plane;
* the Bloch–Wigner dilogarithm $D(z) = \mathrm{Im}\,\mathrm{Li}_2(z) + \arg(1 - z)\log\|z\|$,
  real-line vanishing, conjugation/inversion/reflection antisymmetries, Catalan-constant sign
  witnesses $D(i) > 0 > D(-i)$, global continuity on $\mathbb{C}$, and global cut-free
  real-differentiability on $\mathbb{C} \setminus \{0, 1\}$.

## Main declarations

* `TauCeti.Polylog.polylog_two_eq_integral`, `TauCeti.Polylog.hasSum_polylog_two`,
  `TauCeti.Polylog.polylog_two_one`, `TauCeti.Polylog.polylog_two_neg_one`,
  `TauCeti.Polylog.polylog_two_I_im`, `TauCeti.Polylog.continuousOn_polylog_two_closedBall`,
  `TauCeti.Polylog.norm_polylog_two_sub_sum_le`
* `TauCeti.Polylog.hasDerivAt_polylog_two`, `TauCeti.Polylog.hasDerivAt_polylog_two_zero`,
  `TauCeti.Polylog.mul_deriv_polylog_two`, `TauCeti.Polylog.continuousOn_polylog_two_slit`,
  `TauCeti.Polylog.polylog_two_conj`
* `TauCeti.Polylog.polylog_two_add_polylog_two_inv`,
  `TauCeti.Polylog.polylog_two_add_polylog_two_one_sub`,
  `TauCeti.Polylog.im_polylog_two_ofReal_of_one_lt`,
  `TauCeti.Polylog.exists_eq_polylog_two_sub_mul_log_add_const`
* `TauCeti.Polylog.blochWigner`, `TauCeti.Polylog.blochWigner_def`,
  `TauCeti.Polylog.blochWigner_zero`, `TauCeti.Polylog.blochWigner_one`,
  `TauCeti.Polylog.blochWigner_ofReal`, `TauCeti.Polylog.blochWigner_conj`,
  `TauCeti.Polylog.blochWigner_inv`, `TauCeti.Polylog.blochWigner_one_sub`,
  `TauCeti.Polylog.blochWigner_I`, `TauCeti.Polylog.blochWigner_I_pos`,
  `TauCeti.Polylog.blochWigner_neg_I_neg`, `TauCeti.Polylog.continuous_blochWigner`,
  `TauCeti.Polylog.hasDerivAt_blochWigner_comp`
-/

@[expose] public section

namespace TauCeti.Polylog

open Complex Filter MeasureTheory Set
open scoped Real Topology

/-! ### Integral Representation, Closed-Disk Power Series, and Special Values -/

section IntegralAndSeries

/-- Integral representation of the principal complex dilogarithm:
$\mathrm{Li}_2(z) = \int_0^1 \frac{-\log(1 - t z)}{t}\,dt$. -/
theorem polylog_two_eq_integral (z : ℂ) :
    polylog 2 z = ∫ t : ℝ in (0 : ℝ)..1, (-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ) := by
  simpa using polylog_nat_add_two 0 z

private lemma hasSum_one_div_add_one_sq :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℝ) ^ 2)) (Real.pi ^ 2 / 6) := by
  simpa using (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr hasSum_zeta_two

private lemma integral_Ioc_pow_unit (n : ℕ) :
    ∫ t : ℝ in Set.Ioc (0 : ℝ) 1, t ^ n = (1 : ℝ) / (n + 1 : ℝ) := by
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_pow]; simp

private lemma integral_Ioc_ofReal_pow_unit (n : ℕ) :
    ∫ t : ℝ in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ n = (1 : ℂ) / (n + 1 : ℂ) := by
  have h := Complex.ofRealCLM.integral_comp_comm (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
    (φ := fun t : ℝ ↦ t ^ n) (continuous_pow n).integrableOn_Ioc
  simpa [integral_Ioc_pow_unit] using h

private lemma integrable_polylog_two_term (z : ℂ) (n : ℕ) :
    Integrable (fun t : ℝ ↦ (t : ℂ) ^ n * (z ^ (n + 1) / (n + 1 : ℂ)))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
  ((Complex.continuous_ofReal.pow n).mul continuous_const).integrableOn_Ioc

private lemma integral_norm_polylog_two_term (z : ℂ) (n : ℕ) :
    ∫ t : ℝ in Set.Ioc (0 : ℝ) 1, ‖(t : ℂ) ^ n * (z ^ (n + 1) / (n + 1 : ℂ))‖ =
      ‖z‖ ^ (n + 1) / ((n + 1 : ℝ) ^ 2) := by
  have hnorm : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖(t : ℂ) ^ n * (z ^ (n + 1) / (n + 1 : ℂ))‖ =
        t ^ n * (‖z‖ ^ (n + 1) / (n + 1 : ℝ)) := by
    intro t ht
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg ht.1.le, norm_div, norm_pow]
    congr 2; rw [← Nat.cast_add_one (R := ℂ), Complex.norm_natCast, Nat.cast_add_one]
  rw [setIntegral_congr_fun measurableSet_Ioc hnorm, integral_mul_const, integral_Ioc_pow_unit]
  rw [one_div_mul_eq_div, div_div, sq]

private lemma summable_norm_polylog_two_term {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable (fun n : ℕ ↦ ‖z‖ ^ (n + 1) / ((n + 1 : ℝ) ^ 2)) :=
  hasSum_one_div_add_one_sq.summable.of_nonneg_of_le (fun _ ↦ by positivity) fun _ ↦
    div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg z) hz) (by positivity)

private lemma ae_polylog_two_integrand_eq_tsum {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      (-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ) =
        ∑' n : ℕ, (t : ℂ) ^ n * (z ^ (n + 1) / (n + 1 : ℂ)) := by
  have hIoo : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), t ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hne : ∀ᵐ t : ℝ ∂(volume : Measure ℝ), t ≠ 1 := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with t ht hmem
    exact ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
  filter_upwards [hIoo] with t ht
  have htz : ‖(t : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_of_nonneg ht.1.le]
    calc t * ‖z‖ ≤ t * 1 := mul_le_mul_of_nonneg_left hz ht.1.le
      _ < 1 := by linarith [ht.2]
  have hsum : HasSum (fun n : ℕ ↦ ((t : ℂ) * z) ^ (n + 1) / (n + 1 : ℂ) / (t : ℂ))
      ((-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ)) := by
    simpa [polylog_one] using (hasSum_polylog_one htz).div_const (t : ℂ)
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
  have hcongr : (fun n : ℕ ↦ ((t : ℂ) * z) ^ (n + 1) / (n + 1 : ℂ) / (t : ℂ)) =
      fun n : ℕ ↦ (t : ℂ) ^ n * (z ^ (n + 1) / (n + 1 : ℂ)) := by
    funext n; rw [mul_pow, pow_succ]; field_simp [ht0]
  rw [hcongr] at hsum
  exact hsum.tsum_eq.symm

/-- On the closed unit disk $\|z\| \le 1$, the principal complex dilogarithm equals its power
series $\sum_{n=0}^{\infty} \frac{z^{n+1}}{(n+1)^2}$. -/
theorem hasSum_polylog_two {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun n : ℕ ↦ z ^ (n + 1) / ((n + 1 : ℂ) ^ 2)) (polylog 2 z) := by
  have hsum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm
    (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
    (F := fun (n : ℕ) (t : ℝ) ↦ (t : ℂ) ^ n * (z ^ (n + 1) / (n + 1 : ℂ)))
    (integrable_polylog_two_term z)
    (by simpa only [integral_norm_polylog_two_term] using summable_norm_polylog_two_term hz)
  have hterm : (fun n : ℕ ↦
      ∫ t : ℝ in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ n * (z ^ (n + 1) / (n + 1 : ℂ))) =
      fun n : ℕ ↦ z ^ (n + 1) / ((n + 1 : ℂ) ^ 2) := by
    funext n
    rw [integral_mul_const, integral_Ioc_ofReal_pow_unit, one_div_mul_eq_div, div_div, sq]
  have hint : ∫ t : ℝ in Set.Ioc (0 : ℝ) 1,
      ∑' n : ℕ, (t : ℂ) ^ n * (z ^ (n + 1) / (n + 1 : ℂ)) = polylog 2 z := by
    rw [polylog_two_eq_integral, intervalIntegral.integral_of_le zero_le_one]
    exact integral_congr_ae ((ae_polylog_two_integrand_eq_tsum hz).mono fun _ h ↦ h.symm)
  rwa [hterm, hint] at hsum_int

private lemma integrable_polylog_two_one :
    Integrable (fun t : ℝ ↦ (-Complex.log (1 - (t : ℂ))) / (t : ℂ))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (-Complex.log (1 - (t : ℂ))) / (t : ℂ))
      (Set.Ioo (0 : ℝ) 1) := by
    refine ContinuousOn.div (ContinuousOn.neg fun t ht ↦ ?_) Complex.continuous_ofReal.continuousOn
      (fun t ht ↦ Complex.ofReal_ne_zero.mpr ht.1.ne')
    have hmem : 1 - (t : ℂ) ∈ Complex.slitPlane :=
      Or.inl (by simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]; linarith [ht.2])
    exact (ContinuousAt.comp (g := Complex.log) (f := fun s : ℝ ↦ 1 - (s : ℂ))
      (Complex.differentiableAt_log hmem).continuousAt (by fun_prop)).continuousWithinAt
  refine ⟨by rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
             exact hcont.aestronglyMeasurable measurableSet_Ioo, ?_⟩
  rw [HasFiniteIntegral]
  have hle : ∫⁻ t : ℝ in Set.Ioc (0 : ℝ) 1, ‖(-Complex.log (1 - (t : ℂ))) / (t : ℂ)‖ₑ ≤
      ∑' n : ℕ, ENNReal.ofReal ((1 : ℝ) / ((n + 1 : ℝ) ^ 2)) := by
    calc ∫⁻ t : ℝ in Set.Ioc (0 : ℝ) 1, ‖(-Complex.log (1 - (t : ℂ))) / (t : ℂ)‖ₑ
        = ∫⁻ t : ℝ in Set.Ioc (0 : ℝ) 1,
            ‖∑' n : ℕ, (t : ℂ) ^ n * ((1 : ℂ) ^ (n + 1) / (n + 1 : ℂ))‖ₑ :=
          lintegral_congr_ae ((ae_polylog_two_integrand_eq_tsum (z := 1) (by simp)).mono
            fun _ ht ↦ by simpa using congrArg eNorm ht)
      _ ≤ ∑' n : ℕ, ∫⁻ t : ℝ in Set.Ioc (0 : ℝ) 1,
            ‖(t : ℂ) ^ n * ((1 : ℂ) ^ (n + 1) / (n + 1 : ℂ))‖ₑ :=
          (lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm).trans_eq
            (lintegral_tsum fun n ↦ (integrable_polylog_two_term 1 n).1.eNorm)
      _ = ∑' n : ℕ, ENNReal.ofReal ((1 : ℝ) / ((n + 1 : ℝ) ^ 2)) := by
          congr 1; funext n
          rw [← ofReal_integral_norm_eq_lintegral_eNorm (integrable_polylog_two_term 1 n),
            integral_norm_polylog_two_term]; simp
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
    hasSum_one_div_add_one_sq.summable] at hle
  exact hle.trans_lt ENNReal.ofReal_lt_top

/-- Basel evaluation of the complex dilogarithm: $\mathrm{Li}_2(1) = \pi^2 / 6$. -/
theorem polylog_two_one : polylog 2 1 = (Real.pi ^ 2 / 6 : ℂ) := by
  have h1 : HasSum (fun n : ℕ ↦ (1 : ℂ) / ((n + 1 : ℂ) ^ 2)) (polylog 2 1) := by
    simpa using hasSum_polylog_two (z := 1) (by simp)
  have h2 : HasSum (fun n : ℕ ↦ (1 : ℂ) / ((n + 1 : ℂ) ^ 2)) (Real.pi ^ 2 / 6 : ℂ) := by
    simpa using Complex.ofRealCLM.hasSum hasSum_one_div_add_one_sq
  exact h1.unique h2

/-- Alternating Basel evaluation of the complex dilogarithm: $\mathrm{Li}_2(-1) = -\pi^2 / 12$. -/
theorem polylog_two_neg_one : polylog 2 (-1) = -(Real.pi ^ 2 / 12 : ℂ) := by
  let a : ℕ → ℂ := fun n ↦
    (-1 : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ 2) + (1 : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ 2)
  have hadd : HasSum a (polylog 2 (-1) + polylog 2 1) :=
    (hasSum_polylog_two (z := -1) (by simp)).add (hasSum_polylog_two (z := 1) (by simp))
  have heven : HasSum (fun k : ℕ ↦ a (2 * k)) 0 := by
    have h0 : (fun k : ℕ ↦ a (2 * k)) = fun _ ↦ 0 := by
      funext k; dsimp only [a]
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_pow]; ring
    rw [h0]; exact hasSum_zero
  have hodd : HasSum (fun k : ℕ ↦ a (2 * k + 1)) ((1 / 2 : ℂ) * (Real.pi ^ 2 / 6 : ℂ)) := by
    have hbase : HasSum (fun k : ℕ ↦ (1 / 2 : ℂ) * ((1 : ℂ) / ((k + 1 : ℂ) ^ 2)))
        ((1 / 2 : ℂ) * (Real.pi ^ 2 / 6 : ℂ)) := by
      have h : HasSum (fun k : ℕ ↦ (1 : ℂ) / ((k + 1 : ℂ) ^ 2)) (Real.pi ^ 2 / 6 : ℂ) := by
        simpa using Complex.ofRealCLM.hasSum hasSum_one_div_add_one_sq
      exact h.mul_left (1 / 2 : ℂ)
    refine hbase.congr_fun fun k ↦ ?_
    dsimp only [a]
    have hpow : (-1 : ℂ) ^ (2 * k + 1 + 1) = 1 := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul, neg_one_sq, one_pow]
    have hden : ((2 * k + 1 : ℕ) + 1 : ℂ) = 2 * (k + 1 : ℂ) := by push_cast; ring
    have hk : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    rw [hpow, one_pow, hden]; field_simp [hk]; ring
  have heq : polylog 2 (-1) + polylog 2 1 = 0 + (1 / 2 : ℂ) * (Real.pi ^ 2 / 6 : ℂ) :=
    hadd.unique (heven.even_add_odd hodd)
  rw [polylog_two_one, zero_add] at heq
  linear_combination heq

/-- The imaginary part of $\mathrm{Li}_2(i)$ equals Catalan's constant
$\sum_{n=0}^{\infty} \frac{(-1)^n}{(2n + 1)^2}$. -/
theorem polylog_two_I_im :
    (polylog 2 Complex.I).im = ∑' n : ℕ, (-1 : ℝ) ^ n / ((2 * n + 1 : ℝ) ^ 2) := by
  let a : ℕ → ℝ := fun n ↦ (Complex.I ^ (n + 1) / ((n + 1 : ℂ) ^ 2)).im
  have him : HasSum a (polylog 2 Complex.I).im :=
    Complex.imCLM.hasSum (hasSum_polylog_two (z := Complex.I) (by simp))
  have heven_eq : ∀ k : ℕ, a (2 * k) = (-1 : ℝ) ^ k / ((2 * k + 1 : ℝ) ^ 2) := by
    intro k; dsimp only [a]
    have hpow : Complex.I ^ (2 * k + 1) = (((-1 : ℝ) ^ k : ℝ) : ℂ) * Complex.I := by
      rw [pow_succ, pow_mul, Complex.I_sq]; push_cast; rfl
    have hcast : ((((-1 : ℝ) ^ k : ℝ) : ℂ) * Complex.I / (((2 * k : ℕ) + 1 : ℂ) ^ 2)) =
        (((-1 : ℝ) ^ k / ((2 * k + 1 : ℝ) ^ 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hpow, hcast, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]; ring
  have hodd_zero : ∀ k : ℕ, a (2 * k + 1) = 0 := by
    intro k; dsimp only [a]
    have hpow : Complex.I ^ (2 * k + 1 + 1) = ((-1 : ℝ) ^ (k + 1) : ℂ) := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul, Complex.I_sq]; push_cast; rfl
    have hcast : (((-1 : ℝ) ^ (k + 1) : ℂ) / (((2 * k + 1 : ℕ) + 1 : ℂ) ^ 2)) =
        (((-1 : ℝ) ^ (k + 1) / (((2 * k + 1 : ℕ) + 1 : ℝ) ^ 2) : ℝ) : ℂ) := by push_cast; rfl
    rw [hpow, hcast, Complex.ofReal_im]
  have hs_even : Summable (fun k : ℕ ↦ a (2 * k)) :=
    him.summable.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have hcomb : HasSum a ((∑' k : ℕ, a (2 * k)) + 0) :=
    hs_even.hasSum.even_add_odd (by simpa only [hodd_zero] using hasSum_zero)
  have heq := him.unique hcomb
  simpa only [add_zero, heven_eq] using heq

/-- The principal complex dilogarithm is continuous on the closed unit disk $\|z\| \le 1$. -/
theorem continuousOn_polylog_two_closedBall :
    ContinuousOn (polylog 2) (Metric.closedBall 0 1) := by
  have hcont : ContinuousOn (fun z : ℂ ↦ ∑' n : ℕ, z ^ (n + 1) / ((n + 1 : ℂ) ^ 2))
      (Metric.closedBall 0 1) := by
    refine continuousOn_tsum (fun n ↦ ((continuous_pow (n + 1)).div_const _).continuousOn)
      hasSum_one_div_add_one_sq.summable fun n z hz ↦ ?_
    have hz' : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    rw [norm_div, norm_pow, norm_pow, ← Nat.cast_add_one (R := ℂ), Complex.norm_natCast,
      Nat.cast_add_one]
    exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg z) hz') (by positivity)
  refine hcont.congr fun z hz ↦ ?_
  have hz' : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  exact (hasSum_polylog_two hz').tsum_eq.symm

private lemma hasSum_inv_sub_inv_succ {N : ℕ} (hN : 1 ≤ N) :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k + N : ℕ) : ℝ) - (1 : ℝ) / ((k + 1 + N : ℕ) : ℝ))
      (1 / (N : ℝ)) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ ?_) _).mpr ?_
  · exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega)))
  · have hsum : ∀ M : ℕ,
        ∑ k ∈ Finset.range M,
          ((1 : ℝ) / ((k + N : ℕ) : ℝ) - (1 : ℝ) / ((k + 1 + N : ℕ) : ℝ)) =
          1 / (N : ℝ) - 1 / ((M + N : ℕ) : ℝ) := by
      intro M; induction M with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    simp_rw [hsum]
    have hzero : Tendsto (fun M : ℕ ↦ (1 : ℝ) / ((M + N : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N))
    simpa only [sub_zero] using tendsto_const_nhds.sub hzero

/-- Sharp partial-sum tail bound for the complex dilogarithm on the closed unit disk:
for $\|z\| \le 1$ and $N \ge 1$,
$\left\|\mathrm{Li}_2(z) - \sum_{k=0}^{N-1} \frac{z^{k+1}}{(k+1)^2}\right\| \le
\frac{\|z\|^{N+1}}{N}$. -/
theorem norm_polylog_two_sub_sum_le {z : ℂ} (hz : ‖z‖ ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    ‖polylog 2 z - ∑ k ∈ Finset.range N, z ^ (k + 1) / ((k + 1 : ℂ) ^ 2)‖ ≤
      ‖z‖ ^ (N + 1) / (N : ℝ) := by
  have hs := (hasSum_polylog_two hz).summable
  have hsplit : ∑ k ∈ Finset.range N, z ^ (k + 1) / ((k + 1 : ℂ) ^ 2) +
      ∑' k : ℕ, z ^ (k + N + 1) / (((k + N : ℕ) + 1 : ℂ) ^ 2) = polylog 2 z := by
    rw [← (hasSum_polylog_two hz).tsum_eq]
    simpa only [Nat.cast_add, add_assoc] using hs.sum_add_tsum_nat_add N
  rw [show polylog 2 z - ∑ k ∈ Finset.range N, z ^ (k + 1) / ((k + 1 : ℂ) ^ 2) =
      ∑' k : ℕ, z ^ (k + N + 1) / (((k + N : ℕ) + 1 : ℂ) ^ 2) by
    linear_combination -hsplit]
  have hs_norm : Summable (fun k : ℕ ↦ ‖z ^ (k + N + 1) / (((k + N : ℕ) + 1 : ℂ) ^ 2)‖) := by
    refine ((summable_nat_add_iff N).mpr (summable_norm_polylog_two_term hz)).congr fun k ↦ ?_
    rw [norm_div, norm_pow, norm_pow, ← Nat.cast_add_one (R := ℂ), Complex.norm_natCast]
    push_cast; ring_nf
  have hmaj : HasSum (fun k : ℕ ↦
      ‖z‖ ^ (N + 1) * ((1 : ℝ) / ((k + N : ℕ) : ℝ) - (1 : ℝ) / ((k + 1 + N : ℕ) : ℝ)))
      (‖z‖ ^ (N + 1) / (N : ℝ)) := by
    simpa only [mul_one_div] using (hasSum_inv_sub_inv_succ hN).mul_left (‖z‖ ^ (N + 1))
  refine (norm_tsum_le_tsum_norm hs_norm).trans ?_
  rw [← hmaj.tsum_eq]
  refine hs_norm.tsum_le_tsum (fun k ↦ ?_) hmaj.summable
  rw [norm_div, norm_pow, norm_pow, ← Nat.cast_add_one (R := ℂ), Complex.norm_natCast,
    Nat.cast_add_one, ← mul_one_div]
  have hpow : ‖z‖ ^ (k + N + 1) ≤ ‖z‖ ^ (N + 1) := by
    calc ‖z‖ ^ (k + N + 1) = ‖z‖ ^ (N + 1) * ‖z‖ ^ k := by rw [← pow_add]; congr 1; omega
      _ ≤ ‖z‖ ^ (N + 1) * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hz) (pow_nonneg (norm_nonneg z) _)
      _ = ‖z‖ ^ (N + 1) := mul_one _
  have hkn_pos : (0 : ℝ) < ((k + N : ℕ) : ℝ) := by positivity
  have hkn1_pos : (0 : ℝ) < ((k + N : ℕ) + 1 : ℝ) := by positivity
  have hinv_le : (1 : ℝ) / (((k + N : ℕ) + 1 : ℝ) ^ 2) ≤
      (1 : ℝ) / ((k + N : ℕ) : ℝ) - (1 : ℝ) / ((k + 1 + N : ℕ) : ℝ) := by
    have hdiff : (1 : ℝ) / ((k + N : ℕ) : ℝ) - (1 : ℝ) / ((k + 1 + N : ℕ) : ℝ) =
        1 / (((k + N : ℕ) : ℝ) * ((k + N : ℕ) + 1 : ℝ)) := by
      rw [show ((k + 1 + N : ℕ) : ℝ) = ((k + N : ℕ) : ℝ) + 1 by push_cast; ring]
      field_simp [hkn_pos.ne', hkn1_pos.ne']; ring
    rw [hdiff]
    exact one_div_le_one_div_of_le (mul_pos hkn_pos hkn1_pos) (by nlinarith)
  exact mul_le_mul hpow hinv_le (by positivity) (pow_nonneg (norm_nonneg z) _)

end IntegralAndSeries

/-! ### Holomorphy, Complex Derivative, and Conjugation Symmetry -/

section DerivativeAndConjugation

private lemma one_sub_mul_mem_slitPlane {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - (t : ℂ) * z ∈ Complex.slitPlane := by
  have h := StarConvex.add_smul_mem starConvex_one_slitPlane
    (show 1 + (-z) ∈ Complex.slitPlane by simpa [sub_eq_add_neg] using hz) ht0 ht1
  simpa [sub_eq_add_neg, Complex.real_smul] using h

private lemma exists_ball_slitPlane_bound {z₀ : ℂ} (hz₀ : 1 - z₀ ∈ Complex.slitPlane) :
    ∃ r > 0, ∃ C : ℝ, 0 ≤ C ∧
      ∀ z ∈ Metric.ball z₀ r, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        1 - (t : ℂ) * z ∈ Complex.slitPlane ∧ ‖(1 - (t : ℂ) * z)⁻¹‖ ≤ C := by
  have hopen : IsOpen {p : ℂ × ℝ | 1 - (p.2 : ℂ) * p.1 ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage
      (continuous_const.sub ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst))
  have hsub : {z₀} ×ˢ Set.Icc (0 : ℝ) 1 ⊆
      {p : ℂ × ℝ | 1 - (p.2 : ℂ) * p.1 ∈ Complex.slitPlane} := by
    rintro ⟨z, t⟩ ⟨rfl, ht⟩; exact one_sub_mul_mem_slitPlane hz₀ ht.1 ht.2
  obtain ⟨u, v, hu_open, _, hzu, hIccv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hopen hsub
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hu_open z₀ (hzu rfl)
  have hcb_sub : Metric.closedBall z₀ (r / 2) ×ˢ Set.Icc (0 : ℝ) 1 ⊆
      {p : ℂ × ℝ | 1 - (p.2 : ℂ) * p.1 ∈ Complex.slitPlane} := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    exact huv ⟨hball (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt
      (half_lt_self hr_pos))), hIccv ht⟩
  have hcont : ContinuousOn (fun p : ℂ × ℝ ↦ ‖(1 - (p.2 : ℂ) * p.1)⁻¹‖)
      (Metric.closedBall z₀ (r / 2) ×ˢ Set.Icc (0 : ℝ) 1) :=
    ContinuousOn.norm (ContinuousOn.inv₀ (continuous_const.sub
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst)).continuousOn
      fun _ hp ↦ Complex.slitPlane_ne_zero (hcb_sub hp))
  have hcomp : IsCompact (Metric.closedBall z₀ (r / 2) ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_closedBall z₀ (r / 2)).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont
  refine ⟨r / 2, half_pos hr_pos, max C 0, le_max_right _ _, fun z hz t ht ↦ ?_⟩
  have hmem : (z, t) ∈ Metric.closedBall z₀ (r / 2) ×ˢ Set.Icc (0 : ℝ) 1 :=
    ⟨Metric.ball_subset_closedBall hz, ht⟩
  refine ⟨hcb_sub hmem, ?_⟩
  have hb := hC (z, t) hmem
  rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
  exact hb.trans (le_max_left _ _)

private lemma intervalIntegrable_neg_log_div {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) :
    IntervalIntegrable (fun t : ℝ ↦ (-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ)) volume 0 1 := by
  obtain ⟨r, hr, C, _, hbound⟩ := exists_ball_slitPlane_bound hz
  have hcont : ContinuousOn (fun t : ℝ ↦ (-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ))
      (Set.Ioc (0 : ℝ) 1) := by
    refine ContinuousOn.div (ContinuousOn.neg ?_) Complex.continuous_ofReal.continuousOn
      (fun t ht ↦ Complex.ofReal_ne_zero.mpr ht.1.ne')
    intro t ht
    have hmem := one_sub_mul_mem_slitPlane hz ht.1.le ht.2
    have hg : ContinuousAt (fun s : ℝ ↦ 1 - (s : ℂ) * z) t := by fun_prop
    exact (ContinuousAt.comp (g := Complex.log) (f := fun s : ℝ ↦ 1 - (s : ℂ) * z)
      (Complex.differentiableAt_log hmem).continuousAt hg).continuousWithinAt
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine IntegrableOn.of_bound measure_Ioc_lt_top (hcont.aestronglyMeasurable measurableSet_Ioc)
    (‖z‖ * C) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards with t ht
  have hmem := one_sub_mul_mem_slitPlane hz ht.1.le ht.2
  have hlog : -Complex.log (1 - (t : ℂ) * z) =
      ((t : ℂ) * z) * ∫ s : ℝ in (0 : ℝ)..1, (1 - (s : ℂ) * ((t : ℂ) * z))⁻¹ := by
    have h := Complex.log_inv_eq_integral hmem
    rw [Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hmem)] at h
    simpa [Complex.real_smul] using h
  rw [hlog, mul_assoc, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr ht.1.ne'), norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
  have hnorm_le : ‖∫ s : ℝ in (0 : ℝ)..1, (1 - (s : ℂ) * ((t : ℂ) * z))⁻¹‖ ≤
      C * |1 - (0 : ℝ)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hst : s * t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hs.1.le ht.1.le, by nlinarith [hs.1, hs.2, ht.1, ht.2]⟩
    simpa [Complex.ofReal_mul, mul_assoc] using (hbound z (Metric.mem_ball_self hr) (s * t) hst).2
  simpa using hnorm_le

private lemma hasDerivAt_polylog_two_integral {z₀ : ℂ} (hz₀ : 1 - z₀ ∈ Complex.slitPlane) :
    HasDerivAt (polylog 2) (∫ t : ℝ in (0 : ℝ)..1, (1 - (t : ℂ) * z₀)⁻¹) z₀ := by
  obtain ⟨r, hr, C, _, hbound⟩ := exists_ball_slitPlane_bound hz₀
  rw [show polylog 2 = fun z ↦
      ∫ t : ℝ in (0 : ℝ)..1, (-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ) from
    funext polylog_two_eq_integral]
  have hmeas_F : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (fun t : ℝ ↦ (-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ))
        (volume.restrict (Set.uIoc 0 1)) := by
    filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz
    have hz_slit : 1 - z ∈ Complex.slitPlane := by
      simpa using (hbound z hz 1 ⟨zero_le_one, le_rfl⟩).1
    rw [Set.uIoc_of_le zero_le_one]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_neg_log_div hz_slit)).1
  have hmeas_F' : AEStronglyMeasurable (fun t : ℝ ↦ (1 - (t : ℂ) * z₀)⁻¹)
      (volume.restrict (Set.uIoc 0 1)) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (1 - (t : ℂ) * z₀)⁻¹) (Set.Icc 0 1) := by
      simpa [Complex.real_smul, sub_eq_add_neg] using
        Complex.continuousOn_one_add_mul_inv (z := -z₀) (by simpa [sub_eq_add_neg] using hz₀)
    rw [Set.uIoc_of_le zero_le_one]
    exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z t ↦ (-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ))
    (F' := fun z t ↦ (1 - (t : ℂ) * z)⁻¹) (bound := fun _ ↦ C)
    (Metric.ball_mem_nhds z₀ hr) hmeas_F (intervalIntegrable_neg_log_div hz₀) hmeas_F'
    ?_ intervalIntegrable_const ?_).2
  · filter_upwards with t ht z hz
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact (hbound z hz t ⟨ht.1.le, ht.2⟩).2
  · filter_upwards with t ht z hz
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hmem := (hbound z hz t ⟨ht.1.le, ht.2⟩).1
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have hlin : HasDerivAt (fun w : ℂ ↦ 1 - (t : ℂ) * w) (-(t : ℂ)) z := by
      simpa using ((hasDerivAt_id z).const_mul (t : ℂ)).const_sub (1 : ℂ)
    refine ((hlin.clog hmem).neg.div_const (t : ℂ)).congr_deriv ?_
    field_simp [ht0]

/-- Derivative of the complex dilogarithm at the origin: $\mathrm{Li}_2'(0) = 1$. -/
theorem hasDerivAt_polylog_two_zero : HasDerivAt (polylog 2) 1 0 := by
  simpa using hasDerivAt_polylog_two_integral (z₀ := 0) (by simp [Complex.mem_slitPlane_iff])

/-- Complex derivative of the dilogarithm away from the branch cut $[1, \infty)$ and the origin:
$\mathrm{Li}_2'(z) = -\frac{\log(1 - z)}{z}$. -/
theorem hasDerivAt_polylog_two {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) (hz0 : z ≠ 0) :
    HasDerivAt (polylog 2) (-Complex.log (1 - z) / z) z := by
  refine (hasDerivAt_polylog_two_integral hz).congr_deriv ?_
  have h := Complex.log_inv_eq_integral hz
  rw [Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hz)] at h
  have h' : z * ∫ t : ℝ in (0 : ℝ)..1, (1 - (t : ℂ) * z)⁻¹ = -Complex.log (1 - z) := by
    simpa [Complex.real_smul] using h.symm
  exact eq_div_of_mul_eq hz0 (by rw [mul_comm, h'])

/-- Euler differential equation for the complex dilogarithm on the slit domain
$1 - z \in \mathbb{C} \setminus (-\infty, 0]$: $z\,\mathrm{Li}_2'(z) = -\log(1 - z)$. -/
theorem mul_deriv_polylog_two {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) :
    z * deriv (polylog 2) z = -Complex.log (1 - z) := by
  by_cases hz0 : z = 0
  · subst hz0; simp [hasDerivAt_polylog_two_zero.deriv]
  · rw [(hasDerivAt_polylog_two hz hz0).deriv, mul_div_cancel₀ _ hz0]

/-- The principal complex dilogarithm is continuous on the slit domain
$\{z \in \mathbb{C} : 1 - z \in \mathbb{C} \setminus (-\infty, 0]\}$. -/
theorem continuousOn_polylog_two_slit :
    ContinuousOn (polylog 2) {z : ℂ | 1 - z ∈ Complex.slitPlane} :=
  fun _ hz ↦ (hasDerivAt_polylog_two_integral hz).continuousAt.continuousWithinAt

/-- Schwarz reflection for the complex dilogarithm:
$\mathrm{Li}_2(\overline{z}) = \overline{\mathrm{Li}_2(z)}$ whenever
$1 - z \in \mathbb{C} \setminus (-\infty, 0]$ or $z = 1$. -/
theorem polylog_two_conj {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane ∨ z = 1) :
    polylog 2 (starRingEnd ℂ z) = starRingEnd ℂ (polylog 2 z) := by
  rcases hz with hz | rfl
  · rw [polylog_two_eq_integral, polylog_two_eq_integral]
    have hcomm := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
      (intervalIntegrable_neg_log_div hz)
    change _ = Complex.conjCLE.toContinuousLinearMap _
    rw [← hcomm]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hmem := one_sub_mul_mem_slitPlane hz ht.1.le ht.2
    have hconj : 1 - (t : ℂ) * starRingEnd ℂ z = starRingEnd ℂ (1 - (t : ℂ) * z) := by simp
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_div₀, map_neg,
      Complex.conj_ofReal, hconj]
    rw [Complex.log_conj _ (Complex.slitPlane_arg_ne_pi hmem)]
  · rw [map_one, polylog_two_one]
    have : (Real.pi ^ 2 / 6 : ℂ) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.conj_ofReal]

end DerivativeAndConjugation

/-! ### Euler's Inversion and Reflection Formulas, Branch-Cut Imaginary Part, and Monodromy -/

section FunctionalEquationsAndBranchCut

private lemma isPreconnected_of_starConvex {x : ℂ} {s : Set ℂ} (hx : x ∈ s)
    (hs : StarConvex ℝ x s) : IsPreconnected s := by
  have hpath : IsPathConnected s :=
    ⟨x, hx, fun y hy ↦ ⟨⟨⟨fun t ↦ (1 - (t : ℝ)) • x + (t : ℝ) • y, by fun_prop⟩,
      by simp, by simp⟩,
        fun t ↦ hs hy (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 _)⟩⟩
  exact hpath.isConnected.isPreconnected

private lemma inv_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z⁻¹ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hz ⊢
  rw [Complex.inv_re, Complex.inv_im]
  rcases hz with hre | him
  · exact Or.inl (div_pos hre (Complex.normSq_pos.mpr (Complex.slitPlane_ne_zero (Or.inl hre))))
  · exact Or.inr (div_ne_zero (neg_ne_zero.mpr him)
      (Complex.normSq_pos.mpr (Complex.slitPlane_ne_zero (Or.inr him))).ne')

private lemma one_sub_mem_slitPlane_of_neg_mem_slitPlane {z : ℂ}
    (hz : -z ∈ Complex.slitPlane) : 1 - z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hz ⊢
  rcases hz with hre | him
  · left; simp only [Complex.neg_re] at hre; simp only [Complex.sub_re, Complex.one_re]; linarith
  · right; simp only [Complex.neg_im, neg_ne_zero] at him
    simp only [Complex.sub_im, Complex.one_im, zero_sub, neg_ne_zero]; exact him

private lemma arg_mem_Ico_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    0 ≤ Complex.arg w ∧ Complex.arg w < Real.pi := by
  refine ⟨Complex.arg_nonneg_iff.mpr hw.le, lt_of_le_of_ne (Complex.arg_le_pi w) fun h ↦ ?_⟩
  exact hw.ne' (Complex.arg_eq_pi_iff.mp h).2

private lemma log_one_sub_eq_add_log_neg {z : ℂ} (hz : -z ∈ Complex.slitPlane) :
    Complex.log (1 - z) = Complex.log (1 - z⁻¹) + Complex.log (-z) := by
  have hz0 : z ≠ 0 := neg_ne_zero.mp (Complex.slitPlane_ne_zero hz)
  have h1zinv : 1 - z⁻¹ ∈ Complex.slitPlane :=
    one_sub_mem_slitPlane_of_neg_mem_slitPlane (by simpa [inv_neg] using inv_mem_slitPlane hz)
  rw [← show (1 - z⁻¹) * (-z) = 1 - z by field_simp [hz0]; ring]
  refine Complex.log_mul (Complex.slitPlane_ne_zero h1zinv) (Complex.slitPlane_ne_zero hz) ?_
  have hns_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
  have him_inv : (1 - z⁻¹).im = z.im / Complex.normSq z := by simp [Complex.inv_im, neg_div]
  rcases lt_trichotomy z.im 0 with him | him | him
  · have ha1 := Complex.arg_neg_iff.mpr (show (1 - z⁻¹).im < 0 by
      rw [him_inv]; exact div_neg_of_neg_of_pos him hns_pos)
    have ha2 := arg_mem_Ico_of_im_pos (show 0 < (-z).im by simp [him])
    exact ⟨by linarith [Complex.neg_pi_lt_arg (1 - z⁻¹), ha2.1], by linarith [ha1, ha2.2]⟩
  · have hre_pos : 0 < (-z).re := (Complex.mem_slitPlane_iff.mp hz).resolve_right (by simp [him])
    have hre1_pos : 0 < (1 - z⁻¹).re :=
      (Complex.mem_slitPlane_iff.mp h1zinv).resolve_right (by rw [him_inv, him, zero_div]; simp)
    rw [Complex.arg_eq_zero_iff.mpr ⟨hre1_pos.le, by rw [him_inv, him, zero_div]⟩,
      Complex.arg_eq_zero_iff.mpr ⟨hre_pos.le, by simp [him]⟩, add_zero]
    exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  · have ha1 := arg_mem_Ico_of_im_pos (show 0 < (1 - z⁻¹).im by
      rw [him_inv]; exact div_pos him hns_pos)
    have ha2 := Complex.arg_neg_iff.mpr (show (-z).im < 0 by simp [him])
    exact ⟨by linarith [ha1.1, Complex.neg_pi_lt_arg (-z)], by linarith [ha1.2, ha2]⟩

/-- Euler's inversion formula for the complex dilogarithm on
$-z \in \mathbb{C} \setminus (-\infty, 0]$:
$\mathrm{Li}_2(z) + \mathrm{Li}_2(z^{-1}) = -\frac{\pi^2}{6} - \frac{1}{2}(\log(-z))^2$. -/
theorem polylog_two_add_polylog_two_inv {z : ℂ} (hz : -z ∈ Complex.slitPlane) :
    polylog 2 z + polylog 2 z⁻¹ =
      -(Real.pi ^ 2 / 6 : ℂ) - (1 / 2 : ℂ) * (Complex.log (-z)) ^ 2 := by
  let S : Set ℂ := {w : ℂ | -w ∈ Complex.slitPlane}
  let g : ℂ → ℂ := fun w ↦ polylog 2 w + polylog 2 w⁻¹ + (1 / 2 : ℂ) * (Complex.log (-w)) ^ 2
  have hS_open : IsOpen S := Complex.isOpen_slitPlane.preimage continuous_neg
  have hS_conn : IsPreconnected S := by
    have heq : S = (fun w : ℂ ↦ -w) '' Complex.slitPlane := by ext w; simp [S]
    rw [heq]
    exact (isPreconnected_of_starConvex (by simp [Complex.mem_slitPlane_iff])
      starConvex_one_slitPlane).image _ continuous_neg.continuousOn
  have hg_deriv : ∀ w ∈ S, HasDerivAt g 0 w := by
    intro w hw
    have hw0 : w ≠ 0 := neg_ne_zero.mp (Complex.slitPlane_ne_zero hw)
    have h1w := one_sub_mem_slitPlane_of_neg_mem_slitPlane hw
    have h1winv := one_sub_mem_slitPlane_of_neg_mem_slitPlane
      (by simpa [inv_neg] using inv_mem_slitPlane hw)
    have h1 := hasDerivAt_polylog_two h1w hw0
    have h2 := (hasDerivAt_polylog_two h1winv (inv_ne_zero hw0)).comp w (hasDerivAt_inv hw0)
    have hlog : HasDerivAt (fun u : ℂ ↦ Complex.log (-u)) (-1 / (-w)) w :=
      (hasDerivAt_id w).neg.clog hw
    have h3 : HasDerivAt (fun u : ℂ ↦ (1 / 2 : ℂ) * (Complex.log (-u)) ^ 2)
        ((1 / 2 : ℂ) * (2 * Complex.log (-w) ^ (2 - 1) * (-1 / (-w)))) w :=
      (hlog.pow 2).const_mul (1 / 2 : ℂ)
    refine ((h1.add h2).add h3).congr_deriv ?_
    rw [log_one_sub_eq_add_log_neg hw]; field_simp [hw0]; ring
  have hneg1 : (-1 : ℂ) ∈ S := by simp [S, Complex.mem_slitPlane_iff]
  have hconst : g z = g (-1) :=
    hS_open.is_const_of_deriv_eq_zero hS_conn
      (fun w hw ↦ (hg_deriv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hg_deriv w hw).deriv) hz hneg1
  have hval : g (-1) = -(Real.pi ^ 2 / 6 : ℂ) := by
    simp only [g, inv_neg, inv_one, neg_neg, Complex.log_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero, polylog_two_neg_one]; ring
  rw [hval] at hconst
  dsimp only [g] at hconst
  linear_combination hconst

private lemma tendsto_log_mul_log_one_sub_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ Real.log t * Real.log (1 - t)) (𝓝[>] 0) (𝓝 0) := by
  have hmul : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
    have h := Real.continuous_mul_log.continuousAt (x := 0)
    rw [ContinuousAt, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hslope : Tendsto (fun t : ℝ ↦ Real.log (1 - t) / t) (𝓝[>] 0) (𝓝 (-1)) := by
    have hderiv : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1) 0 :=
      (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).log
        (by norm_num)).congr_deriv (by norm_num)
    refine ((hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))).congr fun t ↦ ?_
    simp [div_eq_inv_mul]
  have hprod : Tendsto (fun t : ℝ ↦ (t * Real.log t) * (Real.log (1 - t) / t))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using hmul.mul hslope
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  field_simp [ne_of_gt ht]

private lemma starConvex_doublySlitPlane :
    StarConvex ℝ ((1 / 2 : ℝ) : ℂ) {z : ℂ | z ∈ Complex.slitPlane ∧ 1 - z ∈ Complex.slitPlane} := by
  intro z hz a b ha hb hab
  have him : (a • ((1 / 2 : ℝ) : ℂ) + b • z).im = b * z.im := by simp [Complex.real_smul]
  have hre : (a • ((1 / 2 : ℝ) : ℂ) + b • z).re = a * (1 / 2 : ℝ) + b * z.re := by
    simp [Complex.real_smul]
  by_cases hbz : b * z.im = 0
  · rcases mul_eq_zero.mp hbz with rfl | hzim
    · have ha1 : a = 1 := by linarith
      subst ha1
      simp only [one_smul, zero_smul, add_zero, Set.mem_ofPred_eq, Complex.mem_slitPlane_iff]
      exact ⟨Or.inl (by norm_num), Or.inl (by norm_num)⟩
    · have hz_re0 : 0 < z.re := (Complex.mem_slitPlane_iff.mp hz.1).resolve_right (not_not.mpr hzim)
      have hz_re1 : z.re < 1 := by
        have h := (Complex.mem_slitPlane_iff.mp hz.2).resolve_right (by simp [hzim])
        simp only [Complex.sub_re, Complex.one_re] at h; linarith
      exact ⟨Or.inl (by rw [hre]; nlinarith),
        Or.inl (by simp only [Complex.sub_re, Complex.one_re, hre]; nlinarith)⟩
  · exact ⟨Or.inr (by rwa [him]),
      Or.inr (by simp only [Complex.sub_im, Complex.one_im, zero_sub, neg_ne_zero]; rwa [him])⟩

/-- Euler's reflection formula for the complex dilogarithm on the doubly slit plane:
$\mathrm{Li}_2(z) + \mathrm{Li}_2(1 - z) = \frac{\pi^2}{6} - \log z \log(1 - z)$. -/
theorem polylog_two_add_polylog_two_one_sub {z : ℂ}
    (hz : z ∈ Complex.slitPlane) (h1z : 1 - z ∈ Complex.slitPlane) :
    polylog 2 z + polylog 2 (1 - z) =
      (Real.pi ^ 2 / 6 : ℂ) - Complex.log z * Complex.log (1 - z) := by
  let D : Set ℂ := {w : ℂ | w ∈ Complex.slitPlane ∧ 1 - w ∈ Complex.slitPlane}
  let h : ℂ → ℂ := fun w ↦ polylog 2 w + polylog 2 (1 - w) + Complex.log w * Complex.log (1 - w)
  have hD_open : IsOpen D := Complex.isOpen_slitPlane.inter
    (Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id))
  have hD_conn : IsPreconnected D :=
    isPreconnected_of_starConvex ⟨Or.inl (by norm_num), Or.inl (by norm_num)⟩
      starConvex_doublySlitPlane
  have hh_deriv : ∀ w ∈ D, HasDerivAt h 0 w := by
    intro w hw
    have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw.1
    have h1w0 : 1 - w ≠ 0 := Complex.slitPlane_ne_zero hw.2
    have hsub := (hasDerivAt_id w).const_sub (1 : ℂ)
    have h1 := hasDerivAt_polylog_two hw.2 hw0
    have h2 := (hasDerivAt_polylog_two (by simpa using hw.1) h1w0).comp w hsub
    have h3 := (Complex.hasDerivAt_log hw.1).mul (hsub.clog hw.2)
    refine ((h1.add h2).add h3).congr_deriv ?_
    simp only [id_eq]
    rw [show 1 - (1 - w) = w by ring]; field_simp [hw0, h1w0]; ring
  have hh_const : ∀ w ∈ D, h w = h z := fun w hw ↦
    hD_open.is_const_of_deriv_eq_zero hD_conn
      (fun u hu ↦ (hh_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hh_deriv u hu).deriv) hw ⟨hz, h1z⟩
  have hlim_const : Tendsto (fun t : ℝ ↦ h (t : ℂ)) (𝓝[>] 0) (𝓝 (h z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    refine (hh_const (t : ℂ) ⟨Or.inl (by simpa using ht.1), Or.inl ?_⟩).symm
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]; linarith [ht.2]
  have hlim1 : Tendsto (fun t : ℝ ↦ polylog 2 (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : ContinuousAt (polylog 2) 0 :=
      continuousOn_polylog_two_closedBall.continuousAt (Metric.closedBall_mem_nhds 0 zero_lt_one)
    rw [ContinuousAt, polylog_zero] at h0
    exact (h0.comp Complex.continuous_ofReal.continuousAt).mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun t : ℝ ↦ polylog 2 (1 - (t : ℂ)))
      (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 6 : ℂ)) := by
    have h1 : ContinuousWithinAt (polylog 2) (Metric.closedBall 0 1) 1 :=
      continuousOn_polylog_two_closedBall 1 (by simp)
    rw [ContinuousWithinAt, polylog_two_one] at h1
    refine h1.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
    · have hc : ContinuousAt (fun t : ℝ ↦ 1 - (t : ℂ)) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      rw [Metric.mem_closedBall, dist_zero_right, show 1 - (t : ℂ) = ((1 - t : ℝ) : ℂ) by
        push_cast; rfl, Complex.norm_of_nonneg (by linarith [ht.2])]
      linarith [ht.1]
  have hlim3 : Tendsto (fun t : ℝ ↦ Complex.log (t : ℂ) * Complex.log (1 - (t : ℂ)))
      (𝓝[>] 0) (𝓝 0) := by
    have hreal : Tendsto (fun t : ℝ ↦ ((Real.log t * Real.log (1 - t) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 0) := by
      have hc := (Complex.continuous_ofReal.tendsto 0).comp tendsto_log_mul_log_one_sub_nhdsGT_zero
      simpa only [Function.comp_def, Complex.ofReal_zero] using hc
    refine hreal.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [show 1 - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_mul, Complex.ofReal_log ht.1.le, Complex.ofReal_log (by linarith [ht.2])]
  have hhz : h z = (Real.pi ^ 2 / 6 : ℂ) := tendsto_nhds_unique hlim_const
    (by simpa only [zero_add, add_zero] using (hlim1.add hlim2).add hlim3)
  dsimp only [h] at hhz
  linear_combination hhz

private lemma intervalIntegrable_polylog_two_ofReal_gt_one {x : ℝ} (hx : 1 < x) :
    IntervalIntegrable (fun t : ℝ ↦ (-Complex.log (1 - (t : ℂ) * (x : ℂ))) / (t : ℂ))
      volume 0 1 := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hinv_pos : 0 < x⁻¹ := inv_pos.mpr hx0
  have hinv_lt : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  have hleft : IntervalIntegrable (fun t : ℝ ↦ (-Complex.log (1 - (t : ℂ) * (x : ℂ))) / (t : ℂ))
      volume 0 x⁻¹ := by
    have h1 : IntervalIntegrable (fun u : ℝ ↦ (-Complex.log (1 - (u : ℂ))) / (u : ℂ))
        volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr integrable_polylog_two_one
    have hcomp : IntervalIntegrable (fun t : ℝ ↦ (-Complex.log (1 - ((x * t : ℝ) : ℂ))) /
        ((x * t : ℝ) : ℂ)) volume 0 x⁻¹ := by
      simpa [mul_zero, mul_inv_cancel₀ hx0.ne'] using h1.comp_mul_left (c := x)
    refine (hcomp.const_mul (x : ℂ)).congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with t ht
    rw [Set.uIoc_of_le hinv_pos.le] at ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    push_cast; field_simp [ht0, hxC]
  have hright : IntervalIntegrable (fun t : ℝ ↦ (-Complex.log (1 - (t : ℂ) * (x : ℂ))) / (t : ℂ))
      volume x⁻¹ 1 := by
    have hlog : IntervalIntegrable (fun t : ℝ ↦ Real.log (x * t - 1)) volume x⁻¹ 1 := by
      have h := (intervalIntegral.intervalIntegrable_log' (a := x * x⁻¹ - 1) (b := x * 1 - 1))
      have h2 := (h.comp_sub_right 1).comp_mul_left (c := x)
      simpa [sub_add_cancel, mul_div_cancel_left₀ _ hx0.ne', div_self hx0.ne'] using h2
    have hlogC : IntervalIntegrable (fun t : ℝ ↦ (Real.log (x * t - 1) : ℂ)) volume x⁻¹ 1 :=
      ⟨Complex.ofRealCLM.integrable_comp hlog.1, Complex.ofRealCLM.integrable_comp hlog.2⟩
    have hnum : IntervalIntegrable
        (fun t : ℝ ↦ -((Real.log (x * t - 1) : ℂ) + (Real.pi : ℂ) * Complex.I)) volume x⁻¹ 1 :=
      (hlogC.add (intervalIntegrable_const (c := (Real.pi : ℂ) * Complex.I))).neg
    have hinv_cont : ContinuousOn (fun t : ℝ ↦ ((t : ℂ))⁻¹) (Set.uIcc x⁻¹ 1) :=
      ContinuousOn.inv₀ Complex.continuous_ofReal.continuousOn fun t ht ↦ by
        rw [Set.uIcc_of_le hinv_lt.le] at ht
        exact Complex.ofReal_ne_zero.mpr (hinv_pos.trans_le ht.1).ne'
    refine (hnum.mul_continuousOn hinv_cont).congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with t ht
    rw [Set.uIoc_of_le hinv_lt.le] at ht
    have hpos : 0 < x * t - 1 := by
      have : 1 < x * t := by
        calc (1 : ℝ) = x * x⁻¹ := (mul_inv_cancel₀ hx0.ne').symm
          _ < x * t := mul_lt_mul_of_pos_left ht.1 hx0
      linarith
    have hrew : 1 - (t : ℂ) * (x : ℂ) = ((x * t - 1 : ℝ) : ℂ) * (-1 : ℂ) := by push_cast; ring
    rw [hrew, Complex.log_ofReal_mul hpos (by norm_num), Complex.log_neg_one, div_eq_mul_inv]
  exact hleft.trans hright

/-- On the branch cut $(1, \infty)$, the principal dilogarithm takes the lower-boundary
imaginary part $\mathrm{Im}\,\mathrm{Li}_2(x) = -\pi \log x$. -/
theorem im_polylog_two_ofReal_of_one_lt {x : ℝ} (hx : 1 < x) :
    (polylog 2 (x : ℂ)).im = -Real.pi * Real.log x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hinv_pos : 0 < x⁻¹ := inv_pos.mpr hx0
  have hinv_lt : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  have hint := intervalIntegrable_polylog_two_ofReal_gt_one hx
  have him_eq : (polylog 2 (x : ℂ)).im =
      ∫ t : ℝ in (0 : ℝ)..1, ((-Complex.log (1 - (t : ℂ) * (x : ℂ))) / (t : ℂ)).im := by
    rw [polylog_two_eq_integral]
    simpa [Complex.imCLM_apply] using (Complex.imCLM.intervalIntegral_comp_comm hint).symm
  rw [him_eq]
  have hint_im : IntervalIntegrable
      (fun t : ℝ ↦ ((-Complex.log (1 - (t : ℂ) * (x : ℂ))) / (t : ℂ)).im) volume 0 1 :=
    ⟨Complex.imCLM.integrable_comp hint.1, Complex.imCLM.integrable_comp hint.2⟩
  have hmem_uIcc : x⁻¹ ∈ Set.uIcc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le zero_le_one]
    exact ⟨hinv_pos.le, hinv_lt.le⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint_im.mono_set (Set.uIcc_subset_uIcc_left hmem_uIcc))
    (hint_im.mono_set (Set.uIcc_subset_uIcc_right hmem_uIcc))]
  have hleft_zero :
      ∫ t : ℝ in (0 : ℝ)..x⁻¹, ((-Complex.log (1 - (t : ℂ) * (x : ℂ))) / (t : ℂ)).im = 0 := by
    have hcongr :
        ∫ t : ℝ in (0 : ℝ)..x⁻¹, ((-Complex.log (1 - (t : ℂ) * (x : ℂ))) / (t : ℂ)).im =
          ∫ _ : ℝ in (0 : ℝ)..x⁻¹, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ t : ℝ ∂(volume : Measure ℝ), t ≠ x⁻¹ := by rw [ae_iff]; simp
      filter_upwards [hne] with t htx ht
      rw [Set.uIoc_of_le hinv_pos.le] at ht
      have hpos : 0 < 1 - t * x := by
        have : t * x < 1 := by
          calc t * x < x⁻¹ * x := mul_lt_mul_of_pos_right (lt_of_le_of_ne ht.2 htx) hx0
            _ = 1 := inv_mul_cancel₀ hx0.ne'
        linarith
      have hrew : (-Complex.log (1 - (t : ℂ) * (x : ℂ))) / (t : ℂ) =
          ((-Real.log (1 - t * x) / t : ℝ) : ℂ) := by
        rw [show 1 - (t : ℂ) * (x : ℂ) = ((1 - t * x : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_log hpos.le]; push_cast; rfl
      rw [hrew, Complex.ofReal_im]
    rw [hcongr, intervalIntegral.integral_zero]
  have hright_val :
      ∫ t : ℝ in x⁻¹..1, ((-Complex.log (1 - (t : ℂ) * (x : ℂ))) / (t : ℂ)).im =
        -Real.pi * Real.log x := by
    have hcongr :
        ∫ t : ℝ in x⁻¹..1, ((-Complex.log (1 - (t : ℂ) * (x : ℂ))) / (t : ℂ)).im =
          ∫ t : ℝ in x⁻¹..1, (-Real.pi) * t⁻¹ := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [Set.uIoc_of_le hinv_lt.le] at ht
      have hpos : 0 < x * t - 1 := by
        have : 1 < x * t := by
          calc (1 : ℝ) = x * x⁻¹ := (mul_inv_cancel₀ hx0.ne').symm
            _ < x * t := mul_lt_mul_of_pos_left ht.1 hx0
        linarith
      rw [show 1 - (t : ℂ) * (x : ℂ) = ((x * t - 1 : ℝ) : ℂ) * (-1 : ℂ) by push_cast; ring,
        Complex.log_ofReal_mul hpos (by norm_num), Complex.log_neg_one,
        div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im]
      simp [Complex.ofReal_re, Complex.ofReal_im]
    rw [hcongr, intervalIntegral.integral_const_mul, integral_inv_of_pos hinv_pos zero_lt_one,
      div_inv_eq_mul, one_mul]
  rw [hleft_zero, zero_add, hright_val]

/-- Additive branch and monodromy characterization of $\mathrm{Li}_2$: on any open preconnected
subdomain $U \subseteq \{z \in \mathbb{C} : z, 1 - z \in \mathbb{C} \setminus (-\infty, 0]\}$,
every holomorphic primitive of $(-\log(1 - z) - 2\pi i k)/z$ differs from
$\mathrm{Li}_2(z) - 2\pi i k \log z$ by an additive constant. -/
theorem exists_eq_polylog_two_sub_mul_log_add_const {U : Set ℂ} (hU_open : IsOpen U)
    (hU_conn : IsPreconnected U)
    (hU_sub : U ⊆ {z : ℂ | z ∈ Complex.slitPlane ∧ 1 - z ∈ Complex.slitPlane})
    {f : ℂ → ℂ} {k : ℤ}
    (hf : ∀ z ∈ U,
      HasDerivAt f ((-Complex.log (1 - z) - 2 * Real.pi * Complex.I * (k : ℂ)) / z) z) :
    ∃ c : ℂ, ∀ z ∈ U,
      f z = polylog 2 z - 2 * Real.pi * Complex.I * (k : ℂ) * Complex.log z + c := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨0, fun _ h ↦ h.elim⟩
  let g : ℂ → ℂ := fun z ↦
    f z - (polylog 2 z - 2 * Real.pi * Complex.I * (k : ℂ) * Complex.log z)
  have hg_deriv : ∀ z ∈ U, HasDerivAt g 0 z := by
    intro z hz
    have hz_mem := hU_sub hz
    have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz_mem.1
    have h1 := hasDerivAt_polylog_two hz_mem.2 hz0
    have h2 := (Complex.hasDerivAt_log hz_mem.1).const_mul (2 * Real.pi * Complex.I * (k : ℂ))
    refine ((hf z hz).sub (h1.sub h2)).congr_deriv ?_
    field_simp [hz0]; ring
  refine ⟨g z₀, fun z hz ↦ ?_⟩
  have heq : g z = g z₀ :=
    hU_open.is_const_of_deriv_eq_zero hU_conn
      (fun u hu ↦ (hg_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hg_deriv u hu).deriv) hz hz₀
  dsimp only [g] at heq
  linear_combination heq

end FunctionalEquationsAndBranchCut

/-! ### The Bloch–Wigner Dilogarithm -/

section BlochWigner

/-- The Bloch–Wigner dilogarithm $D(z) = \mathrm{Im}\,\mathrm{Li}_2(z) + \arg(1 - z)\log\|z\|$,
a real-valued, globally continuous function on $\mathbb{C}$ that is real-analytic on
$\mathbb{C} \setminus \{0, 1\}$. -/
noncomputable def blochWigner (z : ℂ) : ℝ :=
  (polylog 2 z).im + Complex.arg (1 - z) * Real.log ‖z‖

/-- Definitional unfolding of `blochWigner`. -/
theorem blochWigner_def (z : ℂ) :
    blochWigner z = (polylog 2 z).im + Complex.arg (1 - z) * Real.log ‖z‖ :=
  rfl

/-- The Bloch–Wigner dilogarithm vanishes at $0$. -/
@[simp] theorem blochWigner_zero : blochWigner 0 = 0 := by
  simp [blochWigner]

/-- The Bloch–Wigner dilogarithm vanishes at $1$. -/
@[simp] theorem blochWigner_one : blochWigner 1 = 0 := by
  rw [blochWigner, polylog_two_one, norm_one, Real.log_one, mul_zero, add_zero]
  have : (Real.pi ^ 2 / 6 : ℂ) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.ofReal_im]

/-- The Bloch–Wigner dilogarithm vanishes identically on the real line $\mathbb{R}$. -/
theorem blochWigner_ofReal (x : ℝ) : blochWigner (x : ℂ) = 0 := by
  rcases lt_trichotomy x 1 with hx | rfl | hx
  · have h1x : 1 - (x : ℂ) ∈ Complex.slitPlane :=
      Or.inl (by simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]; linarith)
    have him : (polylog 2 (x : ℂ)).im = 0 := by
      have hc := polylog_two_conj (z := (x : ℂ)) (Or.inl h1x)
      rw [Complex.conj_ofReal] at hc
      have h := congrArg Complex.im hc
      simp only [Complex.conj_im] at h; linarith
    have harg : Complex.arg (1 - (x : ℂ)) = 0 := by
      rw [show 1 - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
        Complex.arg_ofReal_of_nonneg (by linarith)]
    simp [blochWigner, him, harg]
  · simp
  · rw [blochWigner, im_polylog_two_ofReal_of_one_lt hx,
      show 1 - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
      Complex.arg_ofReal_of_neg (by linarith),
      Complex.norm_of_nonneg (zero_lt_one.trans hx).le]
    ring

/-- Conjugation antisymmetry of the Bloch–Wigner dilogarithm: $D(\overline{z}) = -D(z)$. -/
theorem blochWigner_conj (z : ℂ) : blochWigner (starRingEnd ℂ z) = -blochWigner z := by
  by_cases him : z.im = 0
  · have hz : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [hz, Complex.conj_ofReal, blochWigner_ofReal, neg_zero]
  · have h1z : 1 - z ∈ Complex.slitPlane := Or.inr (by simp [him])
    rw [blochWigner, blochWigner, polylog_two_conj (Or.inl h1z), Complex.conj_im,
      show 1 - starRingEnd ℂ z = starRingEnd ℂ (1 - z) by simp,
      Complex.arg_conj, ite_eq_right_iff.mpr (fun h ↦ absurd h (Complex.slitPlane_arg_ne_pi h1z)),
      Complex.norm_conj]
    ring

/-- Inversion antisymmetry of the Bloch–Wigner dilogarithm: $D(z^{-1}) = -D(z)$. -/
theorem blochWigner_inv (z : ℂ) : blochWigner z⁻¹ = -blochWigner z := by
  by_cases him : z.im = 0
  · have hz : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [hz, ← Complex.ofReal_inv, blochWigner_ofReal, blochWigner_ofReal, neg_zero]
  · have hneg : -z ∈ Complex.slitPlane := Or.inr (by simp [him])
    have heuler := congrArg Complex.im (polylog_two_add_polylog_two_inv hneg)
    have hlog_sq_im : ((Complex.log (-z)) ^ 2).im = 2 * Real.log ‖z‖ * Complex.arg (-z) := by
      rw [sq, Complex.mul_im, Complex.log_re, Complex.log_im, norm_neg]; ring
    have hsum_im : (polylog 2 z).im + (polylog 2 z⁻¹).im = -Real.log ‖z‖ * Complex.arg (-z) := by
      simp only [Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.mul_im,
        hlog_sq_im] at heuler
      have hpi : ((Real.pi ^ 2 / 6 : ℂ)).im = 0 := by
        have : (Real.pi ^ 2 / 6 : ℂ) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.ofReal_im]
      rw [hpi, show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num,
        show ((1 / 2 : ℂ)).im = 0 by norm_num] at heuler
      linarith
    have harg_eq := congrArg Complex.im (log_one_sub_eq_add_log_neg hneg)
    simp only [Complex.add_im, Complex.log_im] at harg_eq
    rw [blochWigner, blochWigner, norm_inv, Real.log_inv]
    linear_combination hsum_im + Real.log ‖z‖ * harg_eq

/-- Reflection antisymmetry of the Bloch–Wigner dilogarithm: $D(1 - z) = -D(z)$. -/
theorem blochWigner_one_sub (z : ℂ) : blochWigner (1 - z) = -blochWigner z := by
  by_cases him : z.im = 0
  · have hz : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [hz, show 1 - (z.re : ℂ) = ((1 - z.re : ℝ) : ℂ) by push_cast; rfl,
      blochWigner_ofReal, blochWigner_ofReal, neg_zero]
  · have hrefl := congrArg Complex.im
      (polylog_two_add_polylog_two_one_sub (Or.inr him) (Or.inr (by simp [him])))
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.log_re,
      Complex.log_im] at hrefl
    have hpi : ((Real.pi ^ 2 / 6 : ℂ)).im = 0 := by
      have : (Real.pi ^ 2 / 6 : ℂ) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_im]
    rw [hpi, zero_sub] at hrefl
    rw [blochWigner, blochWigner, show 1 - (1 - z) = z by ring]
    linarith

/-- Evaluation of the Bloch–Wigner dilogarithm at $i$: $D(i)$ equals Catalan's constant
$\sum_{n=0}^{\infty} \frac{(-1)^n}{(2n + 1)^2}$. -/
theorem blochWigner_I :
    blochWigner Complex.I = ∑' n : ℕ, (-1 : ℝ) ^ n / ((2 * n + 1 : ℝ) ^ 2) := by
  simp [blochWigner, polylog_two_I_im]

/-- Concrete positivity witness: $D(i) > 0$. -/
theorem blochWigner_I_pos : 0 < blochWigner Complex.I := by
  rw [blochWigner_I]
  let a : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n / ((2 * n + 1 : ℝ) ^ 2)
  have hs_abs : Summable (fun n : ℕ ↦ (1 : ℝ) / ((2 * n + 1 : ℝ) ^ 2)) :=
    hasSum_one_div_add_one_sq.summable.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
      one_div_le_one_div_of_le (by positivity)
        (by have : (n + 1 : ℝ) ≤ (2 * n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
            nlinarith)
  have hs_even : Summable (fun k : ℕ ↦ a (2 * k)) := by
    have h := hs_abs.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
    refine h.congr fun k ↦ ?_
    simp only [Function.comp_def, a, pow_mul, neg_one_sq, one_pow]
  have hs_odd : Summable (fun k : ℕ ↦ a (2 * k + 1)) := by
    have h := (hs_abs.comp_injective
      ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))).neg
    refine h.congr fun k ↦ ?_
    simp only [Function.comp_def, a, pow_succ, pow_mul]; ring
  have hsum_pair : HasSum a (∑' k : ℕ, (a (2 * k) + a (2 * k + 1))) := by
    rw [hs_even.tsum_add hs_odd]
    exact hs_even.hasSum.even_add_odd hs_odd.hasSum
  rw [hsum_pair.tsum_eq]
  refine (hs_even.add hs_odd).tsum_pos (fun k ↦ ?_) (0 : ℕ) ?_
  · have ha1 : a (2 * k) = (1 : ℝ) / ((4 * k + 1 : ℝ) ^ 2) := by
      dsimp only [a]; rw [pow_mul, neg_one_sq, one_pow]; push_cast; ring_nf
    have ha2 : a (2 * k + 1) = -((1 : ℝ) / ((4 * k + 3 : ℝ) ^ 2)) := by
      dsimp only [a]; rw [pow_succ, pow_mul, neg_one_sq, one_pow]; push_cast; ring
    rw [ha1, ha2, ← sub_eq_add_neg]
    refine sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) ?_)
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  · simp only [a]; norm_num

/-- Concrete negativity witness: $D(-i) < 0$. -/
theorem blochWigner_neg_I_neg : blochWigner (-Complex.I) < 0 := by
  rw [show -Complex.I = starRingEnd ℂ Complex.I by simp, blochWigner_conj]
  linarith [blochWigner_I_pos]

private lemma continuousAt_blochWigner_of_slit {z₀ : ℂ}
    (h1z : 1 - z₀ ∈ Complex.slitPlane) (hz0 : z₀ ≠ 0) :
    ContinuousAt blochWigner z₀ := by
  have hopen : IsOpen {z : ℂ | 1 - z ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)
  have h1 : ContinuousAt (fun z : ℂ ↦ (polylog 2 z).im) z₀ :=
    Complex.continuous_im.continuousAt.comp
      (continuousOn_polylog_two_slit.continuousAt (hopen.mem_nhds h1z))
  have h2 : ContinuousAt (fun z : ℂ ↦ Complex.arg (1 - z)) z₀ :=
    (Complex.continuousAt_arg h1z).comp (continuous_const.sub continuous_id).continuousAt
  have h3 : ContinuousAt (fun z : ℂ ↦ Real.log ‖z‖) z₀ :=
    (Real.continuousAt_log (norm_ne_zero_iff.mpr hz0)).comp continuous_norm.continuousAt
  exact h1.add (h2.mul h3)

private lemma continuousAt_blochWigner_zero : ContinuousAt blochWigner 0 := by
  rw [ContinuousAt, blochWigner_zero]
  have h1 : Tendsto (fun z : ℂ ↦ (polylog 2 z).im) (𝓝 0) (𝓝 0) := by
    have h0 : ContinuousAt (polylog 2) 0 :=
      continuousOn_polylog_two_closedBall.continuousAt (Metric.closedBall_mem_nhds 0 zero_lt_one)
    rw [ContinuousAt, polylog_zero] at h0
    simpa only [Function.comp_def, Complex.zero_im] using (Complex.continuous_im.tendsto 0).comp h0
  have h2 : Tendsto (fun z : ℂ ↦ Complex.arg (1 - z) * Real.log ‖z‖) (𝓝 0) (𝓝 0) := by
    have hmul : Tendsto (fun z : ℂ ↦ 2 * |‖z‖ * Real.log ‖z‖|) (𝓝 0) (𝓝 0) := by
      have hc : ContinuousAt (fun r : ℝ ↦ 2 * |r * Real.log r|) ‖(0 : ℂ)‖ :=
        continuousAt_const.mul
          (continuous_abs.continuousAt.comp Real.continuous_mul_log.continuousAt)
      have hcomp := (hc.comp (continuous_norm.continuousAt (x := (0 : ℂ)))).tendsto
      simpa only [Function.comp_def, norm_zero, zero_mul, abs_zero, mul_zero] using hcomp
    refine squeeze_zero_norm' ?_ hmul
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
    have hz_lt : ‖z‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have h1z : 1 - z ∈ Complex.slitPlane := by
      simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one (z := -z)
        (by rw [norm_neg]; linarith)
    have hlog_le : ‖Complex.log (1 - z)‖ ≤ 2 * ‖z‖ := by
      have h := Complex.log_inv_eq_integral h1z
      rw [Complex.log_inv _ (Complex.slitPlane_arg_ne_pi h1z)] at h
      have h' : -Complex.log (1 - z) = z * ∫ t : ℝ in (0 : ℝ)..1, (1 - (t : ℂ) * z)⁻¹ := by
        simpa [Complex.real_smul] using h
      rw [← norm_neg, h', norm_mul]
      have hint_le : ‖∫ t : ℝ in (0 : ℝ)..1, (1 - (t : ℂ) * z)⁻¹‖ ≤ 2 * |1 - (0 : ℝ)| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
        rw [Set.uIoc_of_le zero_le_one] at ht
        rw [norm_inv]
        have hden : 1 / 2 ≤ ‖1 - (t : ℂ) * z‖ := by
          have h1 : ‖(1 : ℂ)‖ - ‖(t : ℂ) * z‖ ≤ ‖1 - (t : ℂ) * z‖ := norm_sub_norm_le 1 _
          rw [norm_one, norm_mul, Complex.norm_of_nonneg ht.1.le] at h1
          have htz : t * ‖z‖ ≤ 1 * (1 / 2) :=
            mul_le_mul ht.2 hz_lt.le (norm_nonneg z) zero_le_one
          linarith
        simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hden
      have hint_le' : ‖∫ t : ℝ in (0 : ℝ)..1, (1 - (t : ℂ) * z)⁻¹‖ ≤ 2 := by simpa using hint_le
      nlinarith [norm_nonneg z]
    have harg_le : |Complex.arg (1 - z)| ≤ 2 * ‖z‖ := by
      rw [← Complex.log_im]; exact (Complex.abs_im_le_norm _).trans hlog_le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg z)]
    calc |Complex.arg (1 - z)| * |Real.log ‖z‖|
        ≤ (2 * ‖z‖) * |Real.log ‖z‖| := mul_le_mul_of_nonneg_right harg_le (abs_nonneg _)
      _ = 2 * (‖z‖ * |Real.log ‖z‖|) := by ring
  change Tendsto (fun z : ℂ ↦ (polylog 2 z).im + Complex.arg (1 - z) * Real.log ‖z‖) (𝓝 0) (𝓝 0)
  simpa only [add_zero] using h1.add h2

private lemma inv_one_sub_mem_slitPlane_of_not_slit {z : ℂ} (hz1 : z ≠ 1)
    (h1z : 1 - z ∉ Complex.slitPlane) : 1 - z⁻¹ ∈ Complex.slitPlane := by
  have him : z.im = 0 := by by_contra h; exact h1z (Or.inr (by simp [h]))
  have hre : 1 < z.re := by
    have hle : (1 - z).re ≤ 0 := by by_contra h; exact h1z (Or.inl (not_le.mp h))
    simp only [Complex.sub_re, Complex.one_re] at hle
    exact lt_of_le_of_ne (by linarith) (fun h ↦ hz1 (Complex.ext h.symm (by simp [him])))
  left
  rw [show z = (z.re : ℂ) from Complex.ext rfl (by simp [him]), ← Complex.ofReal_inv]
  simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]
  linarith [inv_lt_one_of_one_lt₀ hre]

/-- The Bloch–Wigner dilogarithm is globally continuous on $\mathbb{C}$. -/
theorem continuous_blochWigner : Continuous blochWigner := by
  rw [continuous_iff_continuousAt]
  intro z₀
  by_cases hz0 : z₀ = 0
  · subst hz0; exact continuousAt_blochWigner_zero
  by_cases hz1 : z₀ = 1
  · subst hz1
    rw [show blochWigner = fun z : ℂ ↦ -blochWigner (1 - z) by
      funext z; linarith [blochWigner_one_sub z]]
    exact ((by simpa using continuousAt_blochWigner_zero :
      ContinuousAt blochWigner (1 - (1 : ℂ))).comp
      (continuous_const.sub continuous_id).continuousAt).neg
  by_cases h1z : 1 - z₀ ∈ Complex.slitPlane
  · exact continuousAt_blochWigner_of_slit h1z hz0
  · rw [show blochWigner = fun z : ℂ ↦ -blochWigner z⁻¹ by
      funext z; linarith [blochWigner_inv z]]
    exact ((continuousAt_blochWigner_of_slit (inv_one_sub_mem_slitPlane_of_not_slit hz1 h1z)
      (inv_ne_zero hz0)).comp (continuousAt_inv₀ hz0)).neg

private lemma hasDerivAt_log_norm_comp {w : ℝ → ℂ} {w' : ℂ} {t : ℝ}
    (hw : HasDerivAt w w' t) (hw0 : w t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ Real.log ‖w s‖) (w' / w t).re t := by
  have hre : HasDerivAt (fun s : ℝ ↦ (w s).re) w'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hw
  have him : HasDerivAt (fun s : ℝ ↦ (w s).im) w'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hw
  have hsq : HasDerivAt (fun s : ℝ ↦ (w s).re ^ 2 + (w s).im ^ 2)
      (2 * (w t).re * w'.re + 2 * (w t).im * w'.im) t := by
    convert (hre.pow 2).add (him.pow 2) using 1; ring
  have hns_pos : 0 < (w t).re ^ 2 + (w t).im ^ 2 := by
    have h := Complex.normSq_pos.mpr hw0
    rwa [Complex.normSq_apply, ← sq, ← sq] at h
  have hfun : (fun s : ℝ ↦ Real.log ‖w s‖) =
      fun s : ℝ ↦ Real.log ((w s).re ^ 2 + (w s).im ^ 2) / 2 := by
    funext s
    rw [← Real.log_sqrt (by positivity), Complex.norm_def, Complex.normSq_apply, ← sq, ← sq]
  rw [hfun]
  refine ((hsq.log hns_pos.ne').div_const 2).congr_deriv ?_
  rw [Complex.div_re, Complex.normSq_apply, ← sq, ← sq]; field_simp [hns_pos.ne']

private lemma hasDerivAt_blochWigner_comp_of_slit {w : ℝ → ℂ} {w' : ℂ} {t : ℝ}
    (hw : HasDerivAt w w' t) (hw0 : w t ≠ 0) (h1w : 1 - w t ∈ Complex.slitPlane) :
    HasDerivAt (fun s ↦ blochWigner (w s))
      (Real.log ‖w t‖ * (-(w' / (1 - w t))).im -
       Real.log ‖1 - w t‖ * (w' / w t).im) t := by
  have hd_poly : HasDerivAt (fun s : ℝ ↦ polylog 2 (w s))
      ((-Complex.log (1 - w t) / w t) * w') t := by
    have h := ((hasDerivAt_polylog_two h1w hw0).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hw
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using h
  have hd_im : HasDerivAt (fun s : ℝ ↦ (polylog 2 (w s)).im)
      (((-Complex.log (1 - w t) / w t) * w').im) t := by
    simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd_poly
  have hd_sub : HasDerivAt (fun s : ℝ ↦ 1 - w s) (-w') t := hw.const_sub (1 : ℂ)
  have hd_arg : HasDerivAt (fun s : ℝ ↦ Complex.arg (1 - w s)) (-(w' / (1 - w t))).im t := by
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd_sub.clog_real h1w)
    have heq : (fun s : ℝ ↦ Complex.arg (1 - w s)) = fun s : ℝ ↦ (Complex.log (1 - w s)).im := by
      funext s; exact (Complex.log_im _).symm
    rw [heq]
    simpa only [Function.comp_def, Complex.imCLM_apply, neg_div] using h
  refine (hd_im.add (hd_arg.mul (hasDerivAt_log_norm_comp hw hw0))).congr_deriv ?_
  rw [show (-Complex.log (1 - w t) / w t) * w' = -(Complex.log (1 - w t) * (w' / w t)) by ring,
    Complex.neg_im, Complex.mul_im, Complex.log_re, Complex.log_im]
  ring

/-- Global cut-free real-differentiability of the Bloch–Wigner dilogarithm along any
differentiable curve $w \colon \mathbb{R} \to \mathbb{C}$ avoiding $0$ and $1$:
$\frac{d}{dt} D(w(t)) = \log\|w(t)\|\,\mathrm{Im}\!\left(-\frac{w'(t)}{1 - w(t)}\right) -
\log\|1 - w(t)\|\,\mathrm{Im}\!\left(\frac{w'(t)}{w(t)}\right)$. -/
theorem hasDerivAt_blochWigner_comp {w : ℝ → ℂ} {w' : ℂ} {t : ℝ}
    (hw : HasDerivAt w w' t) (hw0 : w t ≠ 0) (hw1 : w t ≠ 1) :
    HasDerivAt (fun s ↦ blochWigner (w s))
      (Real.log ‖w t‖ * (-(w' / (1 - w t))).im -
       Real.log ‖1 - w t‖ * (w' / w t).im) t := by
  by_cases h1w : 1 - w t ∈ Complex.slitPlane
  · exact hasDerivAt_blochWigner_comp_of_slit hw hw0 h1w
  · rw [show (fun s : ℝ ↦ blochWigner (w s)) = fun s : ℝ ↦ -blochWigner (w s)⁻¹ by
      funext s; linarith [blochWigner_inv (w s)]]
    have hd := (hasDerivAt_blochWigner_comp_of_slit (hw.inv hw0) (inv_ne_zero hw0)
      (inv_one_sub_mem_slitPlane_of_not_slit hw1 h1w)).neg
    refine hd.congr_deriv ?_
    simp only [Pi.inv_apply]
    have h1w0 : 1 - w t ≠ 0 := sub_ne_zero.mpr hw1.symm
    have hsub_ne : 1 - (w t)⁻¹ ≠ 0 := fun h ↦
      hw1 (by simpa using congrArg Inv.inv (eq_of_sub_eq_zero h).symm)
    have hquot1 : (-w' / (w t) ^ 2) / (w t)⁻¹ = -(w' / w t) := by field_simp [hw0]
    have hquot2 : -((-w' / (w t) ^ 2) / (1 - (w t)⁻¹)) = -(w' / w t) - w' / (1 - w t) := by
      field_simp [hw0, h1w0, hsub_ne]; ring
    have hlog2 : Real.log ‖1 - (w t)⁻¹‖ = Real.log ‖1 - w t‖ - Real.log ‖w t‖ := by
      rw [show 1 - (w t)⁻¹ = -(1 - w t) / w t by field_simp [hw0]; ring, norm_div, norm_neg,
        Real.log_div (norm_ne_zero_iff.mpr h1w0) (norm_ne_zero_iff.mpr hw0)]
    rw [hquot1, hquot2, norm_inv, Real.log_inv, hlog2]
    simp only [Complex.sub_im, Complex.neg_im]; ring

end BlochWigner

end TauCeti.Polylog
