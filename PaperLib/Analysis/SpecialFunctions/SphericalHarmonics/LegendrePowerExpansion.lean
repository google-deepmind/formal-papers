module

public import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Basic
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import PaperLib.Analysis.Approximation.LegendreProjection
import PaperLib.Analysis.Polynomial.BernsteinEnvelope
import PaperLib.Analysis.SpecialFunctions.GammaRatioAsymp
import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.AdditionTheorem
import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Orthogonality
import PaperLib.NumericalAnalysis.Quadrature.GaussLobattoLebesgue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Legendre Series of Singular Binomial Powers and the Rayleigh–Bauer Plane-Wave Expansion

Develops the Rodrigues integration-by-parts identity for classical Legendre polynomials, the
Gradshteyn–Ryzhik evaluation of Legendre moments of singular binomial powers $(1 - x)^{a - 1}$ for
$\mathrm{Re}(a) > 0$, the Bonnet partial-sum shift identity, Stirling bounds and sharp convergence
and divergence regimes for $\sum_{\ell = 0}^{\infty} c_\ell(a) P_\ell(\mu)$, and the finite
polynomial and Rayleigh–Bauer plane-wave Legendre expansions under standard Lean axioms.

## Main declarations

* `Polynomial.integral_mul_legendre_eq_iteratedDeriv`,
  `Polynomial.integral_mul_legendre_eq_iteratedDeriv_one_sub_sq`,
  `Polynomial.tendstoUniformlyOn_sum_mul_legendre_of_continuousOn`,
  `Polynomial.hasSum_mul_legendre_of_continuousOn`.
* `Polynomial.legendrePowerCoeff`, `Polynomial.legendrePowerCoeff_def`,
  `Polynomial.legendrePowerCoeff_zero`, `Polynomial.legendrePowerCoeff_eq_zero_of_lt`,
  `Polynomial.legendrePowerCoeff_eq_gamma_div`,
  `Polynomial.intervalIntegrable_one_sub_cpow_mul_legendre`,
  `Polynomial.integral_one_sub_cpow_mul_legendre`.
* `Polynomial.one_sub_mul_sum_legendrePowerCoeff`, `Polynomial.exists_norm_legendrePowerCoeff_le`,
  `Polynomial.tendstoUniformlyOn_legendrePowerCoeff_of_one_lt_re`,
  `Polynomial.hasSum_legendrePowerCoeff_of_one_lt_re`,
  `Polynomial.tendsto_sum_legendrePowerCoeff_of_one_fourth_lt_re`,
  `Polynomial.summable_norm_legendrePowerCoeff_mul_legendre_of_three_fourths_lt_re`,
  `Polynomial.hasSum_legendrePowerCoeff_of_three_fourths_lt_re`,
  `Polynomial.tendsto_sum_legendrePowerCoeff_neg_one_of_one_half_lt_re`,
  `Polynomial.four_le_norm_legendrePowerCoeff_one_eighth_even_zero`,
  `Polynomial.not_exists_tendsto_sum_legendrePowerCoeff_one_eighth_zero`.
* `Polynomial.one_sub_pow_eq_sum_legendrePowerCoeff`,
  `Polynomial.integral_exp_mul_legendre_eq_sphericalBesselJ`,
  `Polynomial.tendstoUniformlyOn_legendre_sphericalBesselJ_exp`,
  `Polynomial.hasSum_legendre_sphericalBesselJ_exp`.

## References

* Martin Pijnenburg, Giulia Cusin, Cyril Pitrou, Jean-Philippe Uzan, *Rutherford scattering of
  quantum and classical fields*, arXiv:2211.14113 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Nat Real Topology

namespace Polynomial

/-! ### Rodrigues Integration by Parts and Uniform Legendre Completeness -/

private theorem dvd_iterate_derivative_sub_pow_mul (c : ℝ) :
    ∀ (j r : ℕ) (R : ℝ[X]), (X - C c) ^ (r - j) ∣ (derivative^[j] ((X - C c) ^ r * R))
  | 0, _, _ => by simp
  | _ + 1, 0, _ => by simp
  | j + 1, m + 1, R => by
      rw [Function.iterate_succ_apply, show derivative ((X - C c) ^ (m + 1) * R) =
          (X - C c) ^ m * (C ((m + 1 : ℕ) : ℝ) * R + (X - C c) * derivative R) by
        rw [derivative_mul, derivative_pow, show derivative (X - C c) = 1 by simp, mul_one]
        push_cast; ring, Nat.succ_sub_succ_eq_sub]
      exact dvd_iterate_derivative_sub_pow_mul c j m _

private theorem exists_rodrigues_sub_one_pow (ℓ j : ℕ) :
    ∃ R : ℝ[X], derivative^[j] ((X ^ 2 - 1 : ℝ[X]) ^ ℓ) = (X - 1) ^ (ℓ - j) * R := by
  have hfac : (X ^ 2 - 1 : ℝ[X]) ^ ℓ = (X - C 1) ^ ℓ * (X + 1) ^ ℓ := by
    rw [map_one, ← mul_pow]; congr 1; ring
  obtain ⟨R, hR⟩ := dvd_iterate_derivative_sub_pow_mul 1 j ℓ ((X + 1) ^ ℓ)
  exact ⟨R, by simpa [hfac] using hR⟩

private theorem eval_rodrigues_deriv_endpoints {ℓ j : ℕ} (hj : j < ℓ) :
    (derivative^[j] ((X ^ 2 - 1 : ℝ[X]) ^ ℓ)).eval 1 = 0 ∧
      (derivative^[j] ((X ^ 2 - 1 : ℝ[X]) ^ ℓ)).eval (-1) = 0 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨R, hR⟩ := exists_rodrigues_sub_one_pow ℓ j
    rw [hR, eval_mul, eval_pow, eval_sub, eval_X, eval_one, sub_self,
      zero_pow (Nat.sub_ne_zero_of_lt hj), zero_mul]
  · have hfac : (X ^ 2 - 1 : ℝ[X]) ^ ℓ = (X - C (-1)) ^ ℓ * (X - 1) ^ ℓ := by
      rw [map_neg, map_one, sub_neg_eq_add, ← mul_pow]; congr 1; ring
    obtain ⟨R, hR⟩ := dvd_iterate_derivative_sub_pow_mul (-1) j ℓ ((X - 1) ^ ℓ)
    rw [hfac, hR, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self,
      zero_pow (Nat.sub_ne_zero_of_lt hj), zero_mul]

private theorem hasDerivAt_telescoping_poly (ℓ : ℕ) (g : ℕ → ℝ → ℂ) (Q : ℝ[X]) (x : ℝ)
    (hg : ∀ k < ℓ, HasDerivAt (g k) (g (k + 1) x) x) :
    HasDerivAt (fun y : ℝ ↦ ∑ k ∈ Finset.range ℓ,
        (-1 : ℂ) ^ k * g k y * (((derivative^[ℓ - 1 - k] Q).eval y : ℝ) : ℂ))
      (g 0 x * (((derivative^[ℓ] Q).eval x : ℝ) : ℂ) -
        (-1 : ℂ) ^ ℓ * g ℓ x * ((Q.eval x : ℝ) : ℂ)) x := by
  cases ℓ with
  | zero => simpa using hasDerivAt_const x (0 : ℂ)
  | succ m =>
      let A : ℕ → ℂ := fun k ↦
        (-1 : ℂ) ^ k * g k x * (((derivative^[m + 1 - k] Q).eval x : ℝ) : ℂ)
      have hterm : ∀ k ∈ Finset.range (m + 1), HasDerivAt
          (fun y : ℝ ↦ (-1 : ℂ) ^ k * g k y * (((derivative^[m - k] Q).eval y : ℝ) : ℂ))
          (A k - A (k + 1)) x := fun k hk ↦ by
        have hiter : derivative (derivative^[m - k] Q) = derivative^[m + 1 - k] Q := by
          rw [← Function.iterate_succ_apply' derivative (m - k) Q]; congr 1
          have := Finset.mem_range.mp hk; omega
        have hdQ : HasDerivAt (fun y : ℝ ↦ (((derivative^[m - k] Q).eval y : ℝ) : ℂ))
            (((derivative^[m + 1 - k] Q).eval x : ℝ) : ℂ) x := by
          simpa [hiter] using ((derivative^[m - k] Q).hasDerivAt x).ofReal_comp
        refine (((hg k (Finset.mem_range.mp hk)).const_mul ((-1 : ℂ) ^ k)).mul hdQ).congr_deriv ?_
        dsimp only [A]
        rw [show m + 1 - (k + 1) = m - k by have := Finset.mem_range.mp hk; omega, pow_succ]; ring
      have hsum := HasDerivAt.sum hterm
      rw [Finset.sum_range_sub'] at hsum
      exact (hsum.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)).congr_deriv
        (by simp [A])

/-- Rodrigues integration-by-parts formula for Legendre moments of a $C^\ell$ function. -/
theorem integral_mul_legendre_eq_iteratedDeriv (ℓ : ℕ) {f : ℝ → ℂ} (hf : ContDiff ℝ ℓ f) :
    ∫ x in (-1 : ℝ)..1, f x * (((legendre ℓ).eval x : ℝ) : ℂ) =
      ((-1 : ℂ) ^ ℓ / ((2 ^ ℓ * ℓ.factorial : ℕ) : ℂ)) *
        ∫ x in (-1 : ℝ)..1, iteratedDeriv ℓ f x * (((x ^ 2 - 1) ^ ℓ : ℝ) : ℂ) := by
  let Q : ℝ[X] := (X ^ 2 - 1) ^ ℓ
  let F : ℝ → ℂ := fun y ↦ ∑ k ∈ Finset.range ℓ,
    (-1 : ℂ) ^ k * iteratedDeriv k f y * (((derivative^[ℓ - 1 - k] Q).eval y : ℝ) : ℂ)
  have hrod (x : ℝ) : (((derivative^[ℓ] Q).eval x : ℝ) : ℂ) =
      ((2 ^ ℓ * ℓ.factorial : ℕ) : ℂ) * (((legendre ℓ).eval x : ℝ) : ℂ) := by
    simpa [Q] using congr_arg (fun p : ℝ[X] ↦ ((p.eval x : ℝ) : ℂ))
      (rodrigues_legendre_real ℓ).symm
  have hd (x : ℝ) : HasDerivAt F (f x * (((derivative^[ℓ] Q).eval x : ℝ) : ℂ) -
      (-1 : ℂ) ^ ℓ * iteratedDeriv ℓ f x * ((Q.eval x : ℝ) : ℂ)) x := by
    simpa [F] using hasDerivAt_telescoping_poly ℓ (fun k ↦ iteratedDeriv k f) Q x fun k hk ↦ by
      rw [iteratedDeriv_succ]
      exact (hf.differentiable_iteratedDeriv k (by exact_mod_cast hk)).differentiableAt.hasDerivAt
  have hint1 : IntervalIntegrable
      (fun x : ℝ ↦ f x * (((derivative^[ℓ] Q).eval x : ℝ) : ℂ)) volume (-1) 1 :=
    (hf.continuous.mul (by fun_prop)).intervalIntegrable (-1) 1
  have hint2 : IntervalIntegrable
      (fun x : ℝ ↦ (-1 : ℂ) ^ ℓ * iteratedDeriv ℓ f x * ((Q.eval x : ℝ) : ℂ)) volume (-1) 1 :=
    ((continuous_const.mul (hf.continuous_iteratedDeriv ℓ le_rfl)).mul
      (by fun_prop)).intervalIntegrable (-1) 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x) (hint1.sub hint2)
  have hb1 : F 1 = 0 := Finset.sum_eq_zero fun k hk ↦ by
    rw [(eval_rodrigues_deriv_endpoints (by have := Finset.mem_range.mp hk; omega)).1,
      Complex.ofReal_zero, mul_zero]
  have hb2 : F (-1) = 0 := Finset.sum_eq_zero fun k hk ↦ by
    rw [(eval_rodrigues_deriv_endpoints (by have := Finset.mem_range.mp hk; omega)).2,
      Complex.ofReal_zero, mul_zero]
  rw [hb1, hb2, sub_zero, intervalIntegral.integral_sub hint1 hint2] at hftc
  have heq := sub_eq_zero.mp hftc
  have hlhs : (∫ x in (-1 : ℝ)..1, f x * (((derivative^[ℓ] Q).eval x : ℝ) : ℂ)) =
      ((2 ^ ℓ * ℓ.factorial : ℕ) : ℂ) *
        ∫ x in (-1 : ℝ)..1, f x * (((legendre ℓ).eval x : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by rw [hrod x]; ring
  have hrhs : (∫ x in (-1 : ℝ)..1, (-1 : ℂ) ^ ℓ * iteratedDeriv ℓ f x * ((Q.eval x : ℝ) : ℂ)) =
      (-1 : ℂ) ^ ℓ * ∫ x in (-1 : ℝ)..1, iteratedDeriv ℓ f x * (((x ^ 2 - 1) ^ ℓ : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by dsimp [Q]; simp [mul_assoc]
  rw [hlhs, hrhs] at heq
  have h2 : ((2 ^ ℓ * ℓ.factorial : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (by positivity) (Nat.factorial_ne_zero ℓ)
  rw [div_mul_eq_mul_div, eq_div_iff h2, mul_comm _ (((2 ^ ℓ * ℓ.factorial : ℕ) : ℂ)), heq]

/-- Sign-absorbed Rodrigues integration-by-parts formula with weight $(1 - x^2)^\ell$. -/
theorem integral_mul_legendre_eq_iteratedDeriv_one_sub_sq (ℓ : ℕ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ℓ f) :
    ∫ x in (-1 : ℝ)..1, f x * (((legendre ℓ).eval x : ℝ) : ℂ) =
      (1 / ((2 ^ ℓ * ℓ.factorial : ℕ) : ℂ)) *
        ∫ x in (-1 : ℝ)..1, iteratedDeriv ℓ f x * (((1 - x ^ 2) ^ ℓ : ℝ) : ℂ) := by
  rw [integral_mul_legendre_eq_iteratedDeriv ℓ hf, div_mul_eq_mul_div, one_div, inv_mul_eq_div]
  congr 1; rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hpow : (-1 : ℂ) ^ ℓ * (((x ^ 2 - 1) ^ ℓ : ℝ) : ℂ) = (((1 - x ^ 2) ^ ℓ : ℝ) : ℂ) := by
    push_cast; rw [← mul_pow]; congr 1; ring
  rw [← mul_assoc, mul_comm ((-1 : ℂ) ^ ℓ), mul_assoc, hpow]

private theorem tendsto_sum_finset_zero {ι α : Type*} (s : Finset ι) {g : ι → α → ℂ}
    {l : Filter α} (hg : ∀ i ∈ s, Tendsto (g i) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, g i x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert j t hjt ih =>
      simp_rw [Finset.sum_insert hjt]
      simpa using (hg j (Finset.mem_insert_self j t)).add
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℂ) (a b : ℝ)
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, g i x) = ∑ i ∈ s, ∫ x in a..b, g i x := by
  classical
  have h : IntervalIntegrable (fun x ↦ ∑ i ∈ s, g i x) volume a b ∧
      (∫ x in a..b, ∑ i ∈ s, g i x) = ∑ i ∈ s, ∫ x in a..b, g i x := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j t hjt ih =>
        obtain ⟨ht_int, ht_eq⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
        have hj_int := hg j (Finset.mem_insert_self j t)
        simp_rw [Finset.sum_insert hjt]
        exact ⟨hj_int.add ht_int, by rw [intervalIntegral.integral_add hj_int ht_int, ht_eq]⟩
  exact h.2

private theorem tendsto_intervalIntegral_of_tendstoUniformlyOn {F : ℕ → ℝ → ℂ} {g : ℝ → ℂ}
    (hunif : TendstoUniformlyOn F g atTop (Set.Icc (-1 : ℝ) 1))
    (hF_cont : ∀ N : ℕ, ContinuousOn (F N) (Set.Icc (-1 : ℝ) 1)) :
    Tendsto (fun N : ℕ ↦ ∫ x in (-1 : ℝ)..1, F N x) atTop (𝓝 (∫ x in (-1 : ℝ)..1, g x)) := by
  have hg_cont := hunif.continuousOn (Eventually.of_forall hF_cont).frequently
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp hunif) (ε / 3) (by positivity))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hint_N : IntervalIntegrable (F N) volume (-1) 1 := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le (by norm_num)]; exact hF_cont N
  have hint_g : IntervalIntegrable g volume (-1) 1 := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le (by norm_num)]; exact hg_cont
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hint_N hint_g]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
    (C := ε / 3) fun x hx ↦ by
      have hx' := Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx)
      have hd := hN₀ N hN x hx'; rw [dist_eq_norm, norm_sub_rev] at hd; exact hd.le
  rw [show |1 - (-1 : ℝ)| = 2 by norm_num] at hle; linarith

/-- Uniform convergence on $[-1, 1]$ of the Legendre series of any continuous function whose
Legendre coefficients are absolutely summable. -/
theorem tendstoUniformlyOn_sum_mul_legendre_of_continuousOn {f : ℝ → ℂ} {c : ℕ → ℂ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) (hc : Summable fun ℓ : ℕ ↦ ‖c ℓ‖)
    (hcoeff : ∀ ℓ : ℕ, (((2 * (ℓ : ℝ) + 1) / 2 : ℝ) : ℂ) *
      (∫ x in (-1 : ℝ)..1, f x * (((legendre ℓ).eval x : ℝ) : ℂ)) = c ℓ) :
    TendstoUniformlyOn
      (fun (N : ℕ) (x : ℝ) ↦ ∑ ℓ ∈ Finset.range N, c ℓ * (((legendre ℓ).eval x : ℝ) : ℂ))
      f atTop (Set.Icc (-1 : ℝ) 1) := by
  let P : ℕ → ℝ → ℂ := fun ℓ x ↦ ((legendre ℓ).eval x : ℝ)
  have hP_cont (ℓ : ℕ) : Continuous (P ℓ) := Complex.continuous_ofReal.comp (legendre ℓ).continuous
  have hunif : TendstoUniformlyOn (fun (N : ℕ) (x : ℝ) ↦ ∑ ℓ ∈ Finset.range N, c ℓ * P ℓ x)
      (fun x : ℝ ↦ ∑' ℓ : ℕ, c ℓ * P ℓ x) atTop (Set.Icc (-1 : ℝ) 1) :=
    tendstoUniformlyOn_tsum_nat hc fun ℓ x hx ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (abs_legendre_eval_le_one ℓ hx)
  let S : ℝ → ℂ := fun x ↦ ∑' ℓ : ℕ, c ℓ * P ℓ x
  have hS_cont : ContinuousOn S (Set.Icc (-1 : ℝ) 1) := hunif.continuousOn
    (Eventually.of_forall fun N ↦ (by fun_prop : Continuous fun x ↦
      ∑ ℓ ∈ Finset.range N, c ℓ * P ℓ x).continuousOn).frequently
  have horth (n : ℕ) : ∫ x in Set.Ioo (-1 : ℝ) 1,
      (S x - f x) * ((Real.assocLegendre ((0 : ℤ).natAbs + n) 0 x : ℝ) : ℂ) = 0 := by
    have hunif_n : TendstoUniformlyOn
        (fun (N : ℕ) (x : ℝ) ↦ (∑ ℓ ∈ Finset.range N, c ℓ * P ℓ x) * P n x)
        (fun x : ℝ ↦ S x * P n x) atTop (Set.Icc (-1 : ℝ) 1) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif) ε hε] with N hN x hx
      have hd : ‖S x - ∑ ℓ ∈ Finset.range N, c ℓ * P ℓ x‖ < ε := by
        simpa [dist_eq_norm] using hN x hx
      rw [dist_eq_norm, ← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (norm_nonneg _) (abs_legendre_eval_le_one n hx)).trans_lt hd
    have hSn := tendsto_intervalIntegral_of_tendstoUniformlyOn hunif_n fun N ↦
      (by fun_prop : Continuous fun x ↦ (∑ ℓ ∈ Finset.range N, c ℓ * P ℓ x) * P n x).continuousOn
    have hev : ∀ᶠ N : ℕ in atTop, (∫ x in (-1 : ℝ)..1,
        (∑ ℓ ∈ Finset.range N, c ℓ * P ℓ x) * P n x) = ∫ x in (-1 : ℝ)..1, f x * P n x := by
      filter_upwards [eventually_gt_atTop n] with N hN
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [intervalIntegral_finset_sum (Finset.range N) (fun ℓ x ↦ c ℓ * (P ℓ x * P n x)) (-1) 1
        fun ℓ _ ↦ (by fun_prop : Continuous fun x ↦ c ℓ * (P ℓ x * P n x)).intervalIntegrable _ _]
      have horth_real (ℓ : ℕ) : c ℓ * (∫ x in (-1 : ℝ)..1, P ℓ x * P n x) =
          if ℓ = n then c n * ((2 / (2 * (n : ℝ) + 1) : ℝ) : ℂ) else 0 := by
        have h1 : (fun x : ℝ ↦ P ℓ x * P n x) =
            fun x : ℝ ↦ (((legendre ℓ).eval x * (legendre n).eval x : ℝ) : ℂ) :=
          _root_.funext fun x ↦ by dsimp only [P]; exact (Complex.ofReal_mul _ _).symm
        rw [h1, intervalIntegral.integral_ofReal, integral_legendre_mul_legendre]
        split_ifs with hℓn; · subst hℓn; rfl
        · simp
      simp_rw [intervalIntegral.integral_const_mul, horth_real, Finset.sum_ite_eq']
      simp only [Finset.mem_range.mpr hN, ↓reduceIte]
      rw [← hcoeff n, mul_comm _ (∫ x in (-1 : ℝ)..1, f x * P n x), mul_assoc]
      have hunit : (((2 * (n : ℝ) + 1) / 2 : ℝ) : ℂ) * ((2 / (2 * (n : ℝ) + 1) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul]
        exact_mod_cast (div_mul_div_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)).trans
          (div_self (by positivity))
      rw [hunit, mul_one]
    have hIntEq := tendsto_nhds_unique hSn (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    have hInt_S : IntervalIntegrable (fun x ↦ S x * P n x) volume (-1) 1 := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le (by norm_num)]
      exact hS_cont.mul (hP_cont n).continuousOn
    have hInt_f : IntervalIntegrable (fun x ↦ f x * P n x) volume (-1) 1 := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le (by norm_num)]
      exact hf.mul (hP_cont n).continuousOn
    have hdiff0 : ∫ x in (-1 : ℝ)..1, (S x - f x) * P n x = 0 := by
      simp_rw [sub_mul]; rw [intervalIntegral.integral_sub hInt_S hInt_f, hIntEq, sub_self]
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo] at hdiff0
    simpa [P, Real.assocLegendre_zero_right] using hdiff0
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hS_cont.sub hf)
  have hLp : MemLp (fun x : ℝ ↦ S x - f x) 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    MeasureTheory.MemLp.of_bound
      (((hS_cont.sub hf).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) M
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ hM x (Ioo_subset_Icc_self hx))
  have hae : (fun x ↦ S x - f x) =ᵐ[volume.restrict (Set.Icc (-1 : ℝ) 1)] 0 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact SphericalHarmonic.ae_eq_zero_of_forall_integral_assocLegendre_eq_zero 0 hLp horth
  exact hunif.congr_right fun x hx ↦ sub_eq_zero.mp
    (Measure.eqOn_Icc_of_ae_eq volume (by norm_num) hae (hS_cont.sub hf) continuousOn_const hx)

/-- Pointwise absolute convergence (`HasSum`) on $[-1, 1]$ of the Legendre series of a continuous
function whose Legendre coefficients are absolutely summable. -/
theorem hasSum_mul_legendre_of_continuousOn {f : ℝ → ℂ} {c : ℕ → ℂ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) (hc : Summable fun ℓ : ℕ ↦ ‖c ℓ‖)
    (hcoeff : ∀ ℓ : ℕ, (((2 * (ℓ : ℝ) + 1) / 2 : ℝ) : ℂ) *
      (∫ x in (-1 : ℝ)..1, f x * (((legendre ℓ).eval x : ℝ) : ℂ)) = c ℓ)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun ℓ : ℕ ↦ c ℓ * (((legendre ℓ).eval x : ℝ) : ℂ)) (f x) := by
  have hsum_norm : Summable fun ℓ : ℕ ↦ ‖c ℓ * (((legendre ℓ).eval x : ℝ) : ℂ)‖ :=
    hc.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ℓ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (abs_legendre_eval_le_one ℓ hx)
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsum_norm]
  exact (tendstoUniformlyOn_sum_mul_legendre_of_continuousOn hf hc hcoeff).tendsto_at hx

/-! ### Legendre Moments of Singular Binomial Powers `(1 - x) ^ (a - 1)` -/

/-- The $\ell$-th Legendre series coefficient of the binomial power $(1 - x)^{a - 1}$:
$c_\ell(a) = 2^{a - 1} (2\ell + 1) \Gamma(a) (1 - a)_\ell / \Gamma(\ell + 1 + a)$. -/
def legendrePowerCoeff (a : ℂ) (ℓ : ℕ) : ℂ :=
  (2 : ℂ) ^ (a - 1) * (2 * (ℓ : ℂ) + 1) *
    Complex.Gamma a * (ascPochhammer ℂ ℓ).eval (1 - a) / Complex.Gamma ((ℓ : ℂ) + 1 + a)

/-- Definitional unfolding of `Polynomial.legendrePowerCoeff`. -/
theorem legendrePowerCoeff_def (a : ℂ) (ℓ : ℕ) :
    legendrePowerCoeff a ℓ =
      (2 : ℂ) ^ (a - 1) * (2 * (ℓ : ℂ) + 1) *
        Complex.Gamma a * (ascPochhammer ℂ ℓ).eval (1 - a) /
          Complex.Gamma ((ℓ : ℂ) + 1 + a) := by
  rfl

/-- Zero-mode evaluation $c_0(a) = 2^{a - 1} / a$ away from nonpositive integer poles. -/
theorem legendrePowerCoeff_zero {a : ℂ} (ha : ∀ k : ℕ, a + (k : ℂ) ≠ 0) :
    legendrePowerCoeff a 0 = (2 : ℂ) ^ (a - 1) / a := by
  have ha0 : a ≠ 0 := by simpa using ha 0
  have hG : Complex.Gamma a ≠ 0 :=
    Complex.Gamma_ne_zero fun m hm ↦ ha m (by linear_combination hm)
  rw [legendrePowerCoeff_def]
  simp only [Nat.cast_zero, mul_zero, zero_add, ascPochhammer_zero, eval_one, mul_one]
  rw [show (1 : ℂ) + a = a + 1 by ring, Complex.Gamma_add_one a ha0]; field_simp [ha0, hG]

private theorem eval_ascPochhammer_neg_nat_eq_zero :
    ∀ {n ℓ : ℕ}, n < ℓ → (ascPochhammer ℂ ℓ).eval (-(n : ℂ)) = 0
  | _, 0, h => by omega
  | n, k + 1, h => by
      rw [ascPochhammer_succ_eval]
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
      · rw [eval_ascPochhammer_neg_nat_eq_zero hlt, zero_mul]
      · simp

/-- Truncation of `legendrePowerCoeff ((n : ℂ) + 1) ℓ` for $\ell > n$. -/
theorem legendrePowerCoeff_eq_zero_of_lt {n ℓ : ℕ} (hnℓ : n < ℓ) :
    legendrePowerCoeff ((n : ℂ) + 1) ℓ = 0 := by
  rw [legendrePowerCoeff_def, show (1 : ℂ) - ((n : ℂ) + 1) = -(n : ℂ) by ring,
    eval_ascPochhammer_neg_nat_eq_zero hnℓ, mul_zero, zero_div]

/-- Gamma-ratio representation of `legendrePowerCoeff` when $1 - a \notin -\mathbb{N}$. -/
theorem legendrePowerCoeff_eq_gamma_div {a : ℂ} (ha : ∀ k : ℕ, 1 - a + (k : ℂ) ≠ 0) (ℓ : ℕ) :
    legendrePowerCoeff a ℓ =
      (2 : ℂ) ^ (a - 1) * (2 * (ℓ : ℂ) + 1) *
        (Complex.Gamma a * Complex.Gamma ((ℓ : ℂ) + 1 - a)) /
          (Complex.Gamma (1 - a) * Complex.Gamma ((ℓ : ℂ) + 1 + a)) := by
  have hz : ∀ k : ℕ, (1 - a) ≠ -(k : ℂ) := fun k hk ↦ ha k (by linear_combination hk)
  have hpoch := (Complex.Gamma_add_nat_div_Gamma_eq (n := ℓ) (1 - a) hz).symm
  rw [show (1 - a) + (ℓ : ℂ) = (ℓ : ℂ) + 1 - a by ring] at hpoch
  rw [legendrePowerCoeff_def, hpoch]; ring

private theorem legendrePowerCoeff_succ {a : ℂ} (ha : ∀ k : ℕ, a + (k : ℂ) ≠ 0) (ℓ : ℕ) :
    legendrePowerCoeff a (ℓ + 1) = ((2 * (ℓ : ℂ) + 3) / (2 * (ℓ : ℂ) + 1)) *
      (((ℓ : ℂ) + 1 - a) / ((ℓ : ℂ) + 1 + a)) * legendrePowerCoeff a ℓ := by
  have h2ℓ1 : (2 * (ℓ : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * (ℓ : ℝ) + 1) ≠ 0)
  have hℓa : ((ℓ : ℂ) + 1 + a) ≠ 0 := fun h ↦ ha (ℓ + 1) (by push_cast; linear_combination h)
  have hG : Complex.Gamma ((ℓ : ℂ) + 1 + a) ≠ 0 := Complex.Gamma_ne_zero fun j hj ↦
    ha (ℓ + 1 + j) (by push_cast; linear_combination hj)
  rw [legendrePowerCoeff_def, legendrePowerCoeff_def, ascPochhammer_succ_eval, Nat.cast_add,
    Nat.cast_one, show (ℓ : ℂ) + 1 + 1 + a = ((ℓ : ℂ) + 1 + a) + 1 by ring,
    Complex.Gamma_add_one _ hℓa]
  field_simp [h2ℓ1, hℓa, hG]; ring

private theorem norm_ofReal_cpow_of_pos {r : ℝ} (hr : 0 < r) (w : ℂ) :
    ‖(r : ℂ) ^ w‖ = r ^ w.re := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    ← Complex.ofReal_log hr.le, Complex.norm_exp, Real.rpow_def_of_pos hr]
  congr 1; simp [Complex.mul_re]

private theorem tendsto_one_sub_rpow_nhds_one {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ (1 - x) ^ p) (𝓝 (1 : ℝ)) (𝓝 0) := by
  have h1 := Real.continuousAt_rpow_const 0 p (Or.inr hp.le)
  rw [ContinuousAt, Real.zero_rpow hp.ne'] at h1
  exact h1.comp (by simpa using (by fun_prop : Continuous fun x : ℝ ↦ 1 - x).tendsto (1 : ℝ))

private theorem hasDerivAt_one_sub_cpow (w : ℂ) {x : ℝ} (hx : x < 1) :
    HasDerivAt (fun y : ℝ ↦ ((1 - y : ℝ) : ℂ) ^ w) (-w * ((1 - x : ℝ) : ℂ) ^ (w - 1)) x := by
  have hpos : 0 < 1 - x := sub_pos.mpr hx
  have heq : (fun y : ℝ ↦ ((1 - y : ℝ) : ℂ) ^ w) =ᶠ[𝓝 x]
      fun y : ℝ ↦ Complex.exp (((Real.log (1 - y) : ℝ) : ℂ) * w) := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (sub_pos.mpr hy).ne'),
      ← Complex.ofReal_log (sub_pos.mpr hy).le]
  have hdlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-1 / (1 - x)) x := by
    simpa using ((hasDerivAt_id x).const_sub (1 : ℝ)).log hpos.ne'
  refine ((((hdlog.ofReal_comp).mul_const w).cexp).congr_of_eventuallyEq heq).congr_deriv ?_
  have hx0 : ((1 - x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  rw [Complex.ofReal_log hpos.le, ← Complex.cpow_def_of_ne_zero hx0,
    show w - 1 = w + -1 by ring, Complex.cpow_add _ _ hx0, Complex.cpow_neg_one]
  push_cast; field_simp [hx0]

private theorem intervalIntegrable_one_sub_cpow_mul_continuous {w : ℂ} (hw : -1 < w.re)
    {g : ℝ → ℂ} (hg : Continuous g) :
    IntervalIntegrable (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) ^ w * g x) volume (-1) 1 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  have hcomp : IntervalIntegrable (fun x : ℝ ↦ (1 - x) ^ w.re) volume (-1) 1 := by
    have h1 := IntervalIntegrable.comp_sub_left
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 2) hw) 1 (h := eNorm_ne_top)
    simpa [show (1 : ℝ) - 0 = 1 by ring, show (1 : ℝ) - 2 = -1 by ring] using h1.symm
  have hcont_on : ContinuousOn (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) ^ w * g x) (Set.Ioo (-1 : ℝ) 1) :=
    fun x hx ↦
      ((hasDerivAt_one_sub_cpow w hx.2).continuousAt.mul hg.continuousAt).continuousWithinAt
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) ^ w * g x)
      (volume.restrict (Set.uIoc (-1 : ℝ) 1)) := by
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hcont_on.aestronglyMeasurable measurableSet_Ioo
  refine (hcomp.mul_const M).mono_fun' hmeas ?_
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
  dsimp only; rw [norm_mul, norm_ofReal_cpow_of_pos (sub_pos.mpr hx.2)]
  exact mul_le_mul_of_nonneg_left (hM x (Ioo_subset_Icc_self hx))
    (Real.rpow_nonneg (sub_pos.mpr hx.2).le _)

/-- Integrability of $(1 - x)^{a - 1} P_\ell(x)$ on $(-1, 1)$ for $\mathrm{Re}(a) > 0$. -/
theorem intervalIntegrable_one_sub_cpow_mul_legendre {a : ℂ} (ha : 0 < a.re) (ℓ : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) ^ (a - 1) * (((legendre ℓ).eval x : ℝ) : ℂ)) volume (-1) 1 :=
  intervalIntegrable_one_sub_cpow_mul_continuous
    (by rw [Complex.sub_re, Complex.one_re]; linarith)
    (Complex.continuous_ofReal.comp (legendre ℓ).continuous)

/-- Gradshteyn–Ryzhik 7.127: exact Legendre series coefficients of $(1 - x)^{a - 1}$ on $[-1, 1]$
for all $a \in \mathbb{C}$ with $\mathrm{Re}(a) > 0$ and all degrees $\ell \in \mathbb{N}$. -/
theorem integral_one_sub_cpow_mul_legendre {a : ℂ} (ha : 0 < a.re) (ℓ : ℕ) :
    (((2 * (ℓ : ℝ) + 1) / 2 : ℝ) : ℂ) *
      (∫ x in (-1 : ℝ)..1, ((1 - x : ℝ) : ℂ) ^ (a - 1) * (((legendre ℓ).eval x : ℝ) : ℂ)) =
      legendrePowerCoeff a ℓ := by
  let Q : ℝ[X] := (X ^ 2 - 1) ^ ℓ
  let g : ℕ → ℝ → ℂ := fun k x ↦
    (ascPochhammer ℂ k).eval (1 - a) * ((1 - x : ℝ) : ℂ) ^ (a - 1 - (k : ℂ))
  let H : ℝ → ℂ := fun x ↦
    ∑ k ∈ Finset.range ℓ, (-1 : ℂ) ^ k * g k x * (((derivative^[ℓ - 1 - k] Q).eval x : ℝ) : ℂ)
  have hdg (k : ℕ) {x : ℝ} (hx : x < 1) : HasDerivAt (g k) (g (k + 1) x) x := by
    refine ((hasDerivAt_one_sub_cpow (a - 1 - (k : ℂ)) hx).const_mul _).congr_deriv ?_
    dsimp only [g]; rw [ascPochhammer_succ_eval, Nat.cast_add, Nat.cast_one,
      show a - 1 - (k : ℂ) - 1 = a - 1 - ((k : ℂ) + 1) by ring]; ring
  have hdH : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt H
      (((2 ^ ℓ * ℓ.factorial : ℕ) : ℂ) *
          (((1 - x : ℝ) : ℂ) ^ (a - 1) * (((legendre ℓ).eval x : ℝ) : ℂ)) -
        (ascPochhammer ℂ ℓ).eval (1 - a) *
          (((1 - x : ℝ) : ℂ) ^ (a - 1) * (((1 + x) ^ ℓ : ℝ) : ℂ))) x := fun x hx ↦ by
    refine (hasDerivAt_telescoping_poly ℓ g Q x fun k _ ↦ hdg k hx.2).congr_deriv ?_
    have hrod : (((derivative^[ℓ] Q).eval x : ℝ) : ℂ) =
        ((2 ^ ℓ * ℓ.factorial : ℕ) : ℂ) * (((legendre ℓ).eval x : ℝ) : ℂ) := by
      simpa [Q] using congr_arg (fun p : ℝ[X] ↦ ((p.eval x : ℝ) : ℂ))
        (rodrigues_legendre_real ℓ).symm
    have hx0 : ((1 - x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hx.2).ne'
    have hQeval : ((Q.eval x : ℝ) : ℂ) =
        (-1 : ℂ) ^ ℓ * ((1 - x : ℝ) : ℂ) ^ ℓ * (((1 + x) ^ ℓ : ℝ) : ℂ) := by
      dsimp only [Q]; simp only [eval_pow, eval_sub, eval_X, eval_one]
      push_cast; rw [← mul_pow, ← mul_pow]; congr 1; ring
    have hcpow : ((1 - x : ℝ) : ℂ) ^ (a - 1 - (ℓ : ℂ)) * ((1 - x : ℝ) : ℂ) ^ ℓ =
        ((1 - x : ℝ) : ℂ) ^ (a - 1) := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hx0]; congr 1; ring
    rw [show g 0 x = ((1 - x : ℝ) : ℂ) ^ (a - 1) by simp [g], hrod, hQeval]; dsimp only [g]
    calc ((1 - x : ℝ) : ℂ) ^ (a - 1) *
          (((2 ^ ℓ * ℓ.factorial : ℕ) : ℂ) * (((legendre ℓ).eval x : ℝ) : ℂ)) -
        (-1 : ℂ) ^ ℓ * ((ascPochhammer ℂ ℓ).eval (1 - a) *
          ((1 - x : ℝ) : ℂ) ^ (a - 1 - (ℓ : ℂ))) *
          ((-1 : ℂ) ^ ℓ * ((1 - x : ℝ) : ℂ) ^ ℓ * (((1 + x) ^ ℓ : ℝ) : ℂ))
      _ = ((2 ^ ℓ * ℓ.factorial : ℕ) : ℂ) *
            (((1 - x : ℝ) : ℂ) ^ (a - 1) * (((legendre ℓ).eval x : ℝ) : ℂ)) -
          ((-1 : ℂ) ^ ℓ * (-1 : ℂ) ^ ℓ) * (ascPochhammer ℂ ℓ).eval (1 - a) *
            (((1 - x : ℝ) : ℂ) ^ (a - 1 - (ℓ : ℂ)) * ((1 - x : ℝ) : ℂ) ^ ℓ) *
              (((1 + x) ^ ℓ : ℝ) : ℂ) := by ring
      _ = _ := by rw [← mul_pow, show (-1 : ℂ) * -1 = 1 by ring, one_pow, one_mul, hcpow]; ring
  have hH_left : Tendsto H (𝓝[>] (-1 : ℝ)) (𝓝 0) := by
    refine tendsto_sum_finset_zero (Finset.range ℓ) fun k hk ↦ ?_
    have hcont : ContinuousAt
        (fun x : ℝ ↦ (-1 : ℂ) ^ k * g k x * (((derivative^[ℓ - 1 - k] Q).eval x : ℝ) : ℂ)) (-1) :=
      ((continuousAt_const.mul ((hasDerivAt_one_sub_cpow (a - 1 - (k : ℂ))
        (by norm_num : (-1 : ℝ) < 1)).continuousAt.const_mul _)).mul
          (Complex.continuous_ofReal.comp (derivative^[ℓ - 1 - k] Q).continuous).continuousAt)
    have h0 : (-1 : ℂ) ^ k * g k (-1) * (((derivative^[ℓ - 1 - k] Q).eval (-1) : ℝ) : ℂ) = 0 := by
      rw [(eval_rodrigues_deriv_endpoints (by have := Finset.mem_range.mp hk; omega)).2,
        Complex.ofReal_zero, mul_zero]
    exact h0 ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hH_right : Tendsto H (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    refine tendsto_sum_finset_zero (Finset.range ℓ) fun k hk ↦
      tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    obtain ⟨R, hR⟩ := exists_rodrigues_sub_one_pow ℓ (ℓ - 1 - k)
    rw [show ℓ - (ℓ - 1 - k) = k + 1 by have := Finset.mem_range.mp hk; omega] at hR
    have hcongr : (fun x : ℝ ↦ ‖(-1 : ℂ) ^ k * g k x *
        (((derivative^[ℓ - 1 - k] Q).eval x : ℝ) : ℂ)‖) =ᶠ[𝓝[<] (1 : ℝ)]
        fun x : ℝ ↦ ‖(ascPochhammer ℂ k).eval (1 - a)‖ * |R.eval x| * (1 - x) ^ a.re := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1)
      have hxpos : 0 < 1 - x := sub_pos.mpr hx
      dsimp only [g, Q]
      rw [hR, eval_mul, eval_pow, eval_sub, eval_X, eval_one, norm_mul, norm_mul, norm_pow,
        norm_neg, norm_one, one_pow, one_mul, norm_mul, norm_ofReal_cpow_of_pos hxpos,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow,
        show |x - 1| = 1 - x by rw [abs_sub_comm, abs_of_pos hxpos]]
      have hrpow : (1 - x) ^ (a - 1 - (k : ℂ)).re * (1 - x) ^ (k + 1) = (1 - x) ^ a.re := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hxpos]; congr 1; simp; ring
      linear_combination ‖(ascPochhammer ℂ k).eval (1 - a)‖ * |R.eval x| * hrpow
    have hmul : Tendsto
        (fun x : ℝ ↦ ‖(ascPochhammer ℂ k).eval (1 - a)‖ * |R.eval x| * (1 - x) ^ a.re)
        (𝓝 (1 : ℝ)) (𝓝 0) := by
      simpa using ((continuous_const.mul R.continuous.abs).continuousAt.tendsto).mul
        (tendsto_one_sub_rpow_nhds_one ha)
    exact (hmul.mono_left nhdsWithin_le_nhds).congr' hcongr.symm
  have hint1 := (intervalIntegrable_one_sub_cpow_mul_legendre ha ℓ).const_mul
    ((2 ^ ℓ * ℓ.factorial : ℕ) : ℂ)
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ (ascPochhammer ℂ ℓ).eval (1 - a) *
      (((1 - x : ℝ) : ℂ) ^ (a - 1) * (((1 + x) ^ ℓ : ℝ) : ℂ))) volume (-1) 1 :=
    (intervalIntegrable_one_sub_cpow_mul_continuous (w := a - 1)
      (g := fun x : ℝ ↦ (((1 + x) ^ ℓ : ℝ) : ℂ))
      (by rw [Complex.sub_re, Complex.one_re]; linarith) (by fun_prop)).const_mul _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (by norm_num : (-1 : ℝ) < 1) hdH (hint1.sub hint2) hH_left hH_right
  rw [sub_zero, intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  have heq := sub_eq_zero.mp hftc
  have hbeta : ∫ x in (-1 : ℝ)..1, ((1 - x : ℝ) : ℂ) ^ (a - 1) * (((1 + x) ^ ℓ : ℝ) : ℂ) =
      (2 : ℂ) ^ ((ℓ : ℂ) + a) *
        (Complex.Gamma ((ℓ : ℂ) + 1) * Complex.Gamma a / Complex.Gamma ((ℓ : ℂ) + 1 + a)) := by
    have hshift := intervalIntegral.integral_comp_add_right (a := (-1 : ℝ)) (b := (1 : ℝ))
      (fun u : ℝ ↦ (u : ℂ) ^ (((ℓ : ℂ) + 1) - 1) * (((2 : ℝ) : ℂ) - (u : ℂ)) ^ (a - 1)) (1 : ℝ)
    have h01 : (-1 : ℝ) + (1 : ℝ) = 0 ∧ (1 : ℝ) + (1 : ℝ) = 2 := ⟨by ring, by ring⟩
    rw [h01.1, h01.2] at hshift
    have hcongr : (∫ x in (-1 : ℝ)..1, ((1 - x : ℝ) : ℂ) ^ (a - 1) * (((1 + x) ^ ℓ : ℝ) : ℂ)) =
        ∫ u in (0 : ℝ)..2, (u : ℂ) ^ (((ℓ : ℂ) + 1) - 1) * (((2 : ℝ) : ℂ) - (u : ℂ)) ^ (a - 1) := by
      rw [← hshift]; refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [show ((1 - x : ℝ) : ℂ) = ((2 : ℝ) : ℂ) - ((x + 1 : ℝ) : ℂ) by push_cast; ring,
        show (1 : ℝ) + x = x + 1 by ring, add_sub_cancel_right, Complex.cpow_natCast]
      push_cast; ring
    rw [hcongr, Complex.betaIntegral_scaled ((ℓ : ℂ) + 1) a (by norm_num : (0 : ℝ) < 2),
      Complex.betaIntegral_eq_Gamma_mul_div ((ℓ : ℂ) + 1) a
        (by rw [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity) ha,
      Complex.ofReal_ofNat, show (ℓ : ℂ) + 1 + a - 1 = (ℓ : ℂ) + a by ring]
  have hGamma_nat : Complex.Gamma ((ℓ : ℂ) + 1) = (ℓ.factorial : ℂ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Complex.Gamma_nat_eq_factorial ℓ
  have h2pow : (2 : ℂ) ^ ((ℓ : ℂ) + a) = ((2 ^ ℓ : ℕ) : ℂ) * 2 * (2 : ℂ) ^ (a - 1) := by
    rw [show (ℓ : ℂ) + a = (ℓ : ℂ) + (1 + (a - 1)) by ring,
      Complex.cpow_add _ _ (by norm_num), Complex.cpow_add _ _ (by norm_num), Complex.cpow_one,
      Complex.cpow_natCast]; push_cast; ring
  rw [hbeta, hGamma_nat, h2pow] at heq
  have hfac_ne : ((2 ^ ℓ * ℓ.factorial : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (by positivity) (Nat.factorial_ne_zero ℓ)
  have hint_val : (∫ x in (-1 : ℝ)..1,
      ((1 - x : ℝ) : ℂ) ^ (a - 1) * (((legendre ℓ).eval x : ℝ) : ℂ)) =
      2 * (2 : ℂ) ^ (a - 1) * Complex.Gamma a *
        (ascPochhammer ℂ ℓ).eval (1 - a) / Complex.Gamma ((ℓ : ℂ) + 1 + a) :=
    mul_left_cancel₀ hfac_ne (by rw [heq]; push_cast; ring)
  rw [hint_val, legendrePowerCoeff_def]; push_cast; ring

/-! ### Bonnet Partial-Sum Shift, Stirling Bounds, and Sharp Convergence Regimes -/

/-- Algebraic Bonnet partial-sum shift identity relating the truncated Legendre series of
$(1 - \mu)^{a - 1}$ and $(1 - \mu)^a$ up to two explicit endpoint terms. -/
theorem one_sub_mul_sum_legendrePowerCoeff {a : ℂ} (ha : ∀ n : ℕ, a + (n : ℂ) ≠ 0)
    (μ : ℝ) (N : ℕ) :
    ((1 - μ : ℝ) : ℂ) *
      ∑ ℓ ∈ Finset.range (N + 1), legendrePowerCoeff a ℓ * (((legendre ℓ).eval μ : ℝ) : ℂ) =
      ∑ ℓ ∈ Finset.range (N + 1),
          legendrePowerCoeff (a + 1) ℓ * (((legendre ℓ).eval μ : ℝ) : ℂ) +
        (((N : ℂ) + 1) / (2 * (N : ℂ) + 3)) *
          legendrePowerCoeff a (N + 1) * (((legendre N).eval μ : ℝ) : ℂ) -
        (((N : ℂ) + 1) / (2 * (N : ℂ) + 1)) *
          legendrePowerCoeff a N * (((legendre (N + 1)).eval μ : ℝ) : ℂ) := by
  have ha0 : a ≠ 0 := by simpa using ha 0
  have ha1 : ∀ k : ℕ, (a + 1) + (k : ℂ) ≠ 0 := fun k ↦ by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using ha (1 + k)
  have h2pow : (2 : ℂ) ^ ((a + 1) - 1) = 2 * (2 : ℂ) ^ (a - 1) := by
    rw [show (a + 1) - 1 = 1 + (a - 1) by ring, Complex.cpow_add _ _ (by norm_num),
      Complex.cpow_one]
  have hpos_ne (r : ℝ) (hr : 0 < r) : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  induction N with
  | zero =>
      simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_add,
        legendre_zero, legendre_one, eval_one, eval_X, Complex.ofReal_one, mul_one]
      rw [legendrePowerCoeff_succ ha 0, legendrePowerCoeff_zero ha, legendrePowerCoeff_zero ha1]
      have ha1_ne : a + 1 ≠ 0 := by simpa using ha 1
      have h01a : (0 : ℂ) + 1 + a ≠ 0 := fun h ↦ ha1_ne (by linear_combination h)
      rw [h2pow]; push_cast; field_simp [ha0, ha1_ne, h01a]; ring
  | succ n ih =>
      rw [Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ _ (n + 1), mul_add, ih]
      let P : ℕ → ℂ := fun k ↦ ((legendre k).eval μ : ℝ)
      have hbonnet : ((n : ℂ) + 2) * P (n + 2) + ((n : ℂ) + 1) * P n =
          (2 * (n : ℂ) + 3) * (μ : ℂ) * P (n + 1) := by
        have hr := congr_arg (fun p : ℝ[X] ↦ ((p.eval μ : ℝ) : ℂ))
          (legendre_three_term_recurrence n)
        simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_zero,
          Complex.ofReal_zero] at hr
        dsimp only [P]; push_cast at hr; linear_combination hr
      have h2n1 : (2 * (n : ℂ) + 1) ≠ 0 := by simpa using hpos_ne (2 * (n : ℝ) + 1) (by positivity)
      have h2n3 : (2 * (n : ℂ) + 3) ≠ 0 := by simpa using hpos_ne (2 * (n : ℝ) + 3) (by positivity)
      have h2n3' : (2 * ((n : ℂ) + 1) + 1) ≠ 0 := fun h ↦ h2n3 (by linear_combination h)
      have h2n5 : (2 * (n : ℂ) + 5) ≠ 0 := by simpa using hpos_ne (2 * (n : ℝ) + 5) (by positivity)
      have hn1a : ((n : ℂ) + 1 + a) ≠ 0 := fun h ↦ ha (n + 1) (by push_cast; linear_combination h)
      have hn2a : (((n + 1 : ℕ) : ℂ) + 1 + a) ≠ 0 := fun h ↦
        ha (n + 2) (by push_cast at h ⊢; linear_combination h)
      have hn2a' : ((n : ℂ) + 1 + 1 + a) ≠ 0 := by push_cast at hn2a; exact hn2a
      have hGn : Complex.Gamma ((n : ℂ) + 1 + a) ≠ 0 := Complex.Gamma_ne_zero fun j hj ↦
        ha (n + 1 + j) (by push_cast; linear_combination hj)
      have hc_a1 : legendrePowerCoeff (a + 1) (n + 1) =
          ((2 * (n : ℂ) + 3) / (2 * (n : ℂ) + 1)) *
            (-2 * a ^ 2 / (((n : ℂ) + 1 + 1 + a) * ((n : ℂ) + 1 + a))) *
            legendrePowerCoeff a n := by
        have hp : (ascPochhammer ℂ (n + 1)).eval (1 - (a + 1)) =
            (-a) * (ascPochhammer ℂ n).eval (1 - a) := by
          have h := congr_arg (Polynomial.eval (-a)) (ascPochhammer_succ_left (S := ℂ) n)
          simp only [eval_mul, eval_X, eval_comp, eval_add, eval_one] at h
          rw [show (1 : ℂ) - (a + 1) = -a by ring, h, show -a + 1 = 1 - a by ring]
        have hG2 : Complex.Gamma (((n + 1 : ℕ) : ℂ) + 1 + (a + 1)) =
            (((n + 1 : ℕ) : ℂ) + 1 + a) *
              (((n : ℂ) + 1 + a) * Complex.Gamma ((n : ℂ) + 1 + a)) := by
          rw [show (((n + 1 : ℕ) : ℂ) + 1 + (a + 1)) = (((n + 1 : ℕ) : ℂ) + 1 + a) + 1 by ring,
            Complex.Gamma_add_one _ hn2a,
            show (((n + 1 : ℕ) : ℂ) + 1 + a) = ((n : ℂ) + 1 + a) + 1 by push_cast; ring,
            Complex.Gamma_add_one _ hn1a]
        rw [legendrePowerCoeff_def, legendrePowerCoeff_def, h2pow, Complex.Gamma_add_one a ha0,
          hp, hG2]
        push_cast; field_simp [h2n1, hn1a, hn2a', hGn]; ring
      have hscalar : legendrePowerCoeff a (n + 1) =
          legendrePowerCoeff (a + 1) (n + 1) +
            (((n : ℂ) + 2) / (2 * (n : ℂ) + 5)) * legendrePowerCoeff a (n + 2) +
            (((n : ℂ) + 1) / (2 * (n : ℂ) + 1)) * legendrePowerCoeff a n := by
        rw [show n + 2 = (n + 1) + 1 from rfl, legendrePowerCoeff_succ ha (n + 1),
          legendrePowerCoeff_succ ha n, hc_a1]
        push_cast; field_simp [h2n1, h2n3', h2n5, hn1a, hn2a']; ring
      have hp_comb :
          (((n : ℂ) + 2) / (2 * (n : ℂ) + 3)) * legendrePowerCoeff a (n + 1) * P (n + 2) +
            (((n : ℂ) + 1) / (2 * (n : ℂ) + 3)) * legendrePowerCoeff a (n + 1) * P n =
            (μ : ℂ) * legendrePowerCoeff a (n + 1) * P (n + 1) := by
        apply mul_left_cancel₀ h2n3
        rw [show (2 * (n : ℂ) + 3) * ((((n : ℂ) + 2) / (2 * (n : ℂ) + 3)) *
              legendrePowerCoeff a (n + 1) * P (n + 2) +
            (((n : ℂ) + 1) / (2 * (n : ℂ) + 3)) * legendrePowerCoeff a (n + 1) * P n) =
            legendrePowerCoeff a (n + 1) * (((n : ℂ) + 2) * P (n + 2) + ((n : ℂ) + 1) * P n) by
          field_simp [h2n3], hbonnet]
        ring
      simp only [Nat.cast_add, Nat.cast_one, Complex.ofReal_sub, Complex.ofReal_one]
      rw [show (2 : ℂ) * ((n : ℂ) + 1) + 1 = 2 * (n : ℂ) + 3 by ring,
        show (2 : ℂ) * ((n : ℂ) + 1) + 3 = 2 * (n : ℂ) + 5 by ring,
        show ((n : ℂ) + 1) + 1 = (n : ℂ) + 2 by ring]
      dsimp only [P] at hp_comb; linear_combination P (n + 1) * hscalar + hp_comb

/-- Stirling upper bound on `Polynomial.legendrePowerCoeff`: for $\mathrm{Re}(a) > 0$,
$\|c_\ell(a)\| = O(\ell^{1 - 2\mathrm{Re}(a)})$ uniformly for $\ell \ge 1$. -/
theorem exists_norm_legendrePowerCoeff_le {a : ℂ} (ha : 0 < a.re) :
    ∃ C > 0, ∀ ℓ : ℕ, 1 ≤ ℓ → ‖legendrePowerCoeff a ℓ‖ ≤ C * (ℓ : ℝ) ^ (1 - 2 * a.re) := by
  have htail : ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ B : ℝ, 0 < B ∧ ∀ ℓ : ℕ, N₀ ≤ ℓ →
      ‖legendrePowerCoeff a ℓ‖ ≤ B * (ℓ : ℝ) ^ (1 - 2 * a.re) := by
    by_cases hpole : ∃ m : ℕ, 1 - a + (m : ℂ) = 0
    · obtain ⟨m, hm⟩ := hpole
      refine ⟨m + 1, Nat.succ_le_succ (Nat.zero_le m), 1, zero_lt_one, fun ℓ hℓ ↦ ?_⟩
      rw [show a = (m : ℂ) + 1 by linear_combination -hm,
        legendrePowerCoeff_eq_zero_of_lt (Nat.lt_of_succ_le hℓ), norm_zero]
      exact mul_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg ℓ) _)
    · push Not at hpole
      let R : ℝ := max ‖1 - a‖ ‖1 + a‖
      have hR : 0 ≤ R := (norm_nonneg _).trans (le_max_left _ _)
      let N₀ : ℕ := max 1 ⌈8 + 6 * R ^ 2 + 2 * R⌉₊
      let K : ℝ := ‖(2 : ℂ) ^ (a - 1) * Complex.Gamma a / Complex.Gamma (1 - a)‖
      have hK_pos : 0 < K := norm_pos_iff.mpr (div_ne_zero
        (mul_ne_zero (fun h0 ↦ by
          have := norm_ofReal_cpow_of_pos (by norm_num : (0 : ℝ) < 2) (a - 1)
          rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, h0, norm_zero] at this
          linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (a - 1).re])
          (Complex.Gamma_ne_zero_of_re_pos ha))
        (Complex.Gamma_ne_zero fun k hk ↦ hpole k (by linear_combination hk)))
      refine ⟨N₀, le_max_left _ _, 9 * K, by positivity, fun ℓ hℓ ↦ ?_⟩
      have hℓ1 : 1 ≤ ℓ := (le_max_left 1 _).trans hℓ
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ1
      have hℓR : 8 + 6 * R ^ 2 + 2 * R ≤ (ℓ : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hℓ)
      have hst := PaperLib.Complex.norm_gamma_ratio_div_cpow_sub_one_le hR hℓR
        (a := 1 - a) (b := 1 + a) (le_max_left _ _) (le_max_right _ _)
      have h16 : (16 + 12 * R ^ 2 + 4 * R) / (ℓ : ℝ) ≤ 2 := by rw [div_le_iff₀ hℓ_pos]; linarith
      have hrat_div : ‖Complex.Gamma ((ℓ : ℂ) + (1 - a)) / Complex.Gamma ((ℓ : ℂ) + (1 + a)) /
          (ℓ : ℂ) ^ ((1 - a) - (1 + a))‖ ≤ 3 := by
        have htri := norm_le_norm_sub_add (Complex.Gamma ((ℓ : ℂ) + (1 - a)) /
          Complex.Gamma ((ℓ : ℂ) + (1 + a)) / (ℓ : ℂ) ^ ((1 - a) - (1 + a))) 1
        rw [norm_one] at htri; linarith [hst.trans h16]
      have hcpow_norm : ‖(ℓ : ℂ) ^ ((1 - a) - (1 + a))‖ = (ℓ : ℝ) ^ (-2 * a.re) := by
        simpa [show ((1 - a) - (1 + a)).re = -2 * a.re by simp; ring] using
          norm_ofReal_cpow_of_pos hℓ_pos ((1 - a) - (1 + a))
      have hrat : ‖Complex.Gamma ((ℓ : ℂ) + 1 - a) / Complex.Gamma ((ℓ : ℂ) + 1 + a)‖ ≤
          3 * (ℓ : ℝ) ^ (-2 * a.re) := by
        rw [norm_div, hcpow_norm, div_le_iff₀ (Real.rpow_pos_of_pos hℓ_pos _)] at hrat_div
        simpa [add_sub_assoc, add_assoc] using hrat_div
      have h2ℓ1 : ‖(2 * (ℓ : ℂ) + 1)‖ ≤ 3 * (ℓ : ℝ) := by
        rw [show (2 * (ℓ : ℂ) + 1) = ((2 * (ℓ : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        linarith [show (1 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ1]
      have hrpow_add : (ℓ : ℝ) * (ℓ : ℝ) ^ (-2 * a.re) = (ℓ : ℝ) ^ (1 - 2 * a.re) := by
        have h1 := Real.rpow_add hℓ_pos 1 (-2 * a.re)
        rw [Real.rpow_one, show (1 : ℝ) + (-2 * a.re) = 1 - 2 * a.re by ring] at h1
        exact h1.symm
      rw [show legendrePowerCoeff a ℓ =
          ((2 : ℂ) ^ (a - 1) * Complex.Gamma a / Complex.Gamma (1 - a)) * (2 * (ℓ : ℂ) + 1) *
            (Complex.Gamma ((ℓ : ℂ) + 1 - a) / Complex.Gamma ((ℓ : ℂ) + 1 + a)) by
        rw [legendrePowerCoeff_eq_gamma_div hpole ℓ]; ring, norm_mul, norm_mul]
      calc K * ‖2 * (ℓ : ℂ) + 1‖ *
            ‖Complex.Gamma ((ℓ : ℂ) + 1 - a) / Complex.Gamma ((ℓ : ℂ) + 1 + a)‖
          ≤ K * (3 * (ℓ : ℝ)) * (3 * (ℓ : ℝ) ^ (-2 * a.re)) := by gcongr
        _ = 9 * K * (ℓ : ℝ) ^ (1 - 2 * a.re) := by rw [← hrpow_add]; ring
  obtain ⟨N₀, hN₀, B, hB, htail⟩ := htail
  let M : ℝ := (Finset.Icc 1 N₀).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN₀⟩⟩
    fun ℓ ↦ ‖legendrePowerCoeff a ℓ‖ / (ℓ : ℝ) ^ (1 - 2 * a.re)
  refine ⟨max B M, lt_of_lt_of_le hB (le_max_left _ _), fun ℓ hℓ ↦ ?_⟩
  have hpos : 0 < (ℓ : ℝ) ^ (1 - 2 * a.re) := Real.rpow_pos_of_pos (by exact_mod_cast hℓ) _
  rcases le_or_gt N₀ ℓ with hge | hlt
  · exact (htail ℓ hge).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le)
  · rw [← div_le_iff₀ hpos]
    exact (Finset.le_sup' (fun k ↦ ‖legendrePowerCoeff a k‖ / (k : ℝ) ^ (1 - 2 * a.re))
      (Finset.mem_Icc.mpr ⟨hℓ, hlt.le⟩)).trans (le_max_right _ _)

private theorem continuousOn_one_sub_cpow_of_pos_re {w : ℂ} (hw : 0 < w.re) :
    ContinuousOn (fun μ : ℝ ↦ ((1 - μ : ℝ) : ℂ) ^ w) (Set.Icc (-1 : ℝ) 1) := fun μ hμ ↦ by
  rcases lt_or_eq_of_le hμ.2 with hlt | rfl
  · exact (hasDerivAt_one_sub_cpow w hlt).continuousAt.continuousWithinAt
  · have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
    rw [ContinuousWithinAt, sub_self, Complex.ofReal_zero, Complex.zero_cpow hw0]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ((tendsto_one_sub_rpow_nhds_one hw).mono_left
      nhdsWithin_le_nhds |>.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy
    rcases lt_or_eq_of_le hy.2 with hylt | rfl
    · exact (norm_ofReal_cpow_of_pos (sub_pos.mpr hylt) w).symm
    · simp [Complex.zero_cpow hw0, Real.zero_rpow hw.ne']

private theorem summable_norm_legendrePowerCoeff_of_one_lt_re {a : ℂ} (ha : 1 < a.re) :
    Summable fun ℓ : ℕ ↦ ‖legendrePowerCoeff a ℓ‖ := by
  obtain ⟨C, _, hbound⟩ := exists_norm_legendrePowerCoeff_le (by linarith : 0 < a.re)
  rw [← summable_nat_add_iff 1]
  exact (((summable_nat_add_iff 1).mpr
    (Real.summable_nat_rpow.mpr (by linarith))).mul_left C).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ hbound (k + 1) (Nat.le_add_left 1 k)

/-- Uniform convergence on $[-1, 1]$ of $\sum_{\ell = 0}^{\infty} c_\ell(a) P_\ell(\mu)$ to
$(1 - \mu)^{a - 1}$ when $\mathrm{Re}(a) > 1$. -/
theorem tendstoUniformlyOn_legendrePowerCoeff_of_one_lt_re {a : ℂ} (ha : 1 < a.re) :
    TendstoUniformlyOn
      (fun (N : ℕ) (μ : ℝ) ↦
        ∑ ℓ ∈ Finset.range N, legendrePowerCoeff a ℓ * (((legendre ℓ).eval μ : ℝ) : ℂ))
      (fun μ : ℝ ↦ ((1 - μ : ℝ) : ℂ) ^ (a - 1)) atTop (Set.Icc (-1 : ℝ) 1) :=
  tendstoUniformlyOn_sum_mul_legendre_of_continuousOn
    (continuousOn_one_sub_cpow_of_pos_re (by simp; linarith))
    (summable_norm_legendrePowerCoeff_of_one_lt_re ha)
    (integral_one_sub_cpow_mul_legendre (by linarith))

/-- Pointwise absolute convergence (`HasSum`) on $[-1, 1]$ of the Legendre series of
$(1 - \mu)^{a - 1}$ when $\mathrm{Re}(a) > 1$. -/
theorem hasSum_legendrePowerCoeff_of_one_lt_re {a : ℂ} (ha : 1 < a.re) {μ : ℝ}
    (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun ℓ : ℕ ↦ legendrePowerCoeff a ℓ * (((legendre ℓ).eval μ : ℝ) : ℂ))
      (((1 - μ : ℝ) : ℂ) ^ (a - 1)) :=
  hasSum_mul_legendre_of_continuousOn
    (continuousOn_one_sub_cpow_of_pos_re (by simp; linarith))
    (summable_norm_legendrePowerCoeff_of_one_lt_re ha)
    (integral_one_sub_cpow_mul_legendre (by linarith)) hμ

private theorem exists_abs_legendre_eval_le_of_mem_Ioo {μ : ℝ} (hμ : μ ∈ Set.Ioo (-1 : ℝ) 1) :
    ∃ K > 0, ∀ ℓ : ℕ, 1 ≤ ℓ → |(legendre ℓ).eval μ| ≤ K * (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) := by
  let θ : ℝ := Real.arccos μ
  have hθ0 : 0 < θ := Real.arccos_pos.mpr hμ.2
  have hθpi : θ < π := Real.arccos_lt_pi.mpr hμ.1
  have hsqrt : 0 < Real.sqrt (Real.sin θ) :=
    Real.sqrt_pos.mpr (Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi)
  refine ⟨(Real.sqrt (Real.sin θ))⁻¹, inv_pos.mpr hsqrt, fun ℓ hℓ ↦ ?_⟩
  have hq := Quadrature.sqrt_sin_mul_abs_legendre_le hℓ hθ0 hθpi
  rw [Real.cos_arccos hμ.1.le hμ.2.le, one_div, Real.sqrt_eq_rpow (ℓ : ℝ),
    ← Real.rpow_neg (Nat.cast_nonneg ℓ)] at hq
  exact (le_inv_mul_iff₀ hsqrt).mpr hq

private theorem succ_rpow_le_const_mul_rpow (p : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ((N + 1 : ℕ) : ℝ) ^ p ≤ max 1 ((2 : ℝ) ^ p) * (N : ℝ) ^ p := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rcases le_or_gt 0 p with hp | hp
  · calc ((N + 1 : ℕ) : ℝ) ^ p
        ≤ (2 * (N : ℝ)) ^ p := Real.rpow_le_rpow (by positivity)
            (by exact_mod_cast (by omega : N + 1 ≤ 2 * N)) hp
      _ = (2 : ℝ) ^ p * (N : ℝ) ^ p := Real.mul_rpow (by norm_num) hN_pos.le
      _ ≤ max 1 ((2 : ℝ) ^ p) * (N : ℝ) ^ p :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hN_pos.le _)
  · calc ((N + 1 : ℕ) : ℝ) ^ p
        ≤ 1 * (N : ℝ) ^ p := by
            simpa using Real.rpow_le_rpow_of_nonpos hN_pos (by exact_mod_cast Nat.le_succ N) hp.le
      _ ≤ max 1 ((2 : ℝ) ^ p) * (N : ℝ) ^ p :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hN_pos.le _)

private theorem tendsto_sum_legendrePowerCoeff_of_mode_bound {a : ℂ} (ha : 0 < a.re)
    {μ : ℝ} (hμ1 : -1 ≤ μ) (hμ2 : μ < 1) {q K : ℝ} (hK : 0 < K)
    (hP : ∀ ℓ : ℕ, 1 ≤ ℓ → |(legendre ℓ).eval μ| ≤ K * (ℓ : ℝ) ^ q)
    (hdecay : 1 - 2 * a.re + q < 0) :
    Tendsto
      (fun N : ℕ ↦ ∑ ℓ ∈ Finset.range N, legendrePowerCoeff a ℓ * (((legendre ℓ).eval μ : ℝ) : ℂ))
      atTop (𝓝 (((1 - μ : ℝ) : ℂ) ^ (a - 1))) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have ha_ne (n : ℕ) : a + (n : ℂ) ≠ 0 := fun h ↦ by
    have := congr_arg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨C, hC, hc_le⟩ := exists_norm_legendrePowerCoeff_le ha
  have hSa1 : Tendsto (fun N : ℕ ↦ ∑ ℓ ∈ Finset.range (N + 1),
      legendrePowerCoeff (a + 1) ℓ * (((legendre ℓ).eval μ : ℝ) : ℂ))
      atTop (𝓝 (((1 - μ : ℝ) : ℂ) ^ a)) := by
    have h1 := (tendstoUniformlyOn_legendrePowerCoeff_of_one_lt_re (a := a + 1)
      (by simp; linarith)).tendsto_at ⟨hμ1, hμ2.le⟩
    rw [add_sub_cancel_right] at h1; exact (Filter.tendsto_add_atTop_iff_nat 1).mpr h1
  have hrpow0 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 - 2 * a.re + q)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_rpow_neg_atTop (y := -(1 - 2 * a.re + q)) (by linarith)).comp
        tendsto_natCast_atTop_atTop
  have hrat_le (N m : ℕ) (hm : 1 ≤ m) : ‖(((N : ℂ) + 1) / (2 * (N : ℂ) + (m : ℂ)))‖ ≤ 1 := by
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [show (((N : ℂ) + 1) / (2 * (N : ℂ) + (m : ℂ))) =
        ((((N : ℝ) + 1) / (2 * (N : ℝ) + (m : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hb1 : Tendsto (fun N : ℕ ↦ (((N : ℂ) + 1) / (2 * (N : ℂ) + 3)) *
      legendrePowerCoeff a (N + 1) * (((legendre N).eval μ : ℝ) : ℂ)) atTop (𝓝 0) := by
    let B₁ : ℝ := C * max 1 ((2 : ℝ) ^ (1 - 2 * a.re)) * K
    refine squeeze_zero_norm' ?_ (by simpa using (tendsto_const_nhds (x := B₁)).mul hrpow0)
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖((N : ℂ) + 1) / (2 * (N : ℂ) + 3)‖ ≤ 1 := by simpa using hrat_le N 3 (by norm_num)
    have h2 := (hc_le (N + 1) (by omega)).trans
      (mul_le_mul_of_nonneg_left (succ_rpow_le_const_mul_rpow (1 - 2 * a.re) hN) hC.le)
    have h3 := hP N hN
    calc ‖((N : ℂ) + 1) / (2 * (N : ℂ) + 3)‖ *
          ‖legendrePowerCoeff a (N + 1)‖ * |(legendre N).eval μ|
        ≤ 1 * (C * (max 1 ((2 : ℝ) ^ (1 - 2 * a.re)) * (N : ℝ) ^ (1 - 2 * a.re))) *
            (K * (N : ℝ) ^ q) := by gcongr
      _ = B₁ * (N : ℝ) ^ (1 - 2 * a.re + q) := by rw [Real.rpow_add hN_pos]; dsimp [B₁]; ring
  have hb2 : Tendsto (fun N : ℕ ↦ (((N : ℂ) + 1) / (2 * (N : ℂ) + 1)) *
      legendrePowerCoeff a N * (((legendre (N + 1)).eval μ : ℝ) : ℂ)) atTop (𝓝 0) := by
    let B₂ : ℝ := C * K * max 1 ((2 : ℝ) ^ q)
    refine squeeze_zero_norm' ?_ (by simpa using (tendsto_const_nhds (x := B₂)).mul hrpow0)
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖((N : ℂ) + 1) / (2 * (N : ℂ) + 1)‖ ≤ 1 := by simpa using hrat_le N 1 le_rfl
    have h2 := hc_le N hN
    have h3 := (hP (N + 1) (by omega)).trans
      (mul_le_mul_of_nonneg_left (succ_rpow_le_const_mul_rpow q hN) hK.le)
    calc ‖((N : ℂ) + 1) / (2 * (N : ℂ) + 1)‖ *
          ‖legendrePowerCoeff a N‖ * |(legendre (N + 1)).eval μ|
        ≤ 1 * (C * (N : ℝ) ^ (1 - 2 * a.re)) *
            (K * (max 1 ((2 : ℝ) ^ q) * (N : ℝ) ^ q)) := by gcongr
      _ = B₂ * (N : ℝ) ^ (1 - 2 * a.re + q) := by rw [Real.rpow_add hN_pos]; dsimp [B₂]; ring
  have hmul : Tendsto (fun N : ℕ ↦ ((1 - μ : ℝ) : ℂ) *
      ∑ ℓ ∈ Finset.range (N + 1), legendrePowerCoeff a ℓ * (((legendre ℓ).eval μ : ℝ) : ℂ))
      atTop (𝓝 (((1 - μ : ℝ) : ℂ) ^ a)) := by
    simp_rw [one_sub_mul_sum_legendrePowerCoeff ha_ne μ]; simpa using (hSa1.add hb1).sub hb2
  have h1μ : ((1 - μ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hμ2).ne'
  have hdiv := (tendsto_const_nhds (x := ((1 - μ : ℝ) : ℂ)⁻¹)).mul hmul
  rw [show (((1 - μ : ℝ) : ℂ))⁻¹ * ((1 - μ : ℝ) : ℂ) ^ a = ((1 - μ : ℝ) : ℂ) ^ (a - 1) by
    rw [show a - 1 = -1 + a by ring, Complex.cpow_add _ _ h1μ, Complex.cpow_neg_one]] at hdiv
  exact hdiv.congr fun N ↦ by rw [← mul_assoc, inv_mul_cancel₀ h1μ, one_mul]

/-- Pointwise convergence on $(-1, 1)$ of the Legendre series of $(1 - \mu)^{a - 1}$ for all
$a \in \mathbb{C}$ with $\mathrm{Re}(a) > 1 / 4$. -/
theorem tendsto_sum_legendrePowerCoeff_of_one_fourth_lt_re {a : ℂ} (ha : 1 / 4 < a.re)
    {μ : ℝ} (hμ : μ ∈ Set.Ioo (-1 : ℝ) 1) :
    Tendsto
      (fun N : ℕ ↦ ∑ ℓ ∈ Finset.range N, legendrePowerCoeff a ℓ * (((legendre ℓ).eval μ : ℝ) : ℂ))
      atTop (𝓝 (((1 - μ : ℝ) : ℂ) ^ (a - 1))) := by
  obtain ⟨K, hK, hP⟩ := exists_abs_legendre_eval_le_of_mem_Ioo hμ
  exact tendsto_sum_legendrePowerCoeff_of_mode_bound
    (by linarith) hμ.1.le hμ.2 hK hP (by linarith)

/-- Absolute summability of $\sum_{\ell = 0}^{\infty} c_\ell(a) P_\ell(\mu)$ on $(-1, 1)$ when
$\mathrm{Re}(a) > 3 / 4$. -/
theorem summable_norm_legendrePowerCoeff_mul_legendre_of_three_fourths_lt_re {a : ℂ}
    (ha : 3 / 4 < a.re) {μ : ℝ} (hμ : μ ∈ Set.Ioo (-1 : ℝ) 1) :
    Summable fun ℓ : ℕ ↦ ‖legendrePowerCoeff a ℓ * (((legendre ℓ).eval μ : ℝ) : ℂ)‖ := by
  obtain ⟨C, hC, hc_le⟩ := exists_norm_legendrePowerCoeff_le (by linarith)
  obtain ⟨K, _, hP_le⟩ := exists_abs_legendre_eval_le_of_mem_Ioo hμ
  rw [← summable_nat_add_iff 1]
  refine (((summable_nat_add_iff 1).mpr
    (Real.summable_nat_rpow.mpr (by linarith : 1 / 2 - 2 * a.re < -1))).mul_left
      (C * K)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hk1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc ‖legendrePowerCoeff a (k + 1)‖ * |(legendre (k + 1)).eval μ|
      ≤ (C * ((k + 1 : ℕ) : ℝ) ^ (1 - 2 * a.re)) * (K * ((k + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul (hc_le _ hk1) (hP_le _ hk1) (abs_nonneg _) (by positivity)
    _ = (C * K) * ((k + 1 : ℕ) : ℝ) ^ (1 / 2 - 2 * a.re) := by
        rw [show (1 : ℝ) / 2 - 2 * a.re = (1 - 2 * a.re) + -(1 / 2 : ℝ) by ring,
          Real.rpow_add hk_pos]; ring

/-- Pointwise absolute convergence (`HasSum`) on $(-1, 1)$ of the Legendre series of
$(1 - \mu)^{a - 1}$ when $\mathrm{Re}(a) > 3 / 4$. -/
theorem hasSum_legendrePowerCoeff_of_three_fourths_lt_re {a : ℂ} (ha : 3 / 4 < a.re)
    {μ : ℝ} (hμ : μ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasSum (fun ℓ : ℕ ↦ legendrePowerCoeff a ℓ * (((legendre ℓ).eval μ : ℝ) : ℂ))
      (((1 - μ : ℝ) : ℂ) ^ (a - 1)) :=
  (hasSum_iff_tendsto_nat_of_summable_norm
    (summable_norm_legendrePowerCoeff_mul_legendre_of_three_fourths_lt_re ha hμ)).mpr
    (tendsto_sum_legendrePowerCoeff_of_one_fourth_lt_re (by linarith) hμ)

/-- Endpoint convergence at $\mu = -1$ of the Legendre series of $(1 - \mu)^{a - 1}$ to
$2^{a - 1}$ for all $a \in \mathbb{C}$ with $\mathrm{Re}(a) > 1 / 2$. -/
theorem tendsto_sum_legendrePowerCoeff_neg_one_of_one_half_lt_re {a : ℂ} (ha : 1 / 2 < a.re) :
    Tendsto
      (fun N : ℕ ↦
        ∑ ℓ ∈ Finset.range N, legendrePowerCoeff a ℓ * (((legendre ℓ).eval (-1 : ℝ) : ℝ) : ℂ))
      atTop (𝓝 ((2 : ℂ) ^ (a - 1))) := by
  have h := tendsto_sum_legendrePowerCoeff_of_mode_bound (a := a) (μ := -1) (q := 0) (K := 1)
    (by linarith) le_rfl (by norm_num) zero_lt_one
    (fun ℓ _ ↦ by simpa using abs_legendre_eval_le_one ℓ ⟨le_rfl, by norm_num⟩) (by linarith)
  rwa [show ((1 - (-1 : ℝ) : ℝ) : ℂ) = 2 by norm_num] at h

/-- Sharpness lower bound at $a = 1 / 8$, $\mu = 0$: every even Legendre mode satisfies
$\|c_{2m}(1 / 8) P_{2m}(0)\| \ge 4$. -/
theorem four_le_norm_legendrePowerCoeff_one_eighth_even_zero :
    ∀ m : ℕ, 4 ≤ ‖legendrePowerCoeff (1 / 8 : ℂ) (2 * m) *
      (((legendre (2 * m)).eval 0 : ℝ) : ℂ)‖
  | 0 => by
      have ha_ne (k : ℕ) : (1 / 8 : ℂ) + (k : ℂ) ≠ 0 := fun h ↦ by
        have := congr_arg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) k]
      simp only [mul_zero, legendre_zero, eval_one, Complex.ofReal_one, mul_one,
        legendrePowerCoeff_zero ha_ne]
      rw [norm_div, show ((1 / 8 : ℂ) - 1) = (-7 / 8 : ℂ) by norm_num,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        norm_ofReal_cpow_of_pos (by norm_num : (0 : ℝ) < 2),
        show ‖(1 / 8 : ℂ)‖ = (1 / 8 : ℝ) by norm_num, show (-7 / 8 : ℂ).re = -7 / 8 by norm_num]
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (-1 : ℝ) ≤ -7 / 8)
      rw [Real.rpow_neg_one, inv_eq_one_div] at h; linarith
  | m + 1 => by
      have ih := four_le_norm_legendrePowerCoeff_one_eighth_even_zero m
      have ha_ne (k : ℕ) : (1 / 8 : ℂ) + (k : ℂ) ≠ 0 := fun h ↦ by
        have := congr_arg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hpos_ne (r : ℝ) (hr : 0 < r) : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      have hP_step : ((legendre (2 * m + 2)).eval 0 : ℝ) =
          -((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * (legendre (2 * m)).eval 0 := by
        have hr := congr_arg (Polynomial.eval 0) (legendre_three_term_recurrence (2 * m))
        simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_zero, mul_zero] at hr
        field_simp [show (2 * (m : ℝ) + 2) ≠ 0 by positivity]; push_cast at hr; linarith
      let r : ℝ := ((4 * (m : ℝ) + 5) * (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 7 / 8) *
          (2 * (m : ℝ) + 15 / 8)) /
        ((4 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 9 / 8) * (2 * (m : ℝ) + 17 / 8))
      have hr_ge : 1 ≤ r := by
        dsimp only [r]; rw [one_le_div (by positivity)]
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith [sq_nonneg (m : ℝ), pow_nonneg hm0 3, pow_nonneg hm0 4]
      let u : ℂ := legendrePowerCoeff (1 / 8 : ℂ) (2 * m)
      let v : ℂ := (((legendre (2 * m)).eval 0 : ℝ) : ℂ)
      have hcomb : legendrePowerCoeff (1 / 8 : ℂ) (2 * (m + 1)) *
          (((legendre (2 * (m + 1))).eval 0 : ℝ) : ℂ) = ((-r : ℝ) : ℂ) * (u * v) := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
          legendrePowerCoeff_succ ha_ne (2 * m + 1), legendrePowerCoeff_succ ha_ne (2 * m),
          show (2 * m + 1) + 1 = 2 * m + 2 by omega, hP_step]
        change _ * (_ * u) * (((-_ * _) : ℝ) : ℂ) = _
        simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div]
        change _ * (_ * u) * (-(_ / _) * v) = _
        have d1 : (4 * (m : ℂ) + 1) ≠ 0 := by simpa using hpos_ne (4 * (m : ℝ) + 1) (by positivity)
        have d1' : (2 * (2 * (m : ℂ)) + 1) ≠ 0 := fun h ↦ d1 (by linear_combination h)
        have d2 : (4 * (m : ℂ) + 3) ≠ 0 := by simpa using hpos_ne (4 * (m : ℝ) + 3) (by positivity)
        have d2' : (2 * (2 * (m : ℂ) + 1) + 1) ≠ 0 := fun h ↦ d2 (by linear_combination h)
        have d3 : (2 * (m : ℂ) + 2) ≠ 0 := by simpa using hpos_ne (2 * (m : ℝ) + 2) (by positivity)
        have d4 : (2 * (m : ℂ) + 1 + 1 / 8) ≠ 0 := by
          simpa using hpos_ne (2 * (m : ℝ) + 1 + 1 / 8) (by positivity)
        have d5 : (2 * (m : ℂ) + 1 + 1 + 1 / 8) ≠ 0 := by
          simpa using hpos_ne (2 * (m : ℝ) + 1 + 1 + 1 / 8) (by positivity)
        have d6 : (2 * (m : ℂ) + 9 / 8) ≠ 0 := fun h ↦ d4 (by linear_combination h)
        have d7 : (2 * (m : ℂ) + 17 / 8) ≠ 0 := fun h ↦ d5 (by linear_combination h)
        dsimp only [r]; push_cast; field_simp [d1, d1', d2', d3, d4, d5, d6, d7]; ring
      rw [hcomb, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_pos (lt_of_lt_of_le zero_lt_one hr_ge)]
      dsimp only [u, v]; nlinarith

/-- Sharpness of $\mathrm{Re}(a) > 1 / 4$ on $(-1, 1)$: at $a = 1 / 8$ and $\mu = 0$, the Legendre
partial sums fail to converge. -/
theorem not_exists_tendsto_sum_legendrePowerCoeff_one_eighth_zero :
    ¬ ∃ L : ℂ, Tendsto (fun N : ℕ ↦
      ∑ ℓ ∈ Finset.range N, legendrePowerCoeff (1 / 8 : ℂ) ℓ * (((legendre ℓ).eval 0 : ℝ) : ℂ))
      atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hterm : Tendsto (fun N : ℕ ↦
      legendrePowerCoeff (1 / 8 : ℂ) N * (((legendre N).eval 0 : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa [Finset.sum_range_succ, sub_self] using
      ((Filter.tendsto_add_atTop_iff_nat 1).mpr hL).sub hL
  have heven : Tendsto (fun m : ℕ ↦
      ‖legendrePowerCoeff (1 / 8 : ℂ) (2 * m) * (((legendre (2 * m)).eval 0 : ℝ) : ℂ)‖)
      atTop (𝓝 0) := by
    simpa using (hterm.comp (tendsto_atTop_mono (fun m : ℕ ↦ by dsimp; omega) tendsto_id)).norm
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp
    (heven.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  linarith [four_le_norm_legendrePowerCoeff_one_eighth_even_zero m, hm m le_rfl]

/-! ### Finite Binomial Expansion and the Rayleigh–Bauer Plane-Wave Formula -/

private theorem eval_sum_legendre_map (c : ℕ → ℂ) (z : ℂ) :
    ∀ k : ℕ, (∑ ℓ ∈ Finset.range k, C (c ℓ) * (legendre ℓ).map (algebraMap ℝ ℂ)).eval z =
      ∑ ℓ ∈ Finset.range k, c ℓ * ((legendre ℓ).map (algebraMap ℝ ℂ)).eval z
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, eval_add, eval_mul, eval_C,
        eval_sum_legendre_map c z m]

/-- Finite Legendre expansion of $(1 - x)^n$ for all $n \in \mathbb{N}$ and $x \in \mathbb{R}$. -/
theorem one_sub_pow_eq_sum_legendrePowerCoeff (n : ℕ) (x : ℝ) :
    ((1 - x : ℝ) : ℂ) ^ n =
      ∑ ℓ ∈ Finset.range (n + 1),
        legendrePowerCoeff ((n : ℂ) + 1) ℓ * (((legendre ℓ).eval x : ℝ) : ℂ) := by
  have hIcc (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : ((1 - y : ℝ) : ℂ) ^ n =
      ∑ ℓ ∈ Finset.range (n + 1),
        legendrePowerCoeff ((n : ℂ) + 1) ℓ * (((legendre ℓ).eval y : ℝ) : ℂ) := by
    cases n with
    | zero =>
        have h1_ne (k : ℕ) : (1 : ℂ) + (k : ℂ) ≠ 0 := fun h ↦ by
          have := congr_arg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) k]
        simp [legendrePowerCoeff_zero h1_ne]
    | succ m =>
        have hsum1 := hasSum_legendrePowerCoeff_of_one_lt_re (a := ((m + 1 : ℕ) : ℂ) + 1)
          (by simp; linarith [Nat.cast_nonneg (α := ℝ) m]) hy
        rw [add_sub_cancel_right, Complex.cpow_natCast] at hsum1
        exact hsum1.unique (hasSum_sum_of_ne_finset_zero fun ℓ hℓ ↦ by
          rw [legendrePowerCoeff_eq_zero_of_lt
            (by simp only [Finset.mem_range, not_lt] at hℓ; omega), zero_mul])
  have hmap_eval (ℓ : ℕ) (t : ℝ) :
      ((legendre ℓ).map (algebraMap ℝ ℂ)).eval (t : ℂ) = (((legendre ℓ).eval t : ℝ) : ℂ) := by
    simpa using Polynomial.eval_map_apply (algebraMap ℝ ℂ) (p := legendre ℓ) t
  let P : ℂ[X] := (1 - X) ^ n - ∑ ℓ ∈ Finset.range (n + 1),
    C (legendrePowerCoeff ((n : ℂ) + 1) ℓ) * (legendre ℓ).map (algebraMap ℝ ℂ)
  have hP0 : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine ((Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).image
      Complex.ofReal_injective.injOn).mono ?_
    rintro _ ⟨y, hy, rfl⟩
    change P.IsRoot (y : ℂ)
    rw [Polynomial.IsRoot.def, eval_sub, eval_pow, eval_sub, eval_one, eval_X,
      eval_sum_legendre_map]
    simp_rw [hmap_eval _ y]
    have h := hIcc y hy; simp only [Complex.ofReal_sub, Complex.ofReal_one] at h
    exact sub_eq_zero.mpr h
  have hx0 := congr_arg (Polynomial.eval (x : ℂ)) hP0
  dsimp only [P] at hx0
  rw [eval_zero, eval_sub, eval_pow, eval_sub, eval_one, eval_X, eval_sum_legendre_map] at hx0
  simp_rw [hmap_eval _ x] at hx0
  simpa [Complex.ofReal_sub, Complex.ofReal_one] using sub_eq_zero.mp hx0

private theorem integral_even_pow_mul_one_sub_sq_pow :
    ∀ (ℓ k : ℕ), (∫ x in (-1 : ℝ)..1, x ^ (2 * k) * (1 - x ^ 2) ^ ℓ) / ((2 * k).factorial : ℝ) =
      ((2 ^ (ℓ + 1) * ℓ.factorial : ℕ) : ℝ) / ((2 ^ k * k.factorial * (2 * (ℓ + k) + 1)‼ : ℕ) : ℝ)
  | 0, k => by
      simp only [pow_zero, mul_one, integral_pow, zero_add]
      rw [one_pow, show (-1 : ℝ) ^ (2 * k + 1) = -1 by simp [pow_add, pow_mul],
        show (1 : ℝ) - -1 = 2 by ring, div_div,
        show (↑(2 * k) + 1) * ((2 * k).factorial : ℝ) = ((2 * k + 1).factorial : ℝ) by
          rw [Nat.factorial_succ]; push_cast; ring,
        Nat.factorial_eq_mul_doubleFactorial (2 * k), Nat.doubleFactorial_two_mul k]
      push_cast; ring
  | m + 1, k => by
      let F : ℝ → ℝ := fun x ↦ (x ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) * (1 - x ^ 2) ^ (m + 1)
      have hdF (x : ℝ) : HasDerivAt F (x ^ (2 * k) * (1 - x ^ 2) ^ (m + 1) -
          (2 * ((m : ℝ) + 1) / (2 * (k : ℝ) + 1)) * (x ^ (2 * (k + 1)) * (1 - x ^ 2) ^ m)) x := by
        have h1 : HasDerivAt (fun y : ℝ ↦ y ^ (2 * k + 1) / (2 * (k : ℝ) + 1))
            (x ^ (2 * k)) x :=
          (((hasDerivAt_pow (2 * k + 1) x).div_const _).congr_deriv <| by
            push_cast; field_simp [show (2 * (k : ℝ) + 1) ≠ 0 by positivity])
        have h2 : HasDerivAt (fun y : ℝ ↦ (1 - y ^ 2) ^ (m + 1))
            (((m : ℝ) + 1) * (1 - x ^ 2) ^ m * (-2 * x)) x :=
          ((((hasDerivAt_pow 2 x).const_sub (1 : ℝ)).pow (m + 1)).congr_deriv <| by
            push_cast; ring)
        exact (h1.mul h2).congr_deriv
          (by rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]; ring)
      have hint1 := (by fun_prop : Continuous fun x : ℝ ↦
        x ^ (2 * k) * (1 - x ^ 2) ^ (m + 1)).intervalIntegrable (μ := volume) (-1) 1
      have hint2 := (by fun_prop : Continuous fun x : ℝ ↦
        (2 * ((m : ℝ) + 1) / (2 * (k : ℝ) + 1)) *
          (x ^ (2 * (k + 1)) * (1 - x ^ 2) ^ m)).intervalIntegrable (μ := volume) (-1) 1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hdF x)
        (hint1.sub hint2)
      rw [show F 1 = 0 by simp [F], show F (-1) = 0 by simp [F], sub_zero,
        intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hftc
      have hfac2 : ((2 * (k + 1)).factorial : ℝ) =
          2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      have hk0 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hfk : ((2 * k).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hstep : (∫ x in (-1 : ℝ)..1, x ^ (2 * k) * (1 - x ^ 2) ^ (m + 1)) /
          ((2 * k).factorial : ℝ) = 4 * ((m : ℝ) + 1) * ((k : ℝ) + 1) *
            ((∫ x in (-1 : ℝ)..1, x ^ (2 * (k + 1)) * (1 - x ^ 2) ^ m) /
              ((2 * (k + 1)).factorial : ℝ)) := by
        rw [sub_eq_zero.mp hftc, hfac2]; field_simp [hk0, hk1, hfk]; ring
      rw [hstep, integral_even_pow_mul_one_sub_sq_pow m (k + 1),
        show m + 1 + k = m + (k + 1) by omega]
      have h2k : ((2 : ℝ) ^ k) ≠ 0 := by positivity
      have hfk' : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      have hdf : (((2 * (m + (k + 1)) + 1)‼ : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.doubleFactorial_pos _).ne'
      simp only [pow_succ, Nat.factorial_succ]; push_cast; field_simp [hk1, h2k, hfk', hdf]; ring

private theorem iteratedDeriv_cexp_const_mul (c : ℂ) :
    ∀ ℓ : ℕ, iteratedDeriv ℓ (fun x : ℝ ↦ Complex.exp (c * (x : ℂ))) =
      fun x : ℝ ↦ c ^ ℓ * Complex.exp (c * (x : ℂ))
  | 0 => by ext x; simp
  | m + 1 => by
      rw [iteratedDeriv_succ, iteratedDeriv_cexp_const_mul c m]; ext x
      rw [(((((hasDerivAt_id' x).ofReal_comp).const_mul c).cexp).const_mul (c ^ m)).deriv,
        pow_succ]; simp; ring

/-- Plane-wave Legendre integral (Poisson / 1D Funk–Hecke formula, DLMF 10.54.2):
$\int_{-1}^{1} e^{i z x} P_\ell(x)\,dx = 2 i^\ell j_\ell(z)$ for all $\ell \in \mathbb{N}$ and
$z \in \mathbb{C}$. -/
theorem integral_exp_mul_legendre_eq_sphericalBesselJ (ℓ : ℕ) (z : ℂ) :
    ∫ x in (-1 : ℝ)..1, Complex.exp (Complex.I * z * (x : ℂ)) * (((legendre ℓ).eval x : ℝ) : ℂ) =
      2 * Complex.I ^ ℓ * Complex.sphericalBesselJ ℓ z := by
  have hf_smooth : ContDiff ℝ ℓ (fun x : ℝ ↦ Complex.exp (Complex.I * z * (x : ℂ))) :=
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp).of_le (by exact_mod_cast le_top)
  rw [integral_mul_legendre_eq_iteratedDeriv_one_sub_sq ℓ hf_smooth,
    iteratedDeriv_cexp_const_mul (Complex.I * z) ℓ, show (∫ x in (-1 : ℝ)..1,
      ((Complex.I * z) ^ ℓ * Complex.exp (Complex.I * z * (x : ℂ))) *
        (((1 - x ^ 2) ^ ℓ : ℝ) : ℂ)) =
      (Complex.I * z) ^ ℓ * ∫ x in (-1 : ℝ)..1,
        Complex.exp (Complex.I * z * (x : ℂ)) * (((1 - x ^ 2) ^ ℓ : ℝ) : ℂ) by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ mul_assoc _ _ _]
  let g : ℕ → ℝ → ℂ := fun m x ↦
    ((Complex.I * z * (x : ℂ)) ^ m / (m.factorial : ℂ)) * (((1 - x ^ 2) ^ ℓ : ℝ) : ℂ)
  have hunif : TendstoUniformlyOn (fun (N : ℕ) (x : ℝ) ↦ ∑ m ∈ Finset.range N, g m x)
      (fun x : ℝ ↦ Complex.exp (Complex.I * z * (x : ℂ)) * (((1 - x ^ 2) ^ ℓ : ℝ) : ℂ))
      atTop (Set.Icc (-1 : ℝ) 1) :=
    (tendstoUniformlyOn_tsum_nat (Real.summable_pow_div_factorial ‖z‖) fun m x hx ↦ by
      have hpow1 : |x| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_le.mpr hx)
      have hpow2 : |1 - x ^ 2| ^ ℓ ≤ 1 := pow_le_one₀ (abs_nonneg _)
        (abs_le.mpr ⟨by nlinarith [hx.1, hx.2], by nlinarith [sq_nonneg x]⟩)
      dsimp only [g]
      rw [norm_mul, norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_natCast, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_pow, mul_pow]
      calc ‖z‖ ^ m * |x| ^ m / (m.factorial : ℝ) * |1 - x ^ 2| ^ ℓ
          ≤ ‖z‖ ^ m * 1 / (m.factorial : ℝ) * 1 := by gcongr
        _ = ‖z‖ ^ m / (m.factorial : ℝ) := by ring).congr_right fun x _ ↦ by
      dsimp only [g]; rw [tsum_mul_right, Complex.exp_eq_exp_ℂ,
        (NormedSpace.expSeries_div_hasSum_exp (Complex.I * z * (x : ℂ))).tsum_eq]
  have hg_cont (m : ℕ) : Continuous (g m) := by dsimp only [g]; fun_prop
  have hint_lim := tendsto_intervalIntegral_of_tendstoUniformlyOn hunif fun N ↦
    (by fun_prop : Continuous fun x ↦ ∑ m ∈ Finset.range N, g m x).continuousOn
  let c : ℕ → ℂ := fun m ↦ (1 / ((2 ^ ℓ * ℓ.factorial : ℕ) : ℂ)) * (Complex.I * z) ^ ℓ *
    ∫ x in (-1 : ℝ)..1, g m x
  have hc_tendsto : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, c m) atTop
      (𝓝 ((1 / ((2 ^ ℓ * ℓ.factorial : ℕ) : ℂ)) * ((Complex.I * z) ^ ℓ * ∫ x in (-1 : ℝ)..1,
        Complex.exp (Complex.I * z * (x : ℂ)) * (((1 - x ^ 2) ^ ℓ : ℝ) : ℂ)))) := by
    have hmul := (tendsto_const_nhds
      (x := (1 / ((2 ^ ℓ * ℓ.factorial : ℕ) : ℂ)) * (Complex.I * z) ^ ℓ)).mul hint_lim
    rw [mul_assoc] at hmul
    exact hmul.congr fun N ↦ by
      rw [intervalIntegral_finset_sum _ g (-1) 1 fun m _ ↦
        (hg_cont m).intervalIntegrable (-1) 1, Finset.mul_sum]
  have hpull (m : ℕ) : ∫ x in (-1 : ℝ)..1, g m x =
      (Complex.I * z) ^ m *
        ((((∫ x in (-1 : ℝ)..1, x ^ m * (1 - x ^ 2) ^ ℓ) / (m.factorial : ℝ)) : ℝ) : ℂ) := by
    have hcongr : g m = fun x : ℝ ↦ ((Complex.I * z) ^ m / (m.factorial : ℂ)) *
        ((x ^ m * (1 - x ^ 2) ^ ℓ : ℝ) : ℂ) := _root_.funext fun x ↦ by
      dsimp only [g]; rw [mul_pow]; push_cast; ring
    rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      Complex.ofReal_div, Complex.ofReal_natCast]; ring
  have hc_odd (k : ℕ) : c (2 * k + 1) = 0 := by
    have hodd0 : (∫ x in (-1 : ℝ)..1, x ^ (2 * k + 1) * (1 - x ^ 2) ^ ℓ) = 0 := by
      have hneg := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
        fun x : ℝ ↦ x ^ (2 * k + 1) * (1 - x ^ 2) ^ ℓ
      simp only [neg_neg] at hneg
      have hodd_fn : (∫ x in (-1 : ℝ)..1, (-x) ^ (2 * k + 1) * (1 - (-x) ^ 2) ^ ℓ) =
          -(∫ x in (-1 : ℝ)..1, x ^ (2 * k + 1) * (1 - x ^ 2) ^ ℓ) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun x _ ↦ by
          rw [Odd.neg_pow ⟨k, rfl⟩ x, neg_sq]; ring
      linarith
    dsimp only [c]; rw [hpull, hodd0, zero_div, Complex.ofReal_zero, mul_zero, mul_zero]
  have hc_even (k : ℕ) : c (2 * k) = 2 * Complex.I ^ ℓ * Complex.sphericalBesselJTerm ℓ k z := by
    dsimp only [c]
    rw [hpull, integral_even_pow_mul_one_sub_sq_pow ℓ k, Complex.sphericalBesselJTerm_def]
    have hI2k : (Complex.I * z) ^ (2 * k) = (-1 : ℂ) ^ k * z ^ (2 * k) := by
      rw [mul_pow, pow_mul, Complex.I_sq]
    let D : ℕ := 2 ^ k * k.factorial * (2 * (ℓ + k) + 1)‼
    have hfac_ne : ((2 ^ ℓ * ℓ.factorial : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.mul_ne_zero (by positivity) (Nat.factorial_ne_zero ℓ)
    have hD_ne : (D : ℂ) ≠ 0 := by
      exact_mod_cast Nat.mul_ne_zero (Nat.mul_ne_zero (by positivity) (Nat.factorial_ne_zero k))
        (Nat.doubleFactorial_pos _).ne'
    change (1 / ((2 ^ ℓ * ℓ.factorial : ℕ) : ℂ)) * (Complex.I * z) ^ ℓ *
        ((Complex.I * z) ^ (2 * k) *
          ((((2 ^ (ℓ + 1) * ℓ.factorial : ℕ) : ℝ) / (D : ℝ) : ℝ) : ℂ)) =
      2 * Complex.I ^ ℓ * ((-1 : ℂ) ^ k * z ^ (ℓ + 2 * k) / (D : ℂ))
    rw [hI2k, mul_pow, pow_add z ℓ (2 * k), Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_natCast, show (((2 ^ (ℓ + 1) * ℓ.factorial : ℕ) : ℂ)) =
        2 * ((2 ^ ℓ * ℓ.factorial : ℕ) : ℂ) by rw [pow_succ]; push_cast; ring]
    field_simp [hfac_ne, hD_ne]
  have heven_sum : HasSum (fun k : ℕ ↦ c (2 * k))
      (2 * Complex.I ^ ℓ * Complex.sphericalBesselJ ℓ z) := by
    simp_rw [hc_even]; exact (Complex.hasSum_sphericalBesselJ ℓ z).mul_left (2 * Complex.I ^ ℓ)
  have hodd_sum : HasSum (fun k : ℕ ↦ c (2 * k + 1)) 0 := by simp_rw [hc_odd]; exact hasSum_zero
  have hc_hasSum := heven_sum.even_add_odd hodd_sum; rw [add_zero] at hc_hasSum
  exact tendsto_nhds_unique hc_tendsto hc_hasSum.tendsto_sum_nat

private theorem summable_norm_sphericalBesselJ_mode (ρ : ℝ) :
    Summable fun ℓ : ℕ ↦
      ‖Complex.I ^ ℓ * (2 * (ℓ : ℂ) + 1) * Complex.sphericalBesselJ ℓ (ρ : ℂ)‖ := by
  refine ((Real.summable_pow_div_factorial |ρ|).mul_left 2).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun ℓ ↦ ?_
  have h2ℓ : (2 * (ℓ : ℝ) + 1) ≤ 2 * (2 : ℝ) ^ ℓ := by
    induction ℓ with
    | zero => norm_num
    | succ k ih =>
        push_cast [pow_succ]; linarith [show (1 : ℝ) ≤ 2 ^ k from one_le_pow₀ (by norm_num)]
  have hrep : 2 * Complex.I ^ ℓ * Complex.sphericalBesselJ ℓ (ρ : ℂ) =
      (1 / ((2 ^ ℓ * ℓ.factorial : ℕ) : ℂ)) *
        ∫ x in (-1 : ℝ)..1,
          ((Complex.I * (ρ : ℂ)) ^ ℓ * Complex.exp (Complex.I * (ρ : ℂ) * (x : ℂ))) *
            (((1 - x ^ 2) ^ ℓ : ℝ) : ℂ) := by
    have hf_smooth : ContDiff ℝ ℓ (fun x : ℝ ↦ Complex.exp (Complex.I * (ρ : ℂ) * (x : ℂ))) :=
      ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp).of_le (by exact_mod_cast le_top)
    rw [← integral_exp_mul_legendre_eq_sphericalBesselJ,
      integral_mul_legendre_eq_iteratedDeriv_one_sub_sq ℓ hf_smooth,
      iteratedDeriv_cexp_const_mul (Complex.I * (ρ : ℂ)) ℓ]
  have hint : 2 * ‖Complex.sphericalBesselJ ℓ (ρ : ℂ)‖ ≤
      (1 / ((2 ^ ℓ * ℓ.factorial : ℕ) : ℝ)) * (|ρ| ^ ℓ * 2) := by
    have hnorm := congr_arg Norm.norm hrep
    rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_I, one_pow, mul_one,
      norm_mul, norm_div, norm_one, Complex.norm_natCast] at hnorm
    rw [hnorm]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
      (f := fun x : ℝ ↦
        ((Complex.I * (ρ : ℂ)) ^ ℓ * Complex.exp (Complex.I * (ρ : ℂ) * (x : ℂ))) *
          (((1 - x ^ 2) ^ ℓ : ℝ) : ℂ))
      (C := |ρ| ^ ℓ) fun x hx ↦ by
        have hx' := Set.Ioc_subset_Icc_self
          (by rwa [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx)
        have hexp : ‖Complex.exp (Complex.I * (ρ : ℂ) * (x : ℂ))‖ = 1 := by
          rw [show Complex.I * (ρ : ℂ) * (x : ℂ) = ((ρ * x : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        have h1x : |1 - x ^ 2| ^ ℓ ≤ 1 :=
          pow_le_one₀ (abs_nonneg _)
            (abs_le.mpr ⟨by nlinarith [hx'.1, hx'.2], by nlinarith [sq_nonneg x]⟩)
        simp only [norm_mul, norm_pow, hexp, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
          one_mul, mul_one]
        exact mul_le_of_le_one_right (by positivity) h1x
    rwa [show |(1 : ℝ) - (-1)| = 2 by norm_num] at hbd
  have hJ : ‖Complex.sphericalBesselJ ℓ (ρ : ℂ)‖ ≤
      |ρ| ^ ℓ / ((2 : ℝ) ^ ℓ * (ℓ.factorial : ℝ)) := by
    push_cast at hint; rw [one_div, inv_mul_eq_div] at hint
    have h2 : ‖Complex.sphericalBesselJ ℓ (ρ : ℂ)‖ * 2 ≤
        (|ρ| ^ ℓ / ((2 : ℝ) ^ ℓ * (ℓ.factorial : ℝ))) * 2 := by
      linarith [show |ρ| ^ ℓ * 2 / ((2 : ℝ) ^ ℓ * (ℓ.factorial : ℝ)) =
        (|ρ| ^ ℓ / ((2 : ℝ) ^ ℓ * (ℓ.factorial : ℝ))) * 2 by ring]
    linarith
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
    show (2 * (ℓ : ℂ) + 1) = ((2 * (ℓ : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  calc (2 * (ℓ : ℝ) + 1) * ‖Complex.sphericalBesselJ ℓ (ρ : ℂ)‖
      ≤ (2 * (2 : ℝ) ^ ℓ) * (|ρ| ^ ℓ / ((2 : ℝ) ^ ℓ * (ℓ.factorial : ℝ))) :=
        mul_le_mul h2ℓ hJ (norm_nonneg _) (by positivity)
    _ = 2 * (|ρ| ^ ℓ / (ℓ.factorial : ℝ)) := by field_simp [h2pos.ne']

/-- Uniform convergence on $[-1, 1]$ of the Rayleigh–Bauer plane-wave expansion. -/
theorem tendstoUniformlyOn_legendre_sphericalBesselJ_exp (ρ : ℝ) :
    TendstoUniformlyOn
      (fun (N : ℕ) (x : ℝ) ↦ ∑ ℓ ∈ Finset.range N, Complex.I ^ ℓ * (2 * (ℓ : ℂ) + 1) *
        Complex.sphericalBesselJ ℓ (ρ : ℂ) * (((legendre ℓ).eval x : ℝ) : ℂ))
      (fun x : ℝ ↦ Complex.exp (Complex.I * (ρ : ℂ) * (x : ℂ))) atTop (Set.Icc (-1 : ℝ) 1) :=
  tendstoUniformlyOn_sum_mul_legendre_of_continuousOn
    (by fun_prop :
      Continuous fun x : ℝ ↦ Complex.exp (Complex.I * (ρ : ℂ) * (x : ℂ))).continuousOn
    (summable_norm_sphericalBesselJ_mode ρ) fun ℓ ↦ by
      rw [integral_exp_mul_legendre_eq_sphericalBesselJ ℓ (ρ : ℂ)]; push_cast; ring

/-- Rayleigh–Bauer plane-wave expansion (DLMF 10.60.7): for all $\rho \in \mathbb{R}$ and
$x \in [-1, 1]$, $e^{i \rho x} = \sum_{\ell = 0}^{\infty} i^\ell (2\ell + 1) j_\ell(\rho)
P_\ell(x)$ with pointwise absolute convergence (`HasSum`). -/
theorem hasSum_legendre_sphericalBesselJ_exp (ρ : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun ℓ : ℕ ↦ Complex.I ^ ℓ * (2 * (ℓ : ℂ) + 1) *
      Complex.sphericalBesselJ ℓ (ρ : ℂ) * (((legendre ℓ).eval x : ℝ) : ℂ))
      (Complex.exp (Complex.I * (ρ : ℂ) * (x : ℂ))) :=
  hasSum_mul_legendre_of_continuousOn
    (by fun_prop :
      Continuous fun x : ℝ ↦ Complex.exp (Complex.I * (ρ : ℂ) * (x : ℂ))).continuousOn
    (summable_norm_sphericalBesselJ_mode ρ)
    (fun ℓ ↦ by rw [integral_exp_mul_legendre_eq_sphericalBesselJ ℓ (ρ : ℂ)]; push_cast; ring) hx

end Polynomial
