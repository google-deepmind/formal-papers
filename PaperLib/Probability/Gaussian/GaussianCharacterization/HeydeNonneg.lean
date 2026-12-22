module

public import PaperLib.Probability.Gaussian.GaussianCharacterization.CramerDecomposition
public import PaperLib.Probability.Gaussian.GaussianCharacterization.HeydeQuadratic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Probability.Distributions.Gaussian.CharFun
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Analysis.Bochner.CramerWold
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Feldman's Nonnegative Heyde Functional Equation Theorem on Finite-Dimensional Real Vector Spaces

This module proves **Feldman's Nonnegative Heyde Theorem** under standard Lean axioms across
finite-dimensional real inner-product spaces `E`, Euclidean spaces `EuclideanSpace ℝ ι`, and
coordinate spaces `ι → ℝ` (both standard characteristic-function and `2π`-normalized Fourier
forms), building on `PaperLib.Probability.Gaussian.GaussianCharacterization.HeydeQuadratic` and
`PaperLib.Probability.Gaussian.GaussianCharacterization.CramerDecomposition`, together with
non-degenerate multivariate witnesses and a sharpness counterexample for `I + α` bijectivity.

## Main definitions

No new typeclasses or data structures are introduced; this module establishes Gaussian
characterization theorems on `Mathlib` probability measures.

## Main results

* `PaperLib.ProbabilityTheory.isGaussian_of_charFun_eq_exp_neg_quad_nhds_zero`: local-to-global
  Gaussian characteristic-function rigidity on complete second-countable real inner-product spaces.
* `PaperLib.ProbabilityTheory.isGaussian_and_isNegInvariant_of_nonneg_charFun_heyde_clm`: Feldman's
  nonnegative Heyde theorem for a linear topological automorphism `α : E ≃L[ℝ] E`.
* `PaperLib.ProbabilityTheory.isGaussian_and_isNegInvariant_of_nonneg_charFun_heyde`: Feldman's
  nonnegative Heyde theorem for a continuous additive automorphism `α : E ≃ₜ+ E`.
* `PaperLib.ProbabilityTheory.isGaussian_and_isNegInvariant_of_nonneg_charFun_heyde_euclidean`:
  Feldman's nonnegative Heyde theorem on `EuclideanSpace ℝ ι`.
* `PaperLib.ProbabilityTheory.isGaussian_and_isNegInvariant_of_nonneg_charFun_heyde_pi`:
  Feldman's nonnegative Heyde theorem in dot-product `charFun` form on `ι → ℝ`.
* `PaperLib.ProbabilityTheory.isGaussian_and_isNegInvariant_of_nonneg_fourier_heyde_pi`:
  Feldman's nonnegative Heyde theorem in `2π`-normalized Fourier form on `ι → ℝ`.
* `PaperLib.ProbabilityTheory.exists_nonneg_charFun_heyde_not_isGaussian_of_not_bijective_id_add`:
  sharpness counterexample showing bijectivity of `I + α` cannot be omitted.

## References

* G. M. Feldman, *On a characterization theorem for locally compact abelian groups*,
  Probab. Theory Relat. Fields 133 (2005), 345–357 (`DOI:10.1007/s00440-005-0429-4`).
* W. Bryc, *The Normal Distribution: Characterizations with Applications*, Springer (1995),
  `DOI:10.1007/978-1-4612-2560-7`.
* N. G. Ushakov, *Selected Topics in Characteristic Functions*, De Gruyter (1999),
  `DOI:10.1515/9783110935981`.
* Gennadiy Feldman, *On a characterization of shifts of Haar distributions on compact open
  subgroups of a compact Abelian group*, arXiv:2304.00417 (2023) (source licensed under CC0
  1.0).
-/

public section

open Filter MeasureTheory Metric Set
open PaperLib.ContinuousAddEquiv
open _root_.ProbabilityTheory
open scoped ComplexConjugate ContDiff ENNReal InnerProduct NNReal ProbabilityTheory
  RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Local Gaussian Characteristic Function Rigidity -/

section LocalGaussianRigidity

private lemma second_diff_tendsto_of_contDiffAt {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g 0)
    (hd1 : deriv g 0 = 0) :
    Tendsto (fun h : ℝ ↦ (g 0 - g h) / h ^ 2) (𝓝[≠] 0) (𝓝 (-iteratedDeriv 2 g 0 / 2)) := by
  obtain ⟨u, hu_mem, hu_cd⟩ := hg.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hu_mem
  have hIcc : Icc (-δ / 2) (δ / 2) ⊆ u := fun x hx ↦ hball (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hcd_Icc : ContDiffOn ℝ 2 g (Icc (-δ / 2) (δ / 2)) := hu_cd.mono hIcc
  have h0_mem : (0 : ℝ) ∈ Icc (-δ / 2) (δ / 2) := ⟨by linarith, by linarith⟩
  have h_nhds : Icc (-δ / 2) (δ / 2) ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) (by linarith)
  have h_lo := taylor_isLittleO (convex_Icc (-δ / 2) (δ / 2)) h0_mem hcd_Icc
  rw [nhdsWithin_eq_nhds.mpr h_nhds] at h_lo
  have h_lo' : (fun x ↦ g x - taylorWithinEval g 2 (Icc (-δ / 2) (δ / 2)) 0 x) =o[𝓝 0]
      fun x ↦ x ^ 2 := by
    simpa only [sub_zero] using h_lo
  have hd1_w : iteratedDerivWithin 1 g (Icc (-δ / 2) (δ / 2)) 0 = 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
      (hg.of_le (by norm_cast)) h0_mem, iteratedDeriv_one, hd1]
  have hd2_w : iteratedDerivWithin 2 g (Icc (-δ / 2) (δ / 2)) 0 = iteratedDeriv 2 g 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith)) hg h0_mem
  have htaylor : ∀ h : ℝ,
      taylorWithinEval g 2 (Icc (-δ / 2) (δ / 2)) 0 h =
        g 0 + iteratedDeriv 2 g 0 / 2 * h ^ 2 := by
    intro h
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, sub_zero,
      Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, iteratedDerivWithin_zero,
      Nat.factorial_one, pow_one, hd1_w, hd2_w, Nat.factorial_two, Nat.cast_ofNat, smul_eq_mul]
    ring
  have hlim0 : Tendsto (fun h : ℝ ↦ (g h - (g 0 + iteratedDeriv 2 g 0 / 2 * h ^ 2)) / h ^ 2)
      (𝓝 0) (𝓝 0) := by
    have h1 := h_lo'.tendsto_div_nhds_zero
    simp_rw [htaylor] at h1
    exact h1
  have hlim_ne : Tendsto (fun h : ℝ ↦ -((g h - (g 0 + iteratedDeriv 2 g 0 / 2 * h ^ 2)) / h ^ 2))
      (𝓝[≠] 0) (𝓝 0) := by
    simpa using (hlim0.neg).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hcongr : (fun h : ℝ ↦ (g 0 - g h) / h ^ 2) =ᶠ[𝓝[≠] 0]
      (fun h : ℝ ↦ -((g h - (g 0 + iteratedDeriv 2 g 0 / 2 * h ^ 2)) / h ^ 2) +
        (-iteratedDeriv 2 g 0 / 2)) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have h2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
    calc (g 0 - g h) / h ^ 2
        = -((g h - (g 0 + iteratedDeriv 2 g 0 / 2 * h ^ 2)) / h ^ 2) +
            (-iteratedDeriv 2 g 0 / 2) * (h ^ 2 / h ^ 2) := by ring
      _ = -((g h - (g 0 + iteratedDeriv 2 g 0 / 2 * h ^ 2)) / h ^ 2) +
            (-iteratedDeriv 2 g 0 / 2) := by rw [div_self h2, mul_one]
  exact Tendsto.congr' hcongr.symm (by simpa using hlim_ne.add_const (-iteratedDeriv 2 g 0 / 2))

private lemma cos_one_sub_div_sq_tendsto (x : ℝ) :
    Tendsto (fun h : ℝ ↦ (1 - Real.cos (h * x)) / h ^ 2) (𝓝[≠] 0) (𝓝 (x ^ 2 / 2)) := by
  let g : ℝ → ℝ := fun t ↦ Real.cos (t * x)
  have hg : ContDiffAt ℝ 2 g 0 := by
    have hcd : ContDiff ℝ 2 g := by fun_prop
    exact hcd.contDiffAt
  have hd1_fn : deriv g = fun t ↦ -x * Real.sin (t * x) := by
    ext t
    have h : HasDerivAt g (-Real.sin (t * x) * (1 * x)) t :=
      ((hasDerivAt_id t).mul_const x).cos
    rw [h.deriv]
    ring
  have hd1 : deriv g 0 = 0 := by simp [hd1_fn]
  have hd2 : iteratedDeriv 2 g 0 = -(x ^ 2) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_fn]
    have h : HasDerivAt (fun t : ℝ ↦ -x * Real.sin (t * x))
        (-x * (Real.cos (0 * x) * (1 * x))) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const x).sin).const_mul (-x)
    rw [h.deriv]
    simp [sq]
  have hlim := second_diff_tendsto_of_contDiffAt hg hd1
  simpa [g, hd2] using hlim

private lemma even_moment_step_of_charFun_eq_exp {ν : Measure ℝ} [IsFiniteMeasure ν]
    {c : ℝ} {ε : ℝ} (hε : 0 < ε)
    (hcf : ∀ t : ℝ, |t| < ε → charFun ν t = Complex.exp (-(c : ℂ) * (t : ℂ) ^ 2))
    {k : ℕ} (hk : MemLp id (2 * k : ℕ) ν) :
    Integrable (fun x : ℝ ↦ x ^ (2 * k + 2)) ν := by
  let g : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ k * (iteratedDeriv (2 * k) (charFun ν) t).re
  have hpow_int : Integrable (fun x : ℝ ↦ x ^ (2 * k)) ν := by
    have h1 : Integrable (fun x : ℝ ↦ ‖x‖ ^ (2 * k)) ν := hk.integrable_norm_pow'
    refine h1.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, pow_mul, pow_mul, sq_abs]
  have hg_formula : ∀ t : ℝ, g t = ∫ x : ℝ, x ^ (2 * k) * Real.cos (t * x) ∂ν := by
    intro t
    have hit := iteratedDeriv_charFun (t := t) hk
    have hI : (Complex.I : ℂ) ^ (2 * k) = ((-1 : ℝ) ^ k : ℂ) := by
      rw [pow_mul, Complex.I_sq]
      norm_cast
    have hint_c : Integrable (fun x : ℝ ↦ (x : ℂ) ^ (2 * k) *
        Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) ν := by
      refine Integrable.mono' hpow_int (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have hexp : ‖Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)‖ = 1 := by
        rw [← Complex.ofReal_mul]
        exact Complex.norm_exp_ofReal_mul_I (t * x)
      rw [hexp, mul_one, pow_mul, sq_abs, ← pow_mul]
    have hre : (∫ x : ℝ, (x : ℂ) ^ (2 * k) *
        Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂ν).re =
        ∫ x : ℝ, x ^ (2 * k) * Real.cos (t * x) ∂ν := by
      rw [← RCLike.re_eq_complex_re, ← integral_re hint_c]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [RCLike.re_eq_complex_re, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    dsimp only [g]
    rw [hit, hI, ← Complex.ofReal_pow, Complex.re_ofReal_mul, hre, ← mul_assoc, ← pow_add,
      ← two_mul, Even.neg_one_pow ⟨k, two_mul k⟩, one_mul]
  let g₀ : ℝ → ℝ := fun t ↦
    (-1 : ℝ) ^ k * (iteratedDeriv (2 * k)
      (fun s : ℝ ↦ Complex.exp (-(c : ℂ) * (s : ℂ) ^ 2)) t).re
  have hg_eq_g₀ : g =ᶠ[𝓝 0] g₀ := by
    have hcf_ev : charFun ν =ᶠ[𝓝 0] fun s : ℝ ↦ Complex.exp (-(c : ℂ) * (s : ℂ) ^ 2) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with s hs
      rw [mem_ball, Real.dist_eq, sub_zero] at hs
      exact hcf s hs
    filter_upwards [hcf_ev.iteratedDeriv (2 * k)] with t ht
    dsimp only [g, g₀]
    rw [ht]
  have hg₀_smooth : ContDiff ℝ ∞ g₀ := by
    have hcd_c : ContDiff ℝ ∞ (fun s : ℝ ↦ Complex.exp (-(c : ℂ) * (s : ℂ) ^ 2)) := by
      have hpoly : ContDiff ℝ ∞ (fun s : ℝ ↦ -(c : ℂ) * (Complex.ofRealCLM s) ^ 2) := by fun_prop
      exact Complex.contDiff_exp.comp hpoly
    have hcd_it : ContDiff ℝ ∞ (iteratedDeriv (2 * k)
        (fun s : ℝ ↦ Complex.exp (-(c : ℂ) * (s : ℂ) ^ 2))) := by
      rw [iteratedDeriv_eq_equiv_comp]
      exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin (2 * k)) ℂ).symm.contDiff.comp
        (hcd_c.iteratedFDeriv_right (i := (2 * k : ℕ)) (m := ∞) (by norm_cast))
    exact contDiff_const.mul (Complex.reCLM.contDiff.comp hcd_it)
  have hg_cd : ContDiffAt ℝ 2 g 0 :=
    (hg₀_smooth.contDiffAt.of_le (by simp)).congr_of_eventuallyEq hg_eq_g₀
  have hg_even : ∀ t : ℝ, g (-t) = g t := by
    intro t
    simp only [hg_formula, neg_mul, Real.cos_neg]
  have hd1_g : deriv g 0 = 0 := by
    have hdiff : DifferentiableAt ℝ g 0 := hg_cd.differentiableAt two_ne_zero
    have hd0 : HasDerivAt g (deriv g 0) (-0) := by simpa only [neg_zero] using hdiff.hasDerivAt
    have hneg := hd0.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    have heq : (fun t ↦ g (-t)) = g := funext hg_even
    change HasDerivAt (fun t ↦ g (-t)) ((-1 : ℝ) • deriv g 0) 0 at hneg
    rw [heq, neg_one_smul] at hneg
    have := hdiff.hasDerivAt.unique hneg
    linarith
  have hlim_g : Tendsto (fun n : ℕ ↦ (g 0 - g (1 / ((n : ℝ) + 1))) / (1 / ((n : ℝ) + 1)) ^ 2)
      atTop (𝓝 (-iteratedDeriv 2 g 0 / 2)) := by
    have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n ↦ ?_⟩
      simp only [mem_compl_iff, mem_singleton_iff]
      positivity
    exact (second_diff_tendsto_of_contDiffAt hg_cd hd1_g).comp htend
  let hn : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hhn_ne : ∀ n : ℕ, hn n ≠ 0 := fun n ↦ by dsimp only [hn]; positivity
  let F : ℕ → ℝ → ℝ≥0∞ := fun n x ↦
    ENNReal.ofReal (x ^ (2 * k) * ((1 - Real.cos (hn n * x)) / (hn n) ^ 2))
  have hF_meas : ∀ n : ℕ, Measurable (F n) := fun n ↦
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have hF_int : ∀ n : ℕ, ∫⁻ x, F n x ∂ν = ENNReal.ofReal ((g 0 - g (hn n)) / (hn n) ^ 2) := by
    intro n
    have hnonneg : ∀ x : ℝ, 0 ≤ x ^ (2 * k) * ((1 - Real.cos (hn n * x)) / (hn n) ^ 2) := by
      intro x
      have hx2k : 0 ≤ x ^ (2 * k) := by rw [pow_mul]; positivity
      have hcos : 0 ≤ 1 - Real.cos (hn n * x) := sub_nonneg.mpr (Real.cos_le_one _)
      positivity
    have hint_n : Integrable (fun x : ℝ ↦ x ^ (2 * k) *
        ((1 - Real.cos (hn n * x)) / (hn n) ^ 2)) ν := by
      have hsub : Integrable (fun x : ℝ ↦ x ^ (2 * k) - x ^ (2 * k) * Real.cos (hn n * x)) ν := by
        refine hpow_int.sub ?_
        refine Integrable.mono' hpow_int (by fun_prop) (ae_of_all _ fun x ↦ ?_)
        simp only [norm_mul, Real.norm_eq_abs]
        calc |x ^ (2 * k)| * |Real.cos (hn n * x)|
            ≤ |x ^ (2 * k)| * 1 := by gcongr; exact Real.abs_cos_le_one _
          _ = x ^ (2 * k) := by
              rw [mul_one, abs_of_nonneg (by rw [pow_mul]; positivity)]
      convert hsub.div_const ((hn n) ^ 2) using 1
      ext x
      ring
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n (ae_of_all _ hnonneg)]
    congr 1
    have hcos_int : Integrable (fun x : ℝ ↦ x ^ (2 * k) * Real.cos (hn n * x)) ν := by
      refine Integrable.mono' hpow_int (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      simp only [norm_mul, Real.norm_eq_abs]
      calc |x ^ (2 * k)| * |Real.cos (hn n * x)|
          ≤ |x ^ (2 * k)| * 1 := by gcongr; exact Real.abs_cos_le_one _
        _ = x ^ (2 * k) := by rw [mul_one, abs_of_nonneg (by rw [pow_mul]; positivity)]
    have hrew : (fun x : ℝ ↦ x ^ (2 * k) * ((1 - Real.cos (hn n * x)) / (hn n) ^ 2)) =
        fun x : ℝ ↦ (x ^ (2 * k) - x ^ (2 * k) * Real.cos (hn n * x)) / (hn n) ^ 2 := by
      ext x; ring
    rw [hrew, integral_div, integral_sub hpow_int hcos_int, hg_formula 0, hg_formula (hn n)]
    simp
  have hF_lim : ∀ x : ℝ,
      Tendsto (fun n ↦ F n x) atTop (𝓝 (ENNReal.ofReal (x ^ (2 * k + 2) / 2))) := by
    intro x
    have htend : Tendsto hn atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall hhn_ne⟩
    have h1 := ((cos_one_sub_div_sq_tendsto x).comp htend).const_mul (x ^ (2 * k))
    have h2 : x ^ (2 * k) * (x ^ 2 / 2) = x ^ (2 * k + 2) / 2 := by
      rw [pow_add]; ring
    rw [← h2]
    exact ENNReal.continuous_ofReal.tendsto _ |>.comp h1
  have hfatou : ∫⁻ x, ENNReal.ofReal (x ^ (2 * k + 2) / 2) ∂ν ≤
      ENNReal.ofReal (-iteratedDeriv 2 g 0 / 2) := by
    calc ∫⁻ x, ENNReal.ofReal (x ^ (2 * k + 2) / 2) ∂ν
        = ∫⁻ x, liminf (fun n ↦ F n x) atTop ∂ν := by
          refine lintegral_congr fun x ↦ ?_
          exact (hF_lim x).liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ x, F n x ∂ν) atTop := lintegral_liminf_le hF_meas
      _ = ENNReal.ofReal (-iteratedDeriv 2 g 0 / 2) := by
          simp_rw [hF_int]
          exact (ENNReal.continuous_ofReal.tendsto _ |>.comp hlim_g).liminf_eq
  have hfin : ∫⁻ x, ENNReal.ofReal (x ^ (2 * k + 2)) ∂ν < ⊤ := by
    have htwo : ∀ x : ℝ, ENNReal.ofReal (x ^ (2 * k + 2)) =
        2 * ENNReal.ofReal (x ^ (2 * k + 2) / 2) := by
      intro x
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
      congr 1
      ring
    simp_rw [htwo]
    have hm_half : Measurable (fun x : ℝ ↦ ENNReal.ofReal (x ^ (2 * k + 2) / 2)) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    rw [lintegral_const_mul 2 hm_half]
    exact ENNReal.mul_lt_top (by simp) (lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top)
  refine ⟨by fun_prop, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hfin
  have hx_nn : 0 ≤ x ^ (2 * k + 2) := by
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul]
    positivity
  rw [Real.eNorm_eq_ofReal hx_nn]

private lemma memLp_id_all_of_charFun_eq_exp {ν : Measure ℝ} [IsFiniteMeasure ν]
    {c : ℝ} {ε : ℝ} (hε : 0 < ε)
    (hcf : ∀ t : ℝ, |t| < ε → charFun ν t = Complex.exp (-(c : ℂ) * (t : ℂ) ^ 2)) :
    ∀ n : ℕ, MemLp id n ν := by
  have heven : ∀ k : ℕ, MemLp id (2 * k : ℕ) ν := by
    intro k
    induction k with
    | zero =>
      simpa using memLp_zero_iff.mpr ⟨aemeasurable_id.aestronglyMeasurable, measure_lt_top ν _⟩
    | succ k ih =>
      have hint := even_moment_step_of_charFun_eq_exp hε hcf ih
      have hp_zero : ((2 * (k + 1) : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
      have hp_top : ((2 * (k + 1) : ℕ) : ℝ≥0∞) ≠ (∞ : ℝ≥0∞) := ENNReal.natCast_ne_top _
      rw [← integrable_norm_rpow_iff aemeasurable_id.aestronglyMeasurable hp_zero hp_top]
      simp only [ENNReal.toReal_natCast, Real.rpow_natCast, id_eq, Real.norm_eq_abs]
      refine hint.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      have hmul : 2 * (k + 1) = 2 * k + 2 := by ring
      rw [hmul, show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul, pow_mul, sq_abs]
  intro n
  exact (heven n).mono_exponent (by norm_cast; omega)

private lemma real_eq_gaussianReal_of_charFun_eq_exp_nhds_zero {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {c : ℝ} (hc : 0 ≤ c) {ε : ℝ} (hε : 0 < ε)
    (hcf : ∀ t : ℝ, |t| < ε → charFun ν t = Complex.exp (-(c : ℂ) * (t : ℂ) ^ 2)) :
    ν = gaussianReal 0 (2 * c).toNNReal := by
  set v : ℝ≥0 := (2 * c).toNNReal
  have hv_coe : (v : ℝ) = 2 * c := Real.coe_toNNReal (2 * c) (by positivity)
  set γ : Measure ℝ := gaussianReal 0 v
  have hγ_cf : ∀ t : ℝ, charFun γ t = Complex.exp (-(c : ℂ) * (t : ℂ) ^ 2) := by
    intro t
    rw [charFun_gaussianReal]
    congr 1
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, hv_coe]
    push_cast
    ring
  have hmem_ν : ∀ n : ℕ, MemLp id n ν := memLp_id_all_of_charFun_eq_exp hε hcf
  have hmem_γ : ∀ n : ℕ, MemLp id n γ := fun n ↦ memLp_id_gaussianReal n
  have hmom_eq : ∀ n : ℕ, ∫ x : ℝ, x ^ (2 * n) ∂ν = ∫ x : ℝ, x ^ (2 * n) ∂γ := by
    intro n
    have hcf_ev : charFun ν =ᶠ[𝓝 0] charFun γ := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
      rw [mem_ball, Real.dist_eq, sub_zero] at ht
      rw [hcf t ht, hγ_cf t]
    have hit_eq : iteratedDeriv (2 * n) (charFun ν) 0 = iteratedDeriv (2 * n) (charFun γ) 0 :=
      (hcf_ev.iteratedDeriv (2 * n)).eq_of_nhds
    rw [iteratedDeriv_charFun_zero (hmem_ν (2 * n)),
      iteratedDeriv_charFun_zero (hmem_γ (2 * n))] at hit_eq
    have hI_ne : (Complex.I : ℂ) ^ (2 * n) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    have hcast_eq := mul_left_cancel₀ hI_ne hit_eq
    exact Complex.ofReal_inj.mp hcast_eq
  have hint_abs : ∀ R : ℝ, 0 ≤ R →
      Integrable (fun x : ℝ ↦ Real.exp (R * |x|)) ν := by
    intro R hR
    let f : ℕ → ℝ → ℝ≥0∞ := fun n x ↦
      ENNReal.ofReal ((R ^ (2 * n) / ((2 * n).factorial : ℝ)) * x ^ (2 * n))
    have hf_meas : ∀ n : ℕ, Measurable (f n) := fun n ↦
      ENNReal.measurable_ofReal.comp (by fun_prop)
    have hf_int_eq : ∀ n : ℕ, ∫⁻ x, f n x ∂ν = ∫⁻ x, f n x ∂γ := by
      intro n
      have hnn : ∀ x : ℝ, 0 ≤ (R ^ (2 * n) / ((2 * n).factorial : ℝ)) * x ^ (2 * n) := by
        intro x
        have hx2n : 0 ≤ x ^ (2 * n) := by rw [pow_mul]; positivity
        positivity
      have hint_n_ν : Integrable (fun x : ℝ ↦
          (R ^ (2 * n) / ((2 * n).factorial : ℝ)) * x ^ (2 * n)) ν := by
        have h1 : Integrable (fun x : ℝ ↦ ‖x‖ ^ (2 * n)) ν := (hmem_ν (2 * n)).integrable_norm_pow'
        refine (h1.congr (ae_of_all _ fun x ↦ ?_)).const_mul _
        dsimp only; rw [Real.norm_eq_abs, pow_mul, pow_mul, sq_abs]
      have hint_n_γ : Integrable (fun x : ℝ ↦
          (R ^ (2 * n) / ((2 * n).factorial : ℝ)) * x ^ (2 * n)) γ := by
        have h1 : Integrable (fun x : ℝ ↦ ‖x‖ ^ (2 * n)) γ := (hmem_γ (2 * n)).integrable_norm_pow'
        refine (h1.congr (ae_of_all _ fun x ↦ ?_)).const_mul _
        dsimp only; rw [Real.norm_eq_abs, pow_mul, pow_mul, sq_abs]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_n_ν (ae_of_all _ hnn),
        ← ofReal_integral_eq_lintegral_ofReal hint_n_γ (ae_of_all _ hnn),
        integral_const_mul, integral_const_mul, hmom_eq n]
    have hcosh_eq : ∀ x : ℝ,
        ∑' n : ℕ, f n x = ENNReal.ofReal ((Real.exp (R * |x|) + Real.exp (-R * |x|)) / 2) := by
      intro x
      have hhas1 : HasSum (fun k : ℕ ↦ (R * |x|) ^ k / (k.factorial : ℝ)) (Real.exp (R * |x|)) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp (R * |x|)
      have hhas2 : HasSum (fun k : ℕ ↦ (-R * |x|) ^ k / (k.factorial : ℝ))
          (Real.exp (-R * |x|)) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp (-R * |x|)
      let a : ℕ → ℝ := fun k ↦
        ((R * |x|) ^ k / (k.factorial : ℝ) + (-R * |x|) ^ k / (k.factorial : ℝ)) / 2
      have hhas_a : HasSum a ((Real.exp (R * |x|) + Real.exp (-R * |x|)) / 2) :=
        (hhas1.add hhas2).div_const 2
      have ha_even : ∀ n : ℕ,
          a (2 * n) = (R ^ (2 * n) / ((2 * n).factorial : ℝ)) * x ^ (2 * n) := by
        intro n
        dsimp only [a]
        have h1 : (R * |x|) ^ (2 * n) = R ^ (2 * n) * x ^ (2 * n) := by
          rw [mul_pow, pow_mul |x|, sq_abs, ← pow_mul]
        have h2 : (-R * |x|) ^ (2 * n) = R ^ (2 * n) * x ^ (2 * n) := by
          have : -R * |x| = -(R * |x|) := by ring
          rw [this, Even.neg_pow ⟨n, two_mul n⟩, h1]
        rw [h1, h2]
        ring
      have ha_odd : ∀ n : ℕ, a (2 * n + 1) = 0 := by
        intro n
        dsimp only [a]
        have : -R * |x| = -(R * |x|) := by ring
        rw [this, Odd.neg_pow ⟨n, rfl⟩]
        ring
      have hsum_even : Summable (fun n : ℕ ↦ a (2 * n)) :=
        hhas_a.summable.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
      have hhas_odd : HasSum (fun n : ℕ ↦ a (2 * n + 1)) 0 := by
        simp_rw [ha_odd]
        exact hasSum_zero
      have hhas_comb : HasSum a (∑' n : ℕ, a (2 * n) + 0) :=
        hsum_even.hasSum.even_add_odd hhas_odd
      have htsum_eq : ∑' n : ℕ, (R ^ (2 * n) / ((2 * n).factorial : ℝ)) * x ^ (2 * n) =
          (Real.exp (R * |x|) + Real.exp (-R * |x|)) / 2 := by
        simp_rw [← ha_even]
        have := hhas_comb.unique hhas_a
        linarith
      have hnn_term : ∀ n : ℕ, 0 ≤ (R ^ (2 * n) / ((2 * n).factorial : ℝ)) * x ^ (2 * n) := by
        intro n
        have hx2n : 0 ≤ x ^ (2 * n) := by rw [pow_mul]; positivity
        positivity
      have hsum_term :
          Summable (fun n : ℕ ↦ (R ^ (2 * n) / ((2 * n).factorial : ℝ)) * x ^ (2 * n)) := by
        simpa only [ha_even] using hsum_even
      dsimp only [f]
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn_term hsum_term, htsum_eq]
    have hγ_cosh_int : Integrable (fun x : ℝ ↦
        (Real.exp (R * |x|) + Real.exp (-R * |x|)) / 2) γ := by
      have hpos_int : Integrable (fun x : ℝ ↦ Real.exp (R * |x|)) γ :=
        integrable_exp_mul_abs (integrable_exp_mul_gaussianReal R)
          (by simpa using integrable_exp_mul_gaussianReal (-R))
      have hneg_int : Integrable (fun x : ℝ ↦ Real.exp (-R * |x|)) γ := by
        refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        nlinarith [abs_nonneg x]
      exact (hpos_int.add hneg_int).div_const 2
    have hν_tsum_lt : ∫⁻ x, ENNReal.ofReal
        ((Real.exp (R * |x|) + Real.exp (-R * |x|)) / 2) ∂ν < ⊤ := by
      calc ∫⁻ x, ENNReal.ofReal ((Real.exp (R * |x|) + Real.exp (-R * |x|)) / 2) ∂ν
          = ∫⁻ x, ∑' n : ℕ, f n x ∂ν := lintegral_congr fun x ↦ (hcosh_eq x).symm
        _ = ∑' n : ℕ, ∫⁻ x, f n x ∂ν := lintegral_tsum fun n ↦ (hf_meas n).aemeasurable
        _ = ∑' n : ℕ, ∫⁻ x, f n x ∂γ := by simp_rw [hf_int_eq]
        _ = ∫⁻ x, ∑' n : ℕ, f n x ∂γ := (lintegral_tsum fun n ↦ (hf_meas n).aemeasurable).symm
        _ = ∫⁻ x, ENNReal.ofReal ((Real.exp (R * |x|) + Real.exp (-R * |x|)) / 2) ∂γ :=
            lintegral_congr hcosh_eq
        _ < ⊤ := by
            rw [← ofReal_integral_eq_lintegral_ofReal hγ_cosh_int
              (ae_of_all _ fun x ↦ by positivity)]
            exact ENNReal.ofReal_lt_top
    have hexp_half_lt : ∫⁻ x, ENNReal.ofReal (Real.exp (R * |x|) / 2) ∂ν < ⊤ := by
      refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hν_tsum_lt
      exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos (-R * |x|)])
    have hexp_lt : ∫⁻ x, ENNReal.ofReal (Real.exp (R * |x|)) ∂ν < ⊤ := by
      have htwo : ∀ x : ℝ, ENNReal.ofReal (Real.exp (R * |x|)) =
          2 * ENNReal.ofReal (Real.exp (R * |x|) / 2) := by
        intro x
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
        congr 1; ring
      simp_rw [htwo]
      have hm_half : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (R * |x|) / 2)) :=
        ENNReal.measurable_ofReal.comp (by fun_prop)
      rw [lintegral_const_mul 2 hm_half]
      exact ENNReal.mul_lt_top (by simp) hexp_half_lt
    refine ⟨by fun_prop, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hexp_lt
    rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]
  have hint_exp_ν : integrableExpSet id ν = Set.univ := by
    ext t
    simp only [integrableExpSet, mem_ofPred_eq, mem_univ, iff_true, id_eq]
    refine Integrable.mono' (hint_abs |t| (abs_nonneg t)) (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    exact (le_abs_self (t * x)).trans_eq (abs_mul t x)
  have hint_exp_γ : integrableExpSet id γ = Set.univ := integrableExpSet_id_gaussianReal
  have hdiff_ν : Differentiable ℂ (complexMGF id ν) := by
    rw [← differentiableOn_univ]
    convert differentiableOn_complexMGF (X := id) (μ := ν)
    rw [hint_exp_ν, interior_univ]
    rfl
  have hdiff_γ : Differentiable ℂ (complexMGF id γ) := by
    rw [← differentiableOn_univ]
    convert differentiableOn_complexMGF (X := id) (μ := γ)
    rw [hint_exp_γ, interior_univ]
    rfl
  have hfreq : ∃ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), complexMGF id ν z = complexMGF id γ z := by
    let zn : ℕ → ℂ := fun n ↦ (((ε / 2) * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) * Complex.I
    have hzn_tend : Tendsto zn atTop (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have hreal : Tendsto (fun n : ℕ ↦ (ε / 2) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (ε / 2)
        simpa [zn] using ((Complex.continuous_ofReal.tendsto 0).comp hreal).mul_const Complex.I
      · simp only [zn, mem_compl_iff, mem_singleton_iff, mul_eq_zero, Complex.ofReal_eq_zero,
          Complex.I_ne_zero, or_false]
        push Not
        exact ⟨by positivity, by positivity⟩
    refine hzn_tend.frequently (Frequently.of_forall fun n ↦ ?_)
    dsimp only [zn]
    rw [complexMGF_id_mul_I, complexMGF_id_mul_I]
    have hlt : |(ε / 2) * (1 / ((n : ℝ) + 1))| < ε := by
      rw [abs_of_pos (by positivity)]
      have hle1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      nlinarith
    rw [hcf _ hlt, hγ_cf _]
  have hcmgf_eq : complexMGF id ν = complexMGF id γ :=
    AnalyticOnNhd.eq_of_frequently_eq
      (fun z _ ↦ hdiff_ν.analyticAt z) (fun z _ ↦ hdiff_γ.analyticAt z) hfreq
  exact Measure.ext_of_complexMGF_id_eq hcmgf_eq

/-- **Local Gaussian characteristic-function rigidity**: if a Borel probability measure `μ` on a
complete second-countable real inner-product space `E` satisfies
`charFun μ s = Complex.exp (-(f s s : ℂ) / 2)` on a neighborhood of `0` for a continuous
positive-semidefinite bilinear form `f : E →L[ℝ] E →L[ℝ] ℝ`, then
`charFun μ s = Complex.exp (-(f s s : ℂ) / 2)` for **all** `s : E`, `IsGaussian μ`, and
`μ.IsNegInvariant` (with mean `∫ x, x ∂μ = 0` and `covarianceBilin μ = f`). -/
theorem isGaussian_of_charFun_eq_exp_neg_quad_nhds_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {f : E →L[ℝ] E →L[ℝ] ℝ} (hf : f.toBilinForm.IsPosSemidef)
    (hnhds : ∀ᶠ s : E in 𝓝 0, charFun μ s = Complex.exp (-((f s s : ℝ) : ℂ) / 2)) :
    (∀ s : E, charFun μ s = Complex.exp (-((f s s : ℝ) : ℂ) / 2)) ∧
      IsGaussian μ ∧ μ.IsNegInvariant := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hnhds
  have hglobal : ∀ s : E, charFun μ s = Complex.exp (-((f s s : ℝ) : ℂ) / 2) := by
    intro s
    by_cases hs : s = 0
    · subst hs
      simp
    · have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
      set ε : ℝ := δ / ‖s‖
      have hε : 0 < ε := div_pos hδ hs_pos
      set c : ℝ := f s s / 2
      have hc : 0 ≤ c := by
        have hnn : 0 ≤ f s s := hf.nonneg s
        positivity
      have hray : ∀ t : ℝ, |t| < ε →
          charFun (μ.directionalMarginal s) t = Complex.exp (-(c : ℂ) * (t : ℂ) ^ 2) := by
        intro t ht
        rw [charFun_directionalMarginal]
        have hmem : t • s ∈ ball (0 : E) δ := by
          rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
          exact (lt_div_iff₀ hs_pos).mp ht
        rw [hball (t • s) hmem]
        congr 1
        simp only [map_smul, smul_apply, smul_eq_mul, c]
        push_cast
        ring
      have hmarg := real_eq_gaussianReal_of_charFun_eq_exp_nhds_zero hc hε hray
      have heval := congrArg (fun ν : Measure ℝ ↦ charFun ν 1) hmarg
      rw [charFun_directionalMarginal, one_smul, charFun_gaussianReal] at heval
      rw [heval]
      congr 1
      have hv_coe : ((2 * c).toNNReal : ℝ) = 2 * c := Real.coe_toNNReal (2 * c) (by positivity)
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, hv_coe, c]
      push_cast
      ring
  have hG : IsGaussian μ := by
    rw [isGaussian_iff_gaussian_charFun]
    refine ⟨0, f, hf, fun t ↦ ?_⟩
    rw [hglobal t, inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, neg_div]
  have hsym : μ.IsNegInvariant := by
    rw [isNegInvariant_iff_forall_charFun_im_eq_zero]
    intro s
    rw [hglobal s]
    have hrew : -((f s s : ℝ) : ℂ) / 2 = ((-f s s / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hrew, ← Complex.ofReal_exp, Complex.ofReal_im]
  exact ⟨hglobal, hG, hsym⟩

end LocalGaussianRigidity

/-! ### 2. Feldman's Nonnegative Heyde Theorem on Finite-Dimensional Spaces -/

section NonnegHeydeTheorems

private lemma real_charFun_of_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E}
    (hre : ∀ s : E, (charFun μ s).im = 0 ∧ 0 ≤ (charFun μ s).re) (s : E) :
    charFun μ s = (((charFun μ s).re : ℝ) : ℂ) :=
  Complex.ext rfl (hre s).1

private lemma continuous_re_charFun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] :
    Continuous (fun s : E ↦ (charFun μ s).re) :=
  Complex.continuous_re.comp continuous_charFun

private lemma even_re_charFun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (s : E) :
    (charFun μ (-s)).re = (charFun μ s).re := by
  rw [charFun_neg, Complex.conj_re]

private lemma adjoint_add_id_bijective_of_bijective {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : E ≃L[ℝ] E}
    (hIα : Function.Bijective (fun x : E ↦ x + α x)) :
    Function.Bijective (fun s : E ↦ s + (α : E →L[ℝ] E).adjoint s) := by
  let T : E →L[ℝ] E := ContinuousLinearMap.id ℝ E + (α : E →L[ℝ] E)
  have hT_bij : Function.Bijective T := hIα
  have hT_unit : IsUnit T := ContinuousLinearMap.isUnit_iff_bijective.mpr hT_bij
  have hT_adj_unit : IsUnit (ContinuousLinearMap.adjoint T) :=
    ContinuousLinearMap.isUnit_adjoint_iff.mpr hT_unit
  have hT_adj_bij : Function.Bijective (ContinuousLinearMap.adjoint T) :=
    ContinuousLinearMap.isUnit_iff_bijective.mp hT_adj_unit
  have hT_adj_eq : (ContinuousLinearMap.adjoint T : E → E) =
      fun s : E ↦ s + (α : E →L[ℝ] E).adjoint s := by
    ext s
    change (ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ E + (α : E →L[ℝ] E))) s = _
    rw [map_add, ContinuousLinearMap.adjoint_id, add_apply, ContinuousLinearMap.id_apply]
  rwa [← hT_adj_eq]

private lemma local_pos_charFun_radius {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ₁ μ₂ : Measure E) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    ∃ r > 0, ∀ s ∈ ball (0 : E) r,
      0 < (charFun μ₁ s).re ∧ 0 < (charFun μ₂ s).re := by
  have hc₁ : ContinuousAt (fun s : E ↦ (charFun μ₁ s).re) 0 :=
    (continuous_re_charFun μ₁).continuousAt
  have hc₂ : ContinuousAt (fun s : E ↦ (charFun μ₂ s).re) 0 :=
    (continuous_re_charFun μ₂).continuousAt
  have h0₁ : (charFun μ₁ 0).re = 1 := by simp
  have h0₂ : (charFun μ₂ 0).re = 1 := by simp
  have hev₁ : ∀ᶠ s : E in 𝓝 0, 0 < (charFun μ₁ s).re :=
    hc₁.eventually (Ioi_mem_nhds (by linarith [h0₁]))
  have hev₂ : ∀ᶠ s : E in 𝓝 0, 0 < (charFun μ₂ s).re :=
    hc₂.eventually (Ioi_mem_nhds (by linarith [h0₂]))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hev₁.and hev₂)
  exact ⟨r, hr, hball⟩

/-- **Feldman's Nonnegative Heyde Theorem on finite-dimensional real inner-product spaces**
(`ContinuousLinearEquiv` version): let `E` be a finite-dimensional real inner-product space and
`α : E ≃L[ℝ] E` a linear topological automorphism such that `x ↦ x + α x` is bijective. Suppose
`μ₁, μ₂ : Measure E` are Borel probability measures whose characteristic functions `charFun μ_j`
are real and nonnegative everywhere and satisfy the Heyde functional equation
`charFun μ₁ (u + v) * charFun μ₂ (u + α† v) = charFun μ₁ (u - v) * charFun μ₂ (u - α† v)`
(equivalently, the conditional distribution of `ξ₁ + α ξ₂` given `ξ₁ + ξ₂` is symmetric for
independent `ξ_j ~ μ_j`). Then both `μ₁` and `μ₂` are symmetric Gaussian measures (`IsGaussian`
and `IsNegInvariant`). -/
theorem isGaussian_and_isNegInvariant_of_nonneg_charFun_heyde_clm {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {α : E ≃L[ℝ] E} (hIα : Function.Bijective (fun x : E ↦ x + α x))
    {μ₁ μ₂ : Measure E} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hnn₁ : ∀ s : E, (charFun μ₁ s).im = 0 ∧ 0 ≤ (charFun μ₁ s).re)
    (hnn₂ : ∀ s : E, (charFun μ₂ s).im = 0 ∧ 0 ≤ (charFun μ₂ s).re)
    (hheyde : ∀ u v : E,
      charFun μ₁ (u + v) * charFun μ₂ (u + (α : E →L[ℝ] E).adjoint v) =
        charFun μ₁ (u - v) * charFun μ₂ (u - (α : E →L[ℝ] E).adjoint v)) :
    IsGaussian μ₁ ∧ IsGaussian μ₂ ∧ μ₁.IsNegInvariant ∧ μ₂.IsNegInvariant := by
  let B : E ≃L[ℝ] E := α.adjointEquiv
  have hB_apply : ∀ v : E, B v = (α : E →L[ℝ] E).adjoint v := fun v ↦
    ContinuousLinearEquiv.adjointEquiv_apply α v
  have hIB_eq : (fun s : E ↦ s + B s) = fun s : E ↦ s + (α : E →L[ℝ] E).adjoint s :=
    funext fun s ↦ by rw [hB_apply s]
  have hIB : Function.Bijective (fun s : E ↦ s + B s) := by
    rw [hIB_eq]
    exact adjoint_add_id_bijective_of_bijective hIα
  obtain ⟨r, hr, hpos_ball⟩ := local_pos_charFun_radius μ₁ μ₂
  let g₁ : E → ℝ := fun s ↦ -Real.log (charFun μ₁ s).re
  let g₂ : E → ℝ := fun s ↦ -Real.log (charFun μ₂ s).re
  have hcont₁ : ContinuousOn g₁ (ball (0 : E) r) := fun s hs ↦
    ((continuous_re_charFun μ₁).continuousAt.log (hpos_ball s hs).1.ne').neg.continuousWithinAt
  have hcont₂ : ContinuousOn g₂ (ball (0 : E) r) := fun s hs ↦
    ((continuous_re_charFun μ₂).continuousAt.log (hpos_ball s hs).2.ne').neg.continuousWithinAt
  have hg₁0 : g₁ 0 = 0 := by simp [g₁]
  have hg₂0 : g₂ 0 = 0 := by simp [g₂]
  have heven₁ : ∀ s ∈ ball (0 : E) r, g₁ (-s) = g₁ s := fun s _ ↦ by
    dsimp only [g₁]
    rw [even_re_charFun]
  have heven₂ : ∀ s ∈ ball (0 : E) r, g₂ (-s) = g₂ s := fun s _ ↦ by
    dsimp only [g₂]
    rw [even_re_charFun]
  have hheyde_g : ∀ u v : E, u + v ∈ ball (0 : E) r → u - v ∈ ball (0 : E) r →
      u + B v ∈ ball (0 : E) r → u - B v ∈ ball (0 : E) r →
      g₁ (u + v) + g₂ (u + B v) = g₁ (u - v) + g₂ (u - B v) := by
    intro u v h1 h2 h3 h4
    have hc_eq := congrArg Complex.re (hheyde u v)
    rw [← hB_apply v, real_charFun_of_nonneg hnn₁ (u + v),
      real_charFun_of_nonneg hnn₂ (u + B v), real_charFun_of_nonneg hnn₁ (u - v),
      real_charFun_of_nonneg hnn₂ (u - B v)] at hc_eq
    simp only [← Complex.ofReal_mul, Complex.ofReal_re] at hc_eq
    have hp1 : 0 < (charFun μ₁ (u + v)).re := (hpos_ball _ h1).1
    have hp2 : 0 < (charFun μ₂ (u + B v)).re := (hpos_ball _ h3).2
    have hp3 : 0 < (charFun μ₁ (u - v)).re := (hpos_ball _ h2).1
    have hp4 : 0 < (charFun μ₂ (u - B v)).re := (hpos_ball _ h4).2
    have hlog := congrArg Real.log hc_eq
    rw [Real.log_mul hp1.ne' hp2.ne', Real.log_mul hp3.ne' hp4.ne'] at hlog
    dsimp only [g₁, g₂]
    linarith
  obtain ⟨r₀, hr₀, hr₀_le, hpara⟩ := continuous_heyde_local_parallelogram hIB hr hcont₁ hcont₂
    hg₁0 hg₂0 heven₁ heven₂ hheyde_g
  have hcont_sum : ContinuousOn (g₁ + g₂) (ball (0 : E) r₀) :=
    (hcont₁.add hcont₂).mono (ball_subset_ball hr₀_le)
  have hnonneg_sum : ∀ s ∈ ball (0 : E) r₀, 0 ≤ (g₁ + g₂) s := by
    intro s hs
    have hmem : s ∈ ball (0 : E) r := ball_subset_ball hr₀_le hs
    have hle₁ : (charFun μ₁ s).re ≤ 1 :=
      (Complex.re_le_norm _).trans (norm_charFun_le_one s)
    have hle₂ : (charFun μ₂ s).re ≤ 1 :=
      (Complex.re_le_norm _).trans (norm_charFun_le_one s)
    have hlog₁ : Real.log (charFun μ₁ s).re ≤ 0 :=
      Real.log_nonpos (hpos_ball s hmem).1.le hle₁
    have hlog₂ : Real.log (charFun μ₂ s).re ≤ 0 :=
      Real.log_nonpos (hpos_ball s hmem).2.le hle₂
    change 0 ≤ g₁ s + g₂ s
    dsimp only [g₁, g₂]
    linarith
  obtain ⟨Q, hQ_psd, hQ_eq⟩ := exists_posSemidef_of_local_parallelogram hr₀ hcont_sum
    hnonneg_sum hpara
  let f : E →L[ℝ] E →L[ℝ] ℝ := (2 : ℝ) • Q
  have hf_psd : f.toBilinForm.IsPosSemidef := by
    rw [LinearMap.BilinForm.isPosSemidef_def]
    refine ⟨⟨fun x y ↦ ?_⟩, ⟨fun x ↦ ?_⟩⟩
    · change (2 : ℝ) * Q x y = (2 : ℝ) * Q y x
      have hsym : Q x y = Q y x := hQ_psd.isSymm.eq x y
      rw [hsym]
    · change 0 ≤ (2 : ℝ) * Q x x
      exact mul_nonneg (by norm_num) (hQ_psd.nonneg x)
  have hnhds : ∀ᶠ s : E in 𝓝 0,
      charFun (μ₁ ∗ μ₂) s = Complex.exp (-((f s s : ℝ) : ℂ) / 2) := by
    filter_upwards [ball_mem_nhds (0 : E) hr₀] with s hs
    have hmem : s ∈ ball (0 : E) r := ball_subset_ball hr₀_le hs
    rw [charFun_conv, real_charFun_of_nonneg hnn₁ s, real_charFun_of_nonneg hnn₂ s,
      ← Complex.ofReal_mul]
    have hpos₁ : 0 < (charFun μ₁ s).re := (hpos_ball s hmem).1
    have hpos₂ : 0 < (charFun μ₂ s).re := (hpos_ball s hmem).2
    have hre_eq : (charFun μ₁ s).re * (charFun μ₂ s).re = Real.exp (-(f s s) / 2) := by
      have hQ : Q s s = (g₁ + g₂) s := (hQ_eq s hs).symm
      have hfss : -(f s s) / 2 = -(Q s s) := by
        change -((2 : ℝ) * Q s s) / 2 = -(Q s s)
        ring
      rw [hfss, hQ]
      change (charFun μ₁ s).re * (charFun μ₂ s).re = Real.exp (-(g₁ s + g₂ s))
      have hexp_sum : -(g₁ s + g₂ s) =
          Real.log ((charFun μ₁ s).re * (charFun μ₂ s).re) := by
        dsimp only [g₁, g₂]
        rw [Real.log_mul hpos₁.ne' hpos₂.ne']
        ring
      rw [hexp_sum, Real.exp_log (mul_pos hpos₁ hpos₂)]
    have hc_eq := congrArg Complex.ofReal hre_eq
    rw [Complex.ofReal_exp] at hc_eq
    convert hc_eq using 2
    push_cast
    ring
  have hconv_gauss : IsGaussian (μ₁ ∗ μ₂) :=
    (isGaussian_of_charFun_eq_exp_neg_quad_nhds_zero hf_psd hnhds).2.1
  obtain ⟨hG₁, hG₂⟩ := isGaussian_and_isGaussian_of_conv hconv_gauss
  have hsym₁ : μ₁.IsNegInvariant := by
    rw [isNegInvariant_iff_forall_charFun_im_eq_zero]
    exact fun s ↦ (hnn₁ s).1
  have hsym₂ : μ₂.IsNegInvariant := by
    rw [isNegInvariant_iff_forall_charFun_im_eq_zero]
    exact fun s ↦ (hnn₂ s).1
  exact ⟨hG₁, hG₂, hsym₁, hsym₂⟩

/-- **Feldman's Nonnegative Heyde Theorem** (`ContinuousAddEquiv` version) on any
finite-dimensional real inner-product space `E`: any continuous additive automorphism `α : E ≃ₜ+ E`
is automatically `ℝ`-linear, and if `x ↦ x + α x` is bijective and `μ₁, μ₂` have nonnegative
characteristic functions satisfying the Heyde equation with
`(toContinuousLinearEquiv α).adjoint`, then both `μ₁` and `μ₂` are symmetric Gaussian measures. -/
theorem isGaussian_and_isNegInvariant_of_nonneg_charFun_heyde {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {α : E ≃ₜ+ E} (hIα : Function.Bijective (fun x : E ↦ x + α x))
    {μ₁ μ₂ : Measure E} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hnn₁ : ∀ s : E, (charFun μ₁ s).im = 0 ∧ 0 ≤ (charFun μ₁ s).re)
    (hnn₂ : ∀ s : E, (charFun μ₂ s).im = 0 ∧ 0 ≤ (charFun μ₂ s).re)
    (hheyde : ∀ u v : E,
      charFun μ₁ (u + v) * charFun μ₂ (u + (toContinuousLinearEquiv α : E →L[ℝ] E).adjoint v) =
        charFun μ₁ (u - v) *
          charFun μ₂ (u - (toContinuousLinearEquiv α : E →L[ℝ] E).adjoint v)) :
    IsGaussian μ₁ ∧ IsGaussian μ₂ ∧ μ₁.IsNegInvariant ∧ μ₂.IsNegInvariant :=
  isGaussian_and_isNegInvariant_of_nonneg_charFun_heyde_clm
    (α := toContinuousLinearEquiv α)
    (by simpa only [toContinuousLinearEquiv_apply] using hIα)
    hnn₁ hnn₂ hheyde

/-- **Feldman's Nonnegative Heyde Theorem on `EuclideanSpace ℝ ι`** (`[Fintype ι]`):
characterizes symmetric Gaussian probability measures via nonnegative `charFun` and the Heyde
functional equation under an additive (hence `ℝ`-linear) topological automorphism `α` with
`I + α` bijective. -/
theorem isGaussian_and_isNegInvariant_of_nonneg_charFun_heyde_euclidean {ι : Type*} [Fintype ι]
    {α : EuclideanSpace ℝ ι ≃ₜ+ EuclideanSpace ℝ ι}
    (hIα : Function.Bijective (fun x : EuclideanSpace ℝ ι ↦ x + α x))
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hnn₁ : ∀ s, (charFun μ₁ s).im = 0 ∧ 0 ≤ (charFun μ₁ s).re)
    (hnn₂ : ∀ s, (charFun μ₂ s).im = 0 ∧ 0 ≤ (charFun μ₂ s).re)
    (hheyde : ∀ u v : EuclideanSpace ℝ ι,
      charFun μ₁ (u + v) * charFun μ₂ (u + (toContinuousLinearEquiv α : _ →L[ℝ] _).adjoint v) =
        charFun μ₁ (u - v) *
          charFun μ₂ (u - (toContinuousLinearEquiv α : _ →L[ℝ] _).adjoint v)) :
    IsGaussian μ₁ ∧ IsGaussian μ₂ ∧ μ₁.IsNegInvariant ∧ μ₂.IsNegInvariant :=
  isGaussian_and_isNegInvariant_of_nonneg_charFun_heyde hIα hnn₁ hnn₂ hheyde

/-- **Feldman's Nonnegative Heyde Theorem on `ι → ℝ`** (`[Fintype ι]`):
in dot-product characteristic-function form, let `α : (ι → ℝ) ≃ₜ+ (ι → ℝ)` be a topological
additive automorphism with `x ↦ x + α x` bijective, and let `αDual : (ι → ℝ) →L[ℝ] (ι → ℝ)`
be the transpose satisfying `(α x) ⬝ᵥ s = x ⬝ᵥ (αDual s)` for all `x, s : ι → ℝ`. If `μ₁, μ₂`
are Borel probability measures on `ι → ℝ` whose characteristic functions
`φ_j(s) = ∫ x, cexp ((x ⬝ᵥ s) * I) ∂μ_j` are real and nonnegative and satisfy
`φ₁ (u + v) * φ₂ (u + αDual v) = φ₁ (u - v) * φ₂ (u - αDual v)`, then both `μ₁` and `μ₂` are
symmetric Gaussian measures (`IsGaussian` and `IsNegInvariant`). -/
theorem isGaussian_and_isNegInvariant_of_nonneg_charFun_heyde_pi {ι : Type*} [Fintype ι]
    {α : (ι → ℝ) ≃ₜ+ (ι → ℝ)}
    (hIα : Function.Bijective (fun x : ι → ℝ ↦ x + α x))
    {αDual : (ι → ℝ) →L[ℝ] (ι → ℝ)}
    (hαDual : ∀ x s : ι → ℝ, α x ⬝ᵥ s = x ⬝ᵥ αDual s)
    {μ₁ μ₂ : Measure (ι → ℝ)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hnn₁ : ∀ s : ι → ℝ,
      (∫ x : ι → ℝ, Complex.exp (((x ⬝ᵥ s : ℝ) : ℂ) * Complex.I) ∂μ₁).im = 0 ∧
      0 ≤ (∫ x : ι → ℝ, Complex.exp (((x ⬝ᵥ s : ℝ) : ℂ) * Complex.I) ∂μ₁).re)
    (hnn₂ : ∀ s : ι → ℝ,
      (∫ x : ι → ℝ, Complex.exp (((x ⬝ᵥ s : ℝ) : ℂ) * Complex.I) ∂μ₂).im = 0 ∧
      0 ≤ (∫ x : ι → ℝ, Complex.exp (((x ⬝ᵥ s : ℝ) : ℂ) * Complex.I) ∂μ₂).re)
    (hheyde : ∀ u v : ι → ℝ,
      (∫ x : ι → ℝ, Complex.exp (((x ⬝ᵥ (u + v) : ℝ) : ℂ) * Complex.I) ∂μ₁) *
          (∫ x : ι → ℝ, Complex.exp (((x ⬝ᵥ (u + αDual v) : ℝ) : ℂ) * Complex.I) ∂μ₂) =
        (∫ x : ι → ℝ, Complex.exp (((x ⬝ᵥ (u - v) : ℝ) : ℂ) * Complex.I) ∂μ₁) *
          (∫ x : ι → ℝ, Complex.exp (((x ⬝ᵥ (u - αDual v) : ℝ) : ℂ) * Complex.I) ∂μ₂)) :
    IsGaussian μ₁ ∧ IsGaussian μ₂ ∧ μ₁.IsNegInvariant ∧ μ₂.IsNegInvariant := by
  classical
  let e : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℝ).symm
  let αE : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
    (e.symm.trans (toContinuousLinearEquiv α)).trans e
  have hIαE : Function.Bijective (fun y : EuclideanSpace ℝ ι ↦ y + αE y) := by
    have hconj : (fun y : EuclideanSpace ℝ ι ↦ y + αE y) =
        e ∘ (fun x : ι → ℝ ↦ x + α x) ∘ e.symm := by
      ext y i
      simp [αE, e]
    rw [hconj]
    exact e.bijective.comp (hIα.comp e.symm.bijective)
  have hadj : ∀ s : EuclideanSpace ℝ ι,
      (αE : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι).adjoint s = e (αDual s.ofLp) := by
    intro s
    refine ext_inner_left ℝ fun x ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    have h1 : ⟪(αE : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) x, s⟫ = α x.ofLp ⬝ᵥ s.ofLp := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change s.ofLp i * (αE x).ofLp i = α x.ofLp i * s.ofLp i
      have hαE : (αE x).ofLp i = α x.ofLp i := by
        simp [αE, e]
        rfl
      rw [hαE, mul_comm]
    have h2 : ⟪x, e (αDual s.ofLp)⟫ = x.ofLp ⬝ᵥ αDual s.ofLp := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change αDual s.ofLp i * x.ofLp i = x.ofLp i * αDual s.ofLp i
      exact mul_comm _ _
    rw [h1, h2, hαDual x.ofLp s.ofLp]
  have hchar : ∀ (μ : Measure (ι → ℝ)) (s : EuclideanSpace ℝ ι),
      charFun (μ.map e) s =
        ∫ x : ι → ℝ, Complex.exp (((x ⬝ᵥ s.ofLp : ℝ) : ℂ) * Complex.I) ∂μ := by
    intro μ s
    rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hinner : ⟪e x, s⟫ = x ⬝ᵥ s.ofLp := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change s.ofLp i * x i = x i * s.ofLp i
      exact mul_comm _ _
    dsimp only
    rw [hinner]
  have hprob₁ : IsProbabilityMeasure (μ₁.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.continuous.measurable.aemeasurable).mpr inferInstance
  have hprob₂ : IsProbabilityMeasure (μ₂.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.continuous.measurable.aemeasurable).mpr inferInstance
  obtain ⟨hG₁, hG₂, hneg₁, hneg₂⟩ :=
    isGaussian_and_isNegInvariant_of_nonneg_charFun_heyde_clm (α := αE) hIαE
      (μ₁ := μ₁.map e) (μ₂ := μ₂.map e)
      (fun s ↦ by rw [hchar]; exact hnn₁ s.ofLp)
      (fun s ↦ by rw [hchar]; exact hnn₂ s.ofLp)
      (fun u v ↦ by
        rw [hadj v, hchar, hchar, hchar, hchar]
        have hadd_v : (u + e (αDual v.ofLp)).ofLp = u.ofLp + αDual v.ofLp := by
          ext i; rfl
        have hsub_v : (u - e (αDual v.ofLp)).ofLp = u.ofLp - αDual v.ofLp := by
          ext i; rfl
        have hadd_uv : (u + v).ofLp = u.ofLp + v.ofLp := rfl
        have hsub_uv : (u - v).ofLp = u.ofLp - v.ofLp := rfl
        rw [hadd_v, hsub_v, hadd_uv, hsub_uv]
        exact hheyde u.ofLp v.ofLp)
  have hG₁_pi : IsGaussian μ₁ := by
    rw [isGaussian_pi_iff_map_toLp]
    exact hG₁
  have hG₂_pi : IsGaussian μ₂ := by
    rw [isGaussian_pi_iff_map_toLp]
    exact hG₂
  have hneg_equiv : ∀ (μ : Measure (ι → ℝ)), (μ.map e).IsNegInvariant → μ.IsNegInvariant := by
    intro μ hneg
    refine ⟨?_⟩
    have hmap : ((μ.map e).map Neg.neg).map e.symm = (μ.map e).map e.symm :=
      congrArg (fun ν : Measure (EuclideanSpace ℝ ι) ↦ ν.map e.symm) hneg.neg_eq_self
    have h1 : ((μ.map e).map Neg.neg).map e.symm = μ.map Neg.neg := by
      rw [Measure.map_map e.symm.continuous.measurable continuous_neg.measurable,
        Measure.map_map (e.symm.continuous.comp continuous_neg).measurable e.continuous.measurable]
      congr 1
    have h2 : (μ.map e).map e.symm = μ := by
      rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
      simp
    rwa [h1, h2] at hmap
  exact ⟨hG₁_pi, hG₂_pi, hneg_equiv μ₁ hneg₁, hneg_equiv μ₂ hneg₂⟩

/-- **Feldman's Nonnegative Heyde Theorem on `ι → ℝ` (`2π`-normalized Fourier form)**:
the `exp (2π i (x ⬝ᵥ s))` formulation used with Pontryagin self-duality `ℝ^n ≃ \widehat{ℝ^n}`. -/
theorem isGaussian_and_isNegInvariant_of_nonneg_fourier_heyde_pi {ι : Type*} [Fintype ι]
    {α : (ι → ℝ) ≃ₜ+ (ι → ℝ)}
    (hIα : Function.Bijective (fun x : ι → ℝ ↦ x + α x))
    {αDual : (ι → ℝ) →L[ℝ] (ι → ℝ)}
    (hαDual : ∀ x s : ι → ℝ, α x ⬝ᵥ s = x ⬝ᵥ αDual s)
    {μ₁ μ₂ : Measure (ι → ℝ)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hnn₁ : ∀ s : ι → ℝ,
      (∫ x : ι → ℝ, Complex.exp (2 * ↑Real.pi * Complex.I * ((x ⬝ᵥ s : ℝ) : ℂ)) ∂μ₁).im = 0 ∧
      0 ≤ (∫ x : ι → ℝ, Complex.exp (2 * ↑Real.pi * Complex.I * ((x ⬝ᵥ s : ℝ) : ℂ)) ∂μ₁).re)
    (hnn₂ : ∀ s : ι → ℝ,
      (∫ x : ι → ℝ, Complex.exp (2 * ↑Real.pi * Complex.I * ((x ⬝ᵥ s : ℝ) : ℂ)) ∂μ₂).im = 0 ∧
      0 ≤ (∫ x : ι → ℝ, Complex.exp (2 * ↑Real.pi * Complex.I * ((x ⬝ᵥ s : ℝ) : ℂ)) ∂μ₂).re)
    (hheyde : ∀ u v : ι → ℝ,
      (∫ x : ι → ℝ,
          Complex.exp (2 * ↑Real.pi * Complex.I * ((x ⬝ᵥ (u + v) : ℝ) : ℂ)) ∂μ₁) *
          (∫ x : ι → ℝ,
            Complex.exp (2 * ↑Real.pi * Complex.I * ((x ⬝ᵥ (u + αDual v) : ℝ) : ℂ)) ∂μ₂) =
        (∫ x : ι → ℝ,
          Complex.exp (2 * ↑Real.pi * Complex.I * ((x ⬝ᵥ (u - v) : ℝ) : ℂ)) ∂μ₁) *
          (∫ x : ι → ℝ,
            Complex.exp (2 * ↑Real.pi * Complex.I * ((x ⬝ᵥ (u - αDual v) : ℝ) : ℂ)) ∂μ₂)) :
    IsGaussian μ₁ ∧ IsGaussian μ₂ ∧ μ₁.IsNegInvariant ∧ μ₂.IsNegInvariant := by
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hrewrite : ∀ (μ : Measure (ι → ℝ)) (s : ι → ℝ),
      (∫ x : ι → ℝ, Complex.exp (((x ⬝ᵥ s : ℝ) : ℂ) * Complex.I) ∂μ) =
        ∫ x : ι → ℝ,
          Complex.exp (2 * ↑Real.pi * Complex.I * ((x ⬝ᵥ ((2 * Real.pi)⁻¹ • s) : ℝ) : ℂ)) ∂μ := by
    intro μ s
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [dotProduct_smul, smul_eq_mul]
    have h2pi_c : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast h2pi_ne
    push_cast
    congr 1
    field_simp [h2pi_c]
  refine isGaussian_and_isNegInvariant_of_nonneg_charFun_heyde_pi hIα hαDual
    (fun s ↦ by rw [hrewrite]; exact hnn₁ _)
    (fun s ↦ by rw [hrewrite]; exact hnn₂ _)
    (fun u v ↦ ?_)
  rw [hrewrite, hrewrite, hrewrite, hrewrite]
  have hu_add : (2 * Real.pi)⁻¹ • (u + v) = (2 * Real.pi)⁻¹ • u + (2 * Real.pi)⁻¹ • v :=
    smul_add _ u v
  have hu_sub : (2 * Real.pi)⁻¹ • (u - v) = (2 * Real.pi)⁻¹ • u - (2 * Real.pi)⁻¹ • v :=
    smul_sub _ u v
  have hBv_add : (2 * Real.pi)⁻¹ • (u + αDual v) =
      (2 * Real.pi)⁻¹ • u + αDual ((2 * Real.pi)⁻¹ • v) := by
    rw [smul_add, map_smul]
  have hBv_sub : (2 * Real.pi)⁻¹ • (u - αDual v) =
      (2 * Real.pi)⁻¹ • u - αDual ((2 * Real.pi)⁻¹ • v) := by
    rw [smul_sub, map_smul]
  rw [hu_add, hu_sub, hBv_add, hBv_sub]
  exact hheyde ((2 * Real.pi)⁻¹ • u) ((2 * Real.pi)⁻¹ • v)

end NonnegHeydeTheorems

/-! ### 4. Non-Degenerate Witnesses and Sharpness Counterexamples -/

section HeydeWitnesses

/-- **Non-degenerate Heyde Gaussian witness**: on `EuclideanSpace ℝ (Fin 2)`, the diagonal scaling
`α = -2 • I` (`I + α = -I` bijective) and isotropic Gaussians `μ₁ = multivariateGaussian 0 (2 • 1)`
and `μ₂ = multivariateGaussian 0 (1)` satisfy the nonnegative Heyde functional equation, and both
are non-degenerate symmetric Gaussians. -/
private theorem exists_nondegenerate_heyde_gaussian_witness :
    ∃ (α : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
      (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin 2))),
      IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
      Function.Bijective (fun x ↦ x + α x) ∧
      (∀ s, (charFun μ₁ s).im = 0 ∧ 0 ≤ (charFun μ₁ s).re) ∧
      (∀ s, (charFun μ₂ s).im = 0 ∧ 0 ≤ (charFun μ₂ s).re) ∧
      (∀ u v, charFun μ₁ (u + v) * charFun μ₂ (u + (α : _ →L[ℝ] _).adjoint v) =
        charFun μ₁ (u - v) * charFun μ₂ (u - (α : _ →L[ℝ] _).adjoint v)) ∧
      IsGaussian μ₁ ∧ IsGaussian μ₂ ∧ μ₁.IsNegInvariant ∧ μ₂.IsNegInvariant := by
  let α : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ (-2 : ℝ) • x
      invFun := fun x ↦ (-2⁻¹ : ℝ) • x
      left_inv := fun x ↦ by simp [smul_smul]
      right_inv := fun x ↦ by simp [smul_smul]
      map_add' := fun x y ↦ smul_add _ x y
      map_smul' := fun r x ↦ by simp only [RingHom.id_apply]; rw [smul_comm]
      continuous_toFun :=
        (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin 2) ↦ (-2 : ℝ)).smul
          continuous_id
      continuous_invFun :=
        (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin 2) ↦ (-2⁻¹ : ℝ)).smul
          continuous_id }
  let S₁ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  let S₂ : Matrix (Fin 2) (Fin 2) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hS₁ : S₁.PosSemidef := Matrix.PosSemidef.one.smul (by norm_num)
  have hS₂ : S₂.PosSemidef := Matrix.PosSemidef.one
  let μ₁ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S₁
  let μ₂ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S₂
  have hIα : Function.Bijective (fun x : EuclideanSpace ℝ (Fin 2) ↦ x + α x) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x + α x) = fun x ↦ -x := by
      ext x i
      change x.ofLp i + (-2 : ℝ) * x.ofLp i = -x.ofLp i
      ring
    rw [heq]
    exact neg_involutive.bijective
  have hadj : ∀ v : EuclideanSpace ℝ (Fin 2),
      (α : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).adjoint v =
        (-2 : ℝ) • v := by
    intro v
    refine ext_inner_left ℝ fun x ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪(-2 : ℝ) • x, v⟫ = ⟪x, (-2 : ℝ) • v⟫
    rw [real_inner_smul_left, real_inner_smul_right]
  have hdot_norm : ∀ s : EuclideanSpace ℝ (Fin 2), s.ofLp ⬝ᵥ s.ofLp = ‖s‖ ^ 2 := by
    intro s
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [dotProduct, Real.norm_eq_abs, sq_abs]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hcf₁ : ∀ s : EuclideanSpace ℝ (Fin 2),
      charFun μ₁ s = Complex.exp (((-(‖s‖ ^ 2) : ℝ) : ℂ)) := by
    intro s
    rw [charFun_multivariateGaussian hS₁ s]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, S₁,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hdot_norm s]
    congr 1
    push_cast
    ring
  have hcf₂ : ∀ s : EuclideanSpace ℝ (Fin 2),
      charFun μ₂ s = Complex.exp (((-(1 / 2 : ℝ) * ‖s‖ ^ 2 : ℝ) : ℂ)) := by
    intro s
    rw [charFun_multivariateGaussian hS₂ s]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, S₂,
      Matrix.one_mulVec, hdot_norm s]
    congr 1
    push_cast
    ring
  have hnn₁ : ∀ s, (charFun μ₁ s).im = 0 ∧ 0 ≤ (charFun μ₁ s).re := fun s ↦ by
    rw [hcf₁ s, ← Complex.ofReal_exp]
    exact ⟨Complex.ofReal_im _, (Real.exp_pos _).le⟩
  have hnn₂ : ∀ s, (charFun μ₂ s).im = 0 ∧ 0 ≤ (charFun μ₂ s).re := fun s ↦ by
    rw [hcf₂ s, ← Complex.ofReal_exp]
    exact ⟨Complex.ofReal_im _, (Real.exp_pos _).le⟩
  have hheyde : ∀ u v, charFun μ₁ (u + v) * charFun μ₂ (u + (α : _ →L[ℝ] _).adjoint v) =
      charFun μ₁ (u - v) * charFun μ₂ (u - (α : _ →L[ℝ] _).adjoint v) := by
    intro u v
    rw [hadj v, hcf₁, hcf₂, hcf₁, hcf₂, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hnorm_id : ∀ a b : EuclideanSpace ℝ (Fin 2),
        ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, b⟫ + ‖b‖ ^ 2 := norm_add_sq_real
    have hnorm_sub : ∀ a b : EuclideanSpace ℝ (Fin 2),
        ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * ⟪a, b⟫ + ‖b‖ ^ 2 := norm_sub_sq_real
    rw [hnorm_id u v, hnorm_id u ((-2 : ℝ) • v), hnorm_sub u v, hnorm_sub u ((-2 : ℝ) • v),
      real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      show |(-2 : ℝ)| = 2 by norm_num]
    push_cast
    ring
  refine ⟨α, μ₁, μ₂, inferInstance, inferInstance, hIα, hnn₁, hnn₂, hheyde, ?_⟩
  exact isGaussian_and_isNegInvariant_of_nonneg_charFun_heyde_clm hIα hnn₁ hnn₂ hheyde

/-- **Sharpness of `I + α` bijectivity in Feldman's nonnegative Heyde theorem**:
for `α = -I` (`x + α x = 0`, so `I + α` is NOT bijective, while `I - α = 2 • I` IS bijective),
two identical non-Gaussian probability measures on `ℝ` with nonnegative real characteristic
function — namely the symmetric Rademacher convolution square `ρ ∗ ρ` with characteristic function
`cos²(t) ≥ 0` — satisfy the Heyde functional equation `charFun μ (u + v) * charFun μ (u - v) =
charFun μ (u - v) * charFun μ (u + v)`, yet `μ` is not Gaussian. -/
theorem exists_nonneg_charFun_heyde_not_isGaussian_of_not_bijective_id_add :
    ∃ (α : ℝ ≃L[ℝ] ℝ) (μ : Measure ℝ),
      IsProbabilityMeasure μ ∧ μ.IsNegInvariant ∧
      ¬ Function.Bijective (fun x : ℝ ↦ x + α x) ∧
      Function.Bijective (fun x : ℝ ↦ x - α x) ∧
      (∀ s : ℝ, (charFun μ s).im = 0 ∧ 0 ≤ (charFun μ s).re) ∧
      (∀ u v : ℝ,
        charFun μ (u + v) * charFun μ (u + (α : ℝ →L[ℝ] ℝ).adjoint v) =
          charFun μ (u - v) * charFun μ (u - (α : ℝ →L[ℝ] ℝ).adjoint v)) ∧
      ¬ IsGaussian μ := by
  let α : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.neg ℝ
  obtain ⟨ρ, hprob_ρ, hsym_ρ, _, hconv_not⟩ := exists_nonGaussian_conv_not_isGaussian
  let μ : Measure ℝ := ρ ∗ ρ
  have hprob_μ : IsProbabilityMeasure μ := inferInstance
  have hρ_im : ∀ s : ℝ, (charFun ρ s).im = 0 := fun s ↦ by
    have him := congrArg Complex.im (charFun_neg (μ := ρ) s)
    have hneg_eq : charFun ρ (-s) = charFun ρ s := by
      calc charFun ρ (-s) = charFun (ρ.map Neg.neg) s := by
            simpa [Function.comp_def] using
              (charFun_map_smul (μ := ρ) (-1 : ℝ) s).symm
        _ = charFun ρ.neg s := rfl
        _ = charFun ρ s := by rw [hsym_ρ.neg_eq_self]
    rw [hneg_eq, Complex.conj_im] at him
    linarith
  have hcf_μ : ∀ s : ℝ, charFun μ s = (((charFun ρ s).re ^ 2 : ℝ) : ℂ) := fun s ↦ by
    have hρ_re : charFun ρ s = (((charFun ρ s).re : ℝ) : ℂ) :=
      Complex.ext rfl (hρ_im s)
    calc charFun μ s = charFun ρ s * charFun ρ s := charFun_conv s
      _ = (((charFun ρ s).re : ℝ) : ℂ) * (((charFun ρ s).re : ℝ) : ℂ) := by
          nth_rw 1 [hρ_re]; nth_rw 2 [hρ_re]
      _ = (((charFun ρ s).re ^ 2 : ℝ) : ℂ) := by rw [← Complex.ofReal_mul, sq]
  have hnn_μ : ∀ s : ℝ, (charFun μ s).im = 0 ∧ 0 ≤ (charFun μ s).re := fun s ↦ by
    rw [hcf_μ s, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, sq_nonneg _⟩
  have hsym_μ : μ.IsNegInvariant := by
    rw [isNegInvariant_iff_forall_charFun_im_eq_zero]
    exact fun s ↦ (hnn_μ s).1
  have hadj : ∀ v : ℝ, (α : ℝ →L[ℝ] ℝ).adjoint v = -v := fun v ↦ by
    refine ext_inner_left ℝ fun x ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp [α]
  have hnot_add : ¬ Function.Bijective (fun x : ℝ ↦ x + α x) := fun hbij ↦ by
    have hinj := hbij.1
    have heq : (0 : ℝ) + α 0 = 1 + α 1 := by simp [α]
    exact zero_ne_one (hinj heq)
  have hbij_sub : Function.Bijective (fun x : ℝ ↦ x - α x) := by
    have heq : (fun x : ℝ ↦ x - α x) = fun x : ℝ ↦ (2 : ℝ) • x := by
      ext x; simp [α]; ring
    rw [heq]
    exact Function.bijective_iff_has_inverse.mpr
      ⟨((2⁻¹ : ℝ) • ·), fun x ↦ by simp, fun x ↦ by simp⟩
  have hheyde : ∀ u v : ℝ,
      charFun μ (u + v) * charFun μ (u + (α : ℝ →L[ℝ] ℝ).adjoint v) =
        charFun μ (u - v) * charFun μ (u - (α : ℝ →L[ℝ] ℝ).adjoint v) := by
    intro u v
    rw [hadj v, ← sub_eq_add_neg, sub_neg_eq_add, mul_comm]
  exact ⟨α, μ, hprob_μ, hsym_μ, hnot_add, hbij_sub, hnn_μ, hheyde, hconv_not⟩

end HeydeWitnesses

end PaperLib.ProbabilityTheory
