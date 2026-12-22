module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.Probability.Moments.IntegrableExpMul
public import TauCeti.Probability.Moments.Determinacy

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Moments.VanishingMoments

/-!
# Moments and Exponential Determinacy from Characteristic-Function Smoothness

This module establishes the classical bridge between smoothness of a characteristic function at the
origin and finiteness of moments of a real probability (or finite Borel) measure:

* Order-2 differentiability of `t ↦ (charFun μ t).re` at `0` forces `MemLp id 2 μ` via Fatou's
  lemma applied to `(1 - Real.cos (t * x)) / t ^ 2 → x ^ 2 / 2`.
* By induction on `k`, twisting `μ` by the nonnegative polynomial density `x ^ (2 * k)` converts
  `(-1) ^ k * iteratedDeriv (2 * k) (charFun μ)` into the characteristic function of a finite
  measure, so `ContDiffAt ℝ (2 * k) (charFun μ) 0` implies `MemLp id (2 * k) μ`.
* Infinite differentiability `ContDiffAt ℝ ⊤ (charFun μ) 0` therefore gives finite moments of all
  orders, global `ContDiff ℝ ⊤ (charFun μ)`, and `iteratedDeriv m (charFun μ) 0 = I ^ m * ∫ x^m`.
* Combined with geometric factorial moment growth `∫ x ^ (2 * k) ∂μ ≤ C * (2 * k)! / r ^ (2 * k)`,
  this yields finite exponential moments `∫ exp (a * |x|) ∂μ < ∞` for some `0 < a`, and hence
  uniquely identifies `μ` with any measure `ν` having `0 ∈ interior (integrableExpSet id ν)` and
  matching derivatives of `charFun` at `0`.

## Main declarations

* `PaperLib.MeasureTheory.memLp_two_of_contDiffAt_re_charFun_zero`,
  `PaperLib.MeasureTheory.memLp_two_of_contDiffAt_charFun_zero`: `C²` regularity at `0` implies
  finite second moment.
* `PaperLib.MeasureTheory.memLp_two_mul_of_contDiffAt_charFun_zero`,
  `PaperLib.MeasureTheory.memLp_of_contDiffAt_top_charFun_zero`,
  `PaperLib.MeasureTheory.integrable_pow_of_contDiffAt_top_charFun_zero`: even-order and `C^∞`
  moment existence from regularity of `charFun μ` at `0`.
* `PaperLib.MeasureTheory.contDiff_charFun_of_contDiffAt_top_zero`,
  `PaperLib.MeasureTheory.iteratedDeriv_charFun_zero_of_contDiffAt_top`: global `C^∞` regularity
  and derivative-moment identities from `C^∞` regularity at `0`.
* `PaperLib.MeasureTheory.exists_integrable_exp_abs_of_forall_integral_pow_le`,
  `PaperLib.MeasureTheory.measure_eq_of_forall_iteratedDeriv_charFun_zero_eq`: exponential-moment
  bound and measure determinacy from matching Taylor derivatives of `charFun` at `0`.
* `PaperLib.MeasureTheory.eq_dirac_zero_of_iteratedDeriv_two_charFun_zero`,
  `PaperLib.ProbabilityTheory.ae_eq_zero_of_iteratedDeriv_two_charFun_zero`: vanishing second
  derivative at `0` forces a probability measure (or random variable) to be concentrated at `0`.

## References

* Reza Rastegar, Alex Roitershtein, *On a characterization of exponential and double exponential
  distributions*, arXiv:2203.10495 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal

namespace PaperLib.MeasureTheory

private lemma re_charFun_eq_integral_cos {μ : Measure ℝ} [IsFiniteMeasure μ] (t : ℝ) :
    (charFun μ t).re = ∫ x : ℝ, Real.cos (t * x) ∂μ := by
  have he : Integrable (fun x : ℝ ↦ Complex.exp (t * x * Complex.I)) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) ?_
    filter_upwards with x
    simp [Complex.norm_exp]
  simpa [charFun_apply_real, Complex.exp_re] using (integral_re he).symm

private lemma deriv_even_eq_zero {f : ℝ → ℝ} (heven : ∀ t : ℝ, f (-t) = f t)
    (hd : DifferentiableAt ℝ f 0) : deriv f 0 = 0 := by
  have hd0 : DifferentiableAt ℝ f (-0 : ℝ) := by simpa using hd
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (-t)) (deriv f (-0 : ℝ) * (-1)) 0 :=
    (hd0.hasDerivAt).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have hfun : (fun t : ℝ ↦ f (-t)) = f := funext heven
  rw [hfun, neg_zero] at hcomp
  linarith [hcomp.deriv]

private lemma tendsto_one_sub_cos_div_sq (x : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 - Real.cos (((n : ℝ) + 1)⁻¹ * x)) / (((n : ℝ) + 1)⁻¹) ^ 2)
      atTop (𝓝 (x ^ 2 / 2)) := by
  by_cases hx : x = 0
  · subst hx
    simp
  have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsinc : Tendsto (fun n : ℕ ↦ (x ^ 2 / 2) *
      (Real.sinc (((n : ℝ) + 1)⁻¹ * x / 2)) ^ 2) atTop (𝓝 (x ^ 2 / 2)) := by
    have harg : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * x / 2) atTop (𝓝 0) := by
      simpa using (ht.mul_const x).div_const 2
    have hs : Tendsto (fun n : ℕ ↦ Real.sinc (((n : ℝ) + 1)⁻¹ * x / 2)) atTop (𝓝 1) := by
      have hs0 : Tendsto (fun n : ℕ ↦ Real.sinc (((n : ℝ) + 1)⁻¹ * x / 2)) atTop
          (𝓝 (Real.sinc 0)) := (Real.continuous_sinc.tendsto 0).comp harg
      rwa [Real.sinc_zero] at hs0
    simpa using tendsto_const_nhds.mul (hs.pow 2)
  refine hsinc.congr fun n ↦ ?_
  set t : ℝ := ((n : ℝ) + 1)⁻¹
  have ht0 : t ≠ 0 := by positivity
  have harg0 : t * x / 2 ≠ 0 := by positivity [hx]
  have hcos : 1 - Real.cos (t * x) = 2 * Real.sin (t * x / 2) ^ 2 := by
    have h2 : t * x = 2 * (t * x / 2) := by ring
    have hhalf : 2 * (t * x / 2) / 2 = t * x / 2 := by ring
    rw [h2, Real.cos_two_mul', hhalf]
    linarith [Real.sin_sq_add_cos_sq (t * x / 2)]
  rw [hcos, Real.sinc_of_ne_zero harg0]
  field_simp [ht0, hx]

/-- If the real part of the characteristic function of a finite measure on `ℝ` is `C²` at `0`,
then the measure has finite second moment (`MemLp id 2 μ`). -/
theorem memLp_two_of_contDiffAt_re_charFun_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hφ : ContDiffAt ℝ 2 (fun t : ℝ ↦ (charFun μ t).re) 0) : MemLp id 2 μ := by
  let f : ℝ → ℝ := fun t ↦ (charFun μ t).re
  have heven : ∀ t : ℝ, f (-t) = f t := fun t ↦ by
    simp only [f, charFun_neg, Complex.conj_re]
  have hco := hφ.contDiffOn (m := (2 : ℕ)) (by simp) (by simp)
  obtain ⟨s, hs_nhds, hs_cont⟩ := hco
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hs_nhds
  let I : Set ℝ := Set.Ioo (-δ) δ
  have hI_sub : I ⊆ s := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ht
  have hI_cont : ContDiffOn ℝ 2 f I := hs_cont.mono hI_sub
  have hI_conv : Convex ℝ I := convex_Ioo (-δ) δ
  have h0I : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hφ_diff : DifferentiableAt ℝ f 0 := hφ.differentiableAt (by norm_num)
  have hderiv0 : deriv f 0 = 0 := deriv_even_eq_zero heven hφ_diff
  have htay : Tendsto (fun t : ℝ ↦ (f t - taylorWithinEval f 2 I 0 t) / (t - 0) ^ 2)
      (𝓝[I] 0) (𝓝 0) :=
    Real.taylor_tendsto hI_conv h0I hI_cont
  have htay_eval : ∀ t : ℝ, taylorWithinEval f 2 I 0 t =
      f 0 + (2 : ℝ)⁻¹ * iteratedDeriv 2 f 0 * t ^ 2 := fun t ↦ by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
    have h1 : iteratedDerivWithin 1 f I 0 = 0 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn
        (hφ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) h0I, iteratedDeriv_one, hderiv0]
    have h2 : iteratedDerivWithin 2 f I 0 = iteratedDeriv 2 f 0 :=
      iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn hφ h0I
    simp only [sub_zero, smul_eq_mul, h1, h2]
    norm_num
    ring
  have hlim_sub : Tendsto (fun n : ℕ ↦
      (f 0 - f (((n : ℝ) + 1)⁻¹)) / (((n : ℝ) + 1)⁻¹) ^ 2)
      atTop (𝓝 (-(2 : ℝ)⁻¹ * iteratedDeriv 2 f 0)) := by
    let seq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    have hseq0 : Tendsto seq atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hseqI : ∀ᶠ n : ℕ in atTop, seq n ∈ I := by
      filter_upwards [hseq0.eventually (isOpen_Ioo.mem_nhds h0I)] with n hn using hn
    have hseq_tend : Tendsto seq atTop (𝓝[I] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hseq0, hseqI⟩
    have hcomp := htay.comp hseq_tend
    have hrewrite : (fun n : ℕ ↦ (f 0 - f (seq n)) / (seq n) ^ 2) =
        fun n : ℕ ↦ -(2 : ℝ)⁻¹ * iteratedDeriv 2 f 0 -
          (f (seq n) - taylorWithinEval f 2 I 0 (seq n)) / (seq n - 0) ^ 2 := by
      funext n
      have hsn : seq n ≠ 0 := by positivity [seq]
      rw [htay_eval]
      field_simp [hsn]
      ring
    rw [hrewrite]
    simpa using tendsto_const_nhds.sub hcomp
  let g : ℕ → ℝ → ℝ := fun n x ↦
    (1 - Real.cos (((n : ℝ) + 1)⁻¹ * x)) / (((n : ℝ) + 1)⁻¹) ^ 2
  have hg_nonneg : ∀ n x, 0 ≤ g n x := fun n x ↦
    div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _)
  have hg_meas : ∀ n, Measurable (fun x : ℝ ↦ ENNReal.ofReal (g n x)) := fun n ↦ by
    fun_prop
  have hg_int : ∀ n : ℕ, ∫⁻ x : ℝ, ENNReal.ofReal (g n x) ∂μ =
      ENNReal.ofReal ((f 0 - f (((n : ℝ) + 1)⁻¹)) / (((n : ℝ) + 1)⁻¹) ^ 2) := by
    intro n
    set t : ℝ := ((n : ℝ) + 1)⁻¹
    have hcos_int : Integrable (fun x : ℝ ↦ Real.cos (t * x)) μ :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
        simpa [Real.norm_eq_abs] using abs_cos_le_one (t * x))
    have hint_g : Integrable (g n) μ :=
      ((integrable_const 1).sub hcos_int).div_const (t ^ 2)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ (hg_nonneg n))]
    congr 1
    rw [integral_div, integral_sub (integrable_const 1) hcos_int, integral_const, smul_eq_mul,
      mul_one, ← re_charFun_eq_integral_cos t]
    have hf0 : f 0 = μ.real univ := by simp [f, charFun_zero]
    rw [hf0]
  have hfatou : ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2 / 2) ∂μ ≤
      ENNReal.ofReal (-(2 : ℝ)⁻¹ * iteratedDeriv 2 f 0) := by
    have hpt : ∀ x : ℝ, Filter.liminf (fun n ↦ ENNReal.ofReal (g n x)) atTop =
        ENNReal.ofReal (x ^ 2 / 2) := fun x ↦
      (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_one_sub_cos_div_sq x) |>.liminf_eq
    have hliminf_int : Filter.liminf (fun n ↦ ∫⁻ x : ℝ, ENNReal.ofReal (g n x) ∂μ) atTop =
        ENNReal.ofReal (-(2 : ℝ)⁻¹ * iteratedDeriv 2 f 0) := by
      simp_rw [hg_int]
      exact ((ENNReal.continuous_ofReal.tendsto _).comp hlim_sub).liminf_eq
    calc
      ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2 / 2) ∂μ
          = ∫⁻ x : ℝ, Filter.liminf (fun n ↦ ENNReal.ofReal (g n x)) atTop ∂μ := by
        simp_rw [hpt]
      _ ≤ Filter.liminf (fun n ↦ ∫⁻ x : ℝ, ENNReal.ofReal (g n x) ∂μ) atTop :=
        lintegral_liminf_le hg_meas
      _ = ENNReal.ofReal (-(2 : ℝ)⁻¹ * iteratedDeriv 2 f 0) := hliminf_int
  have hlt : ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂μ < ⊤ := by
    have h2 : (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2)) =
        fun x : ℝ ↦ (2 : ℝ≥0∞) * ENNReal.ofReal (x ^ 2 / 2) := by
      funext x
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    rw [h2, lintegral_const_mul _ (by fun_prop)]
    exact ENNReal.mul_lt_top (by simp) (hfatou.trans_lt ENNReal.ofReal_lt_top)
  refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
  refine ⟨by fun_prop, ?_⟩
  have hfin_eq : (∫⁻ x : ℝ, ‖id x ^ 2‖ₑ ∂μ) = ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    simp only [id_eq]
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg x)]
  rw [HasFiniteIntegral, hfin_eq]
  exact hlt

/-- If the characteristic function of a finite measure on `ℝ` is `C²` at `0`, then the measure has
finite second moment (`MemLp id 2 μ`). -/
theorem memLp_two_of_contDiffAt_charFun_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hφ : ContDiffAt ℝ 2 (charFun μ) 0) : MemLp id 2 μ :=
  memLp_two_of_contDiffAt_re_charFun_zero (Complex.reCLM.contDiff.contDiffAt.comp 0 hφ)

private lemma contDiffAt_iteratedDeriv_of_add {f : ℝ → ℂ} {x : ℝ} {m n : ℕ}
    (hf : ContDiffAt ℝ ((m + n : ℕ) : WithTop ℕ∞) f x) :
    ContDiffAt ℝ n (iteratedDeriv m f) x := by
  have hco := hf.contDiffOn (m := ((m + n : ℕ) : WithTop ℕ∞)) le_rfl
    (by intro h; norm_cast at h)
  obtain ⟨s, hs_nhds, hs_cont⟩ := hco
  obtain ⟨U, hUs, hUopen, hxU⟩ := mem_nhds_iff.mp hs_nhds
  have hUcont : ContDiffOn ℝ (m + n : ℕ) f U := hs_cont.mono hUs
  have hdiff := (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hUopen.uniqueDiffOn).1
    hUcont
  have hiter_eq : ∀ k : ℕ, EqOn (iteratedDerivWithin k (iteratedDeriv m f) U)
      (iteratedDerivWithin (m + k) f U) U := fun k y hy ↦ by
    simp only [iteratedDerivWithin_of_isOpen hUopen hy, iteratedDeriv_eq_iterate, add_comm m k,
      Function.iterate_add_apply]
  have hUderiv : ContDiffOn ℝ n (iteratedDeriv m f) U := by
    rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hUopen.uniqueDiffOn]
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · exact (hdiff.1 (m + k) (by omega)).congr (hiter_eq k)
    · exact (hdiff.2 (m + k) (by omega)).congr (hiter_eq k)
  exact hUderiv.contDiffAt (hUopen.mem_nhds hxU)

/-- If the characteristic function of a finite measure on `ℝ` is `C^{2k}` at `0`, then the measure
has finite moment of order `2 * k`. -/
theorem memLp_two_mul_of_contDiffAt_charFun_zero {μ : Measure ℝ} [IsFiniteMeasure μ] (k : ℕ)
    (hφ : ContDiffAt ℝ ((2 * k : ℕ) : WithTop ℕ∞) (charFun μ) 0) :
    MemLp id ((2 * k : ℕ) : ℝ≥0∞) μ := by
  induction k with
  | zero =>
    simp [aemeasurable_id.aestronglyMeasurable]
  | succ k ih =>
    have hle : ((2 * k : ℕ) : WithTop ℕ∞) ≤ ((2 * (k + 1) : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast Nat.mul_le_mul_left 2 k.le_succ
    have hmk : MemLp id ((2 * k : ℕ) : ℝ≥0∞) μ := ih (hφ.of_le hle)
    have hpow_int : Integrable (fun x : ℝ ↦ x ^ (2 * k)) μ := by
      rcases k with _ | k'
      · simp
      · have hnorm := hmk.integrable_norm_pow'
        refine hnorm.congr (ae_of_all _ fun x ↦ ?_)
        simp only [id_eq, Real.norm_eq_abs, even_two, Even.mul_right, Even.pow_abs]
    let ν : Measure ℝ := μ.withDensity (fun x : ℝ ↦ ENNReal.ofReal (x ^ (2 * k)))
    have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hpow_int.hasFiniteIntegral
    have hchar_ν : charFun ν = fun t ↦ (-1 : ℂ) ^ k * iteratedDeriv (2 * k) (charFun μ) t := by
      ext t
      have hmul_int : Integrable (fun x : ℝ ↦ (x ^ (2 * k) : ℝ) •
          Complex.exp ((t : ℂ) * x * Complex.I)) μ := by
        have hdom : Integrable (fun x : ℝ ↦ x ^ (2 * k)) μ := hpow_int
        refine hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
        rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (even_two.mul_right k |>.pow_nonneg x)]
        have hexp_norm : ‖Complex.exp ((t : ℂ) * x * Complex.I)‖ = 1 := by
          have : (t : ℂ) * (x : ℂ) * Complex.I = (((t * x : ℝ) : ℂ) * Complex.I) := by
            push_cast; rfl
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [hexp_norm, mul_one]
      have hleft : charFun ν t = ∫ x : ℝ, (x ^ (2 * k) : ℂ) *
          Complex.exp ((t : ℂ) * x * Complex.I) ∂μ := by
        rw [charFun_apply_real, integral_withDensity_eq_integral_toReal_smul
          (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (even_two.mul_right k |>.pow_nonneg x), Complex.real_smul]
        push_cast
        rfl
      have hright : iteratedDeriv (2 * k) (charFun μ) t = Complex.I ^ (2 * k) *
          ∫ x : ℝ, (x ^ (2 * k) : ℂ) * Complex.exp ((t : ℂ) * x * Complex.I) ∂μ := by
        simpa using iteratedDeriv_charFun hmk (t := t)
      have hI : Complex.I ^ (2 * k) = (-1 : ℂ) ^ k := by
        rw [pow_mul, Complex.I_sq]
      rw [hleft, hright, hI, ← mul_assoc, ← mul_pow]
      simp
    have hν_cont : ContDiffAt ℝ 2 (charFun ν) 0 := by
      have hadd : ContDiffAt ℝ ((2 * k + 2 : ℕ) : WithTop ℕ∞) (charFun μ) 0 := by
        convert hφ using 2
      have hder := contDiffAt_iteratedDeriv_of_add hadd
      rw [hchar_ν]
      exact contDiffAt_const.mul hder
    have hν2 : MemLp id 2 ν := memLp_two_of_contDiffAt_charFun_zero hν_cont
    have hν_sq : Integrable (fun x : ℝ ↦ x ^ 2) ν :=
      (memLp_two_iff_integrable_sq (by fun_prop)).1 hν2
    have hμ_sq : Integrable (fun x : ℝ ↦ x ^ (2 * (k + 1))) μ := by
      have h1 := (integrable_withDensity_iff_integrable_smul₀'
        (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).1 hν_sq
      refine h1.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (even_two.mul_right k |>.pow_nonneg x), smul_eq_mul,
        ← pow_add]
      congr 1
    have hne0 : (((2 * (k + 1) : ℕ) : ℝ≥0∞)) ≠ 0 := by
      exact_mod_cast Nat.mul_ne_zero two_ne_zero (k + 1).succ_ne_zero
    refine (integrable_norm_rpow_iff (by fun_prop) hne0 ENNReal.coe_ne_top).1 ?_
    refine hμ_sq.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_natCast, Real.rpow_natCast, id_eq, Real.norm_eq_abs,
      even_two.mul_right (k + 1) |>.pow_abs]

/-- If the characteristic function of a finite measure on `ℝ` is `C^∞` at `0`, then the measure
has finite moments of every natural order. -/
theorem memLp_of_contDiffAt_top_charFun_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hφ : ContDiffAt ℝ (⊤ : ℕ∞) (charFun μ) 0) (m : ℕ) : MemLp id m μ := by
  have hm2 : ((2 * m : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  have h2m : MemLp id ((2 * m : ℕ) : ℝ≥0∞) μ :=
    memLp_two_mul_of_contDiffAt_charFun_zero m (hφ.of_le hm2)
  exact h2m.mono_exponent (by exact_mod_cast Nat.le_mul_of_pos_left m two_pos)

/-- If `charFun μ` is `C^∞` at `0`, every monomial `x ↦ x ^ m` is integrable against `μ`. -/
theorem integrable_pow_of_contDiffAt_top_charFun_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hφ : ContDiffAt ℝ (⊤ : ℕ∞) (charFun μ) 0) (m : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ m) μ := by
  rcases m with _ | m
  · simp
  · have hmem := (memLp_of_contDiffAt_top_charFun_zero hφ (m + 1)).integrable_norm_pow'
    refine (Integrable.abs hmem).mono (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    simp [Real.norm_eq_abs, abs_abs]

/-- A characteristic function of a finite measure on `ℝ` that is `C^∞` at `0` is `C^∞` on all of
`ℝ`. -/
theorem contDiff_charFun_of_contDiffAt_top_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hφ : ContDiffAt ℝ (⊤ : ℕ∞) (charFun μ) 0) : ContDiff ℝ (⊤ : ℕ∞) (charFun μ) :=
  contDiff_charFun' (n := (⊤ : ℕ∞)) (memLp_of_contDiffAt_top_charFun_zero hφ)

/-- Derivative-moment formula at `0` when `charFun μ` is `C^∞` at `0`. -/
theorem iteratedDeriv_charFun_zero_of_contDiffAt_top {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hφ : ContDiffAt ℝ (⊤ : ℕ∞) (charFun μ) 0) (m : ℕ) :
    iteratedDeriv m (charFun μ) 0 = Complex.I ^ m * ((∫ x : ℝ, x ^ m ∂μ : ℝ) : ℂ) := by
  simpa using iteratedDeriv_charFun_zero (memLp_of_contDiffAt_top_charFun_zero hφ m)

/-- If the even moments of a finite measure `μ` satisfy a geometric factorial bound
`∫ x ^ (2 * k) ∂μ ≤ C * (2 * k)! / r ^ (2 * k)` with `0 < r`, then `exp (a * |x|)` is
integrable for some `0 < a`. -/
theorem exists_integrable_exp_abs_of_forall_integral_pow_le {μ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ (2 * k)) μ) {C r : ℝ} (hr : 0 < r)
    (hbd : ∀ k : ℕ, ∫ x : ℝ, x ^ (2 * k) ∂μ ≤ C * ((2 * k).factorial : ℝ) / r ^ (2 * k)) :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) μ := by
  have ha : 0 < r / 4 := by positivity
  have hb : 0 < r / 2 := by positivity
  refine ⟨r / 4, ha, ?_⟩
  have hC : 0 ≤ C := by
    have h0 := hbd 0
    simp only [mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one] at h0
    exact (integral_nonneg fun x ↦ pow_nonneg (abs_nonneg x) 0).trans h0
  have heven_bound : ∀ j : ℕ,
      ∫⁻ x : ℝ, ENNReal.ofReal (((r / 2) ^ (2 * j) / ((2 * j).factorial : ℝ)) * x ^ (2 * j)) ∂μ ≤
        ENNReal.ofReal (C * (1 / 2 : ℝ) ^ (2 * j)) := by
    intro j
    have hint : Integrable
        (fun x : ℝ ↦ ((r / 2) ^ (2 * j) / ((2 * j).factorial : ℝ)) * x ^ (2 * j)) μ :=
      (hmom j).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x ↦ mul_nonneg (by positivity) (even_two.mul_right j |>.pow_nonneg x))]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_const_mul]
    have hfac : (0 : ℝ) < ((2 * j).factorial : ℝ) := by positivity
    calc
      ((r / 2) ^ (2 * j) / ((2 * j).factorial : ℝ)) * ∫ x : ℝ, x ^ (2 * j) ∂μ
          ≤ ((r / 2) ^ (2 * j) / ((2 * j).factorial : ℝ)) *
              (C * ((2 * j).factorial : ℝ) / r ^ (2 * j)) := by
            gcongr
            exact hbd j
      _ = C * ((r / 2) / r) ^ (2 * j) := by
            have hj2 : 2 * j = j * 2 := Nat.mul_comm 2 j
            rw [div_pow, hj2]
            field_simp [hfac.ne', hr.ne']
            calc
              C = C * ((1 / 2 : ℝ) * 2) ^ (j * 2) := by norm_num
              _ = C * ((1 / 2 : ℝ) ^ (j * 2) * (2 : ℝ) ^ (j * 2)) := by rw [mul_pow]
              _ = C * (1 / 2 : ℝ) ^ (j * 2) * (2 : ℝ) ^ (j * 2) := by rw [mul_assoc]
              _ = (2 : ℝ) ^ (j * 2) * C * (1 / 2 : ℝ) ^ (j * 2) := by ring
      _ = C * (1 / 2 : ℝ) ^ (2 * j) := by
            have hbr : (r / 2) / r = 1 / 2 := by field_simp [hr.ne']
            rw [hbr]
  have hterm_bound : ∀ k : ℕ,
      ∫⁻ x : ℝ, ENNReal.ofReal (((r / 4) * |x|) ^ k / (k.factorial : ℝ)) ∂μ ≤
        ENNReal.ofReal (4 * C * (1 / 2 : ℝ) ^ k) := by
    intro k
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have h2j : j + j = 2 * j := by ring
      rw [h2j]
      have hle : ∀ x : ℝ,
          ENNReal.ofReal (((r / 4) * |x|) ^ (2 * j) / ((2 * j).factorial : ℝ)) ≤
            ENNReal.ofReal (((r / 2) ^ (2 * j) / ((2 * j).factorial : ℝ)) * x ^ (2 * j)) := by
        intro x
        apply ENNReal.ofReal_le_ofReal
        have hx2j : 0 ≤ x ^ (2 * j) := even_two.mul_right j |>.pow_nonneg x
        rw [mul_pow, even_two.mul_right j |>.pow_abs, div_mul_eq_mul_div]
        gcongr
        linarith
      refine (lintegral_mono hle).trans ((heven_bound j).trans (ENNReal.ofReal_le_ofReal ?_))
      have hnonneg : 0 ≤ C * (1 / 2 : ℝ) ^ (2 * j) := by positivity
      linarith
    · have htwo_pow : ∀ m : ℕ, ((2 * m + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * m + 2) := by
        intro m
        induction m with
        | zero => norm_num
        | succ m ih =>
          have hstep : ((2 * (m + 1) + 2 : ℕ) : ℝ) ≤ 4 * ((2 * m + 2 : ℕ) : ℝ) := by
            push_cast
            linarith
          calc
            ((2 * (m + 1) + 2 : ℕ) : ℝ) ≤ 4 * ((2 * m + 2 : ℕ) : ℝ) := hstep
            _ ≤ 4 * (2 : ℝ) ^ (2 * m + 2) := by gcongr
            _ = (2 : ℝ) ^ (2 * (m + 1) + 2) := by
              have hexp : 2 * (m + 1) + 2 = (2 * m + 2) + 2 := by ring
              rw [hexp, pow_add]
              ring
      have hpow_le : ∀ x : ℝ, ((r / 4) * |x|) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ) ≤
          ((r / 2) ^ (2 * j) / ((2 * j).factorial : ℝ)) * x ^ (2 * j) +
            ((r / 2) ^ (2 * j + 2) / ((2 * j + 2).factorial : ℝ)) * x ^ (2 * j + 2) := by
        intro x
        have hu : 0 ≤ (r / 4) * |x| := by positivity
        have hu_quad : (r / 4) * |x| ≤ 1 + ((r / 4) * |x|) ^ 2 := by
          nlinarith [sq_nonneg ((r / 4) * |x| - 1)]
        have h1 : ((r / 4) * |x|) ^ (2 * j + 1) ≤
            ((r / 4) * |x|) ^ (2 * j) + ((r / 4) * |x|) ^ (2 * j + 2) := by
          calc
            ((r / 4) * |x|) ^ (2 * j + 1) = ((r / 4) * |x|) ^ (2 * j) * ((r / 4) * |x|) := by
              ring
            _ ≤ ((r / 4) * |x|) ^ (2 * j) * (1 + ((r / 4) * |x|) ^ 2) := by gcongr
            _ = ((r / 4) * |x|) ^ (2 * j) + ((r / 4) * |x|) ^ (2 * j + 2) := by ring
        have hfac1 : ((2 * j).factorial : ℝ) ≤ ((2 * j + 1).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (by omega)
        have hfac2 : ((2 * j + 2).factorial : ℝ) =
            ((2 * j + 2 : ℕ) : ℝ) * ((2 * j + 1).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ (2 * j + 1)
        have hb2 : (r / 4) ^ (2 * j + 2) * ((2 * j + 2 : ℕ) : ℝ) ≤ (r / 2) ^ (2 * j + 2) := by
          calc
            (r / 4) ^ (2 * j + 2) * ((2 * j + 2 : ℕ) : ℝ)
                ≤ (r / 4) ^ (2 * j + 2) * (2 : ℝ) ^ (2 * j + 2) := by gcongr; exact htwo_pow j
            _ = (2 * (r / 4)) ^ (2 * j + 2) := by rw [← mul_pow]; ring
            _ = (r / 2) ^ (2 * j + 2) := by ring
        have hterm1 : ((r / 4) * |x|) ^ (2 * j) / ((2 * j + 1).factorial : ℝ) ≤
            ((r / 2) ^ (2 * j) / ((2 * j).factorial : ℝ)) * x ^ (2 * j) := by
          have hx2j : 0 ≤ x ^ (2 * j) := even_two.mul_right j |>.pow_nonneg x
          calc
            ((r / 4) * |x|) ^ (2 * j) / ((2 * j + 1).factorial : ℝ)
                ≤ ((r / 4) * |x|) ^ (2 * j) / ((2 * j).factorial : ℝ) := by gcongr
            _ = ((r / 4) ^ (2 * j) / ((2 * j).factorial : ℝ)) * x ^ (2 * j) := by
              rw [mul_pow, even_two.mul_right j |>.pow_abs, div_mul_eq_mul_div]
            _ ≤ ((r / 2) ^ (2 * j) / ((2 * j).factorial : ℝ)) * x ^ (2 * j) := by
              gcongr
              linarith
        have hterm2 : ((r / 4) * |x|) ^ (2 * j + 2) / ((2 * j + 1).factorial : ℝ) ≤
            ((r / 2) ^ (2 * j + 2) / ((2 * j + 2).factorial : ℝ)) * x ^ (2 * j + 2) := by
          have hfac21 : (0 : ℝ) < ((2 * j + 1).factorial : ℝ) := by positivity
          have hfac22 : (0 : ℝ) < ((2 * j + 2).factorial : ℝ) := by positivity
          have hev2 : Even (2 * j + 2) := ⟨j + 1, by ring⟩
          have hx2j2 : 0 ≤ x ^ (2 * j + 2) := hev2.pow_nonneg x
          have habs2 : |x| ^ (2 * j + 2) = x ^ (2 * j + 2) := hev2.pow_abs x
          calc
            ((r / 4) * |x|) ^ (2 * j + 2) / ((2 * j + 1).factorial : ℝ)
                = ((r / 4) ^ (2 * j + 2) * ((2 * j + 2 : ℕ) : ℝ) /
                    ((2 * j + 2).factorial : ℝ)) * x ^ (2 * j + 2) := by
                  rw [mul_pow, habs2, hfac2]
                  field_simp [hfac21.ne']
            _ ≤ ((r / 2) ^ (2 * j + 2) / ((2 * j + 2).factorial : ℝ)) * x ^ (2 * j + 2) := by
              gcongr
        calc
          ((r / 4) * |x|) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)
              ≤ (((r / 4) * |x|) ^ (2 * j) + ((r / 4) * |x|) ^ (2 * j + 2)) /
                  ((2 * j + 1).factorial : ℝ) := by gcongr
          _ = ((r / 4) * |x|) ^ (2 * j) / ((2 * j + 1).factorial : ℝ) +
                ((r / 4) * |x|) ^ (2 * j + 2) / ((2 * j + 1).factorial : ℝ) := add_div _ _ _
          _ ≤ ((r / 2) ^ (2 * j) / ((2 * j).factorial : ℝ)) * x ^ (2 * j) +
                ((r / 2) ^ (2 * j + 2) / ((2 * j + 2).factorial : ℝ)) * x ^ (2 * j + 2) :=
              add_le_add hterm1 hterm2
      have hle_enn : ∀ x : ℝ,
          ENNReal.ofReal (((r / 4) * |x|) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) ≤
            ENNReal.ofReal (((r / 2) ^ (2 * j) / ((2 * j).factorial : ℝ)) * x ^ (2 * j)) +
              ENNReal.ofReal (((r / 2) ^ (2 * j + 2) / ((2 * j + 2).factorial : ℝ)) *
                x ^ (2 * j + 2)) := fun x ↦
        (ENNReal.ofReal_le_ofReal (hpow_le x)).trans ENNReal.ofReal_add_le
      calc
        ∫⁻ x : ℝ, ENNReal.ofReal (((r / 4) * |x|) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) ∂μ
            ≤ ∫⁻ x : ℝ,
                (ENNReal.ofReal (((r / 2) ^ (2 * j) / ((2 * j).factorial : ℝ)) * x ^ (2 * j)) +
                  ENNReal.ofReal (((r / 2) ^ (2 * j + 2) / ((2 * j + 2).factorial : ℝ)) *
                    x ^ (2 * j + 2))) ∂μ := lintegral_mono hle_enn
        _ = (∫⁻ x : ℝ,
              ENNReal.ofReal (((r / 2) ^ (2 * j) / ((2 * j).factorial : ℝ)) * x ^ (2 * j)) ∂μ) +
            (∫⁻ x : ℝ,
              ENNReal.ofReal (((r / 2) ^ (2 * j + 2) / ((2 * j + 2).factorial : ℝ)) *
                x ^ (2 * j + 2)) ∂μ) :=
            lintegral_add_left (by fun_prop) _
        _ ≤ ENNReal.ofReal (C * (1 / 2 : ℝ) ^ (2 * j)) +
              ENNReal.ofReal (C * (1 / 2 : ℝ) ^ (2 * (j + 1))) :=
            add_le_add (heven_bound j) (heven_bound (j + 1))
        _ ≤ ENNReal.ofReal (4 * C * (1 / 2 : ℝ) ^ (2 * j + 1)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            have h12 : (1 / 2 : ℝ) ^ (2 * (j + 1)) ≤ (1 / 2 : ℝ) ^ (2 * j) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            have hpow_succ : (1 / 2 : ℝ) ^ (2 * j) = 2 * (1 / 2 : ℝ) ^ (2 * j + 1) := by
              rw [pow_succ]
              ring
            nlinarith
  have hexp_lint : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp ((r / 4) * |x|)) ∂μ < ⊤ := by
    have hexp_eq : ∀ x : ℝ, ENNReal.ofReal (Real.exp ((r / 4) * |x|)) =
        ∑' k : ℕ, ENNReal.ofReal (((r / 4) * |x|) ^ k / (k.factorial : ℝ)) := by
      intro x
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div,
        ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
          (Real.summable_pow_div_factorial ((r / 4) * |x|))]
    simp_rw [hexp_eq]
    rw [lintegral_tsum (fun k ↦ by fun_prop)]
    have hsum_geom : Summable (fun k : ℕ ↦ 4 * C * (1 / 2 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (4 * C)
    calc
      ∑' k : ℕ, ∫⁻ x : ℝ, ENNReal.ofReal (((r / 4) * |x|) ^ k / (k.factorial : ℝ)) ∂μ
          ≤ ∑' k : ℕ, ENNReal.ofReal (4 * C * (1 / 2 : ℝ) ^ k) :=
        tsum_le_tsum hterm_bound
      _ = ENNReal.ofReal (∑' k : ℕ, 4 * C * (1 / 2 : ℝ) ^ k) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum_geom).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  refine ⟨by fun_prop, ?_⟩
  simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)] using hexp_lint

/-- If `μ` and `ν` are finite Borel measures on `ℝ` such that `charFun μ` is `C^∞` at `0`,
`0 ∈ interior (integrableExpSet id ν)`, and `iteratedDeriv m (charFun μ) 0 =
iteratedDeriv m (charFun ν) 0` for every `m : ℕ`, then `μ = ν`. -/
theorem measure_eq_of_forall_iteratedDeriv_charFun_zero_eq {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ContDiffAt ℝ (⊤ : ℕ∞) (charFun μ) 0)
    (hν : (0 : ℝ) ∈ interior (integrableExpSet id ν))
    (hderiv : ∀ m : ℕ, iteratedDeriv m (charFun μ) 0 = iteratedDeriv m (charFun ν) 0) :
    μ = ν := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hν)
  have hr_half : 0 < r / 2 := half_pos hr
  have hpos_mem : r / 2 ∈ integrableExpSet id ν := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr_half]
    linarith)
  have hneg_mem : -(r / 2) ∈ integrableExpSet id ν := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hr_half]
    linarith)
  have hint_pos : Integrable (fun x : ℝ ↦ Real.exp ((r / 2) * x)) ν := hpos_mem
  have hint_neg : Integrable (fun x : ℝ ↦ Real.exp (-(r / 2) * x)) ν := hneg_mem
  have hint_abs : Integrable (fun x : ℝ ↦ Real.exp ((r / 2) * |x|)) ν := by
    refine (hint_pos.add hint_neg).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.add_apply]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      linarith [Real.exp_pos (-(r / 2) * x)]
    · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]
      linarith [Real.exp_pos ((r / 2) * x)]
  have hν_memLp : ∀ m : ℕ, MemLp id m ν := fun m ↦ by
    rcases m with _ | m
    · simp [aemeasurable_id.aestronglyMeasurable]
    · have hpow_int : Integrable (fun x : ℝ ↦ x ^ (m + 1)) ν :=
        TauCeti.integrable_pow_of_exp_moment ⟨r / 2, hr_half, hint_abs⟩ (m + 1)
      have hne0 : (((m + 1 : ℕ) : ℝ≥0∞)) ≠ 0 := by exact_mod_cast m.succ_ne_zero
      refine (integrable_norm_rpow_iff (by fun_prop) hne0 ENNReal.coe_ne_top).1 ?_
      refine (Integrable.abs hpow_int).congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_natCast, Real.rpow_natCast, id_eq, Real.norm_eq_abs, abs_pow]
  have hmom_eq : ∀ m : ℕ, ∫ x : ℝ, x ^ m ∂μ = ∫ x : ℝ, x ^ m ∂ν := by
    intro m
    have h1 := iteratedDeriv_charFun_zero_of_contDiffAt_top hμ m
    have h2 := iteratedDeriv_charFun_zero (hν_memLp m)
    rw [hderiv m, h2] at h1
    have hI : (Complex.I : ℂ) ^ m ≠ 0 := pow_ne_zero m Complex.I_ne_zero
    exact Complex.ofReal_injective (mul_left_cancel₀ hI h1).symm
  have hμ_exp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) μ := by
    refine exists_integrable_exp_abs_of_forall_integral_pow_le
      (C := ∫ x : ℝ, Real.exp ((r / 2) * |x|) ∂ν)
      (fun k ↦ integrable_pow_of_contDiffAt_top_charFun_zero hμ (2 * k)) hr_half fun k ↦ ?_
    rw [hmom_eq (2 * k)]
    have hterm : ∀ x : ℝ, x ^ (2 * k) ≤
        (((2 * k).factorial : ℝ) / (r / 2) ^ (2 * k)) * Real.exp ((r / 2) * |x|) := by
      intro x
      have hle : ((r / 2) * |x|) ^ (2 * k) / ((2 * k).factorial : ℝ) ≤
          Real.exp ((r / 2) * |x|) :=
        (Real.sum_le_exp_of_nonneg (by positivity) (2 * k + 1)).trans'
          (Finset.single_le_sum (f := fun i : ℕ ↦ ((r / 2) * |x|) ^ i / (i.factorial : ℝ))
            (fun i _ ↦ by positivity) (Finset.mem_range.mpr (by omega)))
      have hfac : (0 : ℝ) < ((2 * k).factorial : ℝ) := by positivity
      have hr2 : (0 : ℝ) < (r / 2) ^ (2 * k) := by positivity
      calc
        x ^ (2 * k) = |x| ^ (2 * k) := (even_two.mul_right k |>.pow_abs x).symm
        _ = (((2 * k).factorial : ℝ) / (r / 2) ^ (2 * k)) *
              (((r / 2) * |x|) ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
            rw [mul_pow]
            field_simp [hfac.ne', hr2.ne']
        _ ≤ (((2 * k).factorial : ℝ) / (r / 2) ^ (2 * k)) * Real.exp ((r / 2) * |x|) := by
            gcongr
    calc
      ∫ x : ℝ, x ^ (2 * k) ∂ν
          ≤ ∫ x : ℝ, (((2 * k).factorial : ℝ) / (r / 2) ^ (2 * k)) *
              Real.exp ((r / 2) * |x|) ∂ν :=
        integral_mono (TauCeti.integrable_pow_of_exp_moment ⟨r / 2, hr_half, hint_abs⟩ (2 * k))
          (hint_abs.const_mul _) hterm
      _ = (∫ x : ℝ, Real.exp ((r / 2) * |x|) ∂ν) *
            ((2 * k).factorial : ℝ) / (r / 2) ^ (2 * k) := by
        rw [integral_const_mul]
        ring
  exact TauCeti.Measure.ext_of_forall_integral_pow_eq_of_exists_integrable_exp
    hμ_exp ⟨r / 2, hr_half, hint_abs⟩ hmom_eq

/-- If the characteristic function of a probability measure `μ` on `ℝ` is `C²` at `0` with
vanishing second derivative at `0`, then `μ = Measure.dirac 0`. -/
theorem eq_dirac_zero_of_iteratedDeriv_two_charFun_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hφ : ContDiffAt ℝ 2 (charFun μ) 0) (h2 : iteratedDeriv 2 (charFun μ) 0 = 0) :
    μ = Measure.dirac 0 := by
  have hmem : MemLp id 2 μ := memLp_two_of_contDiffAt_charFun_zero hφ
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) μ :=
    (memLp_two_iff_integrable_sq (by fun_prop)).1 hmem
  have hder2 := iteratedDeriv_charFun_zero hmem
  rw [h2, Complex.I_sq] at hder2
  have hint0 : ∫ x : ℝ, x ^ 2 ∂μ = 0 := by
    have hc : ((∫ x : ℝ, x ^ 2 ∂μ : ℝ) : ℂ) = 0 := by linear_combination hder2
    exact Complex.ofReal_eq_zero.mp hc
  have hae_sq : (fun x : ℝ ↦ x ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsq_int).1 hint0
  have hae_zero : ∀ᵐ x : ℝ ∂μ, x = 0 := by
    filter_upwards [hae_sq] with x hx
    exact sq_eq_zero_iff.mp hx
  ext s hs
  have hcompl : μ {x : ℝ | x ≠ 0} = 0 := ae_iff.mp hae_zero
  by_cases h0s : (0 : ℝ) ∈ s
  · have huniv : μ {0} = 1 := by
      have hsplit := measure_add_measure_compl (measurableSet_singleton (0 : ℝ)) (μ := μ)
      rw [measure_univ] at hsplit
      have hsc : ({(0 : ℝ)}ᶜ : Set ℝ) = {x : ℝ | x ≠ 0} := rfl
      rw [hsc, hcompl, add_zero] at hsplit
      exact hsplit
    have hs_eq : μ s = μ {0} := by
      apply le_antisymm
      · calc
          μ s ≤ μ ({0} ∪ {x : ℝ | x ≠ 0}) := measure_mono fun x _ ↦ by
            by_cases hx : x = 0 <;> simp [hx]
          _ ≤ μ {0} + μ {x : ℝ | x ≠ 0} := measure_union_le _ _
          _ = μ {0} := by rw [hcompl, add_zero]
      · exact measure_mono (Set.singleton_subset_iff.mpr h0s)
    rw [hs_eq, huniv, Measure.dirac_apply' _ hs, Set.indicator_of_mem h0s, Pi.one_apply]
  · have hs_sub : s ⊆ {x : ℝ | x ≠ 0} := fun x hx hx0 ↦ h0s (hx0 ▸ hx)
    rw [measure_mono_null hs_sub hcompl, Measure.dirac_apply' _ hs, Set.indicator_of_notMem h0s]

end PaperLib.MeasureTheory

namespace PaperLib.ProbabilityTheory

/-- If a measurable real random variable `X` on a probability space has characteristic function
`C²` at `0` with vanishing second derivative at `0`, then `X =ᵐ[P] 0`. -/
theorem ae_eq_zero_of_iteratedDeriv_two_charFun_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    (hφ : ContDiffAt ℝ 2 (charFun (P.map X)) 0)
    (h2 : iteratedDeriv 2 (charFun (P.map X)) 0 = 0) :
    X =ᵐ[P] 0 := by
  have hmap : P.map X = Measure.dirac 0 :=
    PaperLib.MeasureTheory.eq_dirac_zero_of_iteratedDeriv_two_charFun_zero hφ h2
  rw [Filter.EventuallyEq, ae_iff]
  have hset : {ω : Ω | ¬ X ω = (0 : Ω → ℝ) ω} = X ⁻¹' ({(0 : ℝ)}ᶜ) := by
    ext ω
    simp
  rw [hset, ← Measure.map_apply hX (measurableSet_singleton (0 : ℝ)).compl, hmap,
    Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)).compl]
  simp

end PaperLib.ProbabilityTheory
