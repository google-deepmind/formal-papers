module

public import PaperLib.Probability.LevyProcess.QuasiInfinitelyDivisibleExt

import PaperLib.Analysis.Fourier.UnitalL1Log
import PaperLib.Analysis.Fourier.WienerAlgebraLog
import PaperLib.Probability.LevyProcess.DiscreteQuasiPillar
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Probability.Distributions.Gamma.CharFun

/-!
# Mixture Criteria for Quasi-Infinitely Divisible Distributions on `ℝ`

This module proves Berger's Fourier-analytic criterion characterizing quasi-infinite divisibility of
convex combinations `c • μ_d + (1 - c) • μ_a` (`c ∈ (0, 1]`) of a lattice probability measure `μ_d`
on `a + bℤ` (`b > 0`) and an absolutely continuous probability measure `μ_a ≪ volume` on `ℝ`.
Necessity combines the uniform Lévy–Khintchine logarithmic second-difference bound with
Riemann–Lebesgue decay along lattice periods `2πn / b`; sufficiency inverts `μ_d` in
`DiscreteConvolution.WienerAlgebra`, constructs an integrable Radon–Nikodym series in `L¹(ℝ)`,
applies the even-Cayley and real-`L¹`-logarithm factorization in `MeasureTheory.UnitalL1`, and
realizes the resulting factors via Gamma convolution powers and compound Poisson jump laws.

## Main declarations

* `ProbabilityTheory.isQuasiInfinitelyDivisible_lattice_add_absCont_iff`: Berger's criterion for
  lattice plus absolutely continuous mixtures on `ℝ`.
* `ProbabilityTheory.exists_pos_le_norm_charFun_of_lattice_add_absCont`: uniform lower bound
  `∃ δ > 0, ∀ t, δ ≤ ‖charFun μ_d t‖` for the discrete part of a quasi-infinitely divisible
  lattice plus absolutely continuous mixture.
* `ProbabilityTheory.isQuasiInfinitelyDivisible_dirac_zero_add_gamma`: concrete witness proving that
  `(1 / 2) • Measure.dirac 0 + (1 / 2) • gammaMeasure 1 1` is quasi-infinitely divisible.
* `ProbabilityTheory.not_isQuasiInfinitelyDivisible_bernoulli_add_gamma`: concrete sharpness witness
  exhibiting a lattice plus exponential mixture with nowhere-vanishing characteristic function that
  fails to be quasi-infinitely divisible because its discrete part vanishes at `π`.

## References

* Alexey Khartov, *Denseness in total variation and the class of rational-infinitely divisible
  distributions*, arXiv:2510.24219 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Convex combinations, lattice Wiener series, and Riemann–Lebesgue decay -/

section Helpers

private lemma norm_cexp_I_mul_mul (t x : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))‖ = 1 := by
  rw [show Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma integrable_ofReal_comp {f : ℝ → ℝ} (hf : Integrable f volume) :
    Integrable (fun x : ℝ ↦ (f x : ℂ)) volume :=
  Complex.ofRealCLM.integrable_comp hf

private lemma integrable_cexp_I_mul {f : ℝ → ℂ} (t : ℝ) (hf : Integrable f volume) :
    Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * f x) volume :=
  hf.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by rw [norm_mul, norm_cexp_I_mul_mul, one_mul])

private lemma isProbabilityMeasure_convex_add {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    IsProbabilityMeasure (ENNReal.ofReal c • μ₁ + ENNReal.ofReal (1 - c) • μ₂) := ⟨by
  simp only [FunLike.coe_add, Pi.add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hc₀ (sub_nonneg.mpr hc₁), add_sub_cancel, ENNReal.ofReal_one]⟩

private lemma integrable_cexp_real (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) μ :=
  Integrable.of_bound (by fun_prop) 1
    (ae_of_all _ fun _ ↦ by rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])

private lemma charFun_convex_add {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (t : ℝ) :
    charFun (ENNReal.ofReal c • μ₁ + ENNReal.ofReal (1 - c) • μ₂) t =
      (c : ℂ) * charFun μ₁ t + ((1 - c : ℝ) : ℂ) * charFun μ₂ t := by
  have h1 := (integrable_cexp_real μ₁ t).smul_measure (c := ENNReal.ofReal c) ENNReal.ofReal_ne_top
  have h2 :=
    (integrable_cexp_real μ₂ t).smul_measure (c := ENNReal.ofReal (1 - c)) ENNReal.ofReal_ne_top
  rw [charFun_apply_real, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hc₀, ENNReal.toReal_ofReal (sub_nonneg.mpr hc₁), Complex.real_smul,
    Complex.real_smul, ← charFun_apply_real, ← charFun_apply_real]

private lemma exists_wiener_of_lattice {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ}
    (hb : 0 < b) (hlat : μ {x : ℝ | ∃ k : ℤ, x = a + b * (k : ℝ)}ᶜ = 0) :
    ∃ w : DiscreteConvolution.WienerAlgebra, (∀ k : ℤ, (w.coeff k).im = 0) ∧
      ∀ t : ℝ, charFun μ t = Complex.exp (Complex.I * (a : ℂ) * (t : ℂ)) *
        DiscreteConvolution.fourierEvalAlgHom (b * t) w := by
  let xPt : ℤ → ℝ := fun k ↦ a + b * (k : ℝ)
  have hinj : Function.Injective xPt := fun j k hjk ↦
    Int.cast_injective (mul_left_cancel₀ hb.ne' (add_left_cancel hjk))
  have hdisj : Pairwise (Disjoint on fun k : ℤ ↦ ({xPt k} : Set ℝ)) :=
    fun j k hjk ↦ by simp [hinj.ne hjk]
  have hL_eq : {x : ℝ | ∃ k : ℤ, x = a + b * (k : ℝ)} = ⋃ k : ℤ, ({xPt k} : Set ℝ) := by
    ext x; simp [xPt, eq_comm]
  have htsum_ne : (∑' k : ℤ, μ {xPt k}) ≠ ⊤ := by
    rw [← measure_iUnion hdisj (fun _ ↦ measurableSet_singleton _)]
    exact measure_ne_top μ _
  have hw_sum : Summable fun k : ℤ ↦
      ‖(μ.real {xPt k} : ℂ)‖ * DiscreteConvolution.WeightedAddLpOneAlgebra.expAbsWeight 1 k :=
    (ENNReal.summable_toReal htsum_ne).congr fun k ↦ by
      rw [DiscreteConvolution.expAbsWeight_one_apply, mul_one, Complex.norm_real,
        Real.norm_of_nonneg measureReal_nonneg]; rfl
  let w : DiscreteConvolution.WienerAlgebra :=
    DiscreteConvolution.WeightedAddLpOneAlgebra.ofCoeff (fun k : ℤ ↦ (μ.real {xPt k} : ℂ)) hw_sum
  have hw_coeff (k : ℤ) : w.coeff k = (μ.real {xPt k} : ℂ) :=
    DiscreteConvolution.WeightedAddLpOneAlgebra.coeff_ofCoeff _ hw_sum k
  refine ⟨w, fun k ↦ by rw [hw_coeff k, Complex.ofReal_im], fun t ↦ ?_⟩
  have hrest : μ.restrict (⋃ k : ℤ, ({xPt k} : Set ℝ)) = μ :=
    Measure.restrict_eq_self_of_ae_mem
      (ae_iff.mpr (show μ (⋃ k : ℤ, ({xPt k} : Set ℝ))ᶜ = 0 by rwa [← hL_eq]))
  rw [charFun_apply_real, ← hrest,
    integral_iUnion (fun _ ↦ measurableSet_singleton _) hdisj
      (integrable_cexp_real μ t).integrableOn,
    DiscreteConvolution.fourierEvalAlgHom_apply, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, Complex.real_smul,
    hw_coeff k, mul_left_comm, ← Complex.exp_add, ← Measure.real_def]
  rw [show (t : ℂ) * (xPt k : ℂ) * Complex.I =
    Complex.I * (a : ℂ) * (t : ℂ) + Complex.I * (k : ℂ) * ((b * t : ℝ) : ℂ) by
      dsimp only [xPt]; push_cast; ring]

private lemma charFun_eq_integral_rnDeriv {μ_a : Measure ℝ} [IsProbabilityMeasure μ_a]
    (habs : μ_a ≪ volume) (t : ℝ) :
    charFun μ_a t = ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
      (((μ_a.rnDeriv volume x).toReal : ℝ) : ℂ) := by
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ_a volume habs]
  rw [charFun_apply_real,
    integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv μ_a volume)
      (Measure.rnDeriv_lt_top μ_a volume)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only
    rw [Complex.real_smul, mul_comm,
      show (t : ℂ) * (x : ℂ) * Complex.I = Complex.I * (t : ℂ) * (x : ℂ) by ring])

private lemma tendsto_charFun_cocompact_of_absCont {μ_a : Measure ℝ} [IsProbabilityMeasure μ_a]
    (habs : μ_a ≪ volume) : Tendsto (charFun μ_a) (cocompact ℝ) (𝓝 0) := by
  let f : ℝ → ℂ := fun x ↦ (((μ_a.rnDeriv volume x).toReal : ℝ) : ℂ)
  let κ : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ (-(1 / (2 * Real.pi)))
    (neg_ne_zero.mpr (one_div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)))
  have hcomp := (Real.tendsto_integral_exp_smul_cocompact f).comp κ.map_cocompact.le
  dsimp only [Function.comp_def] at hcomp
  refine hcomp.congr fun t ↦ ?_
  rw [charFun_eq_integral_rnDeriv habs t]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [f]; rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hreal : 2 * Real.pi * -(x * (-(1 / (2 * Real.pi)) * t)) = t * x := by field_simp [hpi]
  simp only [κ, Homeomorph.coe_mulLeft₀]
  rw [hreal, show ((t * x : ℝ) : ℂ) * Complex.I = Complex.I * (t : ℂ) * (x : ℂ) by push_cast; ring]

/-! ### Necessity: second-difference bound vs. Riemann–Lebesgue decay along lattice periods -/

private lemma charFun_d_ne_zero_of_mixture {μ_d μ_a : Measure ℝ}
    [IsProbabilityMeasure μ_d] [IsProbabilityMeasure μ_a] {a b c : ℝ} (hb : 0 < b)
    (hlat : μ_d {x : ℝ | ∃ k : ℤ, x = a + b * (k : ℝ)}ᶜ = 0)
    (habs : μ_a ≪ volume) (hc₀ : 0 < c) (hc₁ : c < 1)
    (hμ : IsConvQuasiInfinitelyDivisible (ENNReal.ofReal c • μ_d + ENNReal.ofReal (1 - c) • μ_a))
    (t₀ : ℝ) : charFun μ_d t₀ ≠ 0 := by
  intro ht₀
  let μ : Measure ℝ := ENNReal.ofReal c • μ_d + ENNReal.ofReal (1 - c) • μ_a
  have hμ_ne : ∀ s : ℝ, charFun μ s ≠ 0 := hμ.charFun_real_ne_zero
  obtain ⟨M, -, hM⟩ := hμ.exists_bound_two_mul_log_norm_charFun_sub t₀
  obtain ⟨w_p, -, hcf_d⟩ := exists_wiener_of_lattice hb hlat
  let τ : ℕ → ℝ := fun n ↦ 2 * Real.pi * (n : ℝ) / b
  have hper_d : ∀ (s : ℝ) (n : ℕ), charFun μ_d (s + τ n) =
      Complex.exp (Complex.I * (a : ℂ) * (τ n : ℂ)) * charFun μ_d s := fun s n ↦ by
    have hbs : b * (s + τ n) = b * s + n * (2 * Real.pi) := by dsimp only [τ]; field_simp [hb.ne']
    have hfp : DiscreteConvolution.fourierEvalAlgHom (b * s + n * (2 * Real.pi)) w_p =
        DiscreteConvolution.fourierEvalAlgHom (b * s) w_p :=
      (DiscreteConvolution.periodic_fourierEvalAlgHom w_p).nat_mul n (b * s)
    rw [hcf_d (s + τ n), hbs, hfp, hcf_d s, ← mul_assoc, ← Complex.exp_add,
      show Complex.I * (a : ℂ) * ((s + τ n : ℝ) : ℂ) =
        Complex.I * (a : ℂ) * (τ n : ℂ) + Complex.I * (a : ℂ) * (s : ℂ) by push_cast; ring]
  have hτ_top : Tendsto τ atTop atTop :=
    (Filter.Tendsto.const_mul_atTop (div_pos Real.two_pi_pos hb)
      tendsto_natCast_atTop_atTop).congr fun n ↦ by dsimp only [τ]; ring
  have hrl : ∀ {u : ℕ → ℝ}, Tendsto u atTop atTop →
      Tendsto (fun n ↦ ‖charFun μ_a (u n)‖) atTop (𝓝 0) := fun {u} hu ↦ by
    have hcc : Tendsto u atTop (cocompact ℝ) :=
      Filter.hasBasis_cocompact.tendsto_right_iff.mpr fun K hK ↦
        let ⟨B, hB⟩ := hK.bddAbove
        (hu.eventually_gt_atTop B).mono fun _ hn hmem ↦ (hB hmem).not_gt hn
    simpa using ((tendsto_charFun_cocompact_of_absCont habs).comp hcc).norm
  have hlog_mid : Tendsto (fun n ↦ Real.log ‖charFun μ (τ n)‖) atTop (𝓝 (Real.log c)) := by
    refine (Real.continuousAt_log hc₀.ne').tendsto.comp (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
    filter_upwards [(hrl hτ_top).eventually (gt_mem_nhds (div_pos hε (sub_pos.mpr hc₁)))] with n hn
    have hd_norm : ‖(c : ℂ) * charFun μ_d (τ n)‖ = c := by
      have h0 : charFun μ_d (τ n) = Complex.exp (Complex.I * (a : ℂ) * (τ n : ℂ)) := by
        simpa using hper_d 0 n
      rw [h0, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc₀.le, norm_cexp_I_mul_mul, mul_one]
    rw [Real.dist_eq, show μ = ENNReal.ofReal c • μ_d + ENNReal.ofReal (1 - c) • μ_a from rfl,
      charFun_convex_add hc₀.le hc₁.le (τ n)]
    calc |‖(c : ℂ) * charFun μ_d (τ n) + ((1 - c : ℝ) : ℂ) * charFun μ_a (τ n)‖ - c|
        = |‖(c : ℂ) * charFun μ_d (τ n) + ((1 - c : ℝ) : ℂ) * charFun μ_a (τ n)‖ -
            ‖(c : ℂ) * charFun μ_d (τ n)‖| := by rw [hd_norm]
      _ ≤ ‖((1 - c : ℝ) : ℂ) * charFun μ_a (τ n)‖ := by
          simpa using abs_norm_sub_norm_le
            ((c : ℂ) * charFun μ_d (τ n) + ((1 - c : ℝ) : ℂ) * charFun μ_a (τ n))
            ((c : ℂ) * charFun μ_d (τ n))
      _ = (1 - c) * ‖charFun μ_a (τ n)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hc₁).le]
      _ < (1 - c) * (ε / (1 - c)) := mul_lt_mul_of_pos_left hn (sub_pos.mpr hc₁)
      _ = ε := mul_div_cancel₀ ε (sub_pos.mpr hc₁).ne'
  have hlog_shift : ∀ s : ℝ, charFun μ_d s = 0 →
      Tendsto (fun n ↦ -Real.log ‖charFun μ (τ n + s)‖) atTop atTop := fun s hs0 ↦ by
    have hnorm0 : Tendsto (fun n ↦ ‖charFun μ (τ n + s)‖) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n ↦ (1 - c) * ‖charFun μ_a (τ n + s)‖) atTop (𝓝 0) := by
        simpa using (hrl (hτ_top.atTop_add tendsto_const_nhds)).const_mul (1 - c)
      refine h0.congr fun n ↦ ?_
      have hd : charFun μ_d (τ n + s) = 0 := by rw [add_comm, hper_d s n, hs0, mul_zero]
      rw [show μ = ENNReal.ofReal c • μ_d + ENNReal.ofReal (1 - c) • μ_a from rfl,
        charFun_convex_add hc₀.le hc₁.le (τ n + s), hd, mul_zero, zero_add, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hc₁).le]
    exact Filter.tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr
        ⟨hnorm0, Filter.Eventually.of_forall fun n ↦ norm_pos_iff.mpr (hμ_ne (τ n + s))⟩))
  have ht₀_neg : charFun μ_d (-t₀) = 0 := by rw [charFun_neg, ht₀, map_zero]
  have hneg_shift : Tendsto (fun n ↦ -Real.log ‖charFun μ (τ n - t₀)‖) atTop atTop := by
    simpa [sub_eq_add_neg] using hlog_shift (-t₀) ht₀_neg
  have hboth_top : Tendsto
      (fun n ↦ -Real.log ‖charFun μ (τ n + t₀)‖ + -Real.log ‖charFun μ (τ n - t₀)‖) atTop atTop :=
    Filter.tendsto_atTop.mpr fun B ↦ by
      filter_upwards [(hlog_shift t₀ ht₀).eventually_ge_atTop B,
        hneg_shift.eventually_ge_atTop 0] with _ h1 h2; linarith
  have hsum_top := (hlog_mid.const_mul 2).add_atTop hboth_top
  obtain ⟨n, hn⟩ := (hsum_top.eventually (Filter.eventually_ge_atTop (M + 1))).exists
  have hle := (le_abs_self _).trans (hM (τ n))
  linarith

/-! ### Sufficiency: Wiener inversion, `L¹` Radon–Nikodym series, Cayley–Gamma, compound Poisson -/

private def fourierRealCLM (t : ℝ) : Lp ℝ 1 (volume : Measure ℝ) →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    ⟨⟨fun f ↦ ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (f x : ℂ), fun f g ↦ by
        rw [← integral_add
          (integrable_cexp_I_mul t (integrable_ofReal_comp (L1.integrable_coeFn f)))
          (integrable_cexp_I_mul t (integrable_ofReal_comp (L1.integrable_coeFn g)))]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [hx, Pi.add_apply, Complex.ofReal_add, mul_add]⟩, fun r f ↦ by
        simp only [RingHom.id_apply, ← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul r f] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]; ring⟩
    1 fun f ↦ by
      rw [one_mul, L1.norm_eq_integral_norm]
      exact norm_integral_le_of_norm_le (L1.integrable_coeFn f).norm
        (ae_of_all _ fun _ ↦ by rw [norm_mul, norm_cexp_I_mul_mul, one_mul, Complex.norm_real])

private lemma fourierRealCLM_translateLp (t d : ℝ) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    fourierRealCLM t ((volume : Measure ℝ).translateLp 1 d f) =
      Complex.exp (-(Complex.I * (t : ℂ) * (d : ℂ))) * fourierRealCLM t f := by
  dsimp only [fourierRealCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  have hae : (fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
        ((((volume : Measure ℝ).translateLp 1 d f) x : ℝ) : ℂ)) =ᵐ[volume]
      fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * ((f (x + d) : ℝ) : ℂ) := by
    filter_upwards [Measure.coeFn_translateLp (mu := (volume : Measure ℝ)) d f] with x hx
    rw [hx]; rfl
  rw [integral_congr_ae hae, ← integral_add_right_eq_self (μ := volume)
    (fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * ((f (x + d) : ℝ) : ℂ)) (-d)]
  simp only [neg_add_cancel_right, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [← mul_assoc, ← Complex.exp_add, show -(Complex.I * (t : ℂ) * (d : ℂ)) +
    Complex.I * (t : ℂ) * (x : ℂ) = Complex.I * (t : ℂ) * ((x + -d : ℝ) : ℂ) by push_cast; ring]

private lemma exists_l1_quotient_of_lattice_absCont {μ_d μ_a : Measure ℝ}
    [IsProbabilityMeasure μ_d] [IsProbabilityMeasure μ_a] {a b c : ℝ} (hb : 0 < b)
    (hlat : μ_d {x : ℝ | ∃ k : ℤ, x = a + b * (k : ℝ)}ᶜ = 0)
    (habs : μ_a ≪ volume) (hne_d : ∀ t : ℝ, charFun μ_d t ≠ 0) :
    ∃ g : ℝ → ℝ, Integrable g volume ∧ ∀ t : ℝ,
      ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (g x : ℂ) =
        ((1 - c : ℝ) : ℂ) * charFun μ_a t / charFun μ_d t := by
  obtain ⟨w_p, hw_re, hcf_d⟩ := exists_wiener_of_lattice hb hlat
  have hw_ne : ∀ θ : ℝ, DiscreteConvolution.fourierEvalAlgHom θ w_p ≠ 0 := fun θ ↦ by
    have hθ := hne_d (θ / b)
    rw [hcf_d (θ / b), mul_div_cancel₀ θ hb.ne'] at hθ; exact right_ne_zero_of_mul hθ
  have hunit : IsUnit w_p := (DiscreteConvolution.isUnit_iff_fourierEval_ne_zero w_p).mpr hw_ne
  let w_inv : DiscreteConvolution.WienerAlgebra := ↑hunit.unit⁻¹
  let q : ℤ → ℝ := fun k ↦ (w_inv.coeff k).re
  have hq_coeff : ∀ k : ℤ, (q k : ℂ) = w_inv.coeff k := fun k ↦
    Complex.ext rfl (DiscreteConvolution.coeff_unit_inv_im_eq_zero hw_re hunit k).symm
  have hq_sum : Summable (fun k : ℤ ↦ |q k|) :=
    (DiscreteConvolution.summable_norm_coeff_wiener w_inv).congr fun k ↦ by
      rw [← hq_coeff k, Complex.norm_real, Real.norm_eq_abs]
  let p : ℝ → ℝ := fun x ↦ (μ_a.rnDeriv volume x).toReal
  have hp_int : Integrable p volume :=
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv μ_a volume).aemeasurable
      (Measure.lintegral_rnDeriv_lt_top μ_a volume).ne
  let p_Lp : Lp ℝ 1 (volume : Measure ℝ) := hp_int.toL1 p
  let u : ℤ → Lp ℝ 1 (volume : Measure ℝ) := fun k ↦
    q k • (volume : Measure ℝ).translateLp 1 (a - b * (k : ℝ)) p_Lp
  have hu_sum : Summable u := Summable.of_norm <| (hq_sum.mul_right ‖p_Lp‖).congr fun k ↦ by
    dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, LinearIsometryEquiv.norm_map]
  let g_Lp : Lp ℝ 1 (volume : Measure ℝ) := (1 - c) • ∑' k : ℤ, u k
  refine ⟨g_Lp, L1.integrable_coeFn g_Lp, fun t ↦ ?_⟩
  have hf_p : fourierRealCLM t p_Lp = charFun μ_a t := by
    rw [charFun_eq_integral_rnDeriv habs t]
    change ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (p_Lp x : ℂ) = _
    refine integral_congr_ae ?_; filter_upwards [hp_int.coeFn_toL1] with x hx; rw [hx]
  have hmul_inv : DiscreteConvolution.fourierEvalAlgHom (b * t) w_p *
      DiscreteConvolution.fourierEvalAlgHom (b * t) w_inv = 1 := by
    rw [← map_mul, show w_p * w_inv = 1 from hunit.mul_val_inv, map_one]
  change fourierRealCLM t g_Lp = _
  rw [map_smul, (fourierRealCLM t).map_tsum hu_sum, Complex.real_smul]
  have htsum : (∑' k : ℤ, fourierRealCLM t (u k)) =
      Complex.exp (-(Complex.I * (a : ℂ) * (t : ℂ))) *
        DiscreteConvolution.fourierEvalAlgHom (b * t) w_inv * charFun μ_a t := by
    rw [DiscreteConvolution.fourierEvalAlgHom_apply, ← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun k ↦ ?_
    dsimp only [u]
    rw [map_smul, fourierRealCLM_translateLp, hf_p, Complex.real_smul, hq_coeff k, ← mul_assoc,
      mul_left_comm (Complex.exp _), ← Complex.exp_add,
      show -(Complex.I * (t : ℂ) * ((a - b * (k : ℝ) : ℝ) : ℂ)) =
        -(Complex.I * (a : ℂ) * (t : ℂ)) + Complex.I * (k : ℂ) * ((b * t : ℝ) : ℂ) by
          push_cast; ring]
  rw [htsum]; apply eq_div_of_mul_eq (hne_d t); rw [hcf_d t]
  calc (((1 - c : ℝ) : ℂ) * (Complex.exp (-(Complex.I * (a : ℂ) * (t : ℂ))) *
          DiscreteConvolution.fourierEvalAlgHom (b * t) w_inv * charFun μ_a t)) *
        (Complex.exp (Complex.I * (a : ℂ) * (t : ℂ)) *
          DiscreteConvolution.fourierEvalAlgHom (b * t) w_p)
      = ((1 - c : ℝ) : ℂ) * charFun μ_a t *
          (Complex.exp (-(Complex.I * (a : ℂ) * (t : ℂ))) *
            Complex.exp (Complex.I * (a : ℂ) * (t : ℂ))) *
          (DiscreteConvolution.fourierEvalAlgHom (b * t) w_p *
            DiscreteConvolution.fourierEvalAlgHom (b * t) w_inv) := by ring
    _ = ((1 - c : ℝ) : ℂ) * charFun μ_a t := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, hmul_inv, mul_one, mul_one]

private lemma isInfinitelyDivisible_convolutionPower {ρ : Measure ℝ}
    (hρ : IsInfinitelyDivisible ρ) (n : ℕ) : IsInfinitelyDivisible (ρ.convolutionPower n) := by
  induction n with
  | zero => simpa using isInfinitelyDivisible_dirac_zero
  | succ n ih => rw [Measure.convolutionPower_succ]; exact ih.conv hρ

private lemma exists_infinitelyDivisible_cayley_zpow (m : ℤ) :
    ∃ γ₁ γ₂ : Measure ℝ, IsInfinitelyDivisible γ₁ ∧ IsInfinitelyDivisible γ₂ ∧ ∀ t : ℝ,
      ((1 + Complex.I * (t : ℂ)) / (1 - Complex.I * (t : ℂ))) ^ m * charFun γ₂ t =
        charFun γ₁ t := by
  let ηPos : Measure ℝ := gammaMeasure 1 1
  let ηNeg : Measure ℝ := (gammaMeasure 1 1).map (fun x : ℝ ↦ 0 + (-1) * x)
  have hηPos : IsInfinitelyDivisible ηPos :=
    isInfinitelyDivisible_gammaMeasure zero_lt_one zero_lt_one
  have hηNeg : IsInfinitelyDivisible ηNeg := hηPos.affineMap 0 (-1)
  let := hηPos.isProbabilityMeasure; let := hηNeg.isProbabilityMeasure
  have hcfPos : ∀ t : ℝ, charFun ηPos t = 1 / (1 - Complex.I * (t : ℂ)) := fun t ↦ by
    simp [ηPos, TauCeti.Probability.charFun_gammaMeasure zero_lt_one zero_lt_one t,
      Complex.cpow_neg_one, one_div]
  have hcfNeg : ∀ t : ℝ, charFun ηNeg t = 1 / (1 + Complex.I * (t : ℂ)) := fun t ↦ by
    have hmap : ηNeg = (gammaMeasure 1 1).map ((-1 : ℝ) * ·) := by simp [ηNeg]
    rw [hmap, charFun_map_mul, neg_one_mul,
      TauCeti.Probability.charFun_gammaMeasure zero_lt_one zero_lt_one (-t)]
    simp [Complex.cpow_neg_one, one_div, sub_eq_add_neg]
  have h1p : ∀ t : ℝ, 1 + Complex.I * (t : ℂ) ≠ 0 := fun t h0 ↦ by
    have := congrArg Complex.re h0; simp at this
  have h1m : ∀ t : ℝ, 1 - Complex.I * (t : ℂ) ≠ 0 := fun t h0 ↦ by
    have := congrArg Complex.re h0; simp at this
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · refine ⟨ηPos.convolutionPower n, ηNeg.convolutionPower n,
      isInfinitelyDivisible_convolutionPower hηPos n,
      isInfinitelyDivisible_convolutionPower hηNeg n, fun t ↦ ?_⟩
    rw [zpow_natCast, Measure.charFun_convolutionPower, Measure.charFun_convolutionPower,
      ← mul_pow, hcfPos t, hcfNeg t]
    congr 1; field_simp [h1p t, h1m t]
  · refine ⟨ηNeg.convolutionPower n, ηPos.convolutionPower n,
      isInfinitelyDivisible_convolutionPower hηNeg n,
      isInfinitelyDivisible_convolutionPower hηPos n, fun t ↦ ?_⟩
    rw [zpow_neg, zpow_natCast, ← inv_pow, Measure.charFun_convolutionPower,
      Measure.charFun_convolutionPower, ← mul_pow, hcfPos t, hcfNeg t]
    congr 1; field_simp [h1p t, h1m t]

private lemma integrable_cexp_sub_one_mul {h : ℝ → ℝ} (hh : Integrable h volume) (t : ℝ) :
    Integrable
      (fun x : ℝ ↦ (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1) * (h x : ℂ)) volume := by
  have hc := integrable_ofReal_comp hh
  exact ((integrable_cexp_I_mul t hc).sub hc).congr (ae_of_all _ fun x ↦ by
    change Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (h x : ℂ) - (h x : ℂ) = _; ring)

private lemma exists_infinitelyDivisible_l1_jump {h : ℝ → ℝ} (hh_nn : ∀ x : ℝ, 0 ≤ h x)
    (hh_int : Integrable h volume) :
    ∃ ρ : Measure ℝ, IsInfinitelyDivisible ρ ∧ ∀ t : ℝ,
      charFun ρ t = Complex.exp
        (∫ x : ℝ, (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1) * (h x : ℂ)) := by
  set R : ℝ := ∫ x : ℝ, h x
  rcases eq_or_lt_of_le (integral_nonneg hh_nn : 0 ≤ R) with hR0 | hR_pos
  · refine ⟨Measure.dirac 0, isInfinitelyDivisible_dirac_zero, fun t ↦ ?_⟩
    have hae : h =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg hh_nn hh_int).mp hR0.symm
    have hint0 : ∫ x : ℝ, (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1) * (h x : ℂ) = 0 :=
      integral_eq_zero_of_ae (hae.mono fun x hx ↦ by simp [hx])
    simp [charFun_dirac, hint0]
  · let q : ℝ → ℝ := fun x ↦ h x / R
    have hq_nn : ∀ x : ℝ, 0 ≤ q x := fun x ↦ div_nonneg (hh_nn x) hR_pos.le
    have hq_int : Integrable q volume := hh_int.div_const R
    have hq_int_one : ∫ x : ℝ, q x = 1 := by
      dsimp only [q]; rw [integral_div, show ∫ x : ℝ, h x = R from rfl, div_self hR_pos.ne']
    let ν : Measure ℝ := volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (q x))
    have : IsProbabilityMeasure ν := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hq_int (ae_of_all _ hq_nn), hq_int_one,
        ENNReal.ofReal_one]⟩
    refine ⟨TauCeti.Probability.compoundPoissonMeasure R.toNNReal ν,
      isInfinitelyDivisible_compoundPoisson R.toNNReal ν, fun t ↦ ?_⟩
    rw [TauCeti.Probability.charFun_compoundPoissonMeasure, Real.coe_toNNReal R hR_pos.le]
    congr 1
    have hcf_ν : charFun ν t =
        ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (q x : ℂ) := by
      rw [charFun_apply_real, integral_withDensity_eq_integral_toReal_smul₀
        hq_int.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only
        rw [ENNReal.toReal_ofReal (hq_nn x), Complex.real_smul, mul_comm,
          show (t : ℂ) * (x : ℂ) * Complex.I = Complex.I * (t : ℂ) * (x : ℂ) by ring])
    have h1_eq : (1 : ℂ) = ∫ x : ℝ, (q x : ℂ) := by
      simpa [hq_int_one] using (Complex.ofRealCLM.integral_comp_comm hq_int).symm
    have hqc_int := integrable_ofReal_comp hq_int
    have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR_pos.ne'
    conv_lhs => rw [hcf_ν, h1_eq]
    rw [← integral_sub (integrable_cexp_I_mul t hqc_int) hqc_int, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only [q]; rw [Complex.ofReal_div]; field_simp [hRc])

end Helpers

/-! ### Main theorems and concrete witnesses -/

/-- **Berger's criterion for lattice plus absolutely continuous mixtures**: for Borel probability
measures $\mu_{\mathrm{d}}, \mu_{\mathrm{a}}$ on $\mathbb{R}$ where $\mu_{\mathrm{d}}$ is
concentrated on $a + b\mathbb{Z}$ ($b > 0$), $\mu_{\mathrm{a}}$ is absolutely continuous with
respect to Lebesgue measure, and $c \in (0, 1]$, the mixture
$c\,\mu_{\mathrm{d}} + (1 - c)\,\mu_{\mathrm{a}}$ is quasi-infinitely divisible if and only if
both $\widehat{\mu}_{\mathrm{d}}$ and the mixture's characteristic function vanish nowhere on
$\mathbb{R}$. -/
theorem isQuasiInfinitelyDivisible_lattice_add_absCont_iff
    {μ_d μ_a : Measure ℝ} [IsProbabilityMeasure μ_d] [IsProbabilityMeasure μ_a]
    {a b c : ℝ} (hb : 0 < b)
    (hlat : μ_d {x : ℝ | ∃ k : ℤ, x = a + b * (k : ℝ)}ᶜ = 0)
    (habs : μ_a ≪ volume) (hc : c ∈ Set.Ioc (0 : ℝ) 1) :
    IsConvQuasiInfinitelyDivisible (ENNReal.ofReal c • μ_d + ENNReal.ofReal (1 - c) • μ_a) ↔
      ∀ t : ℝ, charFun μ_d t ≠ 0 ∧
        charFun (ENNReal.ofReal c • μ_d + ENNReal.ofReal (1 - c) • μ_a) t ≠ 0 := by
  rcases eq_or_lt_of_le hc.2 with rfl | hc₁
  · have hmix_eq : ENNReal.ofReal (1 : ℝ) • μ_d + ENNReal.ofReal (1 - (1 : ℝ)) • μ_a = μ_d := by
      simp
    rw [hmix_eq, isQuasiInfinitelyDivisible_lattice_iff hb hlat]
    exact ⟨fun h t ↦ ⟨h t, h t⟩, fun h t ↦ (h t).1⟩
  · let μ : Measure ℝ := ENNReal.ofReal c • μ_d + ENNReal.ofReal (1 - c) • μ_a
    let : IsProbabilityMeasure μ := isProbabilityMeasure_convex_add hc.1.le hc₁.le
    refine ⟨fun hμ t ↦ ⟨charFun_d_ne_zero_of_mixture hb hlat habs hc.1 hc₁ hμ t,
      hμ.charFun_real_ne_zero t⟩, fun hall ↦ ?_⟩
    have hne_d : ∀ t : ℝ, charFun μ_d t ≠ 0 := fun t ↦ (hall t).1
    have hne_μ : ∀ t : ℝ, charFun μ t ≠ 0 := fun t ↦ (hall t).2
    have hμd : IsConvQuasiInfinitelyDivisible μ_d :=
      (isQuasiInfinitelyDivisible_lattice_iff hb hlat).mpr hne_d
    obtain ⟨g, hg_int, hg_cf⟩ := exists_l1_quotient_of_lattice_absCont (c := c) hb hlat habs hne_d
    have hw_eq : ∀ t : ℝ,
        (c : ℂ) + ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (g x : ℂ) =
          charFun μ t / charFun μ_d t := fun t ↦ by
      rw [hg_cf t, show μ = ENNReal.ofReal c • μ_d + ENNReal.ofReal (1 - c) • μ_a from rfl,
        charFun_convex_add hc.1.le hc₁.le t]
      field_simp [hne_d t]
    have hw0 : (c : ℂ) +
        ∫ x : ℝ, Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (x : ℂ)) * (g x : ℂ) = 1 := by
      rw [hw_eq 0]; simp
    have hwnz : ∀ t : ℝ,
        (c : ℂ) + ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (g x : ℂ) ≠ 0 :=
      fun t ↦ by rw [hw_eq t]; exact div_ne_zero (hne_μ t) (hne_d t)
    obtain ⟨k, ψ, hψ_int, hfact⟩ :=
      MeasureTheory.UnitalL1.exists_even_cayley_and_l1_log hc.1 hg_int hw0 hwnz
    obtain ⟨ν₁, ν₂, hν₁, hν₂, hν_eq⟩ := hμd.exists_infinitelyDivisible_conv
    obtain ⟨γ₁, γ₂, hγ₁, hγ₂, hγ_cf⟩ := exists_infinitelyDivisible_cayley_zpow (2 * k)
    let ψPos : ℝ → ℝ := fun x ↦ max (ψ x) 0
    let ψNeg : ℝ → ℝ := fun x ↦ max (-ψ x) 0
    have hψPos_int : Integrable ψPos volume := hψ_int.sup (integrable_zero _ _ _)
    have hψNeg_int : Integrable ψNeg volume := hψ_int.neg.sup (integrable_zero _ _ _)
    obtain ⟨π₁, hπ₁, hπ₁_cf⟩ :=
      exists_infinitelyDivisible_l1_jump (fun _ ↦ le_max_right _ _) hψPos_int
    obtain ⟨π₂, hπ₂, hπ₂_cf⟩ :=
      exists_infinitelyDivisible_l1_jump (fun _ ↦ le_max_right _ _) hψNeg_int
    let := hν₁.isProbabilityMeasure; let := hν₂.isProbabilityMeasure
    let := hγ₁.isProbabilityMeasure; let := hγ₂.isProbabilityMeasure
    let := hπ₁.isProbabilityMeasure; let := hπ₂.isProbabilityMeasure
    rw [isConvQuasiInfinitelyDivisible_iff]
    refine ⟨inferInstance, ν₁ ∗ (γ₁ ∗ π₁), ν₂ ∗ (γ₂ ∗ π₂), hν₁.conv (hγ₁.conv hπ₁),
      hν₂.conv (hγ₂.conv hπ₂), Measure.ext_of_charFun <| funext fun t ↦ ?_⟩
    have hμ_cf : charFun μ t = charFun μ_d t *
        (((1 + Complex.I * (t : ℂ)) / (1 - Complex.I * (t : ℂ))) ^ (2 * k) *
          Complex.exp
            (∫ x : ℝ, (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1) * (ψ x : ℂ))) := by
      have h := hw_eq t; rw [hfact t] at h; rw [(div_eq_iff (hne_d t)).mp h.symm, mul_comm]
    have hν_cf : charFun μ_d t * charFun ν₂ t = charFun ν₁ t := by rw [← charFun_conv, hν_eq]
    have hπ_prod : Complex.exp
          (∫ x : ℝ, (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1) * (ψ x : ℂ)) *
          charFun π₂ t = charFun π₁ t := by
      rw [hπ₁_cf t, hπ₂_cf t, ← Complex.exp_add]; congr 1
      rw [← integral_add (integrable_cexp_sub_one_mul hψ_int t)
        (integrable_cexp_sub_one_mul hψNeg_int t)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hsplit : ψ x + ψNeg x = ψPos x := by
        dsimp only [ψPos, ψNeg]
        rcases le_total 0 (ψ x) with hx | hx
        · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), add_zero]
        · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), add_neg_cancel]
      dsimp only; rw [← mul_add, ← Complex.ofReal_add, hsplit]
    rw [charFun_conv, charFun_conv, charFun_conv, charFun_conv, charFun_conv, hμ_cf]
    calc (charFun μ_d t *
            (((1 + Complex.I * (t : ℂ)) / (1 - Complex.I * (t : ℂ))) ^ (2 * k) *
              Complex.exp
                (∫ x : ℝ, (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1) * (ψ x : ℂ)))) *
          (charFun ν₂ t * (charFun γ₂ t * charFun π₂ t))
        = (charFun μ_d t * charFun ν₂ t) *
          ((((1 + Complex.I * (t : ℂ)) / (1 - Complex.I * (t : ℂ))) ^ (2 * k) * charFun γ₂ t) *
            (Complex.exp
              (∫ x : ℝ, (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1) * (ψ x : ℂ)) *
              charFun π₂ t)) := by ring
      _ = charFun ν₁ t * (charFun γ₁ t * charFun π₁ t) := by rw [hν_cf, hγ_cf t, hπ_prod]

/-- **Uniform discrete-part separation for lattice plus absolutely continuous mixtures**: if a
convex combination $c\,\mu_{\mathrm{d}} + (1 - c)\,\mu_{\mathrm{a}}$ ($c \in (0, 1]$) of a lattice
probability measure $\mu_{\mathrm{d}}$ on $a + b\mathbb{Z}$ ($b > 0$) and an absolutely continuous
probability measure $\mu_{\mathrm{a}} \ll \mathrm{Leb}$ is quasi-infinitely divisible, then
$\|\widehat{\mu}_{\mathrm{d}}(t)\|$ is uniformly bounded away from zero on $\mathbb{R}$. -/
theorem exists_pos_le_norm_charFun_of_lattice_add_absCont
    {μ_d μ_a : Measure ℝ} [IsProbabilityMeasure μ_d] [IsProbabilityMeasure μ_a]
    {a b c : ℝ} (hb : 0 < b)
    (hlat : μ_d {x : ℝ | ∃ k : ℤ, x = a + b * (k : ℝ)}ᶜ = 0)
    (habs : μ_a ≪ volume) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (hμ : IsConvQuasiInfinitelyDivisible
      (ENNReal.ofReal c • μ_d + ENNReal.ofReal (1 - c) • μ_a)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, δ ≤ ‖charFun μ_d t‖ := by
  have hne := (isQuasiInfinitelyDivisible_lattice_add_absCont_iff hb hlat habs hc).mp hμ
  exact (isQuasiInfinitelyDivisible_lattice_iff_exists_pos_le_norm_charFun hb hlat).mp
    ((isQuasiInfinitelyDivisible_lattice_iff hb hlat).mpr fun t ↦ (hne t).1)

private lemma gammaMeasure_one_one_absCont : gammaMeasure 1 1 ≪ volume := by
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi]
  exact (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

private lemma dirac_compl_eq_zero_of_mem {x : ℝ} {s : Set ℝ} (hx : x ∈ s) :
    (Measure.dirac x) sᶜ = 0 :=
  measure_mono_null (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx)) (by simp)

/-- **Concrete mixture witness**: the equal-weight mixture
$\frac{1}{2}\,\delta_0 + \frac{1}{2}\,\mathrm{Gamma}(1, 1)$ on $\mathbb{R}$ is quasi-infinitely
divisible. -/
theorem isQuasiInfinitelyDivisible_dirac_zero_add_gamma :
    IsConvQuasiInfinitelyDivisible
      (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (1 / 2 : ℝ) • gammaMeasure 1 1) := by
  let := isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (1 / 2 : ℝ) • gammaMeasure 1 1 =
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (1 - (1 / 2 : ℝ)) • gammaMeasure 1 1 := by norm_num
  have hlat : (Measure.dirac (0 : ℝ)) {x : ℝ | ∃ k : ℤ, x = (0 : ℝ) + 1 * (k : ℝ)}ᶜ = 0 :=
    dirac_compl_eq_zero_of_mem ⟨0, by norm_num⟩
  rw [hhalf, isQuasiInfinitelyDivisible_lattice_add_absCont_iff zero_lt_one hlat
    gammaMeasure_one_one_absCont (by norm_num)]
  intro t; refine ⟨by simp, ?_⟩
  rw [charFun_convex_add (by norm_num) (by norm_num) t, charFun_dirac,
    TauCeti.Probability.charFun_gammaMeasure zero_lt_one zero_lt_one t]
  simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
    Complex.ofReal_one, div_one, Complex.cpow_neg_one]
  have h1 : (1 : ℂ) - Complex.I * (t : ℂ) ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this
  have h2 : (2 : ℂ) - Complex.I * (t : ℂ) ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this
  intro h0; apply h2; push_cast at h0; field_simp [h1] at h0; linear_combination h0

/-- **Sharpness of discrete-part nonvanishing**: for the symmetric Bernoulli lattice measure
$\mu_{\mathrm{d}} = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ and
$\mu = \frac{1}{2}\mu_{\mathrm{d}} + \frac{1}{2}\mathrm{Gamma}(1, 1)$, the characteristic function
$\widehat{\mu}$ vanishes nowhere on $\mathbb{R}$, yet $\mu$ is not quasi-infinitely divisible. -/
theorem not_isQuasiInfinitelyDivisible_bernoulli_add_gamma :
    let μ_d : Measure ℝ :=
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (1 : ℝ)
    let μ : Measure ℝ :=
      ENNReal.ofReal (1 / 2 : ℝ) • μ_d + ENNReal.ofReal (1 / 2 : ℝ) • gammaMeasure 1 1
    (∀ t : ℝ, charFun μ t ≠ 0) ∧ ¬ IsConvQuasiInfinitelyDivisible μ := by
  intro μ_d μ
  have hhd : μ_d = ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (1 - (1 / 2 : ℝ)) • Measure.dirac (1 : ℝ) := by dsimp [μ_d]; norm_num
  let : IsProbabilityMeasure μ_d :=
    hhd ▸ isProbabilityMeasure_convex_add (by norm_num) (by norm_num)
  let := isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  have hhμ : μ = ENNReal.ofReal (1 / 2 : ℝ) • μ_d +
      ENNReal.ofReal (1 - (1 / 2 : ℝ)) • gammaMeasure 1 1 := by dsimp [μ]; norm_num
  have hcf_d : ∀ t : ℝ, charFun μ_d t =
      (1 / 2 : ℂ) * (1 + Complex.exp ((t : ℂ) * Complex.I)) := fun t ↦ by
    rw [hhd, charFun_convex_add (by norm_num) (by norm_num) t, charFun_dirac, charFun_dirac]
    simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, mul_one]
    push_cast; ring
  refine ⟨fun t h0 ↦ ?_, fun hqid ↦ ?_⟩
  · have hcf_μ : charFun μ t = (1 / 4 : ℂ) * (1 + Complex.exp ((t : ℂ) * Complex.I)) +
        (1 / 2 : ℂ) * ((1 : ℂ) / ((1 : ℂ) - Complex.I * (t : ℂ))) := by
      rw [hhμ, charFun_convex_add (by norm_num) (by norm_num) t, hcf_d t,
        TauCeti.Probability.charFun_gammaMeasure zero_lt_one zero_lt_one t]
      simp only [Complex.ofReal_one, div_one, Complex.cpow_neg_one, ← one_div]
      push_cast; ring
    rw [hcf_μ] at h0
    have hre := congrArg Complex.re h0
    have hgamma_re : (((1 : ℂ) / ((1 : ℂ) - Complex.I * (t : ℂ))).re) = 1 / (1 + t ^ 2) := by
      rw [one_div, Complex.inv_re, Complex.normSq_apply]; simp [sq]
    simp only [Complex.add_re, Complex.mul_re, Complex.one_re,
      Complex.exp_ofReal_mul_I_re, Complex.zero_re] at hre
    have h1 : ((1 / 4 : ℂ).re) = 1 / 4 ∧ ((1 / 4 : ℂ).im) = 0 := by norm_num
    have h2 : ((1 / 2 : ℂ).re) = 1 / 2 ∧ ((1 / 2 : ℂ).im) = 0 := by norm_num
    rw [h1.1, h1.2, h2.1, h2.2, hgamma_re] at hre
    have hpos : 0 < 1 / (1 + t ^ 2) := div_pos zero_lt_one (by positivity)
    linarith [Real.neg_one_le_cos t]
  · have hlat : μ_d {x : ℝ | ∃ k : ℤ, x = (0 : ℝ) + 1 * (k : ℝ)}ᶜ = 0 := by
      have hd0 := dirac_compl_eq_zero_of_mem (x := (0 : ℝ))
        (s := {x : ℝ | ∃ k : ℤ, x = (0 : ℝ) + 1 * (k : ℝ)}) ⟨0, by norm_num⟩
      have hd1 := dirac_compl_eq_zero_of_mem (x := (1 : ℝ))
        (s := {x : ℝ | ∃ k : ℤ, x = (0 : ℝ) + 1 * (k : ℝ)}) ⟨1, by norm_num⟩
      simp only [μ_d, FunLike.coe_add, Pi.add_apply, smul_apply, hd0, hd1, smul_zero, add_zero]
    rw [hhμ, isQuasiInfinitelyDivisible_lattice_add_absCont_iff zero_lt_one hlat
      gammaMeasure_one_one_absCont (by norm_num)] at hqid
    refine (hqid Real.pi).1 ?_
    rw [hcf_d Real.pi, Complex.exp_pi_mul_I]; ring

end ProbabilityTheory
