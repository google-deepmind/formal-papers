module

public import PaperLib.Probability.Ergodic.StationaryProcess
public import PaperLib.Probability.LongRangeDependence.StationaryGaussian

import PaperLib.Analysis.LectureErgodicTransformations.MeanDecorrelation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Parzen's Characteristic-Function Criterion and Maruyama–Itô Ergodicity

This module establishes Parzen's characteristic-function criterion for ergodicity of discrete-time
strictly stationary real-valued stochastic processes, proves the Maruyama–Itô ergodicity theorem
for stationary centered Gaussian sequences, and applies it to canonical fractional Gaussian noise:

- **Parzen's criterion** (`ProbabilityTheory.isErgodicProcess_iff_parzen`,
  `ProbabilityTheory.isErgodicProcess_iff_parzen_shift`,
  `ProbabilityTheory.isErgodicProcess_iff_parzen_range`): a strictly stationary process
  `X : ℕ → Ω → ℝ` on a probability space `(Ω, μ)` is ergodic if and only if for every
  `K : ℕ`, `t : Fin K → ℕ`, and `z : Fin K → ℝ`, the Cesàro averages of
  `∫ ω, exp (I * ∑ j, z j * (X (t j) ω - X (t j + τ) ω)) ∂μ` converge to
  `‖∫ ω, exp (I * ∑ j, z j * X (t j) ω) ∂μ‖ ^ 2`.
- **Stationary Gaussian stationarity and Maruyama–Itô bridge**
  (`ProbabilityTheory.IsStationaryCenteredGaussianSeq.isStationaryProcess`,
  `ProbabilityTheory.IsStationaryCenteredGaussianSeq.isErgodicProcess_of_cesaro_abs_tendsto_zero`,
  `ProbabilityTheory.IsStationaryCenteredGaussianSeq.isErgodicProcess_of_tendsto_zero`): every
  stationary centered unit-variance Gaussian sequence is strictly stationary, and is ergodic
  whenever `n⁻¹ * ∑ τ < n, |r τ| → 0` (in particular whenever `r τ → 0`).
- **Fractional Gaussian noise ergodicity** (`ProbabilityTheory.tendsto_fbmIncrementCorr_atTop_zero`,
  `ProbabilityTheory.isErgodicProcess_eval_fbmIncrementLaw`): for every Hurst exponent `0 < H < 1`,
  canonical fractional Gaussian noise under `fbmIncrementLaw` is ergodic.
- **Nontrivial separation witnesses**
  (`ProbabilityTheory.exists_nontrivial_isErgodicProcess_gaussian`,
  `ProbabilityTheory.not_isErgodicProcess_parzen_constReal`): a concrete ergodic long-range
  dependent Gaussian process at `H = 3 / 4` and a direct Parzen refutation of ergodicity for a
  constant `±1` process under `uniformBoolMeasure`.

## Main declarations

- `ProbabilityTheory.isErgodicProcess_iff_parzen`,
  `ProbabilityTheory.isErgodicProcess_iff_parzen_shift`,
  `ProbabilityTheory.isErgodicProcess_iff_parzen_range`: Parzen's characteristic-function
  characterizations of ergodicity.
- `ProbabilityTheory.IsStationaryCenteredGaussianSeq.isStationaryProcess`: strict stationarity of
  stationary centered Gaussian sequences.
- `ProbabilityTheory.IsStationaryCenteredGaussianSeq.isErgodicProcess_of_cesaro_abs_tendsto_zero`,
  `ProbabilityTheory.IsStationaryCenteredGaussianSeq.isErgodicProcess_of_tendsto_zero`:
  Maruyama–Itô ergodicity criteria via Cesàro and pointwise autocovariance decay.
- `ProbabilityTheory.tendsto_fbmIncrementCorr_atTop_zero`,
  `ProbabilityTheory.isErgodicProcess_eval_fbmIncrementLaw`: ergodicity of fractional Gaussian
  noise for `0 < H < 1`.
- `ProbabilityTheory.exists_nontrivial_isErgodicProcess_gaussian`,
  `ProbabilityTheory.not_isErgodicProcess_parzen_constReal`: separation witnesses.

## References

* Hubert Woszczek, Agnieszka Wyłomańska, Aleksei Chechkin, *Riemann-Liouville fractional
  Brownian motion with random Hurst exponent*, arXiv:2410.11546 (2024) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal NNReal Real RealInnerProductSpace Topology

namespace ProbabilityTheory

section ParzenCriterion

private noncomputable def parzenChar {K : ℕ} (t : Fin K → ℕ) (z : Fin K → ℝ) (x : ℕ → ℝ) : ℂ :=
  Complex.exp (Complex.I * ∑ j : Fin K, (z j : ℂ) * x (t j))

private lemma measurable_parzenChar {K : ℕ} (t : Fin K → ℕ) (z : Fin K → ℝ) :
    Measurable (parzenChar t z) := by
  unfold parzenChar
  refine Complex.continuous_exp.measurable.comp (Measurable.const_mul ?_ Complex.I)
  refine Finset.measurable_sum Finset.univ fun j _ ↦ Measurable.const_mul ?_ (z j : ℂ)
  exact Complex.continuous_ofReal.measurable.comp (measurable_pi_apply (t j))

private lemma norm_parzenChar {K : ℕ} (t : Fin K → ℕ) (z : Fin K → ℝ) (x : ℕ → ℝ) :
    ‖parzenChar t z x‖ = 1 := by
  unfold parzenChar
  have harg : Complex.I * ∑ j : Fin K, (z j : ℂ) * (x (t j) : ℂ) =
      (((∑ j : Fin K, z j * x (t j) : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma abs_re_parzenChar_le_one {K : ℕ} (t : Fin K → ℕ) (z : Fin K → ℝ) (x : ℕ → ℝ) :
    |(parzenChar t z x).re| ≤ 1 := by
  calc
    |(parzenChar t z x).re| ≤ ‖parzenChar t z x‖ := Complex.abs_re_le_norm _
    _ = 1 := norm_parzenChar t z x

private lemma abs_im_parzenChar_le_one {K : ℕ} (t : Fin K → ℕ) (z : Fin K → ℝ) (x : ℕ → ℝ) :
    |(parzenChar t z x).im| ≤ 1 := by
  calc
    |(parzenChar t z x).im| ≤ ‖parzenChar t z x‖ := Complex.abs_im_le_norm _
    _ = 1 := norm_parzenChar t z x

private lemma parzenChar_mul_star_shift {K : ℕ} (t : Fin K → ℕ) (z : Fin K → ℝ) (τ : ℕ)
    (x : ℕ → ℝ) :
    parzenChar t z x * star (parzenChar t z ((TauCeti.Probability.shift ℝ)^[τ] x)) =
      Complex.exp (Complex.I * ∑ j : Fin K, (z j : ℂ) * (x (t j) - x (t j + τ))) := by
  unfold parzenChar
  rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_I, map_sum, Complex.conj_ofReal,
    TauCeti.Probability.shift_iterate_apply]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring

private lemma integral_parzenChar_pathLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX_path : AEMeasurable (fun ω n ↦ X n ω) μ)
    {K : ℕ} (t : Fin K → ℕ) (z : Fin K → ℝ) :
    ∫ x, parzenChar t z x ∂(TauCeti.Probability.pathLaw μ X) =
      ∫ ω, Complex.exp (Complex.I * ∑ j : Fin K, (z j : ℂ) * X (t j) ω) ∂μ := by
  rw [TauCeti.Probability.pathLaw_def,
    integral_map hX_path (measurable_parzenChar t z).aestronglyMeasurable]
  rfl

private lemma integral_parzenChar_mul_star_shift_pathLaw {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hX_path : AEMeasurable (fun ω n ↦ X n ω) μ)
    {K : ℕ} (t : Fin K → ℕ) (z : Fin K → ℝ) (τ : ℕ) :
    ∫ x, parzenChar t z x * star (parzenChar t z ((TauCeti.Probability.shift ℝ)^[τ] x))
        ∂(TauCeti.Probability.pathLaw μ X) =
      ∫ ω, Complex.exp
        (Complex.I * ∑ j : Fin K, (z j : ℂ) * (X (t j) ω - X (t j + τ) ω)) ∂μ := by
  have hm : Measurable (fun x : ℕ → ℝ ↦
      parzenChar t z x * star (parzenChar t z ((TauCeti.Probability.shift ℝ)^[τ] x))) :=
    (measurable_parzenChar t z).mul
      (continuous_star.measurable.comp
        ((measurable_parzenChar t z).comp (TauCeti.Probability.measurable_shift_iterate τ)))
  rw [TauCeti.Probability.pathLaw_def, integral_map hX_path hm.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  exact parzenChar_mul_star_shift t z τ (fun n ↦ X n ω)

private lemma complex_birkhoff_re_im {T : (ℕ → ℝ) → (ℕ → ℝ)} (f : (ℕ → ℝ) → ℂ)
    (n : ℕ) (x : ℕ → ℝ) :
    (n : ℂ)⁻¹ * ∑ τ ∈ Finset.range n, f (T^[τ] x) =
      ((birkhoffAverage ℝ T (fun y ↦ (f y).re) n x : ℝ) : ℂ) +
        Complex.I * ((birkhoffAverage ℝ T (fun y ↦ (f y).im) n x : ℝ) : ℂ) := by
  have hre : (∑ τ ∈ Finset.range n, f (T^[τ] x)).re =
      ∑ τ ∈ Finset.range n, (f (T^[τ] x)).re := by simp
  have him : (∑ τ ∈ Finset.range n, f (T^[τ] x)).im =
      ∑ τ ∈ Finset.range n, (f (T^[τ] x)).im := by simp
  apply Complex.ext
  · simp [birkhoffAverage, birkhoffSum, hre]
  · simp [birkhoffAverage, birkhoffSum, him]

private lemma parzen_avg_integral_eq {P : Measure (ℕ → ℝ)} [IsProbabilityMeasure P]
    {T : (ℕ → ℝ) → (ℕ → ℝ)} (hT_meas : Measurable T)
    {K : ℕ} (t : Fin K → ℕ) (z : Fin K → ℝ) (n : ℕ) :
    ((n : ℝ) : ℂ)⁻¹ * ∑ τ ∈ Finset.range n,
        ∫ x, parzenChar t z x * star (parzenChar t z (T^[τ] x)) ∂P =
      ∫ x, parzenChar t z x *
        star (((birkhoffAverage ℝ T (fun y ↦ (parzenChar t z y).re) n x : ℝ) : ℂ) +
          Complex.I * ((birkhoffAverage ℝ T (fun y ↦ (parzenChar t z y).im) n x : ℝ) : ℂ)) ∂P := by
  have hf := measurable_parzenChar t z
  have hint : ∀ τ : ℕ, Integrable
      (fun x ↦ parzenChar t z x * star (parzenChar t z (T^[τ] x))) P := fun τ ↦ by
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact (hf.mul
        (continuous_star.measurable.comp (hf.comp (hT_meas.iterate τ)))).aestronglyMeasurable
    · simp [norm_parzenChar]
  rw [← integral_finsetSum (Finset.range n) fun τ _ ↦ hint τ, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hconj : (n : ℂ)⁻¹ = star (n : ℂ)⁻¹ := by simp
  rw [← Finset.mul_sum, mul_left_comm, Complex.ofReal_natCast, ← star_sum, hconj, ← star_mul,
    mul_comm _ (n : ℂ)⁻¹, ← complex_birkhoff_re_im (parzenChar t z) n x]

private lemma measurable_birkhoffAverage {T : (ℕ → ℝ) → (ℕ → ℝ)} (hT : Measurable T)
    {g : (ℕ → ℝ) → ℝ} (hg : Measurable g) (n : ℕ) :
    Measurable (birkhoffAverage ℝ T g n) := by
  change Measurable fun x ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (T^[k] x)
  exact (Finset.measurable_sum (Finset.range n) fun k _ ↦
    hg.comp (hT.iterate k)).const_smul ((n : ℝ)⁻¹)

private lemma integrable_birkhoffAverage_of_abs_le_one {P : Measure (ℕ → ℝ)}
    [IsProbabilityMeasure P] {T : (ℕ → ℝ) → (ℕ → ℝ)} (hT : Measurable T)
    {g : (ℕ → ℝ) → ℝ} (hg : Measurable g) (hg_bdd : ∀ x, |g x| ≤ 1) (n : ℕ) :
    Integrable (birkhoffAverage ℝ T g n) P := by
  refine Integrable.mono' (integrable_const ((n : ℝ)⁻¹ * n))
    (measurable_birkhoffAverage hT hg n).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [birkhoffAverage, birkhoffSum, Real.norm_eq_abs, smul_eq_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_sum fun k _ ↦ hg_bdd _).trans_eq (by simp)

private lemma parzen_birkhoff_tendsto {P : Measure (ℕ → ℝ)} [IsProbabilityMeasure P]
    {T : (ℕ → ℝ) → (ℕ → ℝ)} (hT : Measurable T)
    {K : ℕ} (t : Fin K → ℕ) (z : Fin K → ℝ) {G : (ℕ → ℝ) → ℂ} (hG_meas : Measurable G)
    (hG_int : Integrable G P)
    (hlim_re : Tendsto (fun n ↦
      ∫ x, |birkhoffAverage ℝ T (fun y ↦ (parzenChar t z y).re) n x - (G x).re| ∂P)
      atTop (𝓝 0))
    (hlim_im : Tendsto (fun n ↦
      ∫ x, |birkhoffAverage ℝ T (fun y ↦ (parzenChar t z y).im) n x - (G x).im| ∂P)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) : ℂ)⁻¹ * ∑ τ ∈ Finset.range n,
      ∫ x, parzenChar t z x * star (parzenChar t z (T^[τ] x)) ∂P)
      atTop (𝓝 (∫ x, parzenChar t z x * star (G x) ∂P)) := by
  let f : (ℕ → ℝ) → ℂ := parzenChar t z
  let fre : (ℕ → ℝ) → ℝ := fun x ↦ (f x).re
  let fim : (ℕ → ℝ) → ℝ := fun x ↦ (f x).im
  have hf_meas : Measurable f := measurable_parzenChar t z
  have hfre_meas : Measurable fre := Complex.continuous_re.measurable.comp hf_meas
  have hfim_meas : Measurable fim := Complex.continuous_im.measurable.comp hf_meas
  have hGre_int : Integrable (fun x ↦ (G x).re) P := Complex.reCLM.integrable_comp hG_int
  have hGim_int : Integrable (fun x ↦ (G x).im) P := Complex.imCLM.integrable_comp hG_int
  have hfG_int : Integrable (fun x ↦ f x * star (G x)) P := by
    refine Integrable.mono' hG_int.norm
      (hf_meas.mul (continuous_star.measurable.comp hG_meas)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, norm_parzenChar, one_mul, norm_star]
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
    simpa only [add_zero] using hlim_re.add hlim_im)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with n _hn
  rw [parzen_avg_integral_eq hT t z n]
  have hba_re_int : Integrable (birkhoffAverage ℝ T fre n) P :=
    integrable_birkhoffAverage_of_abs_le_one hT hfre_meas (abs_re_parzenChar_le_one t z) n
  have hba_im_int : Integrable (birkhoffAverage ℝ T fim n) P :=
    integrable_birkhoffAverage_of_abs_le_one hT hfim_meas (abs_im_parzenChar_le_one t z) n
  have hAn_int : Integrable (fun x ↦ f x *
      star (((birkhoffAverage ℝ T fre n x : ℝ) : ℂ) +
        Complex.I * ((birkhoffAverage ℝ T fim n x : ℝ) : ℂ))) P := by
    have hm : Measurable (fun x ↦ f x *
        star (((birkhoffAverage ℝ T fre n x : ℝ) : ℂ) +
          Complex.I * ((birkhoffAverage ℝ T fim n x : ℝ) : ℂ))) :=
      hf_meas.mul (continuous_star.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp (measurable_birkhoffAverage hT hfre_meas n)).add
          (Measurable.const_mul
            (Complex.continuous_ofReal.measurable.comp (measurable_birkhoffAverage hT hfim_meas n))
            Complex.I)))
    refine Integrable.mono' (integrable_const ((n : ℝ)⁻¹ * n + (n : ℝ)⁻¹ * n))
      hm.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, norm_parzenChar, one_mul, norm_star]
    calc
      ‖((birkhoffAverage ℝ T fre n x : ℝ) : ℂ) +
            Complex.I * ((birkhoffAverage ℝ T fim n x : ℝ) : ℂ)‖
          ≤ ‖((birkhoffAverage ℝ T fre n x : ℝ) : ℂ)‖ +
            ‖Complex.I * ((birkhoffAverage ℝ T fim n x : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ |birkhoffAverage ℝ T fre n x| + |birkhoffAverage ℝ T fim n x| := by simp
      _ ≤ (n : ℝ)⁻¹ * n + (n : ℝ)⁻¹ * n := by
            gcongr
            · rw [birkhoffAverage, birkhoffSum, smul_eq_mul, abs_mul,
                abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
              gcongr
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              exact (Finset.sum_le_sum fun k _ ↦ abs_re_parzenChar_le_one t z _).trans_eq (by simp)
            · rw [birkhoffAverage, birkhoffSum, smul_eq_mul, abs_mul,
                abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
              gcongr
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              exact (Finset.sum_le_sum fun k _ ↦ abs_im_parzenChar_le_one t z _).trans_eq (by simp)
  rw [← integral_sub hAn_int hfG_int]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint_re_diff : Integrable (fun x ↦ |birkhoffAverage ℝ T fre n x - (G x).re|) P :=
    (hba_re_int.sub hGre_int).abs
  have hint_im_diff : Integrable (fun x ↦ |birkhoffAverage ℝ T fim n x - (G x).im|) P :=
    (hba_im_int.sub hGim_int).abs
  rw [← integral_add hint_re_diff hint_im_diff]
  refine integral_mono_ae (hAn_int.sub hfG_int).norm (hint_re_diff.add hint_im_diff)
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [← mul_sub, norm_mul, norm_parzenChar, one_mul, ← star_sub, norm_star]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_eq ?_
  simp

private lemma parzen_tendsto_of_ergodic {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : IsErgodicProcess X μ)
    (K : ℕ) (t : Fin K → ℕ) (z : Fin K → ℝ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) : ℂ)⁻¹ * ∑ τ ∈ Finset.range n,
      ∫ ω, Complex.exp (Complex.I * ∑ j : Fin K, (z j : ℂ) * (X (t j) ω - X (t j + τ) ω)) ∂μ)
      atTop (𝓝 ((‖∫ ω, Complex.exp (Complex.I *
        ∑ j : Fin K, (z j : ℂ) * X (t j) ω) ∂μ‖ : ℂ) ^ 2)) := by
  let P : Measure (ℕ → ℝ) := TauCeti.Probability.pathLaw μ X
  let T : (ℕ → ℝ) → (ℕ → ℝ) := TauCeti.Probability.shift ℝ
  have hX_path : AEMeasurable (fun ω n ↦ X n ω) μ := hX.isStationaryProcess.aemeasurable_path
  have : IsProbabilityMeasure P := by
    dsimp only [P]
    rw [TauCeti.Probability.pathLaw_def]
    infer_instance
  let f : (ℕ → ℝ) → ℂ := parzenChar t z
  let fre : (ℕ → ℝ) → ℝ := fun x ↦ (f x).re
  let fim : (ℕ → ℝ) → ℝ := fun x ↦ (f x).im
  have hf_meas : Measurable f := measurable_parzenChar t z
  have hf_int : Integrable f P :=
    Integrable.mono' (integrable_const (1 : ℝ)) hf_meas.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simp [f, norm_parzenChar])
  have hfre_int : Integrable fre P := Complex.reCLM.integrable_comp hf_int
  have hfim_int : Integrable fim P := Complex.imCLM.integrable_comp hf_int
  have hre_avg : ⨍ x, fre x ∂P = (∫ x, f x ∂P).re := by
    rw [average_eq_integral, ← Complex.reCLM_apply]
    exact Complex.reCLM.integral_comp_comm hf_int
  have him_avg : ⨍ x, fim x ∂P = (∫ x, f x ∂P).im := by
    rw [average_eq_integral, ← Complex.imCLM_apply]
    exact Complex.imCLM.integral_comp_comm hf_int
  have hlim_re : Tendsto
      (fun n ↦ ∫ x, |birkhoffAverage ℝ T fre n x - (∫ y, f y ∂P).re| ∂P) atTop (𝓝 0) := by
    have h0 := hX.ergodic_shift.tendsto_integral_abs_birkhoffAverage_sub_average hfre_int
    dsimp only [P, T] at hre_avg ⊢
    rwa [hre_avg] at h0
  have hlim_im : Tendsto
      (fun n ↦ ∫ x, |birkhoffAverage ℝ T fim n x - (∫ y, f y ∂P).im| ∂P) atTop (𝓝 0) := by
    have h0 := hX.ergodic_shift.tendsto_integral_abs_birkhoffAverage_sub_average hfim_int
    dsimp only [P, T] at him_avg ⊢
    rwa [him_avg] at h0
  have hlim_path : Tendsto (fun n : ℕ ↦ ((n : ℝ) : ℂ)⁻¹ * ∑ τ ∈ Finset.range n,
      ∫ x, f x * star (f (T^[τ] x)) ∂P) atTop (𝓝 ((‖∫ x, f x ∂P‖ : ℂ) ^ 2)) := by
    have hconst : (‖∫ x, f x ∂P‖ : ℂ) ^ 2 = ∫ x, f x * star (∫ y, f y ∂P) ∂P := by
      rw [integral_mul_const, RCLike.star_def, Complex.mul_conj']
    rw [hconst]
    exact parzen_birkhoff_tendsto TauCeti.Probability.measurable_shift t z measurable_const
      (integrable_const _) hlim_re hlim_im
  dsimp only [f, P, T] at hlim_path
  rw [← integral_parzenChar_pathLaw hX_path t z]
  refine hlim_path.congr' (Eventually.of_forall fun n ↦ ?_)
  have hsum_eq : ∑ τ ∈ Finset.range n,
      ∫ x, parzenChar t z x * star (parzenChar t z ((TauCeti.Probability.shift ℝ)^[τ] x))
        ∂(TauCeti.Probability.pathLaw μ X) =
      ∑ τ ∈ Finset.range n, ∫ ω, Complex.exp
        (Complex.I * ∑ j : Fin K, (z j : ℂ) * (X (t j) ω - X (t j + τ) ω)) ∂μ :=
    Finset.sum_congr rfl fun τ _ ↦ integral_parzenChar_mul_star_shift_pathLaw hX_path t z τ
  rw [hsum_eq]

private lemma condExp_parzenChar_ae_eq_const {P : Measure (ℕ → ℝ)} [IsProbabilityMeasure P]
    {T : (ℕ → ℝ) → (ℕ → ℝ)} (hT : MeasurePreserving T P P)
    {K : ℕ} (t : Fin K → ℕ) (z : Fin K → ℝ)
    (hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) : ℂ)⁻¹ * ∑ τ ∈ Finset.range n,
        ∫ x, parzenChar t z x * star (parzenChar t z (T^[τ] x)) ∂P)
      atTop (𝓝 ((‖∫ x, parzenChar t z x ∂P‖ : ℂ) ^ 2))) :
    P[fun x ↦ (parzenChar t z x).re | MeasurableSpace.invariants T] =ᵐ[P]
        (fun _ ↦ (∫ x, parzenChar t z x ∂P).re) ∧
      P[fun x ↦ (parzenChar t z x).im | MeasurableSpace.invariants T] =ᵐ[P]
        (fun _ ↦ (∫ x, parzenChar t z x ∂P).im) := by
  let f : (ℕ → ℝ) → ℂ := parzenChar t z
  let fre : (ℕ → ℝ) → ℝ := fun x ↦ (f x).re
  let fim : (ℕ → ℝ) → ℝ := fun x ↦ (f x).im
  let gre : (ℕ → ℝ) → ℝ := P[fre | MeasurableSpace.invariants T]
  let gim : (ℕ → ℝ) → ℝ := P[fim | MeasurableSpace.invariants T]
  let F : (ℕ → ℝ) → ℂ := fun x ↦ (gre x : ℂ) + Complex.I * (gim x : ℂ)
  have hf_meas : Measurable f := measurable_parzenChar t z
  have hf_int : Integrable f P :=
    Integrable.mono' (integrable_const (1 : ℝ)) hf_meas.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simp [f, norm_parzenChar])
  have hfre_meas : Measurable fre := Complex.continuous_re.measurable.comp hf_meas
  have hfim_meas : Measurable fim := Complex.continuous_im.measurable.comp hf_meas
  have hfre_int : Integrable fre P := Complex.reCLM.integrable_comp hf_int
  have hfim_int : Integrable fim P := Complex.imCLM.integrable_comp hf_int
  have hgre_bdd : ∀ᵐ x ∂P, |gre x| ≤ 1 :=
    ae_bdd_abs_condExp_of_ae_bdd_abs (Eventually.of_forall fun x ↦ abs_re_parzenChar_le_one t z x)
  have hgim_bdd : ∀ᵐ x ∂P, |gim x| ≤ 1 :=
    ae_bdd_abs_condExp_of_ae_bdd_abs (Eventually.of_forall fun x ↦ abs_im_parzenChar_le_one t z x)
  have hgre_meas : Measurable gre :=
    (stronglyMeasurable_condExp.mono (MeasurableSpace.invariants_le T)).measurable
  have hgim_meas : Measurable gim :=
    (stronglyMeasurable_condExp.mono (MeasurableSpace.invariants_le T)).measurable
  have hF_meas : Measurable F :=
    (Complex.continuous_ofReal.measurable.comp hgre_meas).add
      (Measurable.const_mul (Complex.continuous_ofReal.measurable.comp hgim_meas) Complex.I)
  have hF_int : Integrable F P :=
    (Complex.ofRealCLM.integrable_comp integrable_condExp).add
      ((Complex.ofRealCLM.integrable_comp integrable_condExp).const_mul Complex.I)
  have hfF_int : Integrable (fun x ↦ f x * star (F x)) P := by
    refine Integrable.mono' hF_int.norm
      (hf_meas.mul (continuous_star.measurable.comp hF_meas)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, norm_parzenChar, one_mul, norm_star]
  have hlim_re : Tendsto (fun n ↦ ∫ x, |birkhoffAverage ℝ T fre n x - (F x).re| ∂P)
      atTop (𝓝 0) := by
    simpa [F] using tendsto_integral_abs_birkhoffAverage_sub_condExp_of_integrable hT hfre_int
  have hlim_im : Tendsto (fun n ↦ ∫ x, |birkhoffAverage ℝ T fim n x - (F x).im| ∂P)
      atTop (𝓝 0) := by
    simpa [F] using tendsto_integral_abs_birkhoffAverage_sub_condExp_of_integrable hT hfim_int
  have hlimF : Tendsto (fun n : ℕ ↦ ((n : ℝ) : ℂ)⁻¹ * ∑ τ ∈ Finset.range n,
      ∫ x, f x * star (f (T^[τ] x)) ∂P) atTop (𝓝 (∫ x, f x * star (F x) ∂P)) :=
    parzen_birkhoff_tendsto hT.measurable t z hF_meas hF_int hlim_re hlim_im
  have hinner_eq : ∫ x, f x * star (F x) ∂P = (‖∫ x, f x ∂P‖ : ℂ) ^ 2 :=
    tendsto_nhds_unique hlimF hlim
  have hre_eq : (∫ x, f x * star (F x) ∂P).re = ‖∫ x, f x ∂P‖ ^ 2 := by
    have h := congrArg Complex.re hinner_eq
    simpa [← Complex.ofReal_pow] using h
  have hfre_gre_int : Integrable (fun x ↦ fre x * gre x) P :=
    Integrable.mono' (integrable_const (1 : ℝ))
      (hfre_meas.mul hgre_meas).aestronglyMeasurable
      (by filter_upwards [hgre_bdd] with x hx
          simpa only [fre, f, Real.norm_eq_abs, abs_mul] using
            (mul_le_mul (abs_re_parzenChar_le_one t z x) hx (abs_nonneg _) zero_le_one).trans_eq
              (mul_one 1))
  have hfim_gim_int : Integrable (fun x ↦ fim x * gim x) P :=
    Integrable.mono' (integrable_const (1 : ℝ))
      (hfim_meas.mul hgim_meas).aestronglyMeasurable
      (by filter_upwards [hgim_bdd] with x hx
          simpa only [fim, f, Real.norm_eq_abs, abs_mul] using
            (mul_le_mul (abs_im_parzenChar_le_one t z x) hx (abs_nonneg _) zero_le_one).trans_eq
              (mul_one 1))
  have hgre_sq_int : Integrable (fun x ↦ (gre x) ^ 2) P :=
    Integrable.mono' (integrable_const (1 : ℝ))
      (hgre_meas.pow_const 2).aestronglyMeasurable
      (by filter_upwards [hgre_bdd] with x hx
          rw [Real.norm_eq_abs, abs_pow]
          nlinarith [abs_nonneg (gre x)])
  have hgim_sq_int : Integrable (fun x ↦ (gim x) ^ 2) P :=
    Integrable.mono' (integrable_const (1 : ℝ))
      (hgim_meas.pow_const 2).aestronglyMeasurable
      (by filter_upwards [hgim_bdd] with x hx
          rw [Real.norm_eq_abs, abs_pow]
          nlinarith [abs_nonneg (gim x)])
  have hpull_re : ∫ x, fre x * gre x ∂P = ∫ x, (gre x) ^ 2 ∂P := by
    calc
      ∫ x, fre x * gre x ∂P
          = ∫ x, P[fre * gre | MeasurableSpace.invariants T] x ∂P :=
            (integral_condExp (MeasurableSpace.invariants_le T)).symm
      _ = ∫ x, (gre * gre) x ∂P :=
          integral_congr_ae (condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp
            hfre_gre_int hfre_int)
      _ = ∫ x, (gre x) ^ 2 ∂P := by simp [sq]
  have hpull_im : ∫ x, fim x * gim x ∂P = ∫ x, (gim x) ^ 2 ∂P := by
    calc
      ∫ x, fim x * gim x ∂P
          = ∫ x, P[fim * gim | MeasurableSpace.invariants T] x ∂P :=
            (integral_condExp (MeasurableSpace.invariants_le T)).symm
      _ = ∫ x, (gim * gim) x ∂P :=
          integral_congr_ae (condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp
            hfim_gim_int hfim_int)
      _ = ∫ x, (gim x) ^ 2 ∂P := by simp [sq]
  have hre_calc : (∫ x, f x * star (F x) ∂P).re =
      ∫ x, ((gre x) ^ 2 + (gim x) ^ 2) ∂P := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hfF_int]
    have hpt : (fun x ↦ Complex.reCLM (f x * star (F x))) =
        fun x ↦ fre x * gre x + fim x * gim x := by
      ext x; simp [F, fre, fim, f]
    rw [hpt, integral_add hfre_gre_int hfim_gim_int, hpull_re, hpull_im,
      ← integral_add hgre_sq_int hgim_sq_int]
  set cre : ℝ := (∫ x, f x ∂P).re
  set cim : ℝ := (∫ x, f x ∂P).im
  have hgre_mean : ∫ x, gre x ∂P = cre := by
    rw [integral_condExp (MeasurableSpace.invariants_le T)]
    simpa only [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hf_int
  have hgim_mean : ∫ x, gim x ∂P = cim := by
    rw [integral_condExp (MeasurableSpace.invariants_le T)]
    simpa only [Complex.imCLM_apply] using Complex.imCLM.integral_comp_comm hf_int
  have hnorm_c : ‖∫ x, f x ∂P‖ ^ 2 = cre ^ 2 + cim ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hvar_zero : ∫ x, ((gre x - cre) ^ 2 + (gim x - cim) ^ 2) ∂P = 0 := by
    have hexp : (fun x ↦ (gre x - cre) ^ 2 + (gim x - cim) ^ 2) =
        fun x ↦ ((gre x) ^ 2 + (gim x) ^ 2) - (2 * cre * gre x + 2 * cim * gim x) +
          (cre ^ 2 + cim ^ 2) := by
      ext x; ring
    have hint1 : Integrable (fun x ↦ (gre x) ^ 2 + (gim x) ^ 2) P := hgre_sq_int.add hgim_sq_int
    have hint2 : Integrable (fun x ↦ 2 * cre * gre x + 2 * cim * gim x) P :=
      (integrable_condExp.const_mul _).add (integrable_condExp.const_mul _)
    rw [hexp,
      integral_add (f := fun x ↦ (gre x) ^ 2 + (gim x) ^ 2 - (2 * cre * gre x + 2 * cim * gim x))
        (g := fun _ ↦ cre ^ 2 + cim ^ 2) (hint1.sub hint2) (integrable_const _),
      integral_sub (f := fun x ↦ (gre x) ^ 2 + (gim x) ^ 2)
        (g := fun x ↦ 2 * cre * gre x + 2 * cim * gim x) hint1 hint2,
      integral_add (f := fun x ↦ 2 * cre * gre x) (g := fun x ↦ 2 * cim * gim x)
        (integrable_condExp.const_mul _) (integrable_condExp.const_mul _),
      integral_const_mul, integral_const_mul, hgre_mean, hgim_mean, ← hre_calc, hre_eq, hnorm_c]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  have hint_var : Integrable (fun x ↦ (gre x - cre) ^ 2 + (gim x - cim) ^ 2) P := by
    have hexp : (fun x ↦ (gre x - cre) ^ 2 + (gim x - cim) ^ 2) =
        fun x ↦ ((gre x) ^ 2 + (gim x) ^ 2) - (2 * cre * gre x + 2 * cim * gim x) +
          (cre ^ 2 + cim ^ 2) := by
      ext x; ring
    rw [hexp]
    exact ((hgre_sq_int.add hgim_sq_int).sub
      ((integrable_condExp.const_mul _).add (integrable_condExp.const_mul _))).add
      (integrable_const _)
  have hae_zero : (fun x ↦ (gre x - cre) ^ 2 + (gim x - cim) ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ by positivity) hint_var).mp hvar_zero
  constructor
  · filter_upwards [hae_zero] with x hx
    simp only [Pi.zero_apply] at hx
    have hsq : (gre x - cre) ^ 2 = 0 := by
      linarith [sq_nonneg (gre x - cre), sq_nonneg (gim x - cim)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · filter_upwards [hae_zero] with x hx
    simp only [Pi.zero_apply] at hx
    have hsq : (gim x - cim) ^ 2 = 0 := by
      linarith [sq_nonneg (gre x - cre), sq_nonneg (gim x - cim)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private lemma setIntegral_parzenChar_invariants {P : Measure (ℕ → ℝ)} [IsProbabilityMeasure P]
    {T : (ℕ → ℝ) → (ℕ → ℝ)} (hT : MeasurePreserving T P P)
    {K : ℕ} (t : Fin K → ℕ) (z : Fin K → ℝ)
    (hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) : ℂ)⁻¹ * ∑ τ ∈ Finset.range n,
        ∫ x, parzenChar t z x * star (parzenChar t z (T^[τ] x)) ∂P)
      atTop (𝓝 ((‖∫ x, parzenChar t z x ∂P‖ : ℂ) ^ 2)))
    {E : Set (ℕ → ℝ)} (hE : MeasurableSet E) (hTE : T ⁻¹' E = E) :
    ∫ x in E, parzenChar t z x ∂P = (P.real E : ℂ) * ∫ x, parzenChar t z x ∂P := by
  let f : (ℕ → ℝ) → ℂ := parzenChar t z
  have hf_meas : Measurable f := measurable_parzenChar t z
  have hf_int : Integrable f P :=
    Integrable.mono' (integrable_const (1 : ℝ)) hf_meas.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simp [f, norm_parzenChar])
  have hfre_int : Integrable (fun x ↦ (f x).re) P := Complex.reCLM.integrable_comp hf_int
  have hfim_int : Integrable (fun x ↦ (f x).im) P := Complex.imCLM.integrable_comp hf_int
  have hE_inv : MeasurableSet[MeasurableSpace.invariants T] E :=
    MeasurableSpace.measurableSet_invariants.mpr ⟨hE, hTE⟩
  obtain ⟨hgre, hgim⟩ := condExp_parzenChar_ae_eq_const hT t z hlim
  have hre_set : (∫ x in E, f x ∂P).re = P.real E * (∫ x, f x ∂P).re := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hf_int.integrableOn]
    calc
      ∫ x in E, (f x).re ∂P
          = ∫ x in E, P[fun y ↦ (f y).re | MeasurableSpace.invariants T] x ∂P :=
            (setIntegral_condExp (MeasurableSpace.invariants_le T) hfre_int hE_inv).symm
      _ = ∫ _x in E, (∫ y, f y ∂P).re ∂P :=
          setIntegral_congr_ae hE (hgre.mono fun _ hx _ ↦ hx)
      _ = P.real E * (∫ y, f y ∂P).re := by rw [setIntegral_const, smul_eq_mul]
  have him_set : (∫ x in E, f x ∂P).im = P.real E * (∫ x, f x ∂P).im := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hf_int.integrableOn]
    calc
      ∫ x in E, (f x).im ∂P
          = ∫ x in E, P[fun y ↦ (f y).im | MeasurableSpace.invariants T] x ∂P :=
            (setIntegral_condExp (MeasurableSpace.invariants_le T) hfim_int hE_inv).symm
      _ = ∫ _x in E, (∫ y, f y ∂P).im ∂P :=
          setIntegral_congr_ae hE (hgim.mono fun _ hx _ ↦ hx)
      _ = P.real E * (∫ y, f y ∂P).im := by rw [setIntegral_const, smul_eq_mul]
  apply Complex.ext
  · simpa [Complex.mul_re] using hre_set
  · simpa [Complex.mul_im] using him_set

private lemma ergodic_of_parzen_range {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : IsStationaryProcess X μ)
    (hpar : ∀ (K : ℕ) (t : Fin K → ℕ) (z : Fin K → ℝ),
      Tendsto (fun n : ℕ ↦ ((n : ℝ) : ℂ)⁻¹ * ∑ τ ∈ Finset.range n,
        ∫ ω, Complex.exp (Complex.I * ∑ j : Fin K, (z j : ℂ) * (X (t j) ω - X (t j + τ) ω)) ∂μ)
        atTop (𝓝 ((‖∫ ω, Complex.exp (Complex.I *
          ∑ j : Fin K, (z j : ℂ) * X (t j) ω) ∂μ‖ : ℂ) ^ 2))) :
    IsErgodicProcess X μ := by
  refine ⟨hX.aemeasurable, ?_⟩
  let P : Measure (ℕ → ℝ) := TauCeti.Probability.pathLaw μ X
  let T : (ℕ → ℝ) → (ℕ → ℝ) := TauCeti.Probability.shift ℝ
  have hX_path : AEMeasurable (fun ω n ↦ X n ω) μ := hX.aemeasurable_path
  have : IsProbabilityMeasure P := by
    dsimp only [P]
    rw [TauCeti.Probability.pathLaw_def]
    infer_instance
  have hT : MeasurePreserving T P P := hX.measurePreserving_shift
  refine Ergodic.of_preimage_eq hT fun E hE hTE ↦ ?_
  have hprefix : ∀ N : ℕ,
      (P.restrict E).map (TauCeti.Probability.prefixProj ℝ N) =
        (ENNReal.ofReal (P.real E) • P).map (TauCeti.Probability.prefixProj ℝ N) := by
    intro N
    have : IsFiniteMeasure (ENNReal.ofReal (P.real E) • P) := ⟨by simp⟩
    refine (MeasurableEquiv.toLp 2 (Fin N → ℝ)).map_measurableEquiv_injective ?_
    refine Measure.ext_of_charFun (funext fun z ↦ ?_)
    have hπ : Measurable (TauCeti.Probability.prefixProj ℝ N) :=
      TauCeti.Probability.measurable_prefixProj N
    have htoLp : Measurable (MeasurableEquiv.toLp 2 (Fin N → ℝ)) :=
      (MeasurableEquiv.toLp 2 (Fin N → ℝ)).measurable
    have hchar_meas : Measurable (fun y : PiLp 2 (fun _ : Fin N ↦ ℝ) ↦
        Complex.exp ((inner ℝ y z : ℂ) * Complex.I)) :=
      (by fun_prop : Continuous fun y : PiLp 2 (fun _ : Fin N ↦ ℝ) ↦
        Complex.exp ((inner ℝ y z : ℂ) * Complex.I)).measurable
    have hid_map : ∀ ρ : Measure (ℕ → ℝ),
        charFun ((ρ.map (TauCeti.Probability.prefixProj ℝ N)).map
            (MeasurableEquiv.toLp 2 (Fin N → ℝ))) z =
          ∫ x, parzenChar (fun j : Fin N ↦ j.val) (fun j : Fin N ↦ z j) x ∂ρ := fun ρ ↦ by
      rw [Measure.map_map htoLp hπ, charFun_apply, integral_map (htoLp.comp hπ).aemeasurable
        hchar_meas.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [Function.comp_apply, MeasurableEquiv.coe_toLp, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, TauCeti.Probability.prefixProj_apply, parzenChar]
      push_cast
      congr 1
      rw [mul_comm _ Complex.I]
    rw [hid_map (P.restrict E), hid_map (ENNReal.ofReal (P.real E) • P)]
    have hpar_N := hpar N (fun j : Fin N ↦ j.val) (fun j : Fin N ↦ z j)
    have hpar_P : Tendsto (fun n : ℕ ↦ ((n : ℝ) : ℂ)⁻¹ * ∑ τ ∈ Finset.range n,
        ∫ x, parzenChar (fun j : Fin N ↦ j.val) (fun j : Fin N ↦ z j) x *
          star (parzenChar (fun j : Fin N ↦ j.val) (fun j : Fin N ↦ z j) (T^[τ] x)) ∂P)
        atTop (𝓝 ((‖∫ x,
          parzenChar (fun j : Fin N ↦ j.val) (fun j : Fin N ↦ z j) x ∂P‖ : ℂ) ^ 2)) := by
      rw [integral_parzenChar_pathLaw hX_path _ _]
      refine hpar_N.congr fun n ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      exact (integral_parzenChar_mul_star_shift_pathLaw hX_path _ _ τ).symm
    have hset := setIntegral_parzenChar_invariants hT (fun j : Fin N ↦ j.val)
      (fun j : Fin N ↦ z j) hpar_P hE hTE
    rw [hset, integral_smul_measure, ENNReal.toReal_ofReal measureReal_nonneg, Complex.real_smul]
  have hmeas_eq : P.restrict E = ENNReal.ofReal (P.real E) • P :=
    TauCeti.Probability.measure_eq_of_prefixProj_map_eq hprefix
  have hsq : P.real E = P.real E * P.real E := by
    have heval := congrArg (fun ρ : Measure (ℕ → ℝ) ↦ (ρ E).toReal) hmeas_eq
    simpa [Measure.restrict_apply hE, Set.inter_self, smul_apply, smul_eq_mul,
      measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal measureReal_nonneg] using heval
  have h01 : P.real E = 0 ∨ P.real E = 1 := by
    have hfac : P.real E * (P.real E - 1) = 0 := by linarith
    exact (mul_eq_zero.mp hfac).imp id sub_eq_zero.mp
  rcases h01 with h0 | h1
  · have hE0 : P E = 0 := by
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
      exact h0.resolve_right (measure_ne_top P E)
    dsimp only [P] at hE0
    exact eventuallyEmptyOrUniv_iff.mpr (Or.inr (ae_iff.mpr (by simpa using hE0)))
  · have hEc_real : P.real Eᶜ = 0 := by
      rw [measureReal_compl hE, probReal_univ, h1, sub_self]
    have hEc0 : P Eᶜ = 0 := by
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hEc_real
      exact hEc_real.resolve_right (measure_ne_top P Eᶜ)
    dsimp only [P] at hEc0
    exact eventuallyEmptyOrUniv_iff.mpr (Or.inl (ae_iff.mpr hEc0))

/-- **Parzen's characteristic-function criterion for ergodicity (`range n` form).** A discrete-time
strictly stationary real-valued process `X : ℕ → Ω → ℝ` on a probability space `(Ω, μ)` is ergodic
if and only if for every `K : ℕ`, `t : Fin K → ℕ`, and `z : Fin K → ℝ`,
`n⁻¹ * ∑ τ < n, ∫ ω, exp (I * ∑ j, z j * (X (t j) ω - X (t j + τ) ω)) ∂μ` converges to
`‖∫ ω, exp (I * ∑ j, z j * X (t j) ω) ∂μ‖ ^ 2`. -/
theorem isErgodicProcess_iff_parzen_range {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : IsStationaryProcess X μ) :
    IsErgodicProcess X μ ↔
      ∀ (K : ℕ) (t : Fin K → ℕ) (z : Fin K → ℝ),
        Tendsto (fun n : ℕ ↦ ((n : ℝ) : ℂ)⁻¹ * ∑ τ ∈ Finset.range n,
          ∫ ω, Complex.exp (Complex.I * ∑ j : Fin K,
            (z j : ℂ) * (X (t j) ω - X (t j + τ) ω)) ∂μ)
          atTop (𝓝 ((‖∫ ω, Complex.exp (Complex.I * ∑ j : Fin K,
            (z j : ℂ) * X (t j) ω) ∂μ‖ : ℂ) ^ 2)) :=
  ⟨fun h K t z ↦ parzen_tendsto_of_ergodic h K t z, ergodic_of_parzen_range hX⟩

/-- **Parzen's characteristic-function criterion for ergodicity.** A discrete-time strictly
stationary real-valued process `X : ℕ → Ω → ℝ` on a probability space `(Ω, μ)` is ergodic if and
only if for every `K : ℕ`, `t : Fin K → ℕ`, and `z : Fin K → ℝ`, the Cesàro averages
`(n + 1)⁻¹ * ∑ τ ≤ n, ∫ ω, exp (I * ∑ j, z j * (X (t j) ω - X (t j + τ) ω)) ∂μ` converge to
`‖∫ ω, exp (I * ∑ j, z j * X (t j) ω) ∂μ‖ ^ 2`. -/
theorem isErgodicProcess_iff_parzen {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : IsStationaryProcess X μ) :
    IsErgodicProcess X μ ↔
      ∀ (K : ℕ) (t : Fin K → ℕ) (z : Fin K → ℝ),
        Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) : ℂ)⁻¹ * ∑ τ ∈ Finset.range (n + 1),
          ∫ ω, Complex.exp (Complex.I * ∑ j : Fin K,
            (z j : ℂ) * (X (t j) ω - X (t j + τ) ω)) ∂μ)
          atTop (𝓝 ((‖∫ ω, Complex.exp (Complex.I * ∑ j : Fin K,
            (z j : ℂ) * X (t j) ω) ∂μ‖ : ℂ) ^ 2)) := by
  rw [isErgodicProcess_iff_parzen_range hX]
  refine forall₃_congr fun K t z ↦ ?_
  have hcast : ∀ n : ℕ, (((n + 1 : ℕ) : ℝ) : ℂ) = ((n + 1 : ℝ) : ℂ) := fun n ↦ by push_cast; rfl
  simpa only [hcast] using (tendsto_add_atTop_iff_nat (k := 1) (f := fun n : ℕ ↦
    ((n : ℝ) : ℂ)⁻¹ * ∑ τ ∈ Finset.range n,
      ∫ ω, Complex.exp (Complex.I * ∑ j : Fin K,
        (z j : ℂ) * (X (t j) ω - X (t j + τ) ω)) ∂μ)
    (l := 𝓝 ((‖∫ ω, Complex.exp (Complex.I * ∑ j : Fin K,
      (z j : ℂ) * X (t j) ω) ∂μ‖ : ℂ) ^ 2))).symm

/-- **Shifted-time form of Parzen's characteristic-function criterion.** For a strictly stationary
process `X : ℕ → Ω → ℝ` on `(Ω, μ)`, ergodicity is equivalent to Parzen's characteristic-function
limit holding simultaneously for all time-shifted index tuples `j ↦ t j + h` (`h : ℕ`). -/
theorem isErgodicProcess_iff_parzen_shift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : IsStationaryProcess X μ) :
    IsErgodicProcess X μ ↔
      ∀ (K : ℕ) (t : Fin K → ℕ) (z : Fin K → ℝ) (h : ℕ),
        Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) : ℂ)⁻¹ * ∑ τ ∈ Finset.range (n + 1),
          ∫ ω, Complex.exp (Complex.I * ∑ j : Fin K,
            (z j : ℂ) * (X (t j + h) ω - X (t j + h + τ) ω)) ∂μ)
          atTop (𝓝 ((‖∫ ω, Complex.exp (Complex.I * ∑ j : Fin K,
            (z j : ℂ) * X (t j + h) ω) ∂μ‖ : ℂ) ^ 2)) := by
  rw [isErgodicProcess_iff_parzen hX]
  refine ⟨fun hpar K t z h ↦ hpar K (fun j ↦ t j + h) z, fun hpar K t z ↦ ?_⟩
  simpa only [Nat.add_zero] using hpar K t z 0

end ParzenCriterion

section StationaryGaussianErgodicity

namespace IsStationaryCenteredGaussianSeq

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ}

private lemma hasGaussianLaw_linear (h : IsStationaryCenteredGaussianSeq X P r)
    {k : ℕ} (idx : Fin k → ℕ) (c : Fin k → ℝ) :
    HasGaussianLaw (fun ω ↦ ∑ i : Fin k, c i * X (idx i) ω) P := by
  let L : (Fin k → ℝ) →L[ℝ] ℝ := ∑ i : Fin k, (c i) • ContinuousLinearMap.proj i
  have hcomp : (L ∘ fun ω (i : Fin k) ↦ X (idx i) ω) = fun ω ↦ ∑ i : Fin k, c i * X (idx i) ω := by
    ext ω
    simp [L, smul_eq_mul]
  exact hcomp ▸ (h.hasGaussianLaw_fin idx).map L

private lemma integral_linear_eq_zero (h : IsStationaryCenteredGaussianSeq X P r)
    {k : ℕ} (idx : Fin k → ℕ) (c : Fin k → ℝ) :
    ∫ ω, ∑ i : Fin k, c i * X (idx i) ω ∂P = 0 := by
  have hint : ∀ i : Fin k, Integrable (fun ω ↦ c i * X (idx i) ω) P := fun i ↦
    (h.hasGaussianLaw_eval (idx i)).integrable.const_mul (c i)
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_const_mul, h.integral_eq_zero (idx i), mul_zero]

private lemma integral_sq_linear (h : IsStationaryCenteredGaussianSeq X P r)
    {k : ℕ} (idx : Fin k → ℕ) (c : Fin k → ℝ) :
    ∫ ω, (∑ i : Fin k, c i * X (idx i) ω) ^ 2 ∂P =
      ∑ i : Fin k, ∑ j : Fin k, c i * c j * r (Int.natAbs ((idx i : ℤ) - idx j)) := by
  have hint : ∀ i j : Fin k, Integrable (fun ω ↦ (c i * X (idx i) ω) * (c j * X (idx j) ω)) P :=
    fun i j ↦
      ((h.hasGaussianLaw_eval (idx i)).memLp_two.const_mul (c i)).integrable_mul
        ((h.hasGaussianLaw_eval (idx j)).memLp_two.const_mul (c j))
  have hexp : ∀ ω, (∑ i : Fin k, c i * X (idx i) ω) ^ 2 =
      ∑ i : Fin k, ∑ j : Fin k, (c i * X (idx i) ω) * (c j * X (idx j) ω) := fun ω ↦ by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum ..
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul : (fun ω ↦ (c i * X (idx i) ω) * (c j * X (idx j) ω)) =
      fun ω ↦ (c i * c j) * (X (idx i) ω * X (idx j) ω) := by
    ext ω; ring
  rw [hmul, integral_const_mul, h.integral_mul_eq (idx i) (idx j)]

private lemma integral_cexp_linear (h : IsStationaryCenteredGaussianSeq X P r)
    {k : ℕ} (idx : Fin k → ℕ) (c : Fin k → ℝ) :
    ∫ ω, Complex.exp (Complex.I * ∑ i : Fin k, (c i : ℂ) * X (idx i) ω) ∂P =
      Complex.exp (-((∑ i : Fin k, ∑ j : Fin k,
        c i * c j * r (Int.natAbs ((idx i : ℤ) - idx j)) : ℝ) : ℂ) / 2) := by
  let Y : Ω → ℝ := fun ω ↦ ∑ i : Fin k, c i * X (idx i) ω
  have hY : HasGaussianLaw Y P := h.hasGaussianLaw_linear idx c
  have hY_mean : ∫ ω, Y ω ∂P = 0 := h.integral_linear_eq_zero idx c
  have hY_var : Var[Y; P] =
      ∑ i : Fin k, ∑ j : Fin k, c i * c j * r (Int.natAbs ((idx i : ℤ) - idx j)) := by
    rw [variance_of_integral_eq_zero hY.aemeasurable hY_mean, h.integral_sq_linear idx c]
  have hcf := hY.charFun_map_eq (1 : ℝ)
  have hcf_lhs : charFun (P.map Y) (1 : ℝ) =
      ∫ ω, Complex.exp (Complex.I * ∑ i : Fin k, (c i : ℂ) * X (idx i) ω) ∂P := by
    have hcont : Continuous (fun y : ℝ ↦ Complex.exp ((y : ℂ) * Complex.I)) := by fun_prop
    simp only [charFun_apply, RCLike.inner_apply, conj_trivial, one_mul]
    rw [integral_map hY.aemeasurable hcont.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp only [Y, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [mul_comm Complex.I]
  have hcf_rhs : Complex.exp (((P[fun ω ↦ ⟪(1 : ℝ), Y ω⟫] : ℝ) : ℂ) * Complex.I -
      ((Var[fun ω ↦ ⟪(1 : ℝ), Y ω⟫; P] : ℝ) : ℂ) / 2) =
      Complex.exp (-((∑ i : Fin k, ∑ j : Fin k,
        c i * c j * r (Int.natAbs ((idx i : ℤ) - idx j)) : ℝ) : ℂ) / 2) := by
    have hproj : (fun ω ↦ ⟪(1 : ℝ), Y ω⟫) = Y := by ext ω; simp
    rw [hproj, hY_mean, hY_var]
    simp [neg_div]
  exact hcf_lhs.symm.trans (hcf.trans hcf_rhs)

/-- Every stationary centered unit-variance Gaussian sequence is a strictly stationary stochastic
process. -/
theorem isStationaryProcess (h : IsStationaryCenteredGaussianSeq X P r) :
    IsStationaryProcess X P := by
  have := h.isProbabilityMeasure
  have hX_ae : ∀ n, AEMeasurable (X n) P := fun n ↦ (h.hasGaussianLaw_eval n).aemeasurable
  refine (isStationaryProcess_iff_forall_blockLaw_eq_prefixLaw hX_ae).mpr fun n m ↦ ?_
  refine (MeasurableEquiv.toLp 2 (Fin n → ℝ)).map_measurableEquiv_injective ?_
  refine Measure.ext_of_charFun (funext fun z ↦ ?_)
  have hchar_block : ∀ idx : Fin n → ℕ,
      charFun ((TauCeti.Probability.blockLaw P X idx).map
          (MeasurableEquiv.toLp 2 (Fin n → ℝ))) z =
        Complex.exp (-((∑ i : Fin n, ∑ j : Fin n,
          z i * z j * r (Int.natAbs ((idx i : ℤ) - idx j)) : ℝ) : ℂ) / 2) := fun idx ↦ by
    have hmap : AEMeasurable (fun ω i ↦ X (idx i) ω) P :=
      AEMeasurable.of_eval fun i ↦ hX_ae (idx i)
    have htoLp : Measurable (MeasurableEquiv.toLp 2 (Fin n → ℝ)) :=
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable
    have hchar_meas : Measurable (fun y : PiLp 2 (fun _ : Fin n ↦ ℝ) ↦
        Complex.exp ((inner ℝ y z : ℂ) * Complex.I)) :=
      (by fun_prop : Continuous fun y : PiLp 2 (fun _ : Fin n ↦ ℝ) ↦
        Complex.exp ((inner ℝ y z : ℂ) * Complex.I)).measurable
    rw [TauCeti.Probability.blockLaw_def,
      AEMeasurable.map_map_of_aemeasurable htoLp.aemeasurable hmap, charFun_apply,
      integral_map (htoLp.aemeasurable.comp_aemeasurable hmap) hchar_meas.aestronglyMeasurable]
    have hint : ∫ ω, Complex.exp ((⟪(MeasurableEquiv.toLp 2 (Fin n → ℝ))
          (fun i ↦ X (idx i) ω), z⟫ : ℝ) * Complex.I) ∂P =
        ∫ ω, Complex.exp (Complex.I * ∑ i : Fin n, (z i : ℂ) * X (idx i) ω) ∂P := by
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      simp only [MeasurableEquiv.coe_toLp, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      push_cast
      congr 1
      rw [mul_comm _ Complex.I]
    dsimp only [Function.comp_apply]
    rw [hint, h.integral_cexp_linear idx fun i ↦ z i]
  rw [TauCeti.Probability.prefixLaw_def, hchar_block, hchar_block]
  refine congrArg (fun s : ℝ ↦ Complex.exp (-(s : ℂ) / 2)) ?_
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : Int.natAbs (((m + i.val : ℕ) : ℤ) - (m + j.val : ℕ)) =
      Int.natAbs ((i.val : ℤ) - j.val) := by
    congr 1; push_cast; ring
  rw [hij]

private lemma abs_exp_sub_one_le {M x : ℝ} (hx : |x| ≤ M) :
    |Real.exp x - 1| ≤ Real.exp M * |x| := by
  have hle : ∀ t ∈ Icc (-M) M, ‖deriv Real.exp t‖ ≤ Real.exp M := fun t ht ↦ by
    rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_pos t).le]
    exact Real.exp_le_exp.mpr ht.2
  have hM : 0 ≤ M := (abs_nonneg x).trans hx
  have hx_mem : x ∈ Icc (-M) M := abs_le.mp hx
  have h0_mem : (0 : ℝ) ∈ Icc (-M) M := ⟨neg_nonpos.mpr hM, hM⟩
  simpa only [Real.exp_zero, Real.norm_eq_abs, sub_zero] using
    (convex_Icc (-M) M).norm_image_sub_le_of_norm_deriv_le
      (fun _ _ ↦ Real.differentiableAt_exp) hle h0_mem hx_mem

private lemma tendsto_cesaro_shifted_abs (h : IsStationaryCenteredGaussianSeq X P r)
    (hr : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ τ ∈ Finset.range n, |r τ|) atTop (𝓝 0))
    (a b : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ τ ∈ Finset.range n,
      |r (Int.natAbs ((a : ℤ) - (b + τ)))|) atTop (𝓝 0) := by
  let f : ℕ → ℝ := fun n ↦ (a : ℝ) / n + ((n + b : ℝ) / n) *
    (((n + b : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + b), |r k|)
  have hf_lim : Tendsto f atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (a : ℝ) / n) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (a : ℝ))).div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ ↦ (n + b : ℝ) / n) atTop (𝓝 1) := by
      have hquot : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (b : ℝ) / n) atTop (𝓝 1) := by
        simpa only [add_zero] using tendsto_const_nhds.add
          ((tendsto_const_nhds (x := (b : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      refine hquot.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      field_simp [hn_pos.ne']
    have h3 : Tendsto (fun n : ℕ ↦ (((n + b : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + b), |r k|))
        atTop (𝓝 0) :=
      hr.comp (tendsto_add_atTop_nat b)
    simpa only [add_zero, mul_zero] using h1.add (h2.mul h3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf_lim
    (Eventually.of_forall fun n ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop (max 1 a)] with n hn
  have hn1 : 1 ≤ n := (le_max_left 1 a).trans hn
  have hna : a ≤ n := (le_max_right 1 a).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  rw [← Finset.sum_range_add_sum_Ico _ hna]
  have hhead : ∑ τ ∈ Finset.range a, |r (Int.natAbs ((a : ℤ) - (b + τ)))| ≤ (a : ℝ) :=
    (Finset.sum_le_sum fun τ _ ↦ h.abs_r_le_one _).trans_eq (by simp)
  have htail : ∑ τ ∈ Finset.Ico a n, |r (Int.natAbs ((a : ℤ) - (b + τ)))| ≤
      ∑ k ∈ Finset.range (n + b), |r k| := by
    have hsub : ∑ τ ∈ Finset.Ico a n, |r (Int.natAbs ((a : ℤ) - (b + τ)))| =
        ∑ τ ∈ Finset.Ico a n, |r (b + τ - a)| := by
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      have hτa : a ≤ τ := (Finset.mem_Ico.mp hτ).1
      rw [show (a : ℤ) - (b + τ) = -((b + τ - a : ℕ) : ℤ) by omega, Int.natAbs_neg,
        Int.natAbs_natCast]
    rw [hsub, ← Finset.sum_image (f := fun k ↦ |r k|) (g := fun τ ↦ b + τ - a)
      (fun τ₁ h₁ τ₂ h₂ heq ↦ by
        have := (Finset.mem_Ico.mp h₁).1
        have := (Finset.mem_Ico.mp h₂).1
        dsimp only at heq
        omega)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun _ _ _ ↦ abs_nonneg _)
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hk
    have := (Finset.mem_Ico.mp hτ).2
    exact Finset.mem_range.mpr (by omega)
  have hsum_le : ∑ τ ∈ Finset.range a, |r (Int.natAbs ((a : ℤ) - (b + τ)))| +
      ∑ τ ∈ Finset.Ico a n, |r (Int.natAbs ((a : ℤ) - (b + τ)))| ≤
      (a : ℝ) + ∑ k ∈ Finset.range (n + b), |r k| := add_le_add hhead htail
  calc
    (n : ℝ)⁻¹ * (∑ τ ∈ Finset.range a, |r (Int.natAbs ((a : ℤ) - (b + τ)))| +
        ∑ τ ∈ Finset.Ico a n, |r (Int.natAbs ((a : ℤ) - (b + τ)))|)
        ≤ (n : ℝ)⁻¹ * ((a : ℝ) + ∑ k ∈ Finset.range (n + b), |r k|) := by gcongr
    _ = f n := by
        dsimp only [f]
        have hnb : ((n + b : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hn_pos.ne', hnb]

/-- **Maruyama–Itô ergodicity criterion (Cesàro form).** A stationary centered unit-variance
Gaussian sequence `X : ℕ → Ω → ℝ` with autocovariance `r : ℕ → ℝ` is ergodic whenever
`n⁻¹ * ∑ τ < n, |r τ| → 0` as `n → ∞`. -/
theorem isErgodicProcess_of_cesaro_abs_tendsto_zero
    (h : IsStationaryCenteredGaussianSeq X P r)
    (hr : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ τ ∈ Finset.range n, |r τ|) atTop (𝓝 0)) :
    IsErgodicProcess X P := by
  have := h.isProbabilityMeasure
  have hstat : IsStationaryProcess X P := h.isStationaryProcess
  refine (isErgodicProcess_iff_parzen_range hstat).mpr fun K t z ↦ ?_
  let v₀ : ℝ := ∑ i : Fin K, ∑ j : Fin K, z i * z j * r (Int.natAbs ((t i : ℤ) - t j))
  let c : ℕ → ℝ := fun τ ↦
    ∑ i : Fin K, ∑ j : Fin K, z i * z j * r (Int.natAbs ((t i : ℤ) - (t j + τ)))
  have hv₀_eq : ∫ ω, Complex.exp (Complex.I * ∑ j : Fin K, (z j : ℂ) * X (t j) ω) ∂P =
      ((Real.exp (-v₀ / 2) : ℝ) : ℂ) := by
    rw [h.integral_cexp_linear t z]
    change Complex.exp (-(v₀ : ℂ) / 2) = ((Real.exp (-v₀ / 2) : ℝ) : ℂ)
    rw [show (-(v₀ : ℂ) / 2) = ((-v₀ / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
  have h_rhs : (‖∫ ω, Complex.exp (Complex.I * ∑ j : Fin K, (z j : ℂ) * X (t j) ω) ∂P‖ : ℂ) ^ 2 =
      ((Real.exp (-v₀) : ℝ) : ℂ) := by
    rw [hv₀_eq, Complex.norm_of_nonneg (Real.exp_pos _).le, ← Complex.ofReal_pow, sq,
      ← Real.exp_add]
    congr 2; ring
  have h_lhs : ∀ τ : ℕ, ∫ ω, Complex.exp (Complex.I * ∑ j : Fin K,
      (z j : ℂ) * (X (t j) ω - X (t j + τ) ω)) ∂P =
      ((Real.exp (-v₀) * Real.exp (c τ) : ℝ) : ℂ) := fun τ ↦ by
    let idx : Fin (K + K) → ℕ := Fin.addCases t (fun j ↦ t j + τ)
    let coef : Fin (K + K) → ℝ := Fin.addCases z (fun j ↦ -z j)
    have hsplit : ∀ ω, ∑ j : Fin K, (z j : ℂ) * (X (t j) ω - X (t j + τ) ω) =
        ∑ i : Fin (K + K), (coef i : ℂ) * X (idx i) ω := fun ω ↦ by
      rw [Fin.sum_univ_add]
      simp only [idx, coef, Fin.addCases_left, Fin.addCases_right, Complex.ofReal_neg, neg_mul,
        Finset.sum_neg_distrib]
      simp_rw [mul_sub, Finset.sum_sub_distrib, sub_eq_add_neg]
    simp_rw [hsplit]
    rw [h.integral_cexp_linear idx coef]
    have hvar_eq : ∑ i : Fin (K + K), ∑ j : Fin (K + K),
        coef i * coef j * r (Int.natAbs ((idx i : ℤ) - idx j)) = 2 * v₀ - 2 * c τ := by
      simp_rw [Fin.sum_univ_add, idx, coef, Fin.addCases_left, Fin.addCases_right,
        Finset.sum_add_distrib]
      have hll : ∑ i : Fin K, ∑ j : Fin K,
          z i * z j * r (Int.natAbs ((t i : ℤ) - t j)) = v₀ := rfl
      have hrr : ∑ i : Fin K, ∑ j : Fin K,
          (-z i) * (-z j) * r (Int.natAbs (((t i + τ : ℕ) : ℤ) - (t j + τ : ℕ))) = v₀ := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hnat : Int.natAbs (((t i + τ : ℕ) : ℤ) - (t j + τ : ℕ)) =
            Int.natAbs ((t i : ℤ) - t j) := by
          congr 1; push_cast; ring
        rw [hnat]; ring
      have hlr : ∑ i : Fin K, ∑ j : Fin K,
          z i * (-z j) * r (Int.natAbs ((t i : ℤ) - (t j + τ : ℕ))) = -c τ := by
        simp only [c, mul_neg, neg_mul, Finset.sum_neg_distrib]
        refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
        push_cast; rfl
      have hrl : ∑ i : Fin K, ∑ j : Fin K,
          (-z i) * z j * r (Int.natAbs (((t i + τ : ℕ) : ℤ) - t j)) = -c τ := by
        rw [Finset.sum_comm]
        simp only [c, neg_mul, Finset.sum_neg_distrib]
        refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
        have hsym : Int.natAbs (((t j + τ : ℕ) : ℤ) - t i) =
            Int.natAbs ((t i : ℤ) - (t j + τ)) := by
          rw [← Int.natAbs_neg]; congr 1; push_cast; ring
        rw [hsym, mul_comm (z j) (z i)]
      rw [hll, hrr, hlr, hrl]; ring
    rw [hvar_eq, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [h_lhs, h_rhs]
  let M : ℝ := ∑ i : Fin K, ∑ j : Fin K, |z i| * |z j|
  have hc_bdd : ∀ τ : ℕ, |c τ| ≤ M := fun τ ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_mul]
    exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (h.abs_r_le_one _)
  have hreal_ces : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ τ ∈ Finset.range n, Real.exp (c τ))
      atTop (𝓝 1) := by
    have hdiff0 : Tendsto (fun n : ℕ ↦ |(n : ℝ)⁻¹ * ∑ τ ∈ Finset.range n, Real.exp (c τ) - 1|)
        atTop (𝓝 0) := by
      let g : ℕ → ℝ := fun n ↦ Real.exp M * ∑ i : Fin K, ∑ j : Fin K, (|z i| * |z j|) *
        ((n : ℝ)⁻¹ * ∑ τ ∈ Finset.range n, |r (Int.natAbs ((t i : ℤ) - (t j + τ)))|)
      have hg_lim : Tendsto g atTop (𝓝 0) := by
        have hzero : (0 : ℝ) = Real.exp M * ∑ i : Fin K, ∑ j : Fin K, (|z i| * |z j|) * 0 := by
          simp
        rw [hzero]
        refine tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦
          tendsto_finsetSum Finset.univ fun j _ ↦ tendsto_const_nhds.mul ?_)
        exact h.tendsto_cesaro_shifted_abs hr (t i) (t j)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg_lim
        (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have h1 : (1 : ℝ) = (n : ℝ)⁻¹ * ∑ _τ ∈ Finset.range n, (1 : ℝ) := by
        simp [hn_pos.ne']
      conv_lhs => rw [h1, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      calc
        (n : ℝ)⁻¹ * |∑ τ ∈ Finset.range n, (Real.exp (c τ) - 1)|
            ≤ (n : ℝ)⁻¹ * ∑ τ ∈ Finset.range n, |Real.exp (c τ) - 1| := by
              gcongr; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ (n : ℝ)⁻¹ * ∑ τ ∈ Finset.range n, (Real.exp M * |c τ|) := by
              gcongr with τ; exact abs_exp_sub_one_le (hc_bdd τ)
        _ ≤ (n : ℝ)⁻¹ * ∑ τ ∈ Finset.range n, (Real.exp M * ∑ i : Fin K, ∑ j : Fin K,
              |z i| * |z j| * |r (Int.natAbs ((t i : ℤ) - (t j + τ)))|) := by
              gcongr with τ
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
              rw [abs_mul, abs_mul]
        _ = g n := by
              dsimp only [g]
              simp_rw [← Finset.mul_sum]
              rw [Finset.sum_comm]
              simp_rw [Finset.sum_comm (s := Finset.range n)]
              rw [mul_left_comm]
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← Finset.mul_sum, mul_left_comm]
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hdiff0)
  have hreal_lim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ τ ∈ Finset.range n,
      Real.exp (-v₀) * Real.exp (c τ)) atTop (𝓝 (Real.exp (-v₀))) := by
    simpa only [mul_one, ← Finset.mul_sum, mul_left_comm] using
      hreal_ces.const_mul (Real.exp (-v₀))
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal_lim).congr fun n ↦ ?_
  simp

private lemma tendsto_cesaro_abs_of_tendsto_zero {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ τ ∈ Finset.range n, |r τ|) atTop (𝓝 0) := by
  have hr_abs : Tendsto (fun τ : ℕ ↦ |r τ|) atTop (𝓝 0) := by simpa only [abs_zero] using hr.abs
  rw [Metric.tendsto_atTop] at hr_abs ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hr_abs (ε / 2) (half_pos hε)
  let S : ℝ := ∑ τ ∈ Finset.range N, |r τ|
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * S / ε)
  refine ⟨max N (max M 1), fun n hn ↦ ?_⟩
  have hnN : N ≤ n := le_of_max_le_left hn
  have hnM : M ≤ n := (le_max_left M 1).trans (le_of_max_le_right hn)
  have hn1 : 1 ≤ n := (le_max_right M 1).trans (le_of_max_le_right hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsum_le : ∑ τ ∈ Finset.range n, |r τ| ≤ S + (n : ℝ) * (ε / 2) := by
    rw [← Finset.sum_range_add_sum_Ico _ hnN]
    refine add_le_add le_rfl ?_
    have hIco : ∑ τ ∈ Finset.Ico N n, |r τ| ≤ ∑ _τ ∈ Finset.Ico N n, (ε / 2) :=
      Finset.sum_le_sum fun τ hτ ↦ by
        have h := hN τ (Finset.mem_Ico.mp hτ).1
        rw [Real.dist_eq, sub_zero, abs_abs] at h
        exact h.le
    refine hIco.trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n N) (half_pos hε).le
  have hdiv : (n : ℝ)⁻¹ * ∑ τ ∈ Finset.range n, |r τ| ≤ S / n + ε / 2 := by
    calc
      (n : ℝ)⁻¹ * ∑ τ ∈ Finset.range n, |r τ|
          ≤ (n : ℝ)⁻¹ * (S + (n : ℝ) * (ε / 2)) := by gcongr
      _ = S / n + ε / 2 := by field_simp [hn_pos.ne']
  have hSn : S / n < ε / 2 := by
    have hM_lt : 2 * S / ε < n := hM.trans_le (Nat.cast_le.mpr hnM)
    exact (div_lt_iff₀ hn_pos).mpr (by nlinarith [(div_lt_iff₀ hε).mp hM_lt])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))]
  linarith

/-- **Maruyama–Itô ergodicity theorem for stationary Gaussian sequences.** Any stationary centered
unit-variance Gaussian sequence whose autocovariance `r τ` converges to `0` as `τ → ∞` is
ergodic. -/
theorem isErgodicProcess_of_tendsto_zero (h : IsStationaryCenteredGaussianSeq X P r)
    (hr : Tendsto r atTop (𝓝 0)) :
    IsErgodicProcess X P :=
  h.isErgodicProcess_of_cesaro_abs_tendsto_zero (tendsto_cesaro_abs_of_tendsto_zero hr)

end IsStationaryCenteredGaussianSeq

private lemma tendsto_secondDiff_rpow_div_sq_atZero (p : ℝ) :
    Tendsto (fun u : ℝ ↦ ((1 + u) ^ p - 2 + (1 - u) ^ p) / u ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (p * (p - 1))) := by
  let g : ℝ → ℝ := fun t ↦ (1 + t) ^ p - 2 + (1 - t) ^ p
  let g' : ℝ → ℝ := fun t ↦ p * (1 + t) ^ (p - 1) - p * (1 - t) ^ (p - 1)
  have hg'_lim : Tendsto (fun t : ℝ ↦ g' t / (2 * t)) (𝓝[>] (0 : ℝ)) (𝓝 (p * (p - 1))) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (p - 1)) (p - 1) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_add 1).rpow_const (p := p - 1)
        (Or.inl (by norm_num))
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (p - 1)) (-(p - 1)) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_sub 1).rpow_const (p := p - 1)
        (Or.inl (by norm_num))
    have hsub : HasDerivAt g' (2 * (p * (p - 1))) 0 := by
      convert (h1.const_mul p).sub (h2.const_mul p) using 1; ring
    have hdiv := ((hasDerivAt_iff_tendsto_slope_zero.mp hsub).mono_left
      (nhdsWithin_mono 0 fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ (ht : 0 < t).ne')).div_const (2 : ℝ)
    rw [mul_div_cancel_left₀ _ two_ne_zero] at hdiv
    refine hdiv.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
    have hg'0 : g' 0 = 0 := by simp [g']
    simp only [smul_eq_mul, zero_add, hg'0, sub_zero]; field_simp [ht.ne']
  rw [Metric.tendsto_nhdsWithin_nhds] at hg'_lim ⊢; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hg'_lim ε hε
  refine ⟨min δ (1 / 2), lt_min hδ_pos (by norm_num), fun u (hu : 0 < u) hdu ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hu] at hdu
  have hu_half : u < 1 / 2 := hdu.trans_le (min_le_right _ _)
  have hg_cont : ContinuousOn g (Icc 0 u) :=
    (((continuousOn_const.add continuousOn_id).rpow_const fun t (ht : t ∈ Icc 0 u) ↦
      Or.inl (by dsimp only [Pi.add_apply, id]; linarith [ht.1])).sub continuousOn_const).add
      ((continuousOn_const.sub continuousOn_id).rpow_const fun t (ht : t ∈ Icc 0 u) ↦
        Or.inl (by dsimp only [Pi.sub_apply, id]; linarith [ht.2, hu_half]))
  have hg_deriv : ∀ t ∈ Ioo 0 u, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hd1 := ((hasDerivAt_id' t).const_add 1).rpow_const (p := p) (Or.inl (by linarith [ht.1]))
    have hd2 := ((hasDerivAt_id' t).const_sub 1).rpow_const (p := p)
      (Or.inl (by linarith [ht.2, hu_half]))
    exact (show 1 * p * (1 + t) ^ (p - 1) + -1 * p * (1 - t) ^ (p - 1) = g' t by
      dsimp only [g']; ring) ▸ (hd1.sub_const 2).add hd2
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g g' hu hg_cont hg_deriv
    (fun t : ℝ ↦ t ^ 2) (fun t ↦ 2 * t) (continuous_pow 2).continuousOn
    (fun t _ ↦ by simpa using hasDerivAt_pow 2 t)
  have hratio_eq : g u / u ^ 2 = g' c / (2 * c) := by
    rw [show g 0 = 0 by dsimp only [g]; norm_num, sub_zero, zero_pow two_ne_zero, sub_zero] at hc_eq
    rw [div_eq_div_iff (pow_pos hu 2).ne' (mul_pos two_pos hc_mem.1).ne']; linarith
  rw [show ((1 + u) ^ p - 2 + (1 - u) ^ p) / u ^ 2 = g u / u ^ 2 from rfl, hratio_eq]
  refine hδ hc_mem.1 ?_
  rw [Real.dist_eq, sub_zero, abs_of_pos hc_mem.1]
  exact hc_mem.2.trans (hdu.trans_le (min_le_left _ _))

/-- For every Hurst exponent `H < 1` (in particular every `0 < H < 1`), the fractional Gaussian
noise increment correlation sequence `fbmIncrementCorr H k` converges to `0` as `k → ∞`. -/
theorem tendsto_fbmIncrementCorr_atTop_zero {H : ℝ} (hH1 : H < 1) :
    Tendsto (fbmIncrementCorr H) atTop (𝓝 0) := by
  have hpow0 : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-(2 - 2 * H))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < 2 - 2 * H)).comp tendsto_natCast_atTop_atTop
  have hdiff : Tendsto (fun k : ℕ ↦
      (((1 + (k : ℝ)⁻¹) ^ (2 * H) - 2 + (1 - (k : ℝ)⁻¹) ^ (2 * H)) / ((k : ℝ)⁻¹) ^ 2) / 2)
      atTop (𝓝 (2 * H * (2 * H - 1) / 2)) :=
    ((tendsto_secondDiff_rpow_div_sq_atZero (2 * H)).comp
      (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop)).div_const 2
  have hprod := hpow0.mul hdiff
  rw [zero_mul] at hprod
  refine hprod.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hadd : (1 + (k : ℝ)⁻¹) ^ (2 * H) = ((k : ℝ) + 1) ^ (2 * H) / (k : ℝ) ^ (2 * H) := by
    rw [show 1 + (k : ℝ)⁻¹ = ((k : ℝ) + 1) / (k : ℝ) by field_simp [hk_pos.ne'],
      Real.div_rpow (by positivity) hk_pos.le]
  have hsub : (1 - (k : ℝ)⁻¹) ^ (2 * H) = |(k : ℝ) - 1| ^ (2 * H) / (k : ℝ) ^ (2 * H) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hk_ge),
      show 1 - (k : ℝ)⁻¹ = ((k : ℝ) - 1) / (k : ℝ) by field_simp [hk_pos.ne'],
      Real.div_rpow (sub_nonneg.mpr hk_ge) hk_pos.le]
  have hpow : (k : ℝ) ^ (-(2 - 2 * H)) = (k : ℝ) ^ (2 * H) * ((k : ℝ)⁻¹) ^ 2 := by
    rw [show -(2 - 2 * H) = 2 * H + (-2 : ℝ) by ring, Real.rpow_add hk_pos,
      Real.rpow_neg hk_pos.le, Real.rpow_two, inv_pow]
  simp only [fbmIncrementCorr_apply, hadd, hsub, hpow]
  field_simp [(Real.rpow_pos_of_pos hk_pos (2 * H)).ne', hk_pos.ne']

/-- **Ergodicity of canonical fractional Gaussian noise.** For every Hurst exponent `0 < H < 1`,
the coordinate process `(i, ω) ↦ ω i` on `(ℕ → ℝ, fbmIncrementLaw H hH0 hH1.le)` is ergodic. -/
theorem isErgodicProcess_eval_fbmIncrementLaw {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    IsErgodicProcess (fun i (ω : ℕ → ℝ) ↦ ω i) (fbmIncrementLaw H hH0 hH1.le) :=
  (isStationaryCenteredGaussianSeq_eval_fbmIncrementLaw hH0 hH1.le).isErgodicProcess_of_tendsto_zero
    (tendsto_fbmIncrementCorr_atTop_zero hH1)

end StationaryGaussianErgodicity

section SeparationWitnesses

/-- Positive nontrivial Gaussian witness: canonical fractional Gaussian noise at Hurst exponent
`H = 3 / 4` is simultaneously a long-range dependent stationary Gaussian sequence and an ergodic
stochastic process. -/
theorem exists_nontrivial_isErgodicProcess_gaussian :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (X : ℕ → Ω → ℝ)
      (P : Measure Ω) (r : ℕ → ℝ) (D : ℝ) (L : ℝ → ℝ),
      IsLRDStationaryGaussianSeq X P r D L ∧ IsErgodicProcess X P :=
  ⟨ℕ → ℝ, inferInstance, inferInstance, fun i ω ↦ ω i,
    fbmIncrementLaw (3 / 4) (by norm_num) (by norm_num), fbmIncrementCorr (3 / 4),
    2 - 2 * (3 / 4), fun _ ↦ (3 / 4) * (2 * (3 / 4) - 1),
    isLRDStationaryGaussianSeq_eval_fbmIncrementLaw (by norm_num) (by norm_num),
    isErgodicProcess_eval_fbmIncrementLaw (by norm_num) (by norm_num)⟩

/-- Negative separation witness via Parzen's criterion: under `uniformBoolMeasure` on `Bool`, the
constant-trajectory real process `fun _ b ↦ if b then (1 : ℝ) else (-1 : ℝ)` is strictly
stationary yet not ergodic, refuted directly by Parzen's criterion at `K = 1`, `t = 0`,
`z = π / 2`. -/
theorem not_isErgodicProcess_parzen_constReal :
    IsStationaryProcess (fun _ b ↦ if b then (1 : ℝ) else (-1 : ℝ)) uniformBoolMeasure ∧
      ¬ IsErgodicProcess (fun _ b ↦ if b then (1 : ℝ) else (-1 : ℝ)) uniformBoolMeasure := by
  let X : ℕ → Bool → ℝ := fun _ b ↦ if b then (1 : ℝ) else (-1 : ℝ)
  have hstat : IsStationaryProcess X uniformBoolMeasure :=
    isStationaryProcess_constBool.comp_measurable (measurable_of_countable _)
  refine ⟨hstat, fun herg ↦ ?_⟩
  have hpar := (isErgodicProcess_iff_parzen hstat).mp herg 1 (fun _ ↦ 0) (fun _ ↦ Real.pi / 2)
  have hlhs : (fun n : ℕ ↦ ((n + 1 : ℝ) : ℂ)⁻¹ * ∑ τ ∈ Finset.range (n + 1),
      ∫ b, Complex.exp (Complex.I * ∑ j : Fin 1,
        ((Real.pi / 2 : ℝ) : ℂ) * (X 0 b - X (0 + τ) b)) ∂uniformBoolMeasure) =
      fun _ ↦ (1 : ℂ) := by
    ext n
    have hint1 : ∀ τ : ℕ, ∫ b, Complex.exp (Complex.I * ∑ j : Fin 1,
        ((Real.pi / 2 : ℝ) : ℂ) * (X 0 b - X (0 + τ) b)) ∂uniformBoolMeasure = (1 : ℂ) := fun τ ↦ by
      have hpt : ∀ b : Bool, Complex.exp (Complex.I * ∑ j : Fin 1,
          ((Real.pi / 2 : ℝ) : ℂ) * (X 0 b - X (0 + τ) b)) = 1 := fun b ↦ by simp [X]
      simp_rw [hpt]
      rw [integral_const, probReal_univ, one_smul]
    simp_rw [hint1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hne : ((n + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hcast : ((n + 1 : ℝ) : ℂ) = ((n + 1 : ℕ) : ℂ) := by push_cast; rfl
    rw [← hcast, inv_mul_cancel₀ hne]
  have hrhs_int : ∫ b, Complex.exp (Complex.I * ∑ j : Fin 1,
      ((Real.pi / 2 : ℝ) : ℂ) * X 0 b) ∂uniformBoolMeasure = 0 := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    have htrue : (uniformBoolMeasure {true}).toReal •
        Complex.exp (Complex.I * ∑ j : Fin 1, ((Real.pi / 2 : ℝ) : ℂ) * X 0 true) =
        ((2⁻¹ : ℝ) : ℂ) * Complex.I := by
      rw [← Measure.real_def, MeasureTheory.measureReal_uniformBoolMeasure_singleton,
        Complex.real_smul]
      have harg : Complex.I * ∑ j : Fin 1, ((Real.pi / 2 : ℝ) : ℂ) * X 0 true =
          ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        simp [X, mul_comm]
      rw [harg, Complex.exp_mul_I]
      simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    have hfalse : (uniformBoolMeasure {false}).toReal •
        Complex.exp (Complex.I * ∑ j : Fin 1, ((Real.pi / 2 : ℝ) : ℂ) * X 0 false) =
        ((2⁻¹ : ℝ) : ℂ) * (-Complex.I) := by
      rw [← Measure.real_def, MeasureTheory.measureReal_uniformBoolMeasure_singleton,
        Complex.real_smul]
      have harg : Complex.I * ∑ j : Fin 1, ((Real.pi / 2 : ℝ) : ℂ) * X 0 false =
          ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
        simp [X, mul_comm, mul_neg]
      rw [harg, Complex.exp_mul_I]
      simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    change (uniformBoolMeasure {true}).toReal • _ +
        (uniformBoolMeasure {false}).toReal • _ = 0
    rw [htrue, hfalse]
    ring
  rw [hlhs, hrhs_int] at hpar
  simp only [norm_zero, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at hpar
  exact zero_ne_one (tendsto_nhds_unique hpar tendsto_const_nhds)

end SeparationWitnesses

end ProbabilityTheory
