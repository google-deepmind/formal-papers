module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Statistics.Asymptotic.Contiguity.LeCamFirst
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Le Cam's Third Lemma and Multivariate Gaussian Mean Shift

General density-tilting form of Le Cam's third lemma (both approximate-density and Radon–Nikodym
versions), the multivariate Gaussian exponential-tilt identity, and the multivariate Gaussian
shift theorems (general approximate-density, eventual absolute-continuity, and affine-score LAN
specializations).

## Main declarations

- `MeasureTheory.isProbabilityMeasure_withDensity_of_integral_eq_one`: `P'.withDensity
  (ENNReal.ofReal ∘ L)` is a probability measure whenever `0 ≤ᵐ[P'] L` and `∫ ω', L ω' ∂P' = 1`.
- `MeasureTheory.tendstoInDistribution_withDensity_of_approx_density`,
  `MeasureTheory.tendstoInDistribution_withDensity_of_tendstoInDistribution_rnDeriv`: Le Cam's
  third lemma transferring joint convergence of `(X_seq i, L_seq i)` under `P i` to convergence
  of `X_seq i` under `Q i` toward the `L`-tilted limit law.
- `ProbabilityTheory.withDensity_exp_map_eq_multivariateGaussian`: exponential tilting of a
  jointly Gaussian pair `(X, Λ)` shifts the marginal law of `X` from `multivariateGaussian μ S`
  to `multivariateGaussian (μ + τ) S`.
- `ProbabilityTheory.tendstoInDistribution_multivariateGaussian_shift`,
  `ProbabilityTheory.tendstoInDistribution_multivariateGaussian_shift_of_eventually_ac`,
  `ProbabilityTheory.tendstoInDistribution_multivariateGaussian_shift_of_linear_expansion`:
  multivariate Gaussian shift theorems and their affine-score LAN specialization.

## References

* Wenjie Hu, Ruoyu Wang, Wei Li, Wang Miao, *Semiparametric Efficient Fusion of Individual Data
  and Summary Statistics*, arXiv:2210.00200 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set BoundedContinuousFunction ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace MeasureTheory


section LeCamThirdLemma

private noncomputable def truncBCF (M : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ max 0 (min x M))
    (continuous_const.max (continuous_id.min continuous_const)) |M| fun x ↦ by
      rw [Real.norm_of_nonneg (le_max_left 0 _)]
      exact (max_le_max_left 0 (min_le_right x M)).trans (max_le (abs_nonneg M) (le_abs_self M))

@[simp] private lemma truncBCF_apply (M x : ℝ) : truncBCF M x = max 0 (min x M) := rfl

private lemma truncBCF_nonneg (M x : ℝ) : 0 ≤ truncBCF M x := le_max_left 0 _

private lemma truncBCF_le_of_nonneg {M x : ℝ} (hx : 0 ≤ x) : truncBCF M x ≤ x :=
  max_le hx (min_le_left x M)

private lemma integrable_comp_bcf {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure Ω} [IsFiniteMeasure μ]
    (f : E →ᵇ ℝ) {X : Ω → E} (hX : AEMeasurable X μ) : Integrable (fun ω ↦ f (X ω)) μ :=
  Integrable.of_bound (f.continuous.measurable.comp_aemeasurable hX).aestronglyMeasurable ‖f‖
    (ae_of_all _ fun ω ↦ f.norm_coe_le_norm (X ω))

private lemma tendsto_integral_truncBCF {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {L : Ω' → ℝ} (hL0 : 0 ≤ᵐ[P'] L) (hL_int : Integrable L P') :
    Tendsto (fun n : ℕ ↦ ∫ ω', truncBCF (n : ℝ) (L ω') ∂P') atTop (𝓝 (∫ ω', L ω' ∂P')) := by
  refine tendsto_integral_of_dominated_convergence (fun ω' ↦ ‖L ω'‖)
    (fun n ↦ (truncBCF (n : ℝ)).continuous.comp_aestronglyMeasurable hL_int.aestronglyMeasurable)
    hL_int.norm (fun n ↦ ?_) ?_
  · filter_upwards [hL0] with ω' hω'
    rw [Real.norm_of_nonneg (truncBCF_nonneg _ _), Real.norm_of_nonneg hω']
    exact truncBCF_le_of_nonneg hω'
  · filter_upwards [hL0] with ω' hω'
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (L ω')) fun n hn ↦ ?_
    have hLn : L ω' ≤ (n : ℝ) := (Nat.le_ceil (L ω')).trans (Nat.cast_le.mpr hn)
    simp only [truncBCF_apply, min_eq_left hLn, max_eq_right (show 0 ≤ L ω' from hω')]

private noncomputable def mulTruncBCF {E : Type*} [TopologicalSpace E]
    (f : E →ᵇ ℝ) (M : ℝ) : (E × ℝ) →ᵇ ℝ :=
  (f.compContinuous ⟨Prod.fst, continuous_fst⟩) *
    ((truncBCF M).compContinuous ⟨Prod.snd, continuous_snd⟩)

@[simp] private lemma mulTruncBCF_apply {E : Type*} [TopologicalSpace E]
    (f : E →ᵇ ℝ) (M : ℝ) (p : E × ℝ) : mulTruncBCF f M p = f p.1 * truncBCF M p.2 := rfl

private lemma abs_integral_sub_integral_mul_le_of_measurable
    {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure Q]
    {g L : Ω → ℝ} {C b : ℝ} (hg_meas : Measurable g) (hg_bound : ∀ ω, |g ω| ≤ C) (hC : 0 ≤ C)
    (hL0 : ∀ ω, 0 ≤ L ω) (hL_int : Integrable L P)
    (happrox : ∀ A : Set Ω, MeasurableSet A → |Q.real A - ∫ ω in A, L ω ∂P| ≤ b) :
    |∫ ω, g ω ∂Q - ∫ ω, g ω * L ω ∂P| ≤ 3 * C * b := by
  let h : Ω → ℝ := fun ω ↦ g ω + C
  have hh_meas : Measurable h := hg_meas.add_const C
  have hh0 (ω : Ω) : 0 ≤ h ω := by linarith [(neg_le_abs _).trans (hg_bound ω)]
  have hh_le (ω : Ω) : h ω ≤ 2 * C := by linarith [(le_abs_self _).trans (hg_bound ω)]
  let ν : Measure Ω := P.withDensity (fun ω ↦ ENNReal.ofReal (L ω))
  have _ : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hL_int.2
  have hν_real (A : Set Ω) (hA : MeasurableSet A) : ν.real A = ∫ ω in A, L ω ∂P := by
    rw [measureReal_def, withDensity_apply _ hA,
      ← ofReal_integral_eq_lintegral_ofReal hL_int.integrableOn (ae_of_all _ hL0),
      ENNReal.toReal_ofReal (setIntegral_nonneg hA fun ω _ ↦ hL0 ω)]
  have hh_int (μ : Measure Ω) [IsFiniteMeasure μ] : Integrable h μ :=
    Integrable.of_bound hh_meas.aestronglyMeasurable (2 * C)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hh0 ω)]; exact hh_le ω)
  have hhν_eq : ∫ ω, h ω ∂ν = ∫ ω, h ω * L ω ∂P := by
    rw [show ν = P.withDensity (fun ω ↦ ((L ω).toNNReal : ℝ≥0∞)) from rfl,
      integral_withDensity_eq_integral_smul₀ hL_int.aemeasurable.real_toNNReal]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      simp [NNReal.smul_def, Real.coe_toNNReal _ (hL0 ω), mul_comm])
  have hIoc_fin : volume (Ioc (0 : ℝ) (2 * C)) ≠ ∞ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have htail_int (μ : Measure Ω) [IsFiniteMeasure μ] :
      IntegrableOn (fun t ↦ μ.real {ω | t ≤ h ω}) (Ioc 0 (2 * C)) volume :=
    Integrable.of_bound
      ((Antitone.measurable fun _ _ hst ↦
        measure_mono fun _ ha ↦ hst.trans ha).ennreal_toReal).aestronglyMeasurable
      (μ.real univ) (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_mono (subset_univ _))
  have h_shift : |∫ ω, h ω ∂Q - ∫ ω, h ω * L ω ∂P| ≤ 2 * C * b := by
    rw [← hhν_eq, (hh_int Q).integral_eq_integral_Ioc_meas_le (ae_of_all _ hh0) (ae_of_all _ hh_le),
      (hh_int ν).integral_eq_integral_Ioc_meas_le (ae_of_all _ hh0) (ae_of_all _ hh_le),
      ← integral_sub (htail_int Q) (htail_int ν)]
    calc |∫ t in Ioc 0 (2 * C), (Q.real {ω | t ≤ h ω} - ν.real {ω | t ≤ h ω})|
      _ ≤ ∫ t in Ioc 0 (2 * C), |Q.real {ω | t ≤ h ω} - ν.real {ω | t ≤ h ω}| :=
        abs_integral_le_integral_abs
      _ ≤ ∫ _ in Ioc 0 (2 * C), b := setIntegral_mono_on
        ((htail_int Q).sub (htail_int ν)).abs (integrableOn_const (hs := hIoc_fin))
        measurableSet_Ioc fun t _ ↦ by
          have hm : MeasurableSet {ω | t ≤ h ω} := measurableSet_le measurable_const hh_meas
          simpa [Pi.sub_apply, hν_real _ hm] using happrox _ hm
      _ = 2 * C * b := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), sub_zero, smul_eq_mul,
          mul_comm]
  have hgQ_int : Integrable g Q := Integrable.of_bound hg_meas.aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hg_bound ω)
  have hgL_int : Integrable (fun ω ↦ g ω * L ω) P := hL_int.bdd_mul hg_meas.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hg_bound ω)
  have hQ_eq : ∫ ω, h ω ∂Q = ∫ ω, g ω ∂Q + C := by
    dsimp only [h]
    rw [integral_add hgQ_int (integrable_const C), integral_const, probReal_univ, one_smul]
  have hP_eq : ∫ ω, h ω * L ω ∂P = ∫ ω, g ω * L ω ∂P + C * ∫ ω, L ω ∂P := by
    simp_rw [show ∀ ω, h ω * L ω = g ω * L ω + C * L ω from fun ω ↦ add_mul (g ω) C (L ω)]
    rw [integral_add hgL_int (hL_int.const_mul C), integral_const_mul]
  have huniv : |1 - ∫ ω, L ω ∂P| ≤ b := by
    simpa [probReal_univ, setIntegral_univ] using happrox univ MeasurableSet.univ
  have hC_err : |C - C * ∫ ω, L ω ∂P| ≤ C * b := by
    rw [show C - C * ∫ ω, L ω ∂P = C * (1 - ∫ ω, L ω ∂P) by ring, abs_mul, abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_left huniv hC
  have hid : ∫ ω, g ω ∂Q - ∫ ω, g ω * L ω ∂P =
      (∫ ω, h ω ∂Q - ∫ ω, h ω * L ω ∂P) - (C - C * ∫ ω, L ω ∂P) := by rw [hQ_eq, hP_eq]; ring
  linarith [hid ▸ abs_sub (∫ ω, h ω ∂Q - ∫ ω, h ω * L ω ∂P) (C - C * ∫ ω, L ω ∂P)]

private lemma abs_integral_mul_sub_truncBCF_le
    {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : E →ᵇ ℝ) {X : Ω → E} {L : Ω → ℝ} (M : ℝ) (hX : AEMeasurable X μ)
    (hL0 : 0 ≤ᵐ[μ] L) (hL_int : Integrable L μ) :
    |∫ ω, f (X ω) * L ω ∂μ - ∫ ω, f (X ω) * truncBCF M (L ω) ∂μ| ≤
      (‖f‖ + 1) * (∫ ω, L ω ∂μ - ∫ ω, truncBCF M (L ω) ∂μ) := by
  let B : ℝ := ‖f‖ + 1
  have hXM : AEMeasurable (fun ω ↦ (X ω, L ω)) μ := hX.prodMk hL_int.aemeasurable
  have hfL_int : Integrable (fun ω ↦ f (X ω) * L ω) μ :=
    hL_int.bdd_mul (f.continuous.measurable.comp_aemeasurable hX).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ f.norm_coe_le_norm (X ω))
  have hfT_int : Integrable (fun ω ↦ f (X ω) * truncBCF M (L ω)) μ :=
    integrable_comp_bcf (mulTruncBCF f M) hXM
  have htrunc_int := integrable_comp_bcf (truncBCF M) hL_int.aemeasurable
  rw [← integral_sub hfL_int hfT_int]
  calc |∫ ω, (f (X ω) * L ω - f (X ω) * truncBCF M (L ω)) ∂μ|
    _ ≤ ∫ ω, |f (X ω) * L ω - f (X ω) * truncBCF M (L ω)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, B * (L ω - truncBCF M (L ω)) ∂μ := by
      refine integral_mono_ae (hfL_int.sub hfT_int).abs ((hL_int.sub htrunc_int).const_mul B) ?_
      filter_upwards [hL0] with ω hω
      have hdiff0 : 0 ≤ L ω - truncBCF M (L ω) := sub_nonneg.mpr (truncBCF_le_of_nonneg hω)
      rw [show f (X ω) * L ω - f (X ω) * truncBCF M (L ω) =
          f (X ω) * (L ω - truncBCF M (L ω)) by ring, abs_mul, abs_of_nonneg hdiff0]
      have h1 := f.norm_coe_le_norm (X ω); rw [Real.norm_eq_abs] at h1
      exact mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) hdiff0
    _ = B * (∫ ω, L ω ∂μ - ∫ ω, truncBCF M (L ω) ∂μ) := by
      rw [integral_const_mul, integral_sub hL_int htrunc_int]

/-- `P'.withDensity (ENNReal.ofReal ∘ L)` is a probability measure when `L ≥ 0` and `∫ L = 1`. -/
theorem isProbabilityMeasure_withDensity_of_integral_eq_one
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {L : Ω' → ℝ}
    (hL0 : 0 ≤ᵐ[P'] L) (hL_int : Integrable L P') (hL1 : ∫ ω', L ω' ∂P' = 1) :
    IsProbabilityMeasure (P'.withDensity (fun ω' ↦ ENNReal.ofReal (L ω'))) where
  measure_univ := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hL_int hL0, hL1, ENNReal.ofReal_one]

section ThirdMain
variable {ι E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P Q : (i : ι) → Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Le Cam's Third Lemma, Part (1)** (approximate-density form): joint convergence of
`(X_seq i, L_seq i)` under `P i` transfers `X_seq i` under `Q i` to the `L`-tilted limit law. -/
theorem tendstoInDistribution_withDensity_of_approx_density
    {X_seq : (i : ι) → Ω i → E} {L_seq : (i : ι) → Ω i → ℝ}
    {X : Ω' → E} {L : Ω' → ℝ} {b : ι → ℝ}
    (hJoint : TendstoInDistribution (fun i ω ↦ (X_seq i ω, L_seq i ω)) l
      (fun ω' ↦ (X ω', L ω')) P P')
    (hX_Q : ∀ i, AEMeasurable (X_seq i) (Q i)) (hL_seq0 : ∀ i ω, 0 ≤ L_seq i ω)
    (hL_seq_int : ∀ i, Integrable (L_seq i) (P i))
    (hL0 : 0 ≤ᵐ[P'] L) (hL_int : Integrable L P') (hL1 : ∫ ω', L ω' ∂P' = 1)
    (hb : Tendsto b l (𝓝 0))
    (happrox : ∀ᶠ i in l, ∀ A : Set (Ω i), MeasurableSet A →
      |(Q i).real A - ∫ ω in A, L_seq i ω ∂(P i)| ≤ b i) :
    let _ : IsProbabilityMeasure (P'.withDensity (fun ω' ↦ ENNReal.ofReal (L ω'))) :=
      isProbabilityMeasure_withDensity_of_integral_eq_one hL0 hL_int hL1
    TendstoInDistribution X_seq l X Q (P'.withDensity (fun ω' ↦ ENNReal.ofReal (L ω'))) := by
  let _ : IsProbabilityMeasure (P'.withDensity (fun ω' ↦ ENNReal.ofReal (L ω'))) :=
    isProbabilityMeasure_withDensity_of_integral_eq_one hL0 hL_int hL1
  have hX_P' : AEMeasurable X P' := measurable_fst.comp_aemeasurable hJoint.aemeasurable_limit
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hX_Q
    (hX_P'.mono_ac (withDensity_absolutelyContinuous _ _))]
  intro f
  have hf_tilt : ∫ ω', f (X ω') ∂(P'.withDensity (fun ω' ↦ ENNReal.ofReal (L ω'))) =
      ∫ ω', f (X ω') * L ω' ∂P' := by
    rw [show (fun ω' ↦ ENNReal.ofReal (L ω')) = fun ω' ↦ ((L ω').toNNReal : ℝ≥0∞) from rfl,
      integral_withDensity_eq_integral_smul₀ hL_int.aemeasurable.real_toNNReal]
    refine integral_congr_ae ?_; filter_upwards [hL0] with ω' hω'
    simp only [NNReal.smul_def, Real.coe_toNNReal _ (show 0 ≤ L ω' from hω'), smul_eq_mul, mul_comm]
  rw [hf_tilt, Metric.tendsto_nhds]; intro ε hε
  let B : ℝ := ‖f‖ + 1
  have hB_pos : 0 < B := by positivity
  have hL_dist : TendstoInDistribution L_seq l L P P' := hJoint.continuous_comp continuous_snd
  have h_dct := tendsto_integral_truncBCF hL0 hL_int; rw [hL1, Metric.tendsto_atTop] at h_dct
  obtain ⟨M, hM⟩ := h_dct (ε / (8 * B)) (by positivity)
  have hM_lt := hM M le_rfl; rw [Real.dist_eq, abs_lt] at hM_lt
  have hconv_L := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hL_dist.forall_aemeasurable hL_dist.aemeasurable_limit).mp hL_dist (truncBCF (M : ℝ))
  have hconv_XL := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hJoint.forall_aemeasurable hJoint.aemeasurable_limit).mp hJoint (mulTruncBCF f (M : ℝ))
  have hev_XL : ∀ᶠ i in l, |∫ ω, f (X_seq i ω) * truncBCF (M : ℝ) (L_seq i ω) ∂(P i) -
      ∫ ω', f (X ω') * truncBCF (M : ℝ) (L ω') ∂P'| < ε / 4 := by
    simpa [Real.dist_eq, mulTruncBCF_apply] using
      Metric.tendsto_nhds.mp hconv_XL (ε / 4) (by positivity)
  have hev_b : ∀ᶠ i in l, 6 * B * |b i| < ε / 4 :=
    (by simpa using (by simpa using hb.abs : Tendsto (fun i ↦ |b i|) l (𝓝 0)).const_mul (6 * B) :
      Tendsto (fun i ↦ 6 * B * |b i|) l (𝓝 0)).eventually (gt_mem_nhds (by positivity))
  filter_upwards [hconv_L.eventually (lt_mem_nhds (by linarith [hM_lt.1] :
    1 - ε / (8 * B) < ∫ ω', truncBCF (M : ℝ) (L ω') ∂P')), hev_XL, hev_b, happrox]
    with i hi_L hi_XL hi_b hi_approx
  rw [Real.dist_eq]
  have hXi_P : AEMeasurable (X_seq i) (P i) :=
    measurable_fst.comp_aemeasurable (hJoint.forall_aemeasurable i)
  let Y_P : Ω i → E := hXi_P.mk (X_seq i)
  have hYP_meas : Measurable Y_P := hXi_P.measurable_mk
  have hXY_ae : X_seq i =ᵐ[P i] Y_P := hXi_P.ae_eq_mk
  let N_null : Set (Ω i) := toMeasurable (P i) {ω | X_seq i ω ≠ Y_P ω}
  have hN_meas : MeasurableSet N_null := measurableSet_toMeasurable _ _
  have hQN_le : (Q i).real N_null ≤ |b i| := by
    have h0 : ∫ ω in N_null, L_seq i ω ∂(P i) = 0 :=
      setIntegral_measure_zero _ (by rw [measure_toMeasurable]; exact ae_iff.mp hXY_ae)
    have h1 := (hi_approx N_null hN_meas).trans (le_abs_self _)
    rwa [h0, sub_zero, abs_of_nonneg measureReal_nonneg] at h1
  have hfX_Q_int := integrable_comp_bcf f (hX_Q i)
  have hfY_Q_int : Integrable (fun ω ↦ f (Y_P ω)) (Q i) :=
    integrable_comp_bcf f hYP_meas.aemeasurable
  have herr_XY_Q : |∫ ω, f (X_seq i ω) ∂(Q i) - ∫ ω, f (Y_P ω) ∂(Q i)| ≤ 2 * B * |b i| := by
    rw [← integral_sub hfX_Q_int hfY_Q_int]
    calc |∫ ω, (f (X_seq i ω) - f (Y_P ω)) ∂(Q i)|
      _ ≤ ∫ ω, N_null.indicator (fun _ ↦ 2 * B) ω ∂(Q i) :=
        abs_integral_le_integral_abs.trans (integral_mono (hfX_Q_int.sub hfY_Q_int).abs
          ((integrable_indicator_iff hN_meas).mpr integrableOn_const) fun ω ↦ by
            by_cases hω : ω ∈ N_null
            · rw [Set.indicator_of_mem hω]
              have h1 := f.norm_coe_le_norm (X_seq i ω); have h2 := f.norm_coe_le_norm (Y_P ω)
              rw [Real.norm_eq_abs] at h1 h2; linarith [abs_sub (f (X_seq i ω)) (f (Y_P ω))]
            · have heq : X_seq i ω = Y_P ω := by
                by_contra hne; exact hω (subset_toMeasurable _ _ hne)
              simp [Set.indicator_of_notMem hω, heq])
      _ ≤ 2 * B * |b i| := by
        rw [integral_indicator hN_meas, setIntegral_const, smul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left hQN_le (by positivity)
  have herr_approx :
      |∫ ω, f (Y_P ω) ∂(Q i) - ∫ ω, f (Y_P ω) * L_seq i ω ∂(P i)| ≤ 3 * B * |b i| :=
    abs_integral_sub_integral_mul_le_of_measurable (f.continuous.measurable.comp hYP_meas)
      (fun ω ↦ by have h1 := f.norm_coe_le_norm (Y_P ω); rw [Real.norm_eq_abs] at h1; linarith)
      hB_pos.le (hL_seq0 i) (hL_seq_int i) (fun A hA ↦ (hi_approx A hA).trans (le_abs_self _))
  have h_YP_eq_P : ∫ ω, f (Y_P ω) * L_seq i ω ∂(P i) = ∫ ω, f (X_seq i ω) * L_seq i ω ∂(P i) :=
    integral_congr_ae (by filter_upwards [hXY_ae] with ω hω using by rw [hω])
  have huniv_i : ∫ ω, L_seq i ω ∂(P i) ≤ 1 + |b i| := by
    have h := (hi_approx univ MeasurableSet.univ).trans (le_abs_self _)
    rw [probReal_univ, setIntegral_univ] at h; linarith [neg_le_abs (1 - ∫ ω, L_seq i ω ∂(P i))]
  have herr_tail_i : |∫ ω, f (X_seq i ω) * L_seq i ω ∂(P i) -
      ∫ ω, f (X_seq i ω) * truncBCF (M : ℝ) (L_seq i ω) ∂(P i)| ≤ B * (|b i| + ε / (8 * B)) :=
    (abs_integral_mul_sub_truncBCF_le f (M : ℝ) hXi_P (ae_of_all _ (hL_seq0 i))
      (hL_seq_int i)).trans (mul_le_mul_of_nonneg_left (by linarith) hB_pos.le)
  have herr_tail_P' : |∫ ω', f (X ω') * truncBCF (M : ℝ) (L ω') ∂P' -
      ∫ ω', f (X ω') * L ω' ∂P'| < B * (ε / (8 * B)) := by
    rw [abs_sub_comm]
    exact (abs_integral_mul_sub_truncBCF_le f (M : ℝ) hX_P' hL0 hL_int).trans_lt
      (mul_lt_mul_of_pos_left (by linarith [hL1, hM_lt.1]) hB_pos)
  have hB_cancel : B * (ε / (8 * B)) = ε / 8 := by field_simp
  have h_mul_B : B * (|b i| + ε / (8 * B)) = B * |b i| + ε / 8 := by rw [mul_add, hB_cancel]
  have h12 := (abs_sub_le (∫ ω, f (X_seq i ω) ∂(Q i)) (∫ ω, f (Y_P ω) ∂(Q i))
    (∫ ω, f (Y_P ω) * L_seq i ω ∂(P i))).trans (add_le_add herr_XY_Q herr_approx)
  rw [h_YP_eq_P] at h12
  have h13 := (abs_sub_le (∫ ω, f (X_seq i ω) ∂(Q i)) (∫ ω, f (X_seq i ω) * L_seq i ω ∂(P i))
    (∫ ω, f (X_seq i ω) * truncBCF (M : ℝ) (L_seq i ω) ∂(P i))).trans (add_le_add h12 herr_tail_i)
  have h45 := (abs_sub_le (∫ ω, f (X_seq i ω) * truncBCF (M : ℝ) (L_seq i ω) ∂(P i))
    (∫ ω', f (X ω') * truncBCF (M : ℝ) (L ω') ∂P') (∫ ω', f (X ω') * L ω' ∂P')).trans_lt
    (add_lt_add hi_XL herr_tail_P')
  linarith [abs_sub_le (∫ ω, f (X_seq i ω) ∂(Q i))
    (∫ ω, f (X_seq i ω) * truncBCF (M : ℝ) (L_seq i ω) ∂(P i)) (∫ ω', f (X ω') * L ω' ∂P')]

/-- **Le Cam's Third Lemma, Part (1)** (Radon–Nikodym form): joint convergence of
`(X_seq i, ((Q i).rnDeriv (P i) ·).toReal)` under `P i` tilts the `Q i`-limit law by `L`. -/
theorem tendstoInDistribution_withDensity_of_tendstoInDistribution_rnDeriv
    {X_seq : (i : ι) → Ω i → E} {X : Ω' → E} {L : Ω' → ℝ}
    (hJoint : TendstoInDistribution (fun i ω ↦ (X_seq i ω, ((Q i).rnDeriv (P i) ω).toReal)) l
      (fun ω' ↦ (X ω', L ω')) P P')
    (hX_Q : ∀ i, AEMeasurable (X_seq i) (Q i))
    (hL0 : 0 ≤ᵐ[P'] L) (hL_int : Integrable L P') (hL1 : ∫ ω', L ω' ∂P' = 1) :
    let _ : IsProbabilityMeasure (P'.withDensity (fun ω' ↦ ENNReal.ofReal (L ω'))) :=
      isProbabilityMeasure_withDensity_of_integral_eq_one hL0 hL_int hL1
    TendstoInDistribution X_seq l X Q (P'.withDensity (fun ω' ↦ ENNReal.ofReal (L ω'))) := by
  refine tendstoInDistribution_withDensity_of_approx_density hJoint hX_Q
    (fun _ _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ Measure.integrable_toReal_rnDeriv) hL0 hL_int hL1
    (tendsto_singularPart_univ_of_tendstoInDistribution_rnDeriv_integral_eq_one
      (hJoint.continuous_comp (g := Prod.snd) continuous_snd) hL0 hL_int hL1)
    (Eventually.of_forall fun i A hA ↦ ?_)
  have hQ : (Q i).real A = ((Q i).singularPart (P i)).real A +
      ∫ ω in A, ((Q i).rnDeriv (P i) ω).toReal ∂(P i) := by
    have hadd : (Q i).real A = ((Q i).singularPart (P i)).real A +
        ((P i).withDensity ((Q i).rnDeriv (P i))).real A := by
      conv_lhs => rw [Measure.haveLebesgueDecomposition_add (Q i) (P i)]
      exact measureReal_add_apply
    rw [hadd, ← Measure.setIntegral_toReal_rnDeriv_eq_withDensity' hA]
  rw [hQ, add_sub_cancel_right, abs_of_nonneg measureReal_nonneg]
  exact measureReal_mono (subset_univ _)
end ThirdMain
end LeCamThirdLemma
end MeasureTheory

namespace ProbabilityTheory

open MeasureTheory Complex Matrix


section MultivariateGaussianShift

private lemma integrable_and_integral_exp_of_hasLaw_gaussianReal
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {Z : Ω' → ℝ} {v : ℝ≥0}
    (hZ : HasLaw Z (gaussianReal (-(v : ℝ) / 2) v) P') :
    Integrable (fun ω' ↦ Real.exp (Z ω')) P' ∧ ∫ ω', Real.exp (Z ω') ∂P' = 1 := by
  refine ⟨?_, ?_⟩
  · simpa [one_mul] using
      hZ.integrable_fun_comp (integrable_exp_mul_gaussianReal (μ := -(v : ℝ) / 2) (v := v) 1)
  · rw [← Function.comp_def, hZ.integral_comp Real.continuous_exp.measurable.aestronglyMeasurable]
    exact integral_exp_gaussianReal_neg_half_var v

private lemma bivariate_gaussian_cexp_i_add
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y₁ Y₂ : Ω' → ℝ} {m₁ s₁ c : ℝ} {v : ℝ≥0}
    (hpair : ∀ a b : ℝ, ∃ w : ℝ≥0,
      (w : ℝ) = a ^ 2 * s₁ + 2 * a * b * c + b ^ 2 * (v : ℝ) ∧
      HasLaw (fun ω' ↦ a * Y₁ ω' + b * Y₂ ω') (gaussianReal (a * m₁ - b * (v : ℝ) / 2) w) P') :
    ∫ ω', cexp ((Y₁ ω' : ℂ) * I + Y₂ ω') ∂P' = cexp ((m₁ + c : ℝ) * I - (s₁ : ℂ) / 2) := by
  obtain ⟨w1, hw1, hY1⟩ := hpair 1 0
  obtain ⟨w2, hw2, hY2⟩ := hpair 0 1
  have hY1_law : HasLaw Y₁ (gaussianReal m₁ w1) P' := by simpa using hY1
  have hY2_law : HasLaw Y₂ (gaussianReal (-(v : ℝ) / 2) v) P' := by
    have hv : w2 = v := by ext; simpa using hw2
    simpa [hv, neg_div] using hY2
  have hs1 : (w1 : ℝ) = s₁ := by simpa using hw1
  have hXY_meas : AEMeasurable (fun ω' ↦ (Y₁ ω', Y₂ ω')) P' :=
    hY1_law.aemeasurable.prodMk hY2_law.aemeasurable
  have hXY_gauss : HasGaussianLaw (fun ω' ↦ (Y₁ ω', Y₂ ω')) P' := by
    refine ⟨hXY_meas, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
    obtain ⟨w, _, hw_law⟩ := hpair (L (1, 0)) (L (0, 1))
    refine ⟨L (1, 0) * m₁ - L (0, 1) * (v : ℝ) / 2, w, ?_⟩
    have hcomp : (L ∘ fun ω' ↦ (Y₁ ω', Y₂ ω')) = fun ω' ↦ L (1, 0) * Y₁ ω' + L (0, 1) * Y₂ ω' := by
      ext ω'; simp only [Function.comp_apply]
      conv_lhs => rw [show (Y₁ ω', Y₂ ω') = Y₁ ω' • ((1 : ℝ), (0 : ℝ)) +
        Y₂ ω' • ((0 : ℝ), (1 : ℝ)) by simp [Prod.smul_mk], map_add, map_smul, map_smul]
      simp only [smul_eq_mul]; ring
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hXY_meas,
      hcomp, hw_law.map_eq]
  by_cases hv0 : v = 0
  · subst hv0
    have hY2_zero : Y₂ =ᵐ[P'] fun _ ↦ (0 : ℝ) :=
      (by simpa [gaussianReal_zero_var] using hY2_law :
        HasLaw Y₂ (Measure.dirac 0) P').ae_eq_of_dirac
    have hc0 : c = 0 := by
      by_contra hne
      obtain ⟨w_bad, hw_bad, _⟩ := hpair (-c) ((s₁ + 1) / 2 + c ^ 2)
      have hnn : (0 : ℝ) ≤ w_bad := w_bad.val_nonneg
      rw [hw_bad] at hnn; simp only [NNReal.coe_zero, mul_zero, add_zero] at hnn
      nlinarith [sq_pos_of_ne_zero hne]
    subst hc0
    have hcongr : ∫ ω', cexp ((Y₁ ω' : ℂ) * I + Y₂ ω') ∂P' = complexMGF Y₁ P' I :=
      integral_congr_ae (by filter_upwards [hY2_zero] with ω' hω' using by simp [hω', mul_comm])
    rw [hcongr, complexMGF_gaussianReal hY1_law I, hs1]; congr 1; simp [I_sq]; ring
  · have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv0)
    let α := c / (v : ℝ)
    let U : Ω' → ℝ := fun ω' ↦ Y₁ ω' - α * Y₂ ω'
    have hUY2_gauss : HasGaussianLaw (fun ω' ↦ (U ω', Y₂ ω')) P' :=
      hXY_gauss.map_fun (ContinuousLinearMap.prod
        (ContinuousLinearMap.fst ℝ ℝ ℝ - α • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (ContinuousLinearMap.snd ℝ ℝ ℝ))
    obtain ⟨wU, hwU, hU_raw⟩ := hpair 1 (-α)
    have hU_law : HasLaw U (gaussianReal (m₁ + α * (v : ℝ) / 2) wU) P' := by
      rwa [show (fun ω' ↦ 1 * Y₁ ω' + -α * Y₂ ω') = U by ext; simp [U]; ring,
        show 1 * m₁ - -α * (v : ℝ) / 2 = m₁ + α * (v : ℝ) / 2 by ring] at hU_raw
    obtain ⟨w11, hw11, h11_raw⟩ := hpair 1 1
    have hY1_lp2 : MemLp Y₁ 2 P' := hXY_gauss.fst.memLp_two
    have hY2_lp2 : MemLp Y₂ 2 P' := hXY_gauss.snd.memLp_two
    have hcov12 : cov[Y₁, Y₂; P'] = c := by
      have hv_add := variance_fun_add hY1_lp2 hY2_lp2
      rw [(by simpa using h11_raw : HasLaw _ (gaussianReal (m₁ - (v : ℝ) / 2) w11) P').variance_eq,
        hY1_law.variance_eq, hY2_law.variance_eq, variance_id_gaussianReal,
        variance_id_gaussianReal, variance_id_gaussianReal, hw11, hs1] at hv_add
      linarith
    have hcovU2 : cov[U, Y₂; P'] = 0 := by
      change cov[fun ω' ↦ Y₁ ω' - α * Y₂ ω', Y₂; P'] = 0
      rw [covariance_fun_sub_left hY1_lp2 (hY2_lp2.const_mul α) hY2_lp2, covariance_const_mul_left,
        covariance_self hY2_law.aemeasurable, hcov12, hY2_law.variance_eq, variance_id_gaussianReal]
      simp [α, div_mul_cancel₀ _ hv_pos.ne']
    let f₁ : ℝ → ℂ := fun x ↦ cexp (I * x)
    let f₂ : ℝ → ℂ := fun y ↦ cexp ((1 + (α : ℂ) * I) * y)
    have hexp_split : (fun ω' ↦ cexp ((Y₁ ω' : ℂ) * I + Y₂ ω')) =
        fun ω' ↦ (f₁ ∘ U) ω' * (f₂ ∘ Y₂) ω' := by
      ext ω'; simp only [Function.comp_apply, f₁, f₂, ← Complex.exp_add, U, ofReal_sub, ofReal_mul]
      congr 1; ring
    have hU_meas : AEMeasurable U P' := hU_law.aemeasurable
    have hY2_meas : AEMeasurable Y₂ P' := hY2_law.aemeasurable
    rw [hexp_split, IndepFun.integral_fun_mul_eq_mul_integral
      (IndepFun.comp (hUY2_gauss.indepFun_of_covariance_eq_zero hcovU2) (by fun_prop) (by fun_prop))
      (by fun_prop) (by fun_prop)]
    change complexMGF U P' I * complexMGF Y₂ P' (1 + (α : ℂ) * I) = _
    rw [complexMGF_gaussianReal hU_law I, complexMGF_gaussianReal hY2_law (1 + (α : ℂ) * I),
      ← Complex.exp_add]
    congr 1
    have hαv_real : α * (v : ℝ) = c := div_mul_cancel₀ c hv_pos.ne'
    have hwU' : (wU : ℝ) = s₁ - α ^ 2 * (v : ℝ) := by
      rw [hwU]; calc 1 ^ 2 * s₁ + 2 * 1 * (-α) * c + (-α) ^ 2 * (v : ℝ)
        _ = s₁ - 2 * α * (α * (v : ℝ)) + α ^ 2 * (v : ℝ) := by rw [hαv_real]; ring
        _ = s₁ - α ^ 2 * (v : ℝ) := by ring
    push_cast [hwU']
    rw [show (c : ℂ) = (α : ℂ) * (v : ℂ) by exact_mod_cast hαv_real.symm,
      show (1 + (α : ℂ) * I) ^ 2 = 1 + 2 * (α : ℂ) * I + (α : ℂ) ^ 2 * I ^ 2 by ring, I_sq]
    ring

/-- **Multivariate Gaussian Exponential-Tilt Identity**: tilting `(X, Λ)` by `Real.exp ∘ Λ` shifts
the pushforward law of `X` to `multivariateGaussian (μ + τ) S`. -/
theorem withDensity_exp_map_eq_multivariateGaussian
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {X : Ω' → EuclideanSpace ℝ I₀} {Λ : Ω' → ℝ}
    {μ τ : EuclideanSpace ℝ I₀} {S : Matrix I₀ I₀ ℝ} {v : ℝ≥0}
    (hS : S.PosSemidef) (hX : AEMeasurable X P')
    (hpair : ∀ (u : EuclideanSpace ℝ I₀) (s : ℝ),
      ∃ w : ℝ≥0, (w : ℝ) = ⟪u, S.toEuclideanLin u⟫ + 2 * s * ⟪u, τ⟫ + s ^ 2 * (v : ℝ) ∧
        HasLaw (fun ω' ↦ ⟪u, X ω'⟫ + s * Λ ω') (gaussianReal (⟪u, μ⟫ - s * (v : ℝ) / 2) w) P') :
    (P'.withDensity (fun ω' ↦ ENNReal.ofReal (Real.exp (Λ ω')))).map X =
      multivariateGaussian (μ + τ) S := by
  obtain ⟨w0, hw0_eq, hΛ_law⟩ := hpair 0 1
  have hΛ_law' : HasLaw Λ (gaussianReal (-(v : ℝ) / 2) v) P' := by
    have hv_eq : w0 = v := by ext; simpa using hw0_eq
    simpa [hv_eq, neg_div] using hΛ_law
  obtain ⟨hint_exp, hmgf1⟩ :=
    integrable_and_integral_exp_of_hasLaw_gaussianReal hΛ_law'
  rw [show P'.withDensity (fun ω' ↦ ENNReal.ofReal (Real.exp (Λ ω'))) = P'.tilted Λ by
    simp [Measure.tilted, hmgf1]]
  have : IsProbabilityMeasure (P'.tilted Λ) := isProbabilityMeasure_tilted hint_exp
  have hX_tilted : AEMeasurable X (P'.tilted Λ) := hX.mono_ac (withDensity_absolutelyContinuous _ _)
  have : IsProbabilityMeasure ((P'.tilted Λ).map X) :=
    (HasLaw.isProbabilityMeasure_iff (hasLaw_map hX_tilted)).mp inferInstance
  apply Measure.ext_of_charFun; ext u
  rw [charFun_multivariateGaussian hS u, charFun_apply, integral_map hX_tilted (by fun_prop),
    integral_tilted, show (fun x ↦ (Real.exp (Λ x) / ∫ x, Real.exp (Λ x) ∂P') •
      cexp (⟪X x, u⟫ * I)) = fun ω' ↦ cexp ((⟪u, X ω'⟫ : ℂ) * I + Λ ω') by
      ext ω'; rw [hmgf1, div_one, real_smul, Complex.ofReal_exp, ← Complex.exp_add,
        real_inner_comm]; congr 1; ring]
  rw [bivariate_gaussian_cexp_i_add (Y₁ := fun ω' ↦ ⟪u, X ω'⟫) (Y₂ := Λ) (m₁ := ⟪u, μ⟫)
    (s₁ := ⟪u, S.toEuclideanLin u⟫) (c := ⟪u, τ⟫) (v := v) fun a b ↦ by
      obtain ⟨w, hw, hlaw⟩ := hpair (a • u) b
      refine ⟨w, ?_, ?_⟩
      · rw [hw, inner_smul_left, map_smul, inner_smul_right, inner_smul_left]
        simp only [conj_trivial]; ring
      · rwa [show (fun ω' ↦ ⟪a • u, X ω'⟫ + b * Λ ω') = fun ω' ↦ a * ⟪u, X ω'⟫ + b * Λ ω' by
          ext _; rw [inner_smul_left]; simp,
          show ⟪a • u, μ⟫ - b * (v : ℝ) / 2 = a * ⟪u, μ⟫ - b * (v : ℝ) / 2 by
            rw [inner_smul_left]; simp] at hlaw]
  congr 1
  rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.inner_toEuclideanCLM,
    inner_add_right (𝕜 := ℝ)]

section ShiftTheorems
variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P Q : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  [∀ i, IsProbabilityMeasure (Q i)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
  [IsProbabilityMeasure P'] {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''}
  [IsProbabilityMeasure P''] {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]

/-- **Le Cam's Third Lemma, Part (2)** (Multivariate Gaussian Shift Formula): joint convergence of
`(X_seq i, Λ_seq i)` under `P i` to a joint Gaussian `(X, Λ)` with cross-covariance `τ` and uniform
event approximation of `Q i` shifts the `Q i`-limit law to `multivariateGaussian (μ + τ) S`. -/
theorem tendstoInDistribution_multivariateGaussian_shift
    {X_seq : (i : ι) → Ω i → EuclideanSpace ℝ I₀} {Λ_seq : (i : ι) → Ω i → ℝ}
    {X : Ω' → EuclideanSpace ℝ I₀} {Λ : Ω' → ℝ} {W : Ω'' → EuclideanSpace ℝ I₀}
    {μ τ : EuclideanSpace ℝ I₀} {S : Matrix I₀ I₀ ℝ} {v : ℝ≥0} {b : ι → ℝ}
    (hS : S.PosSemidef)
    (hJoint : TendstoInDistribution (fun i ω ↦ (X_seq i ω, Λ_seq i ω)) l
      (fun ω' ↦ (X ω', Λ ω')) P P')
    (hpair : ∀ (u : EuclideanSpace ℝ I₀) (s : ℝ),
      ∃ w : ℝ≥0, (w : ℝ) = ⟪u, S.toEuclideanLin u⟫ + 2 * s * ⟪u, τ⟫ + s ^ 2 * (v : ℝ) ∧
        HasLaw (fun ω' ↦ ⟪u, X ω'⟫ + s * Λ ω') (gaussianReal (⟪u, μ⟫ - s * (v : ℝ) / 2) w) P')
    (hW : HasLaw W (multivariateGaussian (μ + τ) S) P'')
    (hX_Q : ∀ i, AEMeasurable (X_seq i) (Q i))
    (hexp_int : ∀ i, Integrable (fun ω ↦ Real.exp (Λ_seq i ω)) (P i))
    (hb : Tendsto b l (𝓝 0))
    (happrox : ∀ᶠ i in l, ∀ A : Set (Ω i), MeasurableSet A →
      |(Q i).real A - ∫ ω in A, Real.exp (Λ_seq i ω) ∂(P i)| ≤ b i) :
    TendstoInDistribution X_seq l W Q P'' := by
  obtain ⟨w0, hw0_eq, hΛ_raw⟩ := hpair 0 1
  have hΛ_law : HasLaw Λ (gaussianReal (-(v : ℝ) / 2) v) P' := by
    have hv_eq : w0 = v := by ext; simpa using hw0_eq
    simpa [hv_eq, neg_div] using hΛ_raw
  obtain ⟨hexpΛ_int, hexpΛ_eq1⟩ :=
    integrable_and_integral_exp_of_hasLaw_gaussianReal hΛ_law
  let Q' : Measure Ω' := P'.withDensity (fun ω' ↦ ENNReal.ofReal (Real.exp (Λ ω')))
  let _ : IsProbabilityMeasure Q' := isProbabilityMeasure_withDensity_of_integral_eq_one
    (ae_of_all _ fun _ ↦ Real.exp_nonneg _) hexpΛ_int hexpΛ_eq1
  have h_tilt : TendstoInDistribution X_seq l X Q Q' :=
    tendstoInDistribution_withDensity_of_approx_density
      (hJoint.continuous_comp (g := fun p : EuclideanSpace ℝ I₀ × ℝ ↦ (p.1, Real.exp p.2))
        (continuous_fst.prodMk (Real.continuous_exp.comp continuous_snd)))
      hX_Q (fun _ _ ↦ Real.exp_nonneg _) hexp_int (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
      hexpΛ_int hexpΛ_eq1 hb happrox
  have hmap_eq : Q'.map X = P''.map W :=
    (withDensity_exp_map_eq_multivariateGaussian hS
      (measurable_fst.comp_aemeasurable hJoint.aemeasurable_limit) hpair).trans hW.map_eq.symm
  refine ⟨hX_Q, hW.aemeasurable, ?_⟩
  exact ((Measure.toProbabilityMeasure_inj _ _).mpr hmap_eq) ▸ h_tilt.tendsto

/-- Eventual absolute-continuity corollary of the multivariate Gaussian shift formula. -/
theorem tendstoInDistribution_multivariateGaussian_shift_of_eventually_ac
    {X_seq : (i : ι) → Ω i → EuclideanSpace ℝ I₀} {Λ_seq : (i : ι) → Ω i → ℝ}
    {X : Ω' → EuclideanSpace ℝ I₀} {Λ : Ω' → ℝ} {W : Ω'' → EuclideanSpace ℝ I₀}
    {μ τ : EuclideanSpace ℝ I₀} {S : Matrix I₀ I₀ ℝ} {v : ℝ≥0}
    (hS : S.PosSemidef)
    (hJoint : TendstoInDistribution (fun i ω ↦ (X_seq i ω, Λ_seq i ω)) l
      (fun ω' ↦ (X ω', Λ ω')) P P')
    (hpair : ∀ (u : EuclideanSpace ℝ I₀) (s : ℝ),
      ∃ w : ℝ≥0, (w : ℝ) = ⟪u, S.toEuclideanLin u⟫ + 2 * s * ⟪u, τ⟫ + s ^ 2 * (v : ℝ) ∧
        HasLaw (fun ω' ↦ ⟪u, X ω'⟫ + s * Λ ω') (gaussianReal (⟪u, μ⟫ - s * (v : ℝ) / 2) w) P')
    (hW : HasLaw W (multivariateGaussian (μ + τ) S) P'') (hX_Q : ∀ i, AEMeasurable (X_seq i) (Q i))
    (hac : ∀ᶠ i in l, Q i ≪ P i)
    (hrn : ∀ᶠ i in l,
      (fun ω ↦ ((Q i).rnDeriv (P i) ω).toReal) =ᵐ[P i] fun ω ↦ Real.exp (Λ_seq i ω)) :
    TendstoInDistribution X_seq l W Q P'' := by
  classical
  let Λ' : (i : ι) → Ω i → ℝ := fun i ↦
    if (Q i ≪ P i) ∧ ((fun ω ↦ ((Q i).rnDeriv (P i) ω).toReal) =ᵐ[P i] fun ω ↦ Real.exp (Λ_seq i ω))
    then Λ_seq i else fun _ ↦ 0
  have hXL'_meas (i : ι) : AEMeasurable (fun ω ↦ (X_seq i ω, Λ' i ω)) (P i) := by
    dsimp only [Λ']; split_ifs
    · exact hJoint.forall_aemeasurable i
    · exact (measurable_fst.comp_aemeasurable (hJoint.forall_aemeasurable i)).prodMk
        aemeasurable_const
  refine tendstoInDistribution_multivariateGaussian_shift hS
    { forall_aemeasurable := hXL'_meas
      aemeasurable_limit := hJoint.aemeasurable_limit
      tendsto := hJoint.tendsto.congr' (by
        filter_upwards [hac, hrn] with i h1 h2
        have hΛ' : Λ' i = Λ_seq i := by simp [Λ', h1, h2]
        exact Subtype.ext (congrArg (Measure.map · (P i))
          (by simp [hΛ'] : (fun ω ↦ (X_seq i ω, Λ_seq i ω)) = fun ω ↦ (X_seq i ω, Λ' i ω)))) }
    hpair hW hX_Q (fun i ↦ by
      dsimp only [Λ']; split_ifs with h
      · exact Measure.integrable_toReal_rnDeriv.congr h.2
      · simp only [Real.exp_zero]; exact integrable_const 1)
    (b := fun _ ↦ 0) tendsto_const_nhds ?_
  filter_upwards [hac, hrn] with i h1 h2 A hA
  have hΛ' : Λ' i = Λ_seq i := by simp [Λ', h1, h2]
  have hint : ∫ ω in A, Real.exp (Λ_seq i ω) ∂(P i) = (Q i).real A := by
    rw [← Measure.setIntegral_toReal_rnDeriv h1 A]
    exact setIntegral_congr_ae hA (by filter_upwards [h2] with ω hω _ using hω.symm)
  simp [hΛ', hint]

/-- **Affine-Score LAN Specialization of Le Cam's Third Lemma**: linear-quadratic log-likelihood
expansion in `Δ_seq i` shifts its limit law by `I_mat.toEuclideanLin h` under `Q i`. -/
theorem tendstoInDistribution_multivariateGaussian_shift_of_linear_expansion
    [l.IsCountablyGenerated]
    {Δ_seq : (i : ι) → Ω i → EuclideanSpace ℝ I₀} {Λ_seq R_seq : (i : ι) → Ω i → ℝ}
    {Δ : Ω' → EuclideanSpace ℝ I₀} {W : Ω'' → EuclideanSpace ℝ I₀}
    {μ h : EuclideanSpace ℝ I₀} {I_mat : Matrix I₀ I₀ ℝ}
    (hI : I_mat.PosSemidef) (hΔ_dist : TendstoInDistribution Δ_seq l Δ P P')
    (hΔ_law : HasLaw Δ (multivariateGaussian μ I_mat) P')
    (hW : HasLaw W (multivariateGaussian (μ + I_mat.toEuclideanLin h) I_mat) P'')
    (hΔ_Q : ∀ i, AEMeasurable (Δ_seq i) (Q i)) (hΛ_meas : ∀ i, AEMeasurable (Λ_seq i) (P i))
    (hΛ_exp : ∀ᶠ i in l, ∀ ω,
      Λ_seq i ω = ⟪h, Δ_seq i ω⟫ - ⟪h, μ⟫ - ⟪h, I_mat.toEuclideanLin h⟫ / 2 + R_seq i ω)
    (hR_prob : ∀ ε > 0, Tendsto (fun i ↦ (P i).real {ω | ε ≤ |R_seq i ω|}) l (𝓝 0))
    (hac : ∀ᶠ i in l, Q i ≪ P i)
    (hrn : ∀ᶠ i in l,
      (fun ω ↦ ((Q i).rnDeriv (P i) ω).toReal) =ᵐ[P i] fun ω ↦ Real.exp (Λ_seq i ω)) :
    TendstoInDistribution Δ_seq l W Q P'' := by
  let linScore : EuclideanSpace ℝ I₀ → ℝ :=
    fun x ↦ ⟪h, x⟫ - ⟪h, μ⟫ - ⟪h, I_mat.toEuclideanLin h⟫ / 2
  have hJoint0 : TendstoInDistribution (fun i ω ↦ (Δ_seq i ω, linScore (Δ_seq i ω))) l
      (fun ω' ↦ (Δ ω', linScore (Δ ω'))) P P' :=
    hΔ_dist.continuous_comp (g := fun x ↦ (x, linScore x))
      (continuous_id.prodMk (((continuous_const.inner continuous_id).sub continuous_const).sub
        continuous_const))
  have hJoint : TendstoInDistribution (fun i ω ↦ (Δ_seq i ω, Λ_seq i ω)) l
      (fun ω' ↦ (Δ ω', linScore (Δ ω'))) P P' := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hJoint0
      (fun i ↦ (hΔ_dist.forall_aemeasurable i).prodMk (hΛ_meas i)) fun ε hε ↦ ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hR_prob ε hε)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hΛ_exp] with i hi
    refine measureReal_mono fun ω hω ↦ ?_
    have hdist : dist (Δ_seq i ω, Λ_seq i ω) (Δ_seq i ω, linScore (Δ_seq i ω)) = |R_seq i ω| := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _), hi ω]
      dsimp only [linScore]; congr 1; ring
    rwa [Set.mem_ofPred_eq, hdist] at hω
  let v_nn : ℝ≥0 := ⟨⟪h, I_mat.toEuclideanLin h⟫, by
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.inner_toEuclideanCLM]
    exact hI.dotProduct_mulVec_nonneg h.ofLp⟩
  refine tendstoInDistribution_multivariateGaussian_shift_of_eventually_ac
    (S := I_mat) (μ := μ) (τ := I_mat.toEuclideanLin h) (v := v_nn)
    hI hJoint (fun u s ↦ ?_) hW hΔ_Q hac hrn
  let v_vec : EuclideanSpace ℝ I₀ := u + s • h
  let L_dual : EuclideanSpace ℝ I₀ →L[ℝ] ℝ :=
    InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ I₀) v_vec
  have hL_gauss : HasGaussianLaw (L_dual ∘ Δ) P' := hΔ_law.hasGaussianLaw.map L_dual
  have hL_mean : P'[L_dual ∘ Δ] = ⟪v_vec, μ⟫ := by
    rw [hΔ_law.integral_comp L_dual.continuous.aestronglyMeasurable,
      ContinuousLinearMap.integral_comp_comm L_dual IsGaussian.integrable_fun_id,
      integral_id_multivariateGaussian]
    rfl
  have hL_var : Var[L_dual ∘ Δ; P'] =
      ⟪u, I_mat.toEuclideanLin u⟫ + 2 * s * ⟪u, I_mat.toEuclideanLin h⟫ + s ^ 2 * (v_nn : ℝ) := by
    rw [((hasLaw_map L_dual.continuous.measurable.aemeasurable).comp hΔ_law).variance_eq,
      variance_map aemeasurable_id L_dual.continuous.measurable.aemeasurable]
    change Var[fun x ↦ ⟪v_vec, x⟫; multivariateGaussian μ I_mat] = _
    rw [← covarianceBilin_self IsGaussian.memLp_two_id, covarianceBilin_multivariateGaussian hI,
      ← Matrix.inner_toEuclideanCLM, Matrix.toEuclideanCLM_apply]
    have hsymm : ⟪h, I_mat.toEuclideanLin u⟫ = ⟪u, I_mat.toEuclideanLin h⟫ := by
      have hT : I_matᵀ = I_mat := by simpa using hI.isHermitian.eq
      rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ) I_mat h,
        Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]
    have hv_coe : (v_nn : ℝ) = ⟪h, I_mat.toEuclideanLin h⟫ := rfl
    rw [hv_coe]
    simp only [v_vec, inner_add_left, inner_smul_left, map_add, map_smul,
      inner_add_right, inner_smul_right, conj_trivial, hsymm]
    ring
  refine ⟨Var[L_dual ∘ Δ; P'].toNNReal, ?_, ?_⟩
  · rw [Real.coe_toNNReal _ (variance_nonneg _ _), hL_var]
  · have hL_law : HasLaw (fun ω' ↦ ⟪v_vec, Δ ω'⟫)
        (gaussianReal ⟪v_vec, μ⟫ Var[L_dual ∘ Δ; P'].toNNReal) P' :=
      ⟨by fun_prop, by change P'.map (L_dual ∘ Δ) = _; rw [hL_gauss.map_eq_gaussianReal, hL_mean]⟩
    let c_shift : ℝ := -(s * ⟪h, μ⟫ + s * (v_nn : ℝ) / 2)
    have hshift := gaussianReal_add_const hL_law c_shift
    have hv_coe : (v_nn : ℝ) = ⟪h, I_mat.toEuclideanLin h⟫ := rfl
    rwa [show (fun ω' ↦ ⟪v_vec, Δ ω'⟫ + c_shift) = fun ω' ↦ ⟪u, Δ ω'⟫ + s * linScore (Δ ω') by
        ext ω'; dsimp only [v_vec, c_shift, linScore]; rw [hv_coe, inner_add_left, inner_smul_left]
        simp only [conj_trivial]; ring,
      show ⟪v_vec, μ⟫ + c_shift = ⟪u, μ⟫ - s * (v_nn : ℝ) / 2 by
        simp only [v_vec, c_shift, inner_add_left, inner_smul_left, conj_trivial]; ring] at hshift
end ShiftTheorems
end MultivariateGaussianShift

end ProbabilityTheory

end
