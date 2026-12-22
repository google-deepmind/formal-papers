module

public import PaperLib.Analysis.HomogeneousGroup.Defs
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-!
# Complex Measure Convolution, Minkowski–Young Bounds, Associativity, and Dirac Singularity

This module develops finite complex Borel measure calculus, dilated measures, left group
convolution with finite measures and $L^1$ kernels, Minkowski–Young $L^p$ bounds ($1 \le p \le
\infty$), Fubini associativity, $L^2$-adjoint formulas, and Dirac mutual singularity on a
homogeneous group `HomogeneousGroup`.

## Main declarations

- `HomogeneousGroup.complexMeasureVar`, `HomogeneousGroup.complexMeasureMass`,
  `HomogeneousGroup.norm_apply_le_complexMeasureVar`, `HomogeneousGroup.complexIntegral`,
  `HomogeneousGroup.norm_complexIntegral_le`, `HomogeneousGroup.enorm_complexIntegral_le`,
  `HomogeneousGroup.complexIntegral_add`, `HomogeneousGroup.complexIntegral_smul`,
  `HomogeneousGroup.complexIntegral_congr_ae`: Jordan-part total variation upper bound, mass, and
  complex measure integration.
- `HomogeneousGroup.ofFiniteMeasure`, `HomogeneousGroup.ofIntegrable`,
  `HomogeneousGroup.HasCompactSupportMeasure`,
  `HomogeneousGroup.exists_ball_support_of_hasCompactSupportMeasure`: canonical embeddings of
  finite positive measures and $L^1$ densities into `ComplexMeasure G`, and compact support.
- `HomogeneousGroup.dilatedMeasure`, `HomogeneousGroup.dilatedComplexMeasure`,
  `HomogeneousGroup.complexIntegral_dilatedComplexMeasure`,
  `HomogeneousGroup.dilatedComplexMeasure_ofIntegrable`: anisotropic measure dilation and
  compatibility with $L^1$ kernel dilation.
- `HomogeneousGroup.haarConv`, `HomogeneousGroup.leftMeasureConv`,
  `HomogeneousGroup.leftComplexMeasureConv`,
  `HomogeneousGroup.eLpNorm_leftMeasureConv_le`, `HomogeneousGroup.memLp_leftMeasureConv`,
  `HomogeneousGroup.eLpNorm_leftComplexMeasureConv_le`,
  `HomogeneousGroup.memLp_leftComplexMeasureConv`,
  `HomogeneousGroup.leftComplexMeasureConvCLM`, `HomogeneousGroup.haarConvCLM`:
  pointwise and bounded $L^p$ convolution operators ($1 \le p \le \infty$) with Minkowski–Young
  norm bounds.
- `HomogeneousGroup.smoothedKernel`, `HomogeneousGroup.integrable_smoothedKernel`,
  `HomogeneousGroup.leftComplexMeasureConv_haarConv_ae_eq`,
  `HomogeneousGroup.leftComplexMeasureConvCLM_comp_haarConvCLM`,
  `HomogeneousGroup.smoothedKernel_dilatedComplexMeasure`,
  `HomogeneousGroup.adjoint_haarConvCLM`: measure–kernel smoothing, Fubini associativity,
  dilation equivariance, and $L^2$-adjoint formula.
- `HomogeneousGroup.haarMeasure_singleton_eq_zero`,
  `HomogeneousGroup.not_absolutelyContinuous_dirac_haarMeasure`,
  `HomogeneousGroup.not_exists_density_dirac_haarMeasure`: non-atomicity of Haar measure and
  impossibility of representing a Dirac mass by an $L^1$ density on any nontrivial homogeneous
  group.

## References

* Duván Cardona, Julio Delgado, Michael Ruzhansky, *Boundedness of the dyadic maximal function
  on graded Lie groups*, arXiv:2301.08964 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology ComplexOrder InnerProductSpace

namespace HomogeneousGroup

/-! ### Jordan Decomposition, Complex Integration, and Canonical Embeddings -/

section MeasurableComplexMeasures

variable {G : Type*} [MeasurableSpace G]

/-- Positive finite measure dominating the four canonical Jordan parts of a complex measure
$\sigma$: $\lvert\sigma\rvert_J := \sigma_{\mathrm{re}}^+ + \sigma_{\mathrm{re}}^- +
\sigma_{\mathrm{im}}^+ + \sigma_{\mathrm{im}}^-$. -/
noncomputable def complexMeasureVar (σ : ComplexMeasure G) : Measure G :=
  σ.re.toJordanDecomposition.posPart + σ.re.toJordanDecomposition.negPart +
    σ.im.toJordanDecomposition.posPart + σ.im.toJordanDecomposition.negPart

/-- Definitional unfolding of `HomogeneousGroup.complexMeasureVar`. -/
theorem complexMeasureVar_def (σ : ComplexMeasure G) :
    complexMeasureVar σ =
      σ.re.toJordanDecomposition.posPart + σ.re.toJordanDecomposition.negPart +
        σ.im.toJordanDecomposition.posPart + σ.im.toJordanDecomposition.negPart := rfl

/-- `complexMeasureVar σ` is a finite measure. -/
instance instIsFiniteMeasureComplexMeasureVar (σ : ComplexMeasure G) :
    IsFiniteMeasure (complexMeasureVar σ) := by
  rw [complexMeasureVar_def]; infer_instance

/-- Total Jordan mass of a complex measure $\sigma$. -/
noncomputable def complexMeasureMass (σ : ComplexMeasure G) : ℝ :=
  (complexMeasureVar σ Set.univ).toReal

/-- Definitional unfolding of `HomogeneousGroup.complexMeasureMass`. -/
theorem complexMeasureMass_def (σ : ComplexMeasure G) :
    complexMeasureMass σ = (complexMeasureVar σ Set.univ).toReal := rfl

/-- `complexMeasureMass σ` is nonnegative. -/
theorem complexMeasureMass_nonneg (σ : ComplexMeasure G) : 0 ≤ complexMeasureMass σ :=
  ENNReal.toReal_nonneg

@[simp, grind =]
theorem complexMeasureVar_zero : complexMeasureVar (0 : ComplexMeasure G) = 0 := by
  rw [complexMeasureVar_def, map_zero ComplexMeasure.re, map_zero ComplexMeasure.im,
    SignedMeasure.toJordanDecomposition_zero]; simp

@[simp, grind =]
theorem complexMeasureMass_zero : complexMeasureMass (0 : ComplexMeasure G) = 0 := by
  simp [complexMeasureMass_def]

private theorem re_posPart_le_var (σ : ComplexMeasure G) :
    σ.re.toJordanDecomposition.posPart ≤ complexMeasureVar σ :=
  Measure.le_add_right (Measure.le_add_right (Measure.le_add_right le_rfl))

private theorem re_negPart_le_var (σ : ComplexMeasure G) :
    σ.re.toJordanDecomposition.negPart ≤ complexMeasureVar σ :=
  Measure.le_add_right (Measure.le_add_right (Measure.le_add_left le_rfl))

private theorem im_posPart_le_var (σ : ComplexMeasure G) :
    σ.im.toJordanDecomposition.posPart ≤ complexMeasureVar σ :=
  Measure.le_add_right (Measure.le_add_left le_rfl)

private theorem im_negPart_le_var (σ : ComplexMeasure G) :
    σ.im.toJordanDecomposition.negPart ≤ complexMeasureVar σ :=
  Measure.le_add_left le_rfl

/-- For every measurable set $s$, $\|\sigma(s)\| \le (\mathrm{complexMeasureVar}\,\sigma)(s)$. -/
theorem norm_apply_le_complexMeasureVar (σ : ComplexMeasure G) (s : Set G) :
    ‖σ s‖ ≤ (complexMeasureVar σ s).toReal := by
  by_cases hs : MeasurableSet s
  · have habs : ∀ t : SignedMeasure G, |t s| ≤
        (t.toJordanDecomposition.posPart s).toReal + (t.toJordanDecomposition.negPart s).toReal :=
      fun t ↦ by
        rw [SignedMeasure.apply_eq_posPart_real_sub_negPart_real t hs,
          measureReal_def, measureReal_def]
        exact (abs_sub _ _).trans (by
          rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg])
    have hvar : (complexMeasureVar σ s).toReal =
        (σ.re.toJordanDecomposition.posPart s).toReal +
          (σ.re.toJordanDecomposition.negPart s).toReal +
          (σ.im.toJordanDecomposition.posPart s).toReal +
          (σ.im.toJordanDecomposition.negPart s).toReal := by
      rw [complexMeasureVar_def]; simp only [FunLike.coe_add, Pi.add_apply]
      rw [ENNReal.toReal_add (by finiteness) (measure_ne_top _ _),
        ENNReal.toReal_add (by finiteness) (measure_ne_top _ _),
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    have hre : |(σ s).re| ≤ _ := habs σ.re
    have him : |(σ s).im| ≤ _ := habs σ.im
    exact (Complex.norm_le_abs_re_add_abs_im (σ s)).trans (by linarith)
  · rw [σ.not_measurable hs, norm_zero]; exact ENNReal.toReal_nonneg

/-- Bochner integral of a complex-vector-valued function against a complex measure $\sigma$,
defined via its four canonical Jordan parts. -/
noncomputable def complexIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (σ : ComplexMeasure G) (f : G → E) : E :=
  (∫ y, f y ∂σ.re.toJordanDecomposition.posPart) -
    (∫ y, f y ∂σ.re.toJordanDecomposition.negPart) +
    Complex.I • ((∫ y, f y ∂σ.im.toJordanDecomposition.posPart) -
      (∫ y, f y ∂σ.im.toJordanDecomposition.negPart))

/-- Definitional unfolding of `HomogeneousGroup.complexIntegral`. -/
theorem complexIntegral_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (σ : ComplexMeasure G) (f : G → E) :
    complexIntegral σ f =
      (∫ y, f y ∂σ.re.toJordanDecomposition.posPart) -
        (∫ y, f y ∂σ.re.toJordanDecomposition.negPart) +
        Complex.I • ((∫ y, f y ∂σ.im.toJordanDecomposition.posPart) -
          (∫ y, f y ∂σ.im.toJordanDecomposition.negPart)) := rfl

section ComplexIntegralProps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

@[simp, grind =]
theorem complexIntegral_zero (σ : ComplexMeasure G) :
    complexIntegral σ (fun _ : G ↦ (0 : E)) = 0 := by simp [complexIntegral_def]

@[simp, grind =]
theorem complexIntegral_zero_measure (f : G → E) :
    complexIntegral (0 : ComplexMeasure G) f = 0 := by
  rw [complexIntegral_def, map_zero ComplexMeasure.re, map_zero ComplexMeasure.im,
    SignedMeasure.toJordanDecomposition_zero]; simp

/-- Additivity of `complexIntegral` for functions integrable against `complexMeasureVar σ`. -/
theorem complexIntegral_add {σ : ComplexMeasure G} {f g : G → E}
    (hf : Integrable f (complexMeasureVar σ)) (hg : Integrable g (complexMeasureVar σ)) :
    complexIntegral σ (fun y ↦ f y + g y) = complexIntegral σ f + complexIntegral σ g := by
  rw [complexIntegral_def, complexIntegral_def, complexIntegral_def,
    integral_add (hf.mono_measure (re_posPart_le_var σ)) (hg.mono_measure (re_posPart_le_var σ)),
    integral_add (hf.mono_measure (re_negPart_le_var σ)) (hg.mono_measure (re_negPart_le_var σ)),
    integral_add (hf.mono_measure (im_posPart_le_var σ)) (hg.mono_measure (im_posPart_le_var σ)),
    integral_add (hf.mono_measure (im_negPart_le_var σ)) (hg.mono_measure (im_negPart_le_var σ))]
  module

/-- Complex scalar homogeneity of `complexIntegral`. -/
theorem complexIntegral_smul (σ : ComplexMeasure G) (c : ℂ) (f : G → E) :
    complexIntegral σ (fun y ↦ c • f y) = c • complexIntegral σ f := by
  rw [complexIntegral_def, complexIntegral_def]; simp_rw [integral_smul]; module

/-- Almost-everywhere congruence for `complexIntegral` with respect to `complexMeasureVar σ`. -/
theorem complexIntegral_congr_ae {σ : ComplexMeasure G} {f g : G → E}
    (h : f =ᵐ[complexMeasureVar σ] g) :
    complexIntegral σ f = complexIntegral σ g := by
  rw [complexIntegral_def, complexIntegral_def,
    integral_congr_ae (Measure.absolutelyContinuous_of_le (re_posPart_le_var σ) h),
    integral_congr_ae (Measure.absolutelyContinuous_of_le (re_negPart_le_var σ) h),
    integral_congr_ae (Measure.absolutelyContinuous_of_le (im_posPart_le_var σ) h),
    integral_congr_ae (Measure.absolutelyContinuous_of_le (im_negPart_le_var σ) h)]

/-- Extended-norm triangle inequality for `complexIntegral`. -/
theorem enorm_complexIntegral_le (σ : ComplexMeasure G) (f : G → E) :
    ‖complexIntegral σ f‖ₑ ≤ ∫⁻ y, ‖f y‖ₑ ∂complexMeasureVar σ := by
  have hI : ‖Complex.I‖ₑ = 1 := by simp [ENorm.eNorm]
  rw [complexIntegral_def, complexMeasureVar_def]
  have h1 : ‖(∫ y, f y ∂σ.re.toJordanDecomposition.posPart) -
      (∫ y, f y ∂σ.re.toJordanDecomposition.negPart) +
      Complex.I • ((∫ y, f y ∂σ.im.toJordanDecomposition.posPart) -
        (∫ y, f y ∂σ.im.toJordanDecomposition.negPart))‖ₑ ≤
      (‖∫ y, f y ∂σ.re.toJordanDecomposition.posPart‖ₑ +
        ‖∫ y, f y ∂σ.re.toJordanDecomposition.negPart‖ₑ) +
      (‖∫ y, f y ∂σ.im.toJordanDecomposition.posPart‖ₑ +
        ‖∫ y, f y ∂σ.im.toJordanDecomposition.negPart‖ₑ) :=
    (eNorm_add_le _ _).trans (add_le_add eNorm_sub_le
      (by rw [eNorm_smul, hI, one_mul]; exact eNorm_sub_le))
  refine h1.trans ((add_le_add (add_le_add (eNorm_integral_le_lintegral_eNorm f)
    (eNorm_integral_le_lintegral_eNorm f)) (add_le_add (eNorm_integral_le_lintegral_eNorm f)
    (eNorm_integral_le_lintegral_eNorm f))).trans_eq ?_)
  simp only [lintegral_add_measure]; abel

/-- Norm triangle inequality for `complexIntegral` of `complexMeasureVar σ`-integrable
functions. -/
theorem norm_complexIntegral_le {σ : ComplexMeasure G} {f : G → E}
    (hf : Integrable f (complexMeasureVar σ)) :
    ‖complexIntegral σ f‖ ≤ ∫ y, ‖f y‖ ∂complexMeasureVar σ := by
  have hle := ENNReal.toReal_mono hf.2.ne (enorm_complexIntegral_le σ f)
  rwa [toReal_eNorm, ← ofReal_integral_norm_eq_lintegral_eNorm hf,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)] at hle

end ComplexIntegralProps

/-- Canonical embedding of a finite positive measure $\mu$ into `ComplexMeasure G`. -/
noncomputable def ofFiniteMeasure (μ : Measure G) [IsFiniteMeasure μ] : ComplexMeasure G :=
  μ.toSignedMeasure.toComplexMeasure 0

/-- Definitional unfolding of `HomogeneousGroup.ofFiniteMeasure`. -/
theorem ofFiniteMeasure_def (μ : Measure G) [IsFiniteMeasure μ] :
    ofFiniteMeasure μ = μ.toSignedMeasure.toComplexMeasure 0 := rfl

@[simp, grind =]
theorem ofFiniteMeasure_re (μ : Measure G) [IsFiniteMeasure μ] :
    (ofFiniteMeasure μ).re = μ.toSignedMeasure := rfl

@[simp, grind =]
theorem ofFiniteMeasure_im (μ : Measure G) [IsFiniteMeasure μ] :
    (ofFiniteMeasure μ).im = 0 := rfl

private theorem toJordanDecomposition_toSignedMeasure_of_finite (μ : Measure G)
    [IsFiniteMeasure μ] :
    μ.toSignedMeasure.toJordanDecomposition = ⟨μ, 0, Measure.MutuallySingular.zero_right⟩ :=
  SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])

@[simp, grind =]
theorem complexMeasureVar_ofFiniteMeasure (μ : Measure G) [IsFiniteMeasure μ] :
    complexMeasureVar (ofFiniteMeasure μ) = μ := by
  rw [complexMeasureVar_def, ofFiniteMeasure_re, ofFiniteMeasure_im,
    toJordanDecomposition_toSignedMeasure_of_finite, SignedMeasure.toJordanDecomposition_zero]; simp

/-- Upper bound `complexMeasureVar (ofFiniteMeasure μ) ≤ μ`. -/
theorem complexMeasureVar_ofFiniteMeasure_le (μ : Measure G) [IsFiniteMeasure μ] :
    complexMeasureVar (ofFiniteMeasure μ) ≤ μ := (complexMeasureVar_ofFiniteMeasure μ).le

@[simp, grind =]
theorem complexIntegral_ofFiniteMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μ : Measure G) [IsFiniteMeasure μ] (f : G → E) :
    complexIntegral (ofFiniteMeasure μ) f = ∫ y, f y ∂μ := by
  rw [complexIntegral_def, ofFiniteMeasure_re, ofFiniteMeasure_im,
    toJordanDecomposition_toSignedMeasure_of_finite, SignedMeasure.toJordanDecomposition_zero]; simp

private theorem toJordanDecomposition_withDensityᵥ_real {μ : Measure G} {g : G → ℝ}
    (hg : Integrable g μ) :
    SignedMeasure.toJordanDecomposition (μ.withDensityᵥ g) =
      @JordanDecomposition.mk G _
        (μ.withDensity fun x ↦ ENNReal.ofReal (g x))
        (μ.withDensity fun x ↦ ENNReal.ofReal (-g x))
        (isFiniteMeasure_withDensity_ofReal hg.2) (isFiniteMeasure_withDensity_ofReal hg.neg.2)
        (by
          let gm := hg.1.mk g
          have hmeas : MeasurableSet {x : G | 0 ≤ gm x} :=
            measurableSet_le measurable_const hg.1.stronglyMeasurable_mk.measurable
          refine ⟨{x : G | 0 ≤ gm x}ᶜ, hmeas.compl, ?_, ?_⟩
          · rw [withDensity_apply _ hmeas.compl, ← lintegral_indicator hmeas.compl]
            refine (lintegral_eq_zero_iff'
              (hg.aemeasurable.ennreal_ofReal.indicator hmeas.compl)).mpr ?_
            filter_upwards [hg.1.ae_eq_mk] with x hx
            by_cases hmem : x ∈ {x : G | 0 ≤ gm x}ᶜ
            · have hlt : g x < 0 := by rw [hx]; exact not_le.mp hmem
              simp [Set.indicator_of_mem hmem, ENNReal.ofReal_of_nonpos hlt.le]
            · simp [Set.indicator_of_notMem hmem]
          · rw [compl_compl, withDensity_apply _ hmeas, ← lintegral_indicator hmeas]
            refine (lintegral_eq_zero_iff'
              (hg.neg.aemeasurable.ennreal_ofReal.indicator hmeas)).mpr ?_
            filter_upwards [hg.1.ae_eq_mk] with x hx
            by_cases hmem : x ∈ {x : G | 0 ≤ gm x}
            · have hge : 0 ≤ g x := by rw [hx]; exact hmem
              simp [Set.indicator_of_mem hmem, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hge)]
            · simp [Set.indicator_of_notMem hmem]) :=
  SignedMeasure.toJordanDecomposition_eq
    (withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hg)

private theorem integral_jordan_withDensityᵥ_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure G} {g : G → ℝ} {f : G → E}
    (hg : Integrable g μ) (hgf : Integrable (fun y ↦ g y • f y) μ) :
    (∫ y, f y ∂(SignedMeasure.toJordanDecomposition (μ.withDensityᵥ g)).posPart) -
      (∫ y, f y ∂(SignedMeasure.toJordanDecomposition (μ.withDensityᵥ g)).negPart) =
      ∫ y, g y • f y ∂μ := by
  have hneg_m : AEMeasurable (fun x ↦ ENNReal.ofReal (-g x)) μ := hg.neg.aemeasurable.ennreal_ofReal
  rw [toJordanDecomposition_withDensityᵥ_real hg]
  dsimp only
  rw [integral_withDensity_eq_integral_toReal_smul₀ hg.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul₀ hneg_m
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hpos_int : Integrable (fun y ↦ (ENNReal.ofReal (g y)).toReal • f y) μ :=
    (hgf.indicator
      (measurableSet_le (measurable_const (a := (0 : ℝ)))
        hg.1.stronglyMeasurable_mk.measurable)).congr
      (hg.1.ae_eq_mk.mono fun y hy ↦ by
        dsimp only; by_cases h0 : 0 ≤ g y
        · have h0' : y ∈ {y | (0 : ℝ) ≤ hg.1.mk g y} := by simpa [← hy] using h0
          simp [Set.indicator_of_mem h0', ENNReal.toReal_ofReal h0]
        · have h0' : y ∉ {y | (0 : ℝ) ≤ hg.1.mk g y} := by simpa [← hy] using h0
          push Not at h0; simp [Set.indicator_of_notMem h0', ENNReal.ofReal_of_nonpos h0.le])
  have hneg_int : Integrable (fun y ↦ (ENNReal.ofReal (-g y)).toReal • f y) μ :=
    (hgf.neg.indicator
      (measurableSet_lt hg.1.stronglyMeasurable_mk.measurable
        (measurable_const (a := (0 : ℝ))))).congr
      (hg.1.ae_eq_mk.mono fun y hy ↦ by
        dsimp only; by_cases h0 : g y < 0
        · have h0' : y ∈ {y | hg.1.mk g y < (0 : ℝ)} := by simpa [← hy] using h0
          simp [Set.indicator_of_mem h0', ENNReal.toReal_ofReal (neg_nonneg.mpr h0.le)]
        · have h0' : y ∉ {y | hg.1.mk g y < (0 : ℝ)} := by simpa [← hy] using h0
          push Not at h0
          simp [Set.indicator_of_notMem h0', ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h0)])
  rw [← integral_sub hpos_int hneg_int]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only; rw [← sub_smul]
  by_cases hy : 0 ≤ g y
  · rw [ENNReal.toReal_ofReal hy, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hy),
      ENNReal.toReal_zero, sub_zero]
  · push Not at hy
    rw [ENNReal.ofReal_of_nonpos hy.le, ENNReal.toReal_zero,
      ENNReal.toReal_ofReal (neg_nonneg.mpr hy.le), zero_sub, neg_neg]

end MeasurableComplexMeasures

section CompactSupport

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G]

/-- A complex measure $\sigma$ has **compact support** if its Jordan variation vanishes outside
some compact set $K \subseteq G$. -/
def HasCompactSupportMeasure (σ : ComplexMeasure G) : Prop :=
  ∃ K : Set G, IsCompact K ∧ complexMeasureVar σ Kᶜ = 0

/-- Definitional unfolding of `HomogeneousGroup.HasCompactSupportMeasure`. -/
theorem hasCompactSupportMeasure_def (σ : ComplexMeasure G) :
    HasCompactSupportMeasure σ ↔ ∃ K : Set G, IsCompact K ∧ complexMeasureVar σ Kᶜ = 0 := Iff.rfl

@[simp, grind =]
theorem hasCompactSupportMeasure_iff {σ : ComplexMeasure G} :
    HasCompactSupportMeasure σ ↔ ∃ K : Set G, IsCompact K ∧ complexMeasureVar σ Kᶜ = 0 := Iff.rfl

/-- Every Dirac mass $\delta_x$ has compact support. -/
theorem hasCompactSupportMeasure_ofFiniteMeasure_dirac [MeasurableSingletonClass G] (x : G) :
    HasCompactSupportMeasure (ofFiniteMeasure (Measure.dirac x)) :=
  ⟨{x}, isCompact_singleton, by
    rw [complexMeasureVar_ofFiniteMeasure, Measure.dirac_apply' _ (measurableSet_singleton x).compl]
    simp⟩

end CompactSupport

section ComplexMeasuresOnHomGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]

/-- Canonical embedding of an $L^1$ complex density $K \in L^1(G)$ into `ComplexMeasure G` as
$K(x)\,d\mu(x)$. -/
noncomputable def ofIntegrable (K : G → ℂ) (hK : Integrable K (haarMeasure G)) :
    ComplexMeasure G :=
  SignedMeasure.toComplexMeasure
    (have := isFiniteMeasure_withDensity_ofReal hK.re.2
     have := isFiniteMeasure_withDensity_ofReal hK.re.neg.2
     ((haarMeasure G).withDensity (fun x ↦ ENNReal.ofReal (K x).re)).toSignedMeasure -
       ((haarMeasure G).withDensity (fun x ↦ ENNReal.ofReal (-(K x).re))).toSignedMeasure)
    (have := isFiniteMeasure_withDensity_ofReal hK.im.2
     have := isFiniteMeasure_withDensity_ofReal hK.im.neg.2
     ((haarMeasure G).withDensity (fun x ↦ ENNReal.ofReal (K x).im)).toSignedMeasure -
       ((haarMeasure G).withDensity (fun x ↦ ENNReal.ofReal (-(K x).im))).toSignedMeasure)

/-- `ofIntegrable K hK` equals `SignedMeasure.toComplexMeasure` of the real and imaginary
`withDensityᵥ` signed measures. -/
theorem ofIntegrable_def (K : G → ℂ) (hK : Integrable K (haarMeasure G)) :
    ofIntegrable K hK =
      SignedMeasure.toComplexMeasure
        ((haarMeasure G).withDensityᵥ (fun x ↦ (K x).re))
        ((haarMeasure G).withDensityᵥ (fun x ↦ (K x).im)) := by
  have hKre : Integrable (fun x ↦ (K x).re) (haarMeasure G) := hK.re
  have hKim : Integrable (fun x ↦ (K x).im) (haarMeasure G) := hK.im
  unfold ofIntegrable
  rw [← withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hKre,
    ← withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hKim]

@[grind =]
theorem ofIntegrable_re (K : G → ℂ) (hK : Integrable K (haarMeasure G)) :
    (ofIntegrable K hK).re = (haarMeasure G).withDensityᵥ (fun x ↦ (K x).re) := by
  rw [ofIntegrable_def]; rfl

@[grind =]
theorem ofIntegrable_im (K : G → ℂ) (hK : Integrable K (haarMeasure G)) :
    (ofIntegrable K hK).im = (haarMeasure G).withDensityᵥ (fun x ↦ (K x).im) := by
  rw [ofIntegrable_def]; rfl

private theorem integrable_proj_smul_of_integrable_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {K : G → ℂ} (hK : Integrable K (haarMeasure G)) {f : G → E}
    (hKf : Integrable (fun y ↦ K y • f y) (haarMeasure G))
    (φ : ℂ → ℝ) (hφc : Continuous φ) (hφle : ∀ z : ℂ, |φ z| ≤ ‖z‖) :
    Integrable (fun y ↦ φ (K y) • f y) (haarMeasure G) := by
  have hratio : ∀ y, φ (K y) • f y = ((φ (K y) : ℂ) / K y) • (K y • f y) := fun y ↦ by
    by_cases hy : K y = 0
    · have hφ0 : φ 0 = 0 := abs_eq_zero.mp (le_antisymm (by simpa using hφle 0) (abs_nonneg _))
      simp [hy, hφ0]
    · rw [smul_smul, div_mul_cancel₀ _ hy, Complex.coe_smul]
  have hmeas : AEStronglyMeasurable (fun y ↦ φ (K y) • f y) (haarMeasure G) := by
    simp_rw [hratio]
    exact (((Complex.continuous_ofReal.comp hφc).measurable.comp_aemeasurable hK.aemeasurable).div
      hK.aemeasurable).aestronglyMeasurable.smul hKf.1
  refine hKf.norm.mono' hmeas (.of_forall fun y ↦ ?_)
  rw [norm_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hφle (K y)) (norm_nonneg _)

/-- Complex integration against `ofIntegrable K hK` agrees with Haar integration weighted by
$K$. -/
theorem complexIntegral_ofIntegrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K : G → ℂ} (hK : Integrable K (haarMeasure G)) {f : G → E}
    (hKf : Integrable (fun y ↦ K y • f y) (haarMeasure G)) :
    complexIntegral (ofIntegrable K hK) f = ∫ y, K y • f y ∂haarMeasure G := by
  have hKre : Integrable (fun y ↦ (K y).re) (haarMeasure G) := hK.re
  have hKim : Integrable (fun y ↦ (K y).im) (haarMeasure G) := hK.im
  have hKref := integrable_proj_smul_of_integrable_smul hK hKf Complex.re Complex.continuous_re
    Complex.abs_re_le_norm
  have hKimf := integrable_proj_smul_of_integrable_smul hK hKf Complex.im Complex.continuous_im
    Complex.abs_im_le_norm
  have hKimfI : Integrable (fun y ↦ Complex.I • ((K y).im • f y)) (haarMeasure G) :=
    hKimf.smul Complex.I
  rw [complexIntegral_def, ofIntegrable_re, ofIntegrable_im,
    integral_jordan_withDensityᵥ_real hKre hKref,
    integral_jordan_withDensityᵥ_real hKim hKimf, ← integral_smul, ← integral_add hKref hKimfI]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  calc (K y).re • f y + Complex.I • ((K y).im • f y)
    _ = ((K y).re : ℂ) • f y + (Complex.I * ((K y).im : ℂ)) • f y := by
        rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul]
    _ = (((K y).re : ℂ) + ((K y).im : ℂ) * Complex.I) • f y := by rw [← add_smul, mul_comm]
    _ = K y • f y := by rw [Complex.re_add_im]

/-- Every compactly supported complex Borel measure is supported inside a closed homogeneous
ball `{x | homNorm x ≤ R}` of some strictly positive radius $R > 0$. -/
theorem exists_ball_support_of_hasCompactSupportMeasure {σ : ComplexMeasure G}
    (hσ : HasCompactSupportMeasure σ) :
    ∃ R > 0, complexMeasureVar σ {x : G | R < homNorm x} = 0 := by
  obtain ⟨K, hK, hK0⟩ := hσ
  obtain ⟨M, hM⟩ := hK.bddAbove_image continuous_homNorm.continuousOn
  refine ⟨max 1 M, by positivity, measure_mono_null (fun x hx ↦ ?_) hK0⟩
  intro hxK
  exact not_lt.mpr ((hM ⟨x, hxK, rfl⟩).trans (le_max_right 1 M)) hx

/-- Pushforward of a positive Borel measure $\mu$ under anisotropic dilation $\delta_r$. -/
noncomputable def dilatedMeasure (r : ℝ) (μ : Measure G) : Measure G :=
  Measure.map (dilation r) μ

/-- Definitional unfolding of `HomogeneousGroup.dilatedMeasure`. -/
theorem dilatedMeasure_def (r : ℝ) (μ : Measure G) :
    dilatedMeasure r μ = Measure.map (dilation r) μ := rfl

/-- `dilatedMeasure r μ` is finite whenever `μ` is finite. -/
instance instIsFiniteMeasureDilatedMeasure (r : ℝ) (μ : Measure G) [IsFiniteMeasure μ] :
    IsFiniteMeasure (dilatedMeasure r μ) := by rw [dilatedMeasure_def]; infer_instance

/-- Pushforward of a complex Borel measure $\sigma$ under anisotropic dilation $\delta_r$. -/
noncomputable def dilatedComplexMeasure (r : ℝ) (σ : ComplexMeasure G) : ComplexMeasure G :=
  σ.map (dilation r)

/-- Definitional unfolding of `HomogeneousGroup.dilatedComplexMeasure`. -/
theorem dilatedComplexMeasure_def (r : ℝ) (σ : ComplexMeasure G) :
    dilatedComplexMeasure r σ = σ.map (dilation r) := rfl

private theorem map_re_eq (r : ℝ) (σ : ComplexMeasure G) :
    (dilatedComplexMeasure r σ).re = σ.re.map (dilation r) := by
  ext s hs
  change (dilatedComplexMeasure r σ s).re = (σ.re.map (dilation r)) s
  rw [dilatedComplexMeasure_def,
    VectorMeasure.map_apply σ (continuous_dilation r).measurable hs,
    VectorMeasure.map_apply σ.re (continuous_dilation r).measurable hs]; rfl

private theorem map_im_eq (r : ℝ) (σ : ComplexMeasure G) :
    (dilatedComplexMeasure r σ).im = σ.im.map (dilation r) := by
  ext s hs
  change (dilatedComplexMeasure r σ s).im = (σ.im.map (dilation r)) s
  rw [dilatedComplexMeasure_def,
    VectorMeasure.map_apply σ (continuous_dilation r).measurable hs,
    VectorMeasure.map_apply σ.im (continuous_dilation r).measurable hs]; rfl

private theorem toJordanDecomposition_map_dilation {r : ℝ} (hr : 0 < r) (s : SignedMeasure G) :
    SignedMeasure.toJordanDecomposition (s.map (dilation r)) =
      ⟨Measure.map (dilation r) s.toJordanDecomposition.posPart,
        Measure.map (dilation r) s.toJordanDecomposition.negPart,
        by
          obtain ⟨A, hA, hpos, hneg⟩ := s.toJordanDecomposition.mutuallySingular
          let e : G ≃ᵐ G := (dilationHomeomorph r hr).toMeasurableEquiv
          have hpreA : dilation r ⁻¹' (e.symm ⁻¹' A) = A := by
            ext x; simp [e, dilation_inv_dilation hr]
          have hpreAc : dilation r ⁻¹' (e.symm ⁻¹' A)ᶜ = Aᶜ := by
            ext x; simp [e, dilation_inv_dilation hr]
          refine ⟨e.symm ⁻¹' A, e.symm.measurable hA, ?_, ?_⟩
          · rw [Measure.map_apply (continuous_dilation r).measurable (e.symm.measurable hA),
              hpreA, hpos]
          · rw [Measure.map_apply (continuous_dilation r).measurable
              (e.symm.measurable hA).compl, hpreAc, hneg]⟩ := by
  refine SignedMeasure.toJordanDecomposition_eq ?_
  ext t ht
  rw [VectorMeasure.map_apply _ (continuous_dilation r).measurable ht,
    JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_sub_apply ht,
    measureReal_def, measureReal_def,
    Measure.map_apply (continuous_dilation r).measurable ht,
    Measure.map_apply (continuous_dilation r).measurable ht,
    SignedMeasure.apply_eq_posPart_real_sub_negPart_real s
      ((continuous_dilation r).measurable ht),
    measureReal_def, measureReal_def]

/-- For $r > 0$, the Jordan variation of `dilatedComplexMeasure r σ` equals the dilated Jordan
variation `dilatedMeasure r (complexMeasureVar σ)`. -/
theorem complexMeasureVar_dilatedComplexMeasure {r : ℝ} (hr : 0 < r) (σ : ComplexMeasure G) :
    complexMeasureVar (dilatedComplexMeasure r σ) = dilatedMeasure r (complexMeasureVar σ) := by
  have hm := (continuous_dilation (G := G) r).measurable
  rw [complexMeasureVar_def, map_re_eq, map_im_eq,
    toJordanDecomposition_map_dilation hr, toJordanDecomposition_map_dilation hr,
    dilatedMeasure_def, complexMeasureVar_def,
    Measure.map_add _ _ hm, Measure.map_add _ _ hm, Measure.map_add _ _ hm]

/-- For $r > 0$, the Jordan variation of `dilatedComplexMeasure r σ` is bounded by the dilated
Jordan variation. -/
theorem complexMeasureVar_dilatedComplexMeasure_le {r : ℝ} (hr : 0 < r) (σ : ComplexMeasure G) :
    complexMeasureVar (dilatedComplexMeasure r σ) ≤ dilatedMeasure r (complexMeasureVar σ) :=
  (complexMeasureVar_dilatedComplexMeasure hr σ).le

/-- Change of variables in `complexIntegral` under positive measure dilation ($r > 0$). -/
theorem complexIntegral_dilatedComplexMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r : ℝ} (hr : 0 < r) (σ : ComplexMeasure G) (f : G → E) :
    complexIntegral (dilatedComplexMeasure r σ) f =
      complexIntegral σ (fun y ↦ f (dilation r y)) := by
  let e : G ≃ᵐ G := (dilationHomeomorph r hr).toMeasurableEquiv
  have hmap : ∀ μ : Measure G, ∫ y, f y ∂Measure.map (dilation r) μ =
      ∫ y, f (dilation r y) ∂μ := fun μ ↦ integral_map_equiv e f
  rw [complexIntegral_def, complexIntegral_def, map_re_eq, map_im_eq,
    toJordanDecomposition_map_dilation hr, toJordanDecomposition_map_dilation hr]
  dsimp only; rw [hmap, hmap, hmap, hmap]

/-- Compatibility of measure dilation with $L^1$ kernel dilation: for $r > 0$ and
$K_r(y) = r^{-Q} K(\delta_{r^{-1}}(y))$, `dilatedComplexMeasure r (ofIntegrable K hK)` equals
`ofIntegrable K_r`. -/
theorem dilatedComplexMeasure_ofIntegrable {r : ℝ} (hr : 0 < r) {K : G → ℂ}
    (hK : Integrable K (haarMeasure G))
    (hKr : Integrable (fun y ↦ ((r ^ (-homDim G) : ℝ) : ℂ) * K (dilation r⁻¹ y))
      (haarMeasure G)) :
    dilatedComplexMeasure r (ofIntegrable K hK) =
      ofIntegrable (fun y ↦ ((r ^ (-homDim G) : ℝ) : ℂ) * K (dilation r⁻¹ y)) hKr := by
  have hreal : ∀ {g : G → ℝ} (hg : Integrable g (haarMeasure G))
      (hgr : Integrable (fun y ↦ r ^ (-homDim G) * g (dilation r⁻¹ y)) (haarMeasure G)),
      ((haarMeasure G).withDensityᵥ g).map (dilation r) =
        (haarMeasure G).withDensityᵥ (fun y ↦ r ^ (-homDim G) * g (dilation r⁻¹ y)) := by
    intro g hg hgr; ext s hs
    rw [VectorMeasure.map_apply _ (continuous_dilation r).measurable hs,
      withDensityᵥ_apply hg ((continuous_dilation r).measurable hs), withDensityᵥ_apply hgr hs,
      ← integral_indicator ((continuous_dilation r).measurable hs), ← integral_indicator hs]
    have hcomp := integral_comp_dilation (G := G) hr
      (Set.indicator s (fun y ↦ r ^ (-homDim G) * g (dilation r⁻¹ y)))
    have hind : (fun x ↦ Set.indicator s (fun y ↦ r ^ (-homDim G) * g (dilation r⁻¹ y))
        (dilation r x)) =
        fun x ↦ r ^ (-homDim G) • Set.indicator (dilation r ⁻¹' s) g x := by
      ext x
      by_cases hx : dilation r x ∈ s
      · have hx' : x ∈ dilation r ⁻¹' s := hx
        simp [Set.indicator_of_mem hx, Set.indicator_of_mem hx', dilation_inv_dilation hr]
      · have hx' : x ∉ dilation r ⁻¹' s := hx
        simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
    rw [hind, integral_smul] at hcomp
    exact smul_right_injective ℝ (Real.rpow_pos_of_pos hr _).ne' hcomp
  ext s hs
  refine Complex.ext ?_ ?_
  · change (dilatedComplexMeasure r (ofIntegrable K hK)).re s =
      (ofIntegrable (fun y ↦ ((r ^ (-homDim G) : ℝ) : ℂ) * K (dilation r⁻¹ y)) hKr).re s
    rw [map_re_eq, ofIntegrable_re, ofIntegrable_re]
    have hrew : (fun y ↦ (((r ^ (-homDim G) : ℝ) : ℂ) * K (dilation r⁻¹ y)).re) =
        fun y ↦ r ^ (-homDim G) * (K (dilation r⁻¹ y)).re := by ext y; simp [Complex.mul_re]
    have hK_re : Integrable (fun y ↦ (K y).re) (haarMeasure G) := hK.re
    have hgr : Integrable (fun y ↦ r ^ (-homDim G) * (K (dilation r⁻¹ y)).re) (haarMeasure G) := by
      simpa [hrew] using hKr.re
    rw [hrew, hreal hK_re hgr]
  · change (dilatedComplexMeasure r (ofIntegrable K hK)).im s =
      (ofIntegrable (fun y ↦ ((r ^ (-homDim G) : ℝ) : ℂ) * K (dilation r⁻¹ y)) hKr).im s
    rw [map_im_eq, ofIntegrable_im, ofIntegrable_im]
    have hrew : (fun y ↦ (((r ^ (-homDim G) : ℝ) : ℂ) * K (dilation r⁻¹ y)).im) =
        fun y ↦ r ^ (-homDim G) * (K (dilation r⁻¹ y)).im := by ext y; simp [Complex.mul_im]
    have hK_im : Integrable (fun y ↦ (K y).im) (haarMeasure G) := hK.im
    have hgr : Integrable (fun y ↦ r ^ (-homDim G) * (K (dilation r⁻¹ y)).im) (haarMeasure G) := by
      simpa [hrew] using hKr.im
    rw [hrew, hreal hK_im hgr]

end ComplexMeasuresOnHomGroup

/-! ### Pointwise Convolution, Minkowski–Young Bounds, and $L^p$ Operators -/

section PointwiseMeasureConvDefs

variable {G : Type*} [Group G] [MeasurableSpace G]

/-- Left convolution by a positive measure: $(\mu * f)(x) = \int_G f(y^{-1} x)\,d\mu(y)$. -/
noncomputable def leftMeasureConv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure G) (f : G → E) (x : G) : E :=
  ∫ y : G, f (y⁻¹ * x) ∂μ

/-- Definitional unfolding of `HomogeneousGroup.leftMeasureConv`. -/
theorem leftMeasureConv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure G) (f : G → E) (x : G) :
    leftMeasureConv μ f x = ∫ y : G, f (y⁻¹ * x) ∂μ := rfl

/-- Left convolution by a complex measure: $(\sigma * f)(x) = \int_G f(y^{-1} x)\,d\sigma(y)$. -/
noncomputable def leftComplexMeasureConv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (σ : ComplexMeasure G) (f : G → E) (x : G) : E :=
  complexIntegral σ (fun y ↦ f (y⁻¹ * x))

/-- Definitional unfolding of `HomogeneousGroup.leftComplexMeasureConv`. -/
theorem leftComplexMeasureConv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (σ : ComplexMeasure G) (f : G → E) (x : G) :
    leftComplexMeasureConv σ f x = complexIntegral σ (fun y ↦ f (y⁻¹ * x)) := rfl

@[simp, grind =]
theorem leftComplexMeasureConv_ofFiniteMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μ : Measure G) [IsFiniteMeasure μ] (f : G → E) (x : G) :
    leftComplexMeasureConv (ofFiniteMeasure μ) f x = leftMeasureConv μ f x := by
  rw [leftComplexMeasureConv_def, leftMeasureConv_def, complexIntegral_ofFiniteMeasure]

/-- Smoothed kernel $(\sigma * \Phi)(x) := \int_G \Phi(y^{-1} x)\,d\sigma(y)$. -/
noncomputable def smoothedKernel (σ : ComplexMeasure G) (Φ : G → ℂ) (x : G) : ℂ :=
  leftComplexMeasureConv σ Φ x

/-- Definitional unfolding of `HomogeneousGroup.smoothedKernel`. -/
theorem smoothedKernel_def (σ : ComplexMeasure G) (Φ : G → ℂ) (x : G) :
    smoothedKernel σ Φ x = leftComplexMeasureConv σ Φ x := rfl

end PointwiseMeasureConvDefs

section ConvolutionAndMinkowskiYoung

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]

/-- Left Haar convolution $(K * f)(x) = \int_G K(y) \cdot f(y^{-1} x)\,d\mu(y)$. -/
noncomputable def haarConv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K : G → ℂ) (f : G → E) (x : G) : E :=
  ∫ y : G, K y • f (y⁻¹ * x) ∂haarMeasure G

/-- Definitional unfolding of `HomogeneousGroup.haarConv`. -/
theorem haarConv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K : G → ℂ) (f : G → E) (x : G) :
    haarConv K f x = ∫ y : G, K y • f (y⁻¹ * x) ∂haarMeasure G := rfl

/-- Left convolution by `ofIntegrable K hK` agrees with `haarConv K` wherever
$y \mapsto K(y) \cdot f(y^{-1} x)$ is Haar-integrable. -/
theorem leftComplexMeasureConv_ofIntegrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K : G → ℂ} (hK : Integrable K (haarMeasure G)) {f : G → E} {x : G}
    (hKf : Integrable (fun y ↦ K y • f (y⁻¹ * x)) (haarMeasure G)) :
    leftComplexMeasureConv (ofIntegrable K hK) f x = haarConv K f x := by
  rw [leftComplexMeasureConv_def, haarConv_def, complexIntegral_ofIntegrable hK hKf]

/-- Left convolution by a positively dilated complex measure $\sigma_r$ ($r > 0$):
$(\sigma_r * f)(x) = \int_G f(\delta_r(y)^{-1} x)\,d\sigma(y)$. -/
theorem leftComplexMeasureConv_dilatedComplexMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {r : ℝ} (hr : 0 < r) (σ : ComplexMeasure G) (f : G → E) (x : G) :
    leftComplexMeasureConv (dilatedComplexMeasure r σ) f x =
      complexIntegral σ (fun y ↦ f ((dilation r y)⁻¹ * x)) := by
  rw [leftComplexMeasureConv_def, complexIntegral_dilatedComplexMeasure hr]

private theorem measurable_inv_mul_pair : Measurable (fun p : G × G ↦ p.2⁻¹ * p.1) := by
  have : SecondCountableTopology G := secondCountableTopology G
  exact (continuous_snd.inv.mul continuous_fst).measurable

private theorem quasiMeasurePreserving_inv_mul_snd (μ : Measure G) [SFinite μ] :
    QuasiMeasurePreserving (fun p : G × G ↦ p.2⁻¹ * p.1)
      ((haarMeasure G).prod μ) (haarMeasure G) := by
  refine QuasiMeasurePreserving.prod_of_left measurable_inv_mul_pair.aemeasurable ?_
  refine .of_forall fun y ↦ (measurePreserving_mul_left (haarMeasure G) y⁻¹).quasiMeasurePreserving

private theorem aestronglyMeasurable_inv_mul_prod {E : Type*} [NormedAddCommGroup E]
    (μ : Measure G) [SFinite μ] {f : G → E} (hf : AEStronglyMeasurable f (haarMeasure G)) :
    AEStronglyMeasurable (fun p : G × G ↦ f (p.2⁻¹ * p.1)) ((haarMeasure G).prod μ) :=
  hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_inv_mul_snd μ)

private theorem aestronglyMeasurable_leftMeasureConv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure G) [SFinite μ] {f : G → E}
    (hf : AEStronglyMeasurable f (haarMeasure G)) :
    AEStronglyMeasurable (leftMeasureConv μ f) (haarMeasure G) :=
  (aestronglyMeasurable_inv_mul_prod μ hf).integral_prod_right'

private theorem aemeasurable_prodMk_left {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} [SFinite ν] {f : α × β → γ}
    (hf : AEMeasurable f (μ.prod ν)) :
    ∀ᵐ x ∂μ, AEMeasurable (fun y ↦ f (x, y)) ν := by
  obtain ⟨g, hg, hfg⟩ := hf
  filter_upwards [Measure.ae_ae_of_ae_prod hfg] with x hx
  exact ⟨fun y ↦ g (x, y), hg.comp measurable_prodMk_left, hx⟩

/-- Pointwise Hölder bound for finite-measure Lebesgue integrals ($1 \le p < \infty$):
`((∫⁻ y, g y ∂μ) ^ p) ≤ (μ Set.univ) ^ (p - 1) * ∫⁻ y, (g y) ^ p ∂μ`. -/
private theorem lintegral_rpow_le_mul_lintegral_rpow {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {p : ℝ} (hp : 1 ≤ p) {g : α → ℝ≥0∞}
    (hg : AEMeasurable g μ) :
    (∫⁻ y, g y ∂μ) ^ p ≤ μ Set.univ ^ (p - 1) * ∫⁻ y, g y ^ p ∂μ := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · simp
  · let q : ℝ := p / (p - 1)
    have hne : p - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne'
    have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
    have hpq : p.HolderConjugate q := by
      refine Real.holderConjugate_iff.mpr ⟨hp1, ?_⟩
      simp only [q]; field_simp; ring
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hg
      (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at hholder
    have hpow := ENNReal.rpow_le_rpow hholder (zero_le_one.trans hp)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans hp), ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp0, ENNReal.rpow_one] at hpow
    have hexp : 1 / q * p = p - 1 := by simp only [q]; field_simp
    rw [hexp, mul_comm] at hpow
    exact hpow

/-- Core Minkowski–Young estimate for `x ↦ ∫⁻ y, g (y⁻¹ * x) ∂μ` ($1 \le p \le \infty$). -/
private theorem eLpNorm_lintegral_inv_mul_le (μ : Measure G) [IsFiniteMeasure μ]
    {g : G → ℝ≥0∞} {p : ℝ≥0∞} (hp : 1 ≤ p) (hg : AEMeasurable g (haarMeasure G)) :
    eLpNorm (fun x ↦ ∫⁻ y : G, g (y⁻¹ * x) ∂μ) p (haarMeasure G) ≤
      μ Set.univ * eLpNorm g p (haarMeasure G) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hprod_m : AEMeasurable (fun q : G × G ↦ g (q.2⁻¹ * q.1)) ((haarMeasure G).prod μ) :=
    hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_inv_mul_snd μ)
  have hsm_lhs : AEStronglyMeasurable (fun x ↦ ∫⁻ y : G, g (y⁻¹ * x) ∂μ) (haarMeasure G) :=
    hprod_m.lintegral_prod_right'.aestronglyMeasurable
  have hsm_g : AEStronglyMeasurable g (haarMeasure G) := hg.aestronglyMeasurable
  by_cases hp_top : p = ∞
  · subst hp_top
    rw [eLpNorm_exponent_top hsm_lhs, eLpNorm_exponent_top hsm_g]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    have hprod : ∀ᵐ q : G × G ∂(haarMeasure G).prod μ,
        ‖g (q.2⁻¹ * q.1)‖ₑ ≤ eLpNormEssSup g (haarMeasure G) :=
      (quasiMeasurePreserving_inv_mul_snd μ).ae ae_le_eLpNormEssSup
    filter_upwards [Measure.ae_ae_of_ae_prod hprod] with x hx
    change ∫⁻ y : G, g (y⁻¹ * x) ∂μ ≤ μ Set.univ * eLpNormEssSup g (haarMeasure G)
    calc ∫⁻ y : G, g (y⁻¹ * x) ∂μ
      _ ≤ ∫⁻ _y : G, eLpNormEssSup g (haarMeasure G) ∂μ := lintegral_mono_ae hx
      _ = μ Set.univ * eLpNormEssSup g (haarMeasure G) := by rw [lintegral_const, mul_comm]
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hsm_lhs,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hsm_g]
    have hp_real : 1 ≤ p.toReal := by
      rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hp_top hp
    have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp_real
    have hinner : ∫⁻ x : G, (∫⁻ y : G, g (y⁻¹ * x) ∂μ) ^ p.toReal ∂haarMeasure G ≤
        μ Set.univ ^ p.toReal * ∫⁻ x : G, g x ^ p.toReal ∂haarMeasure G := by
      calc ∫⁻ x : G, (∫⁻ y : G, g (y⁻¹ * x) ∂μ) ^ p.toReal ∂haarMeasure G
        _ ≤ ∫⁻ x : G, (μ Set.univ ^ (p.toReal - 1) *
              ∫⁻ y : G, g (y⁻¹ * x) ^ p.toReal ∂μ) ∂haarMeasure G := by
            refine lintegral_mono_ae ?_
            filter_upwards [aemeasurable_prodMk_left hprod_m] with x hx
            exact lintegral_rpow_le_mul_lintegral_rpow μ hp_real hx
        _ = μ Set.univ ^ (p.toReal - 1) *
              ∫⁻ y : G, (∫⁻ x : G, g (y⁻¹ * x) ^ p.toReal ∂haarMeasure G) ∂μ := by
            rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp_real)
              (measure_ne_top μ Set.univ)),
              lintegral_lintegral_swap (hprod_m.pow_const p.toReal)]
        _ = μ Set.univ ^ (p.toReal - 1) *
              (μ Set.univ * ∫⁻ x : G, g x ^ p.toReal ∂haarMeasure G) := by
            congr 1
            calc ∫⁻ y : G, ∫⁻ x : G, g (y⁻¹ * x) ^ p.toReal ∂haarMeasure G ∂μ
              _ = ∫⁻ _y : G, ∫⁻ x : G, g x ^ p.toReal ∂haarMeasure G ∂μ :=
                  lintegral_congr fun y ↦ lintegral_mul_left_eq_self (fun x ↦ g x ^ p.toReal) y⁻¹
              _ = μ Set.univ * ∫⁻ x : G, g x ^ p.toReal ∂haarMeasure G := by
                  rw [lintegral_const, mul_comm]
        _ = μ Set.univ ^ p.toReal * ∫⁻ x : G, g x ^ p.toReal ∂haarMeasure G := by
            rw [← mul_assoc]; congr 1
            have hadd := ENNReal.rpow_add_of_nonneg (x := μ Set.univ) (p.toReal - 1) 1
              (sub_nonneg.mpr hp_real) zero_le_one
            rw [sub_add_cancel, ENNReal.rpow_one] at hadd; exact hadd.symm
    calc (∫⁻ x : G, ‖∫⁻ y : G, g (y⁻¹ * x) ∂μ‖ₑ ^ p.toReal ∂haarMeasure G) ^ (1 / p.toReal)
      _ ≤ (μ Set.univ ^ p.toReal * ∫⁻ x : G, g x ^ p.toReal ∂haarMeasure G) ^ (1 / p.toReal) :=
          ENNReal.rpow_le_rpow hinner (by positivity)
      _ = μ Set.univ * (∫⁻ x : G, ‖g x‖ₑ ^ p.toReal ∂haarMeasure G) ^ (1 / p.toReal) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]; rfl

/-- **Minkowski–Young $L^p$ inequality** for convolution by a finite positive Borel measure $\mu$
on a homogeneous group ($1 \le p \le \infty$). -/
theorem eLpNorm_leftMeasureConv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure G) [IsFiniteMeasure μ] {f : G → E} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hf : AEStronglyMeasurable f (haarMeasure G)) :
    eLpNorm (leftMeasureConv μ f) p (haarMeasure G) ≤
      μ Set.univ * eLpNorm f p (haarMeasure G) := by
  calc eLpNorm (leftMeasureConv μ f) p (haarMeasure G)
    _ ≤ eLpNorm (fun x ↦ ∫⁻ y : G, ‖f (y⁻¹ * x)‖ₑ ∂μ) p (haarMeasure G) :=
        eLpNorm_mono_eNorm_ae (aestronglyMeasurable_leftMeasureConv μ hf)
          (.of_forall fun x ↦ eNorm_integral_le_lintegral_eNorm _)
    _ ≤ μ Set.univ * eLpNorm (fun x ↦ ‖f x‖ₑ) p (haarMeasure G) :=
        eLpNorm_lintegral_inv_mul_le μ hp hf.eNorm
    _ = μ Set.univ * eLpNorm f p (haarMeasure G) := by
        congr 1
        exact eLpNorm_congr_eNorm_ae hf.eNorm.aestronglyMeasurable hf (.of_forall fun _ ↦ rfl)

/-- `MemLp` stability for left convolution by a finite positive Borel measure
($1 \le p \le \infty$). -/
theorem memLp_leftMeasureConv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure G) [IsFiniteMeasure μ] {f : G → E} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hf : MemLp f p (haarMeasure G)) :
    MemLp (leftMeasureConv μ f) p (haarMeasure G) :=
  (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).mpr <|
    (eLpNorm_leftMeasureConv_le μ hp hf.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top (measure_lt_top μ Set.univ) hf.eLpNorm_lt_top)

/-- `AEStronglyMeasurable` for `leftComplexMeasureConv`. -/
theorem aestronglyMeasurable_leftComplexMeasureConv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (σ : ComplexMeasure G) {f : G → E}
    (hf : AEStronglyMeasurable f (haarMeasure G)) :
    AEStronglyMeasurable (leftComplexMeasureConv σ f) (haarMeasure G) := by
  have heq : leftComplexMeasureConv σ f =
      fun x ↦ (leftMeasureConv σ.re.toJordanDecomposition.posPart f x -
        leftMeasureConv σ.re.toJordanDecomposition.negPart f x) +
        Complex.I • (leftMeasureConv σ.im.toJordanDecomposition.posPart f x -
          leftMeasureConv σ.im.toJordanDecomposition.negPart f x) := by ext x; rfl
  rw [heq]
  exact ((aestronglyMeasurable_leftMeasureConv _ hf).sub
      (aestronglyMeasurable_leftMeasureConv _ hf)).add
    (((aestronglyMeasurable_leftMeasureConv _ hf).sub
      (aestronglyMeasurable_leftMeasureConv _ hf)).const_smul Complex.I)

/-- **Minkowski–Young $L^p$ inequality** for convolution by a complex Borel measure $\sigma$
($1 \le p \le \infty$). -/
theorem eLpNorm_leftComplexMeasureConv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (σ : ComplexMeasure G) {f : G → E} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hf : AEStronglyMeasurable f (haarMeasure G)) :
    eLpNorm (leftComplexMeasureConv σ f) p (haarMeasure G) ≤
      complexMeasureVar σ Set.univ * eLpNorm f p (haarMeasure G) := by
  calc eLpNorm (leftComplexMeasureConv σ f) p (haarMeasure G)
    _ ≤ eLpNorm (fun x ↦ ∫⁻ y : G, ‖f (y⁻¹ * x)‖ₑ ∂complexMeasureVar σ) p (haarMeasure G) :=
        eLpNorm_mono_eNorm_ae (aestronglyMeasurable_leftComplexMeasureConv σ hf)
          (.of_forall fun x ↦ enorm_complexIntegral_le σ _)
    _ ≤ complexMeasureVar σ Set.univ * eLpNorm (fun x ↦ ‖f x‖ₑ) p (haarMeasure G) :=
        eLpNorm_lintegral_inv_mul_le (complexMeasureVar σ) hp hf.eNorm
    _ = complexMeasureVar σ Set.univ * eLpNorm f p (haarMeasure G) := by
        congr 1
        exact eLpNorm_congr_eNorm_ae hf.eNorm.aestronglyMeasurable hf (.of_forall fun _ ↦ rfl)

/-- `MemLp` stability for left convolution by a complex Borel measure ($1 \le p \le \infty$). -/
theorem memLp_leftComplexMeasureConv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (σ : ComplexMeasure G) {f : G → E} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hf : MemLp f p (haarMeasure G)) :
    MemLp (leftComplexMeasureConv σ f) p (haarMeasure G) :=
  (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).mpr <|
    (eLpNorm_leftComplexMeasureConv_le σ hp hf.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top (measure_lt_top (complexMeasureVar σ) Set.univ) hf.eLpNorm_lt_top)

private theorem ae_integrable_inv_mul_of_memLp {E : Type*} [NormedAddCommGroup E]
    (μ : Measure G) [IsFiniteMeasure μ] {f : G → E} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hf : MemLp f p (haarMeasure G)) :
    ∀ᵐ x ∂haarMeasure G, Integrable (fun y ↦ f (y⁻¹ * x)) μ := by
  have hprod_m := aestronglyMeasurable_inv_mul_prod μ hf.aestronglyMeasurable
  have hmem_int : MemLp (fun x ↦ ∫⁻ y : G, ‖f (y⁻¹ * x)‖ₑ ∂μ) p (haarMeasure G) := by
    have hle := eLpNorm_lintegral_inv_mul_le μ hp hf.aestronglyMeasurable.eNorm
    have heq : eLpNorm (fun x ↦ ‖f x‖ₑ) p (haarMeasure G) = eLpNorm f p (haarMeasure G) :=
      eLpNorm_congr_eNorm_ae hf.aestronglyMeasurable.eNorm.aestronglyMeasurable
        hf.aestronglyMeasurable (.of_forall fun _ ↦ rfl)
    rw [heq] at hle
    exact (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).mpr <|
      hle.trans_lt (ENNReal.mul_lt_top (measure_lt_top μ Set.univ) hf.eLpNorm_lt_top)
  have hae_lt : ∀ᵐ x ∂haarMeasure G, ∫⁻ y : G, ‖f (y⁻¹ * x)‖ₑ ∂μ < ⊤ := by
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    by_cases hp_top : p = ∞
    · subst hp_top
      filter_upwards [ae_le_eLpNormEssSup (f := fun x ↦ ∫⁻ y : G, ‖f (y⁻¹ * x)‖ₑ ∂μ)
        (μ := haarMeasure G)] with x hx
      exact lt_of_le_of_lt hx (eLpNormEssSup_le_eLpNorm_top.trans_lt hmem_int.eLpNorm_lt_top)
    · have hp_pos : 0 < p.toReal := zero_lt_one.trans_le
        (by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hp_top hp)
      have hfin : ∫⁻ x : G, (∫⁻ y : G, ‖f (y⁻¹ * x)‖ₑ ∂μ) ^ p.toReal ∂haarMeasure G < ⊤ := by
        have hlt := hmem_int.eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hmem_int.aestronglyMeasurable] at hlt
        by_contra htop; rw [not_lt, top_le_iff] at htop
        have htop' : (∫⁻ x : G, ‖∫⁻ y : G, ‖f (y⁻¹ * x)‖ₑ ∂μ‖ₑ ^ p.toReal ∂haarMeasure G) = ⊤ :=
          htop
        rw [htop', ENNReal.top_rpow_of_pos (by positivity)] at hlt; exact lt_irrefl ⊤ hlt
      filter_upwards [ae_lt_top' (hprod_m.eNorm.lintegral_prod_right'.pow_const p.toReal) hfin.ne]
        with x hx
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos hp_pos] at hx; exact lt_irrefl ⊤ hx
  filter_upwards [hprod_m.prodMk_left, hae_lt] with x hx_m hx_lt
  exact ⟨hx_m, hx_lt⟩

/-- Almost-everywhere congruence of `leftComplexMeasureConv σ` in its function argument. -/
theorem leftComplexMeasureConv_congr_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (σ : ComplexMeasure G) {f g : G → E} (hfg : f =ᵐ[haarMeasure G] g) :
    leftComplexMeasureConv σ f =ᵐ[haarMeasure G] leftComplexMeasureConv σ g := by
  have hprod : ∀ᵐ q : G × G ∂(haarMeasure G).prod (complexMeasureVar σ),
      f (q.2⁻¹ * q.1) = g (q.2⁻¹ * q.1) :=
    (quasiMeasurePreserving_inv_mul_snd (complexMeasureVar σ)).ae hfg
  filter_upwards [Measure.ae_ae_of_ae_prod hprod] with x hx
  exact complexIntegral_congr_ae hx

/-- Left convolution by a complex Borel measure $\sigma$ as a bounded $\mathbb{C}$-linear operator
on $L^p(G; E)$ ($1 \le p \le \infty$). -/
noncomputable def leftComplexMeasureConvCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (σ : ComplexMeasure G) (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] :
    Lp E p (haarMeasure G) →L[ℂ] Lp E p (haarMeasure G) :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦
        (memLp_leftComplexMeasureConv σ hp.out (Lp.memLp f)).toLp (leftComplexMeasureConv σ f)
       map_add' := fun f g ↦ by
         refine Lp.ext ?_
         have hf := memLp_leftComplexMeasureConv σ hp.out (Lp.memLp f)
         have hg := memLp_leftComplexMeasureConv σ hp.out (Lp.memLp g)
         have hfg := memLp_leftComplexMeasureConv σ hp.out (Lp.memLp (f + g))
         filter_upwards [MemLp.coeFn_toLp hfg, Lp.coeFn_add (hf.toLp _) (hg.toLp _),
           MemLp.coeFn_toLp hf, MemLp.coeFn_toLp hg,
           leftComplexMeasureConv_congr_ae σ (Lp.coeFn_add f g),
           ae_integrable_inv_mul_of_memLp (complexMeasureVar σ) hp.out (Lp.memLp f),
           ae_integrable_inv_mul_of_memLp (complexMeasureVar σ) hp.out (Lp.memLp g)]
           with x h1 h2 h3 h4 h5 hfi hgi
         rw [h1, h2, Pi.add_apply, h3, h4, h5]; exact complexIntegral_add hfi hgi
       map_smul' := fun c f ↦ by
         refine Lp.ext ?_
         have hf := memLp_leftComplexMeasureConv σ hp.out (Lp.memLp f)
         have hcf := memLp_leftComplexMeasureConv σ hp.out (Lp.memLp (c • f))
         filter_upwards [MemLp.coeFn_toLp hcf, Lp.coeFn_smul c (hf.toLp _), MemLp.coeFn_toLp hf,
           leftComplexMeasureConv_congr_ae σ (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
         rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4]
         exact complexIntegral_smul σ c _ } :
      Lp E p (haarMeasure G) →ₗ[ℂ] Lp E p (haarMeasure G))
    (complexMeasureMass σ) fun f ↦ by
      rw [Lp.norm_def, Lp.norm_def, complexMeasureMass_def]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [eLpNorm_congr_ae (MemLp.coeFn_toLp _), ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (Lp.eLpNorm_ne_top f))
        (eLpNorm_leftComplexMeasureConv_le σ hp.out (Lp.aestronglyMeasurable f))

/-- Almost-everywhere evaluation formula for `leftComplexMeasureConvCLM`. -/
theorem leftComplexMeasureConvCLM_coeFn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (σ : ComplexMeasure G) (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (f : Lp E p (haarMeasure G)) :
    (leftComplexMeasureConvCLM σ p f : G → E) =ᵐ[haarMeasure G] leftComplexMeasureConv σ f :=
  MemLp.coeFn_toLp (memLp_leftComplexMeasureConv σ hp.out (Lp.memLp f))

/-- Operator-norm bound for `leftComplexMeasureConvCLM`:
`‖leftComplexMeasureConvCLM σ p‖ ≤ complexMeasureMass σ`. -/
theorem opNorm_leftComplexMeasureConvCLM_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (σ : ComplexMeasure G) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖leftComplexMeasureConvCLM (E := E) σ p‖ ≤ complexMeasureMass σ :=
  LinearMap.mkContinuous_norm_le _ (complexMeasureMass_nonneg σ) _

private theorem aestronglyMeasurable_haarConv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K : G → ℂ} (hK : AEStronglyMeasurable K (haarMeasure G)) {f : G → E}
    (hf : AEStronglyMeasurable f (haarMeasure G)) :
    AEStronglyMeasurable (haarConv K f) (haarMeasure G) :=
  (hK.comp_snd.smul (aestronglyMeasurable_inv_mul_prod (haarMeasure G) hf)).integral_prod_right'

/-- **Minkowski–Young $L^p$ inequality** for Haar convolution by an $L^1$ kernel $K$
($1 \le p \le \infty$). -/
theorem eLpNorm_haarConv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K : G → ℂ} (hK : Integrable K (haarMeasure G)) {f : G → E} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hf : AEStronglyMeasurable f (haarMeasure G)) :
    eLpNorm (haarConv K f) p (haarMeasure G) ≤
      (∫⁻ y, ‖K y‖ₑ ∂haarMeasure G) * eLpNorm f p (haarMeasure G) := by
  let ν : Measure G := (haarMeasure G).withDensity (fun y ↦ ‖K y‖ₑ)
  have hν_fin : IsFiniteMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]; exact hK.2⟩
  have hν_univ : ν Set.univ = ∫⁻ y, ‖K y‖ₑ ∂haarMeasure G := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hprod_m : AEMeasurable (fun q : G × G ↦ ‖f (q.2⁻¹ * q.1)‖ₑ)
      ((haarMeasure G).prod (haarMeasure G)) :=
    (aestronglyMeasurable_inv_mul_prod (haarMeasure G) hf).eNorm
  have hae_le : ∀ᵐ x ∂haarMeasure G, ‖haarConv K f x‖ₑ ≤ ‖∫⁻ y, ‖f (y⁻¹ * x)‖ₑ ∂ν‖ₑ := by
    filter_upwards [aemeasurable_prodMk_left hprod_m] with x hx
    change ‖haarConv K f x‖ₑ ≤ ∫⁻ y, ‖f (y⁻¹ * x)‖ₑ ∂ν
    calc ‖haarConv K f x‖ₑ
      _ ≤ ∫⁻ y, ‖K y • f (y⁻¹ * x)‖ₑ ∂haarMeasure G := eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ y, ‖K y‖ₑ * ‖f (y⁻¹ * x)‖ₑ ∂haarMeasure G :=
          lintegral_congr fun y ↦ eNorm_smul (K y) (f (y⁻¹ * x))
      _ = ∫⁻ y, ‖f (y⁻¹ * x)‖ₑ ∂ν :=
          (lintegral_withDensity_eq_lintegral_mul₀ hK.1.eNorm hx).symm
  calc eLpNorm (haarConv K f) p (haarMeasure G)
    _ ≤ eLpNorm (fun x ↦ ∫⁻ y, ‖f (y⁻¹ * x)‖ₑ ∂ν) p (haarMeasure G) :=
        eLpNorm_mono_eNorm_ae (aestronglyMeasurable_haarConv hK.1 hf) hae_le
    _ ≤ ν Set.univ * eLpNorm (fun x ↦ ‖f x‖ₑ) p (haarMeasure G) :=
        eLpNorm_lintegral_inv_mul_le ν hp hf.eNorm
    _ = (∫⁻ y, ‖K y‖ₑ ∂haarMeasure G) * eLpNorm f p (haarMeasure G) := by
        rw [hν_univ]; congr 1
        exact eLpNorm_congr_eNorm_ae hf.eNorm.aestronglyMeasurable hf (.of_forall fun _ ↦ rfl)

/-- `MemLp` stability for Haar convolution by an $L^1$ kernel $K$ ($1 \le p \le \infty$). -/
theorem memLp_haarConv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K : G → ℂ} (hK : Integrable K (haarMeasure G)) {f : G → E} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hf : MemLp f p (haarMeasure G)) :
    MemLp (haarConv K f) p (haarMeasure G) :=
  (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).mpr <|
    (eLpNorm_haarConv_le hK hp hf.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top hK.2 hf.eLpNorm_lt_top)

private theorem ae_integrable_haarConv_of_memLp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {K : G → ℂ} (hK : Integrable K (haarMeasure G)) {f : G → E} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hf : MemLp f p (haarMeasure G)) :
    ∀ᵐ x ∂haarMeasure G, Integrable (fun y ↦ K y • f (y⁻¹ * x)) (haarMeasure G) := by
  let ν : Measure G := (haarMeasure G).withDensity (fun y ↦ ‖K y‖ₑ)
  have hν_fin : IsFiniteMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]; exact hK.2⟩
  have hprod_m : AEStronglyMeasurable (fun q : G × G ↦ K q.2 • f (q.2⁻¹ * q.1))
      ((haarMeasure G).prod (haarMeasure G)) :=
    hK.1.comp_snd.smul (aestronglyMeasurable_inv_mul_prod (haarMeasure G) hf.aestronglyMeasurable)
  have hprod_f : AEMeasurable (fun q : G × G ↦ ‖f (q.2⁻¹ * q.1)‖ₑ)
      ((haarMeasure G).prod (haarMeasure G)) :=
    (aestronglyMeasurable_inv_mul_prod (haarMeasure G) hf.aestronglyMeasurable).eNorm
  filter_upwards [hprod_m.prodMk_left, aemeasurable_prodMk_left hprod_f,
    ae_integrable_inv_mul_of_memLp ν hp hf] with x hx_m hxf_m hx_ν
  refine ⟨hx_m, ?_⟩; rw [HasFiniteIntegral]
  calc ∫⁻ y, ‖K y • f (y⁻¹ * x)‖ₑ ∂haarMeasure G
    _ = ∫⁻ y, ‖K y‖ₑ * ‖f (y⁻¹ * x)‖ₑ ∂haarMeasure G :=
        lintegral_congr fun y ↦ eNorm_smul (K y) (f (y⁻¹ * x))
    _ = ∫⁻ y, ‖f (y⁻¹ * x)‖ₑ ∂ν :=
        (lintegral_withDensity_eq_lintegral_mul₀ hK.1.eNorm hxf_m).symm
    _ < ⊤ := hx_ν.2

/-- Almost-everywhere congruence of `haarConv K` in its function argument. -/
theorem haarConv_congr_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K : G → ℂ) {f g : G → E} (hfg : f =ᵐ[haarMeasure G] g) :
    haarConv K f =ᵐ[haarMeasure G] haarConv K g := by
  have hprod : ∀ᵐ q : G × G ∂(haarMeasure G).prod (haarMeasure G),
      f (q.2⁻¹ * q.1) = g (q.2⁻¹ * q.1) :=
    (quasiMeasurePreserving_inv_mul_snd (haarMeasure G)).ae hfg
  filter_upwards [Measure.ae_ae_of_ae_prod hprod] with x hx
  refine integral_congr_ae (hx.mono fun y hy ↦ by dsimp only; rw [hy])

/-- Left Haar convolution by an $L^1$ kernel $K$ as a bounded $\mathbb{C}$-linear operator on
$L^p(G; E)$ ($1 \le p \le \infty$). -/
noncomputable def haarConvCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K : G → ℂ) (hK : Integrable K (haarMeasure G)) (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] :
    Lp E p (haarMeasure G) →L[ℂ] Lp E p (haarMeasure G) :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ (memLp_haarConv hK hp.out (Lp.memLp f)).toLp (haarConv K f)
       map_add' := fun f g ↦ by
         refine Lp.ext ?_
         have hf_int := ae_integrable_haarConv_of_memLp hK hp.out (Lp.memLp f)
         have hg_int := ae_integrable_haarConv_of_memLp hK hp.out (Lp.memLp g)
         filter_upwards [MemLp.coeFn_toLp (memLp_haarConv hK hp.out (Lp.memLp (f + g))),
           Lp.coeFn_add ((memLp_haarConv hK hp.out (Lp.memLp f)).toLp _)
             ((memLp_haarConv hK hp.out (Lp.memLp g)).toLp _),
           MemLp.coeFn_toLp (memLp_haarConv hK hp.out (Lp.memLp f)),
           MemLp.coeFn_toLp (memLp_haarConv hK hp.out (Lp.memLp g)),
           haarConv_congr_ae K (Lp.coeFn_add f g), hf_int, hg_int]
           with x h1 h2 h3 h4 h5 hfi hgi
         rw [h1, h2, Pi.add_apply, h3, h4, h5, haarConv_def, haarConv_def, haarConv_def]
         simp_rw [Pi.add_apply, smul_add]; exact integral_add hfi hgi
       map_smul' := fun c f ↦ by
         refine Lp.ext ?_
         filter_upwards [MemLp.coeFn_toLp (memLp_haarConv hK hp.out (Lp.memLp (c • f))),
           Lp.coeFn_smul c ((memLp_haarConv hK hp.out (Lp.memLp f)).toLp _),
           MemLp.coeFn_toLp (memLp_haarConv hK hp.out (Lp.memLp f)),
           haarConv_congr_ae K (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
         rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, haarConv_def, haarConv_def]
         simp_rw [Pi.smul_apply, smul_comm (K _) c]; exact integral_smul c _ } :
      Lp E p (haarMeasure G) →ₗ[ℂ] Lp E p (haarMeasure G))
    (∫ x, ‖K x‖ ∂haarMeasure G) fun f ↦ by
      rw [Lp.norm_def, Lp.norm_def]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hKint : ∫ x, ‖K x‖ ∂haarMeasure G = (∫⁻ x, ‖K x‖ₑ ∂haarMeasure G).toReal := by
        rw [← ofReal_integral_norm_eq_lintegral_eNorm hK,
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      rw [eLpNorm_congr_ae (MemLp.coeFn_toLp _), hKint, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hK.2.ne (Lp.eLpNorm_ne_top f))
        (eLpNorm_haarConv_le hK hp.out (Lp.aestronglyMeasurable f))

/-- Almost-everywhere evaluation formula for `haarConvCLM`. -/
theorem haarConvCLM_coeFn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K : G → ℂ) (hK : Integrable K (haarMeasure G)) (p : ℝ≥0∞) [hp : Fact (1 ≤ p)]
    (f : Lp E p (haarMeasure G)) :
    (haarConvCLM K hK p f : G → E) =ᵐ[haarMeasure G] haarConv K f :=
  MemLp.coeFn_toLp (memLp_haarConv hK hp.out (Lp.memLp f))

/-- Operator-norm bound for `haarConvCLM`: `‖haarConvCLM K hK p‖ ≤ ∫ x, ‖K x‖`. -/
theorem opNorm_haarConvCLM_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K : G → ℂ) (hK : Integrable K (haarMeasure G)) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖haarConvCLM (E := E) K hK p‖ ≤ ∫ x, ‖K x‖ ∂haarMeasure G :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ ↦ norm_nonneg _) _

/-- `leftComplexMeasureConvCLM (ofIntegrable K hK) p` coincides with `haarConvCLM K hK p`. -/
theorem leftComplexMeasureConvCLM_ofIntegrable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (K : G → ℂ) (hK : Integrable K (haarMeasure G)) (p : ℝ≥0∞)
    [hp : Fact (1 ≤ p)] :
    leftComplexMeasureConvCLM (E := E) (ofIntegrable K hK) p = haarConvCLM K hK p := by
  ext1 f; refine Lp.ext ?_
  filter_upwards [leftComplexMeasureConvCLM_coeFn (ofIntegrable K hK) p f,
    haarConvCLM_coeFn K hK p f,
    ae_integrable_haarConv_of_memLp hK hp.out (Lp.memLp f)] with x h1 h2 h3
  rw [h1, h2, leftComplexMeasureConv_ofIntegrable hK h3]

end ConvolutionAndMinkowskiYoung

/-! ### Measure–Kernel Smoothing, Fubini Associativity, Dilation, and $L^2$ Adjoint -/

section SmoothingAssociativityAdjoint

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]

/-- Integrability of the smoothed kernel `smoothedKernel σ Φ` for $\Phi \in L^1(G)$. -/
theorem integrable_smoothedKernel (σ : ComplexMeasure G) {Φ : G → ℂ}
    (hΦ : Integrable Φ (haarMeasure G)) :
    Integrable (smoothedKernel σ Φ) (haarMeasure G) :=
  memLp_one_iff_integrable.mp (memLp_leftComplexMeasureConv σ le_rfl
    (memLp_one_iff_integrable.mpr hΦ))

/-- $L^1$ norm bound for the smoothed kernel:
$\int_G \|(\sigma * \Phi)(x)\|\,d\mu(x) \le \lvert\sigma\rvert_J(G) \int_G \|\Phi(x)\|\,d\mu(x)$. -/
theorem integral_norm_smoothedKernel_le (σ : ComplexMeasure G) {Φ : G → ℂ}
    (hΦ : Integrable Φ (haarMeasure G)) :
    ∫ x, ‖smoothedKernel σ Φ x‖ ∂haarMeasure G ≤
      complexMeasureMass σ * ∫ x, ‖Φ x‖ ∂haarMeasure G := by
  have hsm := integrable_smoothedKernel σ hΦ
  have h1 : ∫ x, ‖smoothedKernel σ Φ x‖ ∂haarMeasure G =
      (eLpNorm (smoothedKernel σ Φ) 1 (haarMeasure G)).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hsm.1, ← ofReal_integral_norm_eq_lintegral_eNorm hsm,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  have h2 : ∫ x, ‖Φ x‖ ∂haarMeasure G = (eLpNorm Φ 1 (haarMeasure G)).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hΦ.1, ← ofReal_integral_norm_eq_lintegral_eNorm hΦ,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  rw [h1, h2, complexMeasureMass_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top (measure_ne_top _ _) (memLp_one_iff_integrable.mpr hΦ).eLpNorm_lt_top.ne)
    (eLpNorm_leftComplexMeasureConv_le σ le_rfl hΦ.1)

private theorem leftMeasureConv_haarConv_ae_eq (μ : Measure G) [IsFiniteMeasure μ]
    {Φ : G → ℂ} (hΦ : Integrable Φ (haarMeasure G)) {f : G → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hf : MemLp f p (haarMeasure G)) :
    leftMeasureConv μ (haarConv Φ f) =ᵐ[haarMeasure G] haarConv (leftMeasureConv μ Φ) f := by
  have : SecondCountableTopology G := secondCountableTopology G
  let νΦ : Measure G := (haarMeasure G).withDensity (fun z ↦ ‖Φ z‖ₑ)
  have hνΦ_fin : IsFiniteMeasure νΦ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]; exact hΦ.2⟩
  have hq : QuasiMeasurePreserving (fun t : G × (G × G) ↦ t.2.2⁻¹ * (t.2.1⁻¹ * t.1))
      ((haarMeasure G).prod (μ.prod (haarMeasure G))) (haarMeasure G) := by
    refine QuasiMeasurePreserving.prod_of_left
      ((continuous_snd.comp continuous_snd).inv.mul
        ((continuous_fst.comp continuous_snd).inv.mul continuous_fst)).measurable.aemeasurable
      (.of_forall fun p2 ↦ ?_)
    have heq : (fun x : G ↦ p2.2⁻¹ * (p2.1⁻¹ * x)) = fun x : G ↦ (p2.1 * p2.2)⁻¹ * x := by
      ext x; simp [mul_assoc]
    rw [heq]
    exact (measurePreserving_mul_left (haarMeasure G) (p2.1 * p2.2)⁻¹).quasiMeasurePreserving
  have hprod_f : AEStronglyMeasurable (fun t : G × (G × G) ↦ f (t.2.2⁻¹ * (t.2.1⁻¹ * t.1)))
      ((haarMeasure G).prod (μ.prod (haarMeasure G))) :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving hq
  have hprod_meas : AEStronglyMeasurable
      (fun t : G × (G × G) ↦ Φ t.2.2 * f (t.2.2⁻¹ * (t.2.1⁻¹ * t.1)))
      ((haarMeasure G).prod (μ.prod (haarMeasure G))) :=
    (hΦ.1.comp_snd).comp_snd.mul hprod_f
  let μ_conv : Measure G := Measure.map (fun q : G × G ↦ q.1 * q.2) (μ.prod νΦ)
  have hμc_fin : IsFiniteMeasure μ_conv := by
    change IsFiniteMeasure (Measure.map _ (μ.prod νΦ)); infer_instance
  have hae_fin : ∀ᵐ x ∂haarMeasure G,
      ∫⁻ q : G × G, ‖Φ q.2 * f (q.2⁻¹ * (q.1⁻¹ * x))‖ₑ ∂(μ.prod (haarMeasure G)) < ⊤ := by
    filter_upwards [ae_integrable_inv_mul_of_memLp μ_conv hp hf,
      aemeasurable_prodMk_left hprod_f.eNorm,
      aemeasurable_prodMk_left hprod_meas.eNorm] with x hxf hxf_m hxm
    have hmap_eq : ∫⁻ q : G × G, ‖f (q.2⁻¹ * (q.1⁻¹ * x))‖ₑ ∂(μ.prod νΦ) =
        ∫⁻ z : G, ‖f (z⁻¹ * x)‖ₑ ∂μ_conv := by
      rw [lintegral_map' hxf.1.eNorm (continuous_fst.mul continuous_snd).measurable.aemeasurable]
      exact lintegral_congr fun q ↦ by simp [mul_inv_rev, mul_assoc]
    have hwd : ∫⁻ q : G × G, ‖Φ q.2 * f (q.2⁻¹ * (q.1⁻¹ * x))‖ₑ ∂(μ.prod (haarMeasure G)) =
        ∫⁻ q : G × G, ‖f (q.2⁻¹ * (q.1⁻¹ * x))‖ₑ ∂(μ.prod νΦ) := by
      rw [lintegral_prod _ hxm,
        lintegral_prod _ (hxf_m.mono_ac (Measure.AbsolutelyContinuous.rfl.prod
          (withDensity_absolutelyContinuous _ _)))]
      refine lintegral_congr_ae ?_
      filter_upwards [aemeasurable_prodMk_left hxf_m] with y hy
      calc ∫⁻ u : G, ‖Φ u * f (u⁻¹ * (y⁻¹ * x))‖ₑ ∂haarMeasure G
        _ = ∫⁻ u : G, ‖Φ u‖ₑ * ‖f (u⁻¹ * (y⁻¹ * x))‖ₑ ∂haarMeasure G :=
            lintegral_congr fun u ↦ eNorm_mul (Φ u) _
        _ = ∫⁻ u : G, ‖f (u⁻¹ * (y⁻¹ * x))‖ₑ ∂νΦ :=
            (lintegral_withDensity_eq_lintegral_mul₀ hΦ.1.eNorm hy).symm
    rw [hwd, hmap_eq]; exact hxf.2
  filter_upwards [hprod_meas.prodMk_left, hae_fin] with x hxm hxfin
  have hint : Integrable (fun q : G × G ↦ Φ q.2 * f (q.2⁻¹ * (q.1⁻¹ * x)))
      (μ.prod (haarMeasure G)) := ⟨hxm, hxfin⟩
  calc leftMeasureConv μ (haarConv Φ f) x
    _ = ∫ y : G, ∫ u : G, Φ u * f (u⁻¹ * (y⁻¹ * x)) ∂haarMeasure G ∂μ := rfl
    _ = ∫ y : G, ∫ z : G, Φ (y⁻¹ * z) * f (z⁻¹ * x) ∂haarMeasure G ∂μ := by
        refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only
        rw [← integral_mul_left_eq_self (fun u ↦ Φ u * f (u⁻¹ * (y⁻¹ * x))) y⁻¹]
        exact integral_congr_ae (.of_forall fun z ↦ by simp [mul_inv_rev, mul_assoc])
    _ = ∫ z : G, ∫ y : G, Φ (y⁻¹ * z) * f (z⁻¹ * x) ∂μ ∂haarMeasure G := by
        let e : G × G ≃ᵐ G × G :=
          { toFun := fun q ↦ (q.1, q.1 * q.2), invFun := fun q ↦ (q.1, q.1⁻¹ * q.2)
            left_inv := fun ⟨y, u⟩ ↦ by simp
            right_inv := fun ⟨y, z⟩ ↦ by simp
            measurable_toFun := continuous_fst.measurable.prodMk
              (continuous_fst.mul continuous_snd).measurable
            measurable_invFun := continuous_fst.measurable.prodMk
              (continuous_fst.inv.mul continuous_snd).measurable }
        have he_mp : MeasurePreserving e (μ.prod (haarMeasure G)) (μ.prod (haarMeasure G)) := by
          refine ⟨e.measurable, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
          rw [Measure.map_apply e.measurable (hs.prod ht),
            Measure.prod_apply (e.measurable (hs.prod ht))]
          have h1 : ∀ y : G, haarMeasure G (Prod.mk y ⁻¹' (e ⁻¹' (s ×ˢ t))) =
              Set.indicator s (fun _ ↦ haarMeasure G t) y := fun y ↦ by
            by_cases hy : y ∈ s
            · rw [Set.indicator_of_mem hy,
                show Prod.mk y ⁻¹' (e ⁻¹' (s ×ˢ t)) = (fun u ↦ y * u) ⁻¹' t by ext u; simp [e, hy],
                measure_preimage_mul]
            · rw [Set.indicator_of_notMem hy,
                show Prod.mk y ⁻¹' (e ⁻¹' (s ×ˢ t)) = ∅ by ext u; simp [e, hy], measure_empty]
          simp_rw [h1]; rw [lintegral_indicator_const hs, mul_comm]
        have hcomp : (uncurry fun y z : G ↦ Φ (y⁻¹ * z) * f (z⁻¹ * x)) ∘ e =
            fun q : G × G ↦ Φ q.2 * f (q.2⁻¹ * (q.1⁻¹ * x)) := by
          ext ⟨y, u⟩; simp [e, uncurry, mul_inv_rev, mul_assoc]
        exact integral_integral_swap
          ((he_mp.integrable_comp_emb e.measurableEmbedding).mp (by rwa [hcomp]))
    _ = haarConv (leftMeasureConv μ Φ) f x := by
        rw [haarConv_def]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        dsimp only; rw [smul_eq_mul, leftMeasureConv_def, integral_mul_const]

/-- **Fubini associativity** for complex-measure convolution with an $L^1$ kernel:
$(\sigma * (\Phi * f)) = (\sigma * \Phi) * f$ Haar-almost everywhere for $\Phi \in L^1(G)$ and
$f \in L^p(G)$ ($1 \le p \le \infty$). -/
theorem leftComplexMeasureConv_haarConv_ae_eq (σ : ComplexMeasure G) {Φ : G → ℂ}
    (hΦ : Integrable Φ (haarMeasure G)) {f : G → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hf : MemLp f p (haarMeasure G)) :
    leftComplexMeasureConv σ (haarConv Φ f) =ᵐ[haarMeasure G]
      haarConv (smoothedKernel σ Φ) f := by
  have hi : ∀ (μ : Measure G) [IsFiniteMeasure μ], ∀ᵐ x ∂haarMeasure G,
      Integrable (fun y ↦ leftMeasureConv μ Φ y • f (y⁻¹ * x)) (haarMeasure G) := fun μ _ ↦
    ae_integrable_haarConv_of_memLp
      (memLp_one_iff_integrable.mp (memLp_leftMeasureConv μ le_rfl
        (memLp_one_iff_integrable.mpr hΦ))) hp hf
  filter_upwards [leftMeasureConv_haarConv_ae_eq σ.re.toJordanDecomposition.posPart hΦ hp hf,
    leftMeasureConv_haarConv_ae_eq σ.re.toJordanDecomposition.negPart hΦ hp hf,
    leftMeasureConv_haarConv_ae_eq σ.im.toJordanDecomposition.posPart hΦ hp hf,
    leftMeasureConv_haarConv_ae_eq σ.im.toJordanDecomposition.negPart hΦ hp hf,
    hi σ.re.toJordanDecomposition.posPart, hi σ.re.toJordanDecomposition.negPart,
    hi σ.im.toJordanDecomposition.posPart, hi σ.im.toJordanDecomposition.negPart]
    with x hx1 hx2 hx3 hx4 hix1 hix2 hix3 hix4
  change (leftMeasureConv σ.re.toJordanDecomposition.posPart (haarConv Φ f) x -
      leftMeasureConv σ.re.toJordanDecomposition.negPart (haarConv Φ f) x) +
      Complex.I • (leftMeasureConv σ.im.toJordanDecomposition.posPart (haarConv Φ f) x -
        leftMeasureConv σ.im.toJordanDecomposition.negPart (haarConv Φ f) x) =
      haarConv (smoothedKernel σ Φ) f x
  have hre : Integrable (fun y ↦
      leftMeasureConv σ.re.toJordanDecomposition.posPart Φ y • f (y⁻¹ * x) -
        leftMeasureConv σ.re.toJordanDecomposition.negPart Φ y • f (y⁻¹ * x)) (haarMeasure G) :=
    hix1.sub hix2
  have him : Integrable (fun y ↦ Complex.I •
      (leftMeasureConv σ.im.toJordanDecomposition.posPart Φ y • f (y⁻¹ * x) -
        leftMeasureConv σ.im.toJordanDecomposition.negPart Φ y • f (y⁻¹ * x))) (haarMeasure G) :=
    (hix3.sub hix4).smul Complex.I
  rw [hx1, hx2, hx3, hx4, haarConv_def, haarConv_def, haarConv_def, haarConv_def, haarConv_def,
    ← integral_sub hix1 hix2, ← integral_sub hix3 hix4, ← integral_smul, ← integral_add hre him]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only [smoothedKernel, leftComplexMeasureConv, complexIntegral, leftMeasureConv]
  simp only [smul_eq_mul]; ring

/-- Operator-level associativity on $L^p(G; \mathbb{C})$ ($1 \le p \le \infty$):
`leftComplexMeasureConvCLM σ p (haarConvCLM Φ hΦ p f) = haarConvCLM (smoothedKernel σ Φ) _ p f`. -/
theorem leftComplexMeasureConvCLM_comp_haarConvCLM (σ : ComplexMeasure G) {Φ : G → ℂ}
    (hΦ : Integrable Φ (haarMeasure G)) (p : ℝ≥0∞) [hp : Fact (1 ≤ p)]
    (f : Lp ℂ p (haarMeasure G)) :
    leftComplexMeasureConvCLM σ p (haarConvCLM Φ hΦ p f) =
      haarConvCLM (smoothedKernel σ Φ) (integrable_smoothedKernel σ hΦ) p f := by
  refine Lp.ext ?_
  filter_upwards [leftComplexMeasureConvCLM_coeFn σ p (haarConvCLM Φ hΦ p f),
    leftComplexMeasureConv_congr_ae σ (haarConvCLM_coeFn Φ hΦ p f),
    leftComplexMeasureConv_haarConv_ae_eq σ hΦ hp.out (Lp.memLp f),
    haarConvCLM_coeFn (smoothedKernel σ Φ) (integrable_smoothedKernel σ hΦ) p f]
    with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]

/-- **Dilation equivariance of smoothed kernels**: for $r > 0$,
$(\sigma_r * \Phi_r)(x) = r^{-Q} (\sigma * \Phi)(\delta_{r^{-1}}(x))$ where
$\Phi_r(x) = r^{-Q} \Phi(\delta_{r^{-1}}(x))$. -/
theorem smoothedKernel_dilatedComplexMeasure {r : ℝ} (hr : 0 < r) (σ : ComplexMeasure G)
    (Φ : G → ℂ) (x : G) :
    smoothedKernel (dilatedComplexMeasure r σ)
        (fun z ↦ ((r ^ (-homDim G) : ℝ) : ℂ) * Φ (dilation r⁻¹ z)) x =
      ((r ^ (-homDim G) : ℝ) : ℂ) * smoothedKernel σ Φ (dilation r⁻¹ x) := by
  rw [smoothedKernel_def, smoothedKernel_def, leftComplexMeasureConv_dilatedComplexMeasure hr,
    leftComplexMeasureConv_def, ← smul_eq_mul, ← complexIntegral_smul]
  congr 1; ext y
  rw [smul_eq_mul, dilation_mul (inv_pos.mpr hr), dilation_inv (inv_pos.mpr hr),
    dilation_inv_dilation hr]

/-- **$L^2$ adjoint of Haar convolution**: on $L^2(G; \mathbb{C})$, the adjoint of convolution by
$K \in L^1(G)$ is convolution by the involuted kernel $K^*(x) = \overline{K(x^{-1})}$. -/
theorem adjoint_haarConvCLM {K : G → ℂ} (hK : Integrable K (haarMeasure G)) :
    ContinuousLinearMap.adjoint (haarConvCLM (E := ℂ) K hK 2) =
      haarConvCLM (E := ℂ) (fun x ↦ starRingEnd ℂ (K x⁻¹))
        (Complex.conjCLE.toContinuousLinearMap.integrable_comp hK.comp_inv) 2 := by
  have : SecondCountableTopology G := secondCountableTopology G
  have hKstar : Integrable (fun x ↦ starRingEnd ℂ (K x⁻¹)) (haarMeasure G) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hK.comp_inv
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro f g
  rw [L2.inner_def, L2.inner_def]
  have hL : ∫ x, ⟪(haarConvCLM (E := ℂ) (fun x ↦ starRingEnd ℂ (K x⁻¹)) hKstar 2 f) x, g x⟫_ℂ
      ∂haarMeasure G =
      ∫ x, starRingEnd ℂ (haarConv (fun z ↦ starRingEnd ℂ (K z⁻¹)) f x) * g x
      ∂haarMeasure G :=
    integral_congr_ae ((haarConvCLM_coeFn (E := ℂ) _ hKstar 2 f).mono fun x hx ↦ by
      dsimp only; rw [hx, RCLike.inner_apply, mul_comm])
  have hR : ∫ x, ⟪f x, (haarConvCLM (E := ℂ) K hK 2 g) x⟫_ℂ ∂haarMeasure G =
      ∫ x, starRingEnd ℂ (f x) * haarConv K g x ∂haarMeasure G :=
    integral_congr_ae ((haarConvCLM_coeFn (E := ℂ) K hK 2 g).mono fun x hx ↦ by
      dsimp only; rw [hx, RCLike.inner_apply, mul_comm])
  rw [hL, hR]
  have hprod_int : Integrable (fun q : G × G ↦ starRingEnd ℂ (f q.1) * (K q.2 * g (q.2⁻¹ * q.1)))
      ((haarMeasure G).prod (haarMeasure G)) := by
    have hmeas : AEStronglyMeasurable
        (fun q : G × G ↦ starRingEnd ℂ (f q.1) * (K q.2 * g (q.2⁻¹ * q.1)))
        ((haarMeasure G).prod (haarMeasure G)) :=
      ((Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)).comp_fst)
        |>.mul (hK.1.comp_snd.mul (aestronglyMeasurable_inv_mul_prod (haarMeasure G)
          (Lp.aestronglyMeasurable g)))
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.eNorm]
    have hstep : ∀ y : G,
        ∫⁻ x : G, ‖starRingEnd ℂ (f x) * (K y * g (y⁻¹ * x))‖ₑ ∂haarMeasure G ≤
          ‖K y‖ₑ * (eLpNorm f 2 (haarMeasure G) * eLpNorm g 2 (haarMeasure G)) := fun y ↦ by
      have hrew : ∀ x : G, ‖starRingEnd ℂ (f x) * (K y * g (y⁻¹ * x))‖ₑ =
          ‖K y‖ₑ * (‖f x‖ₑ * ‖g (y⁻¹ * x)‖ₑ) := fun x ↦ by
        rw [eNorm_mul, eNorm_mul, RCLike.eNorm_conj]; ring
      simp_rw [hrew]; rw [lintegral_const_mul' _ _ eNorm_ne_top]; gcongr
      have h22 : (2 : ℝ).HolderConjugate (2 : ℝ) :=
        Real.holderConjugate_iff.mpr ⟨one_lt_two, by norm_num⟩
      have hgm : AEMeasurable (fun x : G ↦ ‖g (y⁻¹ * x)‖ₑ) (haarMeasure G) :=
        ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving
          (measurePreserving_mul_left (haarMeasure G) y⁻¹).quasiMeasurePreserving).eNorm
      have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (haarMeasure G) h22
        (Lp.aestronglyMeasurable f).eNorm hgm
      have hf2 : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂haarMeasure G) ^ (1 / (2 : ℝ)) =
          eLpNorm f 2 (haarMeasure G) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          (Lp.aestronglyMeasurable f)]; simp
      have hg2 : (∫⁻ x, ‖g (y⁻¹ * x)‖ₑ ^ (2 : ℝ) ∂haarMeasure G) ^ (1 / (2 : ℝ)) =
          eLpNorm g 2 (haarMeasure G) := by
        rw [lintegral_mul_left_eq_self (fun x ↦ ‖g x‖ₑ ^ (2 : ℝ)) y⁻¹,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
            (Lp.aestronglyMeasurable g)]; simp
      rw [hf2, hg2] at hcs; exact hcs
    exact ((lintegral_mono hstep).trans_eq (lintegral_mul_const' _ _
      (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) (Lp.eLpNorm_ne_top g)))).trans_lt
      (ENNReal.mul_lt_top hK.2 (ENNReal.mul_lt_top (Lp.eLpNorm_lt_top f) (Lp.eLpNorm_lt_top g)))
  have hR_eq : ∫ x, starRingEnd ℂ (f x) * haarConv K g x ∂haarMeasure G =
      ∫ y, ∫ x, starRingEnd ℂ (f x) * (K y * g (y⁻¹ * x)) ∂haarMeasure G ∂haarMeasure G := by
    rw [← integral_integral_swap hprod_int]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [haarConv_def, ← integral_const_mul]; simp only [smul_eq_mul]
  have hL_eq : ∫ x, starRingEnd ℂ (haarConv (fun z ↦ starRingEnd ℂ (K z⁻¹)) f x) * g x
      ∂haarMeasure G =
      ∫ y, ∫ x, starRingEnd ℂ (f x) * (K y * g (y⁻¹ * x)) ∂haarMeasure G ∂haarMeasure G := by
    have hconj_int : ∀ x : G,
        starRingEnd ℂ (haarConv (fun z ↦ starRingEnd ℂ (K z⁻¹)) f x) * g x =
          ∫ z, K z⁻¹ * (starRingEnd ℂ (f (z⁻¹ * x)) * g x) ∂haarMeasure G := fun x ↦ by
      rw [haarConv_def, ← integral_conj, ← integral_mul_const]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      simp only [smul_eq_mul, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_assoc]
    simp_rw [hconj_int]
    let e : G × G ≃ᵐ G × G :=
      { toFun := fun q ↦ (q.2⁻¹ * q.1, q.2⁻¹), invFun := fun q ↦ (q.2⁻¹ * q.1, q.2⁻¹)
        left_inv := fun ⟨x, z⟩ ↦ by simp
        right_inv := fun ⟨u, y⟩ ↦ by simp
        measurable_toFun := measurable_inv_mul_pair.prodMk continuous_snd.inv.measurable
        measurable_invFun := measurable_inv_mul_pair.prodMk continuous_snd.inv.measurable }
    have he_mp : MeasurePreserving e ((haarMeasure G).prod (haarMeasure G))
        ((haarMeasure G).prod (haarMeasure G)) := by
      refine ⟨e.measurable, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
      rw [Measure.map_apply e.measurable (hs.prod ht),
        Measure.prod_apply_symm (e.measurable (hs.prod ht))]
      have h1 : ∀ z : G, haarMeasure G ((fun x : G ↦ (x, z)) ⁻¹' (e ⁻¹' (s ×ˢ t))) =
          Set.indicator (Inv.inv ⁻¹' t) (fun _ ↦ haarMeasure G s) z := fun z ↦ by
        by_cases hz : z ∈ Inv.inv ⁻¹' t
        · have hz' : z⁻¹ ∈ t := hz
          rw [Set.indicator_of_mem hz,
            show (fun x : G ↦ (x, z)) ⁻¹' (e ⁻¹' (s ×ˢ t)) = (fun x : G ↦ z⁻¹ * x) ⁻¹' s by
              ext x; simp [e, hz'], measure_preimage_mul]
        · have hz' : z⁻¹ ∉ t := hz
          rw [Set.indicator_of_notMem hz,
            show (fun x : G ↦ (x, z)) ⁻¹' (e ⁻¹' (s ×ˢ t)) = ∅ by ext x; simp [e, hz'],
            measure_empty]
      simp_rw [h1]
      rw [lintegral_indicator_const (continuous_inv.measurable ht), Measure.measure_preimage_inv]
    have hcomp : (fun q : G × G ↦ starRingEnd ℂ (f q.1) * (K q.2 * g (q.2⁻¹ * q.1))) ∘ e =
        uncurry fun x z : G ↦ K z⁻¹ * (starRingEnd ℂ (f (z⁻¹ * x)) * g x) := by
      ext ⟨x, z⟩; simp [e, uncurry]; ring
    rw [integral_integral_swap
        (hcomp ▸ (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hprod_int),
      ← integral_inv_eq_self _ (haarMeasure G)]
    refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only
    rw [← integral_mul_left_eq_self _ y⁻¹]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; simp only [inv_inv, mul_inv_cancel_left]; ring
  rw [hL_eq, hR_eq]

end SmoothingAssociativityAdjoint

/-! ### Dirac Mutual Singularity on Nontrivial Homogeneous Groups -/

section DiracSingularity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]

/-- On any nontrivial homogeneous group, every singleton has Haar measure zero. -/
theorem haarMeasure_singleton_eq_zero [Nontrivial G] (x : G) :
    haarMeasure G {x} = 0 := by
  have hdim : 0 < dim G := dim_pos (G := G)
  have : Nonempty (Fin (dim G)) := ⟨⟨0, hdim⟩⟩
  have : T2Space G := t2Space G
  rw [haarMeasure_def,
    Measure.map_apply coords.symm.continuous.measurable (measurableSet_singleton x)]
  have hpre : coords.symm ⁻¹' ({x} : Set G) = {coords x} := by
    ext u; simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h, coords.apply_symm_apply], fun h ↦ by rw [h, coords.symm_apply_apply]⟩
  rw [hpre]; exact measure_singleton (coords x)

/-- On any nontrivial homogeneous group, the Dirac measure $\delta_x$ is not absolutely
continuous with respect to `haarMeasure G`. -/
theorem not_absolutelyContinuous_dirac_haarMeasure [Nontrivial G] (x : G) :
    ¬ Measure.dirac x ≪ haarMeasure G := fun hac ↦ by
  have h0 := hac (haarMeasure_singleton_eq_zero x)
  have h1 : Measure.dirac x ({x} : Set G) = 1 := by simp
  rw [h1] at h0; exact one_ne_zero h0

/-- On any nontrivial homogeneous group, a Dirac mass $\delta_x$ cannot be represented as
`ofIntegrable K hK` for any $K \in L^1(G)$. -/
theorem not_exists_density_dirac_haarMeasure [Nontrivial G] (x : G) :
    ¬ ∃ (K : G → ℂ) (hK : Integrable K (haarMeasure G)),
        ofFiniteMeasure (Measure.dirac x) = ofIntegrable K hK := by
  rintro ⟨K, hK, hEq⟩
  have : T2Space G := t2Space G
  have hK_re : Integrable (fun y ↦ (K y).re) (haarMeasure G) := hK.re
  have hre : (ofFiniteMeasure (Measure.dirac x)).re {x} = (ofIntegrable K hK).re {x} := by rw [hEq]
  rw [ofFiniteMeasure_re, ofIntegrable_re,
    Measure.toSignedMeasure_apply_measurable (measurableSet_singleton x),
    withDensityᵥ_apply hK_re (measurableSet_singleton x),
    measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton x),
    Set.indicator_of_mem (Set.mem_singleton x), Pi.one_apply, ENNReal.toReal_one,
    Measure.restrict_zero_set (haarMeasure_singleton_eq_zero x), integral_zero_measure] at hre
  exact one_ne_zero hre

end DiracSingularity

end HomogeneousGroup
