module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Right Half-Plane Hardy Space `H²(ℂ_+; E)` and Cauchy Reproducing Kernels

Vector-valued Hardy space `H²(ℂ_+; E)` on `{s : ℂ | 0 < s.re}` with normalized imaginary-axis
measure `dω / (2π)`, algebraic closure, `(1 + ‖s‖)⁻¹` decay criterion, elementary rectangular
Cauchy integral formula, reproducing and derivative kernels, sharp pointwise evaluation bound,
antilinear (conjugate-transpose / adjoint) variants, and concrete scalar witnesses.

## Main declarations

- Domains & measure: `Complex.openRightHalfPlane`, `Complex.openLeftHalfPlane`,
  `Complex.closedRightHalfPlane`, `Complex.imagAxisSet`, `Complex.imagAxisParam`,
  `Complex.imagAxisMeasure`, `Complex.measurableEmbedding_imagAxisParam`,
  `Complex.ae_mem_imagAxisSet`, `Complex.integrable_imagAxisMeasure_iff`,
  `Complex.integral_imagAxisMeasure_eq`, `Complex.setIntegral_imagAxisSet_eq`,
  `Complex.measurePreserving_star_imagAxisMeasure`.
- Hardy space: `Complex.IsInHalfPlaneHardy`, `Complex.halfPlaneHardyNormSq`, linear & CLM closure
  (`.add`, `.smul`, `.neg`, `.sub`, `.comp_clm`, `.congr`), `isInHalfPlaneHardy_of_norm_le_div`,
  `isInHalfPlaneHardy_inv_sub`.
- Cauchy kernels & bounds: `integral_boundary_rect_inv_sub`, `integral_boundary_rect_sub_inv_smul`,
  `integral_inv_sub_imagAxisMeasure_eq`, `integral_inv_star_sub_smul_imagAxisMeasure`,
  `integral_inv_star_sub_sq_smul_imagAxisMeasure`, `norm_le_of_mem_openRightHalfPlane`,
  `eq_zero_of_halfPlaneHardyNormSq_eq_zero`, `integral_inv_sub_smul_comp_antilinear`,
  `integral_inv_sub_sq_smul_comp_antilinear`.
- Witnesses: `isInHalfPlaneHardy_inv_add_one`, `halfPlaneHardyNormSq_inv_add_one`,
  `not_differentiableOn_inv_add_one_openLeftHalfPlane`, `not_isInHalfPlaneHardy_const_one`.

## References

* Uyen Le, Dmitry E. Pelinovsky, *Green's function for the fractional KdV equation on the
  periodic domain via Mittag-Leffler's function*, arXiv:2101.02269 (2021) (source licensed under
  CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Interval

namespace Complex

/-! ### Domains and the normalized imaginary-axis measure -/

/-- The open right half-plane `{s ∈ ℂ | 0 < Re s}`. -/
def openRightHalfPlane : Set ℂ := {s | 0 < s.re}

/-- The open left half-plane `{s ∈ ℂ | Re s < 0}`. -/
def openLeftHalfPlane : Set ℂ := {s | s.re < 0}

/-- The closed right half-plane `{s ∈ ℂ | 0 ≤ Re s}`. -/
def closedRightHalfPlane : Set ℂ := {s | 0 ≤ s.re}

/-- The imaginary axis `{s ∈ ℂ | Re s = 0}`. -/
def imagAxisSet : Set ℂ := {s | s.re = 0}

/-- The canonical parametrization `ω ↦ i * ω` of the imaginary axis `iℝ ⊆ ℂ`. -/
def imagAxisParam (ω : ℝ) : ℂ := I * (ω : ℂ)

/-- The normalized Lebesgue measure `dω / (2π)` supported on the imaginary axis `iℝ ⊆ ℂ`. -/
def imagAxisMeasure : Measure ℂ :=
  ENNReal.ofReal (2 * Real.pi)⁻¹ • Measure.map imagAxisParam volume

theorem openRightHalfPlane_def : openRightHalfPlane = {s : ℂ | 0 < s.re} := by rfl

theorem openLeftHalfPlane_def : openLeftHalfPlane = {s : ℂ | s.re < 0} := by rfl

theorem closedRightHalfPlane_def : closedRightHalfPlane = {s : ℂ | 0 ≤ s.re} := by rfl

theorem imagAxisSet_def : imagAxisSet = {s : ℂ | s.re = 0} := by rfl

theorem imagAxisParam_def (ω : ℝ) : imagAxisParam ω = I * (ω : ℂ) := by rfl

theorem imagAxisMeasure_def :
    imagAxisMeasure = ENNReal.ofReal (2 * Real.pi)⁻¹ • Measure.map imagAxisParam volume := by rfl

@[simp] theorem mem_openRightHalfPlane_iff {s : ℂ} : s ∈ openRightHalfPlane ↔ 0 < s.re := by rfl

@[simp] theorem mem_openLeftHalfPlane_iff {s : ℂ} : s ∈ openLeftHalfPlane ↔ s.re < 0 := by rfl

@[simp] theorem mem_closedRightHalfPlane_iff {s : ℂ} : s ∈ closedRightHalfPlane ↔ 0 ≤ s.re := by rfl

@[simp] theorem mem_imagAxisSet_iff {s : ℂ} : s ∈ imagAxisSet ↔ s.re = 0 := by rfl

theorem isOpen_openRightHalfPlane : IsOpen openRightHalfPlane :=
  isOpen_lt continuous_const continuous_re

theorem isOpen_openLeftHalfPlane : IsOpen openLeftHalfPlane :=
  isOpen_lt continuous_re continuous_const

theorem isClosed_closedRightHalfPlane : IsClosed closedRightHalfPlane :=
  isClosed_le continuous_const continuous_re

theorem isClosed_imagAxisSet : IsClosed imagAxisSet := isClosed_eq continuous_re continuous_const

theorem openRightHalfPlane_subset_closedRightHalfPlane :
    openRightHalfPlane ⊆ closedRightHalfPlane := fun _ hs ↦
  mem_closedRightHalfPlane_iff.mpr (le_of_lt (mem_openRightHalfPlane_iff.mp hs))

theorem imagAxisSet_subset_closedRightHalfPlane : imagAxisSet ⊆ closedRightHalfPlane := fun _ hs ↦
  mem_closedRightHalfPlane_iff.mpr (le_of_eq (mem_imagAxisSet_iff.mp hs).symm)

theorem neg_star_mem_openRightHalfPlane_iff {lam : ℂ} :
    -star lam ∈ openRightHalfPlane ↔ lam ∈ openLeftHalfPlane := by
  simp [openRightHalfPlane, openLeftHalfPlane]

@[simp] theorem imagAxisParam_re (ω : ℝ) : (imagAxisParam ω).re = 0 := by simp [imagAxisParam]

@[simp] theorem imagAxisParam_im (ω : ℝ) : (imagAxisParam ω).im = ω := by simp [imagAxisParam]

theorem imagAxisParam_mem_imagAxisSet (ω : ℝ) : imagAxisParam ω ∈ imagAxisSet :=
  imagAxisParam_re ω

theorem imagAxisParam_mem_closedRightHalfPlane (ω : ℝ) :
    imagAxisParam ω ∈ closedRightHalfPlane :=
  imagAxisSet_subset_closedRightHalfPlane (imagAxisParam_mem_imagAxisSet ω)

@[simp] theorem star_imagAxisParam (ω : ℝ) : star (imagAxisParam ω) = imagAxisParam (-ω) := by
  apply Complex.ext <;> simp [imagAxisParam]

theorem range_imagAxisParam : range imagAxisParam = imagAxisSet := by
  ext s; refine ⟨fun ⟨ω, h⟩ ↦ h ▸ imagAxisParam_re ω, fun hs ↦ ⟨s.im, ?_⟩⟩
  apply Complex.ext <;> simp [imagAxisParam, mem_imagAxisSet_iff.mp hs]

theorem injective_imagAxisParam : Function.Injective imagAxisParam := fun _ _ h ↦ by
  simpa using congrArg Complex.im h

theorem continuous_imagAxisParam : Continuous imagAxisParam :=
  continuous_const.mul continuous_ofReal

theorem isClosedEmbedding_imagAxisParam : Topology.IsClosedEmbedding imagAxisParam := by
  have hiso : Isometry imagAxisParam := Isometry.of_dist_eq fun x y ↦ by
    simp [imagAxisParam, Complex.dist_eq, ← mul_sub, ← Complex.ofReal_sub, Real.dist_eq]
  exact ⟨hiso.isEmbedding, by rw [range_imagAxisParam]; exact isClosed_imagAxisSet⟩

/-- The parametrization `imagAxisParam : ℝ → ℂ` is a measurable embedding onto `iℝ`. -/
theorem measurableEmbedding_imagAxisParam : MeasurableEmbedding imagAxisParam :=
  isClosedEmbedding_imagAxisParam.measurableEmbedding

/-- Almost every point with respect to `imagAxisMeasure` lies on the imaginary axis `iℝ`. -/
theorem ae_mem_imagAxisSet : ∀ᵐ s ∂imagAxisMeasure, s ∈ imagAxisSet := by
  rw [imagAxisMeasure_def, ae_iff]
  change (ENNReal.ofReal (2 * Real.pi)⁻¹ • Measure.map imagAxisParam volume) imagAxisSetᶜ = 0
  rw [smul_apply, smul_eq_mul, Measure.map_apply measurableEmbedding_imagAxisParam.measurable
    isClosed_imagAxisSet.measurableSet.compl]
  have hempty : imagAxisParam ⁻¹' imagAxisSetᶜ = ∅ := by ext ω; simp
  simp [hempty]

/-- `f : ℂ → F` is integrable against `imagAxisMeasure` iff `ω ↦ f (iω)` is integrable on `ℝ`. -/
theorem integrable_imagAxisMeasure_iff {F : Type*} [NormedAddCommGroup F] {f : ℂ → F} :
    Integrable f imagAxisMeasure ↔ Integrable (fun ω : ℝ ↦ f (I * (ω : ℂ))) volume := by
  have hc₀ : ENNReal.ofReal (2 * Real.pi)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (by positivity))).ne'
  rw [imagAxisMeasure_def, integrable_smul_measure hc₀ ENNReal.ofReal_ne_top,
    measurableEmbedding_imagAxisParam.integrable_map_iff]
  rfl

/-- Integration against `imagAxisMeasure` equals `(2π)⁻¹` times the real Bochner integral
along the imaginary axis `ω ↦ f (iω)`. -/
theorem integral_imagAxisMeasure_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℂ → F) :
    ∫ s, f s ∂imagAxisMeasure = (2 * Real.pi)⁻¹ • ∫ ω : ℝ, f (I * (ω : ℂ)) := by
  rw [imagAxisMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    measurableEmbedding_imagAxisParam.integral_map]
  rfl

/-- The set integral over `imagAxisSet` against `imagAxisMeasure` equals the full integral. -/
theorem setIntegral_imagAxisSet_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℂ → F) :
    ∫ s in imagAxisSet, f s ∂imagAxisMeasure = ∫ s, f s ∂imagAxisMeasure := by
  rw [Measure.restrict_eq_self_of_ae_mem ae_mem_imagAxisSet]

/-- Complex conjugation preserves the normalized imaginary-axis measure `imagAxisMeasure`. -/
theorem measurePreserving_star_imagAxisMeasure :
    MeasurePreserving (star : ℂ → ℂ) imagAxisMeasure imagAxisMeasure := by
  have hmeas : Measurable (star : ℂ → ℂ) := continuous_star.measurable
  refine ⟨hmeas, ?_⟩
  rw [imagAxisMeasure_def, Measure.map_smul _ hmeas.aemeasurable,
    Measure.map_map hmeas measurableEmbedding_imagAxisParam.measurable,
    show (star : ℂ → ℂ) ∘ imagAxisParam = imagAxisParam ∘ Neg.neg from funext star_imagAxisParam,
    ← Measure.map_map measurableEmbedding_imagAxisParam.measurable measurable_neg,
    Measure.map_neg_eq_self]

/-- Complex conjugation leaves integrals against `imagAxisMeasure` invariant. -/
theorem integral_star_imagAxisMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℂ → F) : ∫ s, f (star s) ∂imagAxisMeasure = ∫ s, f s ∂imagAxisMeasure := by
  rw [← measurePreserving_star_imagAxisMeasure.integral_comp
    Complex.conjCLE.toHomeomorph.toMeasurableEquiv.measurableEmbedding f]

/-! ### Half-plane Hardy space `H²(ℂ_+; E)` -/

section HardyNormSq
variable {E : Type*} [NormedAddCommGroup E]

/-- The squared Hardy `H²(ℂ_+; E)` norm `(2π)⁻¹ ∫_{-∞}^{∞} ‖F (iω)‖ ^ 2 dω`. -/
def halfPlaneHardyNormSq (F : ℂ → E) : ℝ := ∫ s, ‖F s‖ ^ 2 ∂imagAxisMeasure

theorem halfPlaneHardyNormSq_def (F : ℂ → E) :
    halfPlaneHardyNormSq F = ∫ s, ‖F s‖ ^ 2 ∂imagAxisMeasure := by rfl

theorem halfPlaneHardyNormSq_eq_integral (F : ℂ → E) :
    halfPlaneHardyNormSq F = (2 * Real.pi)⁻¹ * ∫ ω : ℝ, ‖F (I * (ω : ℂ))‖ ^ 2 := by
  simpa [halfPlaneHardyNormSq_def, smul_eq_mul] using
    integral_imagAxisMeasure_eq (fun s ↦ ‖F s‖ ^ 2)

theorem halfPlaneHardyNormSq_nonneg (F : ℂ → E) : 0 ≤ halfPlaneHardyNormSq F :=
  integral_nonneg fun _ ↦ sq_nonneg _

@[simp] theorem halfPlaneHardyNormSq_zero :
    halfPlaneHardyNormSq (fun _ : ℂ ↦ (0 : E)) = 0 := by simp [halfPlaneHardyNormSq_def]

@[simp] theorem halfPlaneHardyNormSq_neg (F : ℂ → E) :
    halfPlaneHardyNormSq (fun s ↦ -F s) = halfPlaneHardyNormSq F := by
  simp [halfPlaneHardyNormSq_def]

private lemma norm_add_sq_le {u v : E} : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have := norm_add_le u v; nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg (u + v)]

private lemma norm_sub_sq_le {u v : E} : ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  simpa [sub_eq_add_neg, norm_neg] using norm_add_sq_le (u := u) (v := -v)

private lemma integrable_sq_of_le {f : ℝ → E} {g : ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) (hg : Integrable g volume) (hle : ∀ ω, ‖f ω‖ ^ 2 ≤ g ω) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) volume ∧ ∫ ω, ‖f ω‖ ^ 2 ≤ ∫ ω, g ω := by
  have hint : Integrable (fun ω ↦ ‖f ω‖ ^ 2) volume := hg.mono' (hf.norm.pow 2)
    (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle ω)
  exact ⟨hint, integral_mono hint hg hle⟩

private lemma integrable_sq_add_le {f g : ℝ → E}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (hf2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) volume) (hg2 : Integrable (fun ω ↦ ‖g ω‖ ^ 2) volume) :
    Integrable (fun ω ↦ ‖f ω + g ω‖ ^ 2) volume ∧
      ∫ ω, ‖f ω + g ω‖ ^ 2 ≤ 2 * (∫ ω, ‖f ω‖ ^ 2) + 2 * (∫ ω, ‖g ω‖ ^ 2) := by
  have ⟨hint, hle⟩ := integrable_sq_of_le (f := fun ω ↦ f ω + g ω)
    (g := fun ω ↦ 2 * ‖f ω‖ ^ 2 + 2 * ‖g ω‖ ^ 2) (hf.add hg)
    ((hf2.const_mul 2).add (hg2.const_mul 2)) fun _ ↦ norm_add_sq_le
  rw [integral_add (hf2.const_mul 2) (hg2.const_mul 2), integral_const_mul,
    integral_const_mul] at hle
  exact ⟨hint, hle⟩

end HardyNormSq

section HardySpaceDef
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem halfPlaneHardyNormSq_smul (c : ℂ) (F : ℂ → E) :
    halfPlaneHardyNormSq (fun s ↦ c • F s) = ‖c‖ ^ 2 * halfPlaneHardyNormSq F := by
  simp only [halfPlaneHardyNormSq_def, norm_smul, mul_pow, integral_const_mul]

/-- Membership in the right half-plane Hardy space `H²(ℂ_+; E)`: holomorphicity on
`openRightHalfPlane`, uniform vertical `L²` bound for `η > 0`, measurable square-integrable
boundary trace on `iℝ`, and `L²` boundary convergence as `η → 0+`. -/
def IsInHalfPlaneHardy (F : ℂ → E) : Prop :=
  DifferentiableOn ℂ F openRightHalfPlane ∧
    (∃ M : ℝ, ∀ η : ℝ, 0 < η →
      Integrable (fun ω : ℝ ↦ ‖F (↑η + I * (ω : ℂ))‖ ^ 2) volume ∧
        (∫ ω : ℝ, ‖F (↑η + I * (ω : ℂ))‖ ^ 2) ≤ M) ∧
    (AEStronglyMeasurable (fun ω : ℝ ↦ F (I * (ω : ℂ))) volume ∧
      Integrable (fun ω : ℝ ↦ ‖F (I * (ω : ℂ))‖ ^ 2) volume) ∧
    Tendsto (fun η : ℝ ↦ ∫ ω : ℝ, ‖F (↑η + I * (ω : ℂ)) - F (I * (ω : ℂ))‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0)

theorem isInHalfPlaneHardy_def (F : ℂ → E) :
    IsInHalfPlaneHardy F ↔
      DifferentiableOn ℂ F openRightHalfPlane ∧
        (∃ M : ℝ, ∀ η : ℝ, 0 < η →
          Integrable (fun ω : ℝ ↦ ‖F (↑η + I * (ω : ℂ))‖ ^ 2) volume ∧
            (∫ ω : ℝ, ‖F (↑η + I * (ω : ℂ))‖ ^ 2) ≤ M) ∧
        (AEStronglyMeasurable (fun ω : ℝ ↦ F (I * (ω : ℂ))) volume ∧
          Integrable (fun ω : ℝ ↦ ‖F (I * (ω : ℂ))‖ ^ 2) volume) ∧
        Tendsto (fun η : ℝ ↦ ∫ ω : ℝ, ‖F (↑η + I * (ω : ℂ)) - F (I * (ω : ℂ))‖ ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by rfl

theorem IsInHalfPlaneHardy.differentiableOn {F : ℂ → E} (hF : IsInHalfPlaneHardy F) :
    DifferentiableOn ℂ F openRightHalfPlane := by exact hF.1

theorem IsInHalfPlaneHardy.exists_uniform_bound {F : ℂ → E} (hF : IsInHalfPlaneHardy F) :
    ∃ M : ℝ, ∀ η : ℝ, 0 < η →
      Integrable (fun ω : ℝ ↦ ‖F (↑η + I * (ω : ℂ))‖ ^ 2) volume ∧
        (∫ ω : ℝ, ‖F (↑η + I * (ω : ℂ))‖ ^ 2) ≤ M := by exact hF.2.1

theorem IsInHalfPlaneHardy.integrable_sq_vertical {F : ℂ → E} (hF : IsInHalfPlaneHardy F)
    {η : ℝ} (hη : 0 < η) : Integrable (fun ω : ℝ ↦ ‖F (↑η + I * (ω : ℂ))‖ ^ 2) volume :=
  let ⟨_, hM⟩ := hF.exists_uniform_bound; (hM η hη).1

theorem IsInHalfPlaneHardy.continuous_vertical {F : ℂ → E} (hF : IsInHalfPlaneHardy F)
    {η : ℝ} (hη : 0 < η) : Continuous (fun ω : ℝ ↦ F (↑η + I * (ω : ℂ))) :=
  hF.differentiableOn.continuousOn.comp_continuous
    (continuous_const.add (continuous_const.mul continuous_ofReal))
    fun _ ↦ by simp [openRightHalfPlane, hη]

theorem IsInHalfPlaneHardy.aestronglyMeasurable_boundary {F : ℂ → E} (hF : IsInHalfPlaneHardy F) :
    AEStronglyMeasurable (fun ω : ℝ ↦ F (I * (ω : ℂ))) volume := by exact hF.2.2.1.1

theorem IsInHalfPlaneHardy.integrable_sq_boundary {F : ℂ → E} (hF : IsInHalfPlaneHardy F) :
    Integrable (fun ω : ℝ ↦ ‖F (I * (ω : ℂ))‖ ^ 2) volume := by exact hF.2.2.1.2

theorem IsInHalfPlaneHardy.integrable_sq_imagAxisMeasure {F : ℂ → E} (hF : IsInHalfPlaneHardy F) :
    Integrable (fun s ↦ ‖F s‖ ^ 2) imagAxisMeasure :=
  integrable_imagAxisMeasure_iff.mpr hF.integrable_sq_boundary

theorem IsInHalfPlaneHardy.tendsto_boundary {F : ℂ → E} (hF : IsInHalfPlaneHardy F) :
    Tendsto (fun η : ℝ ↦ ∫ ω : ℝ, ‖F (↑η + I * (ω : ℂ)) - F (I * (ω : ℂ))‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by exact hF.2.2.2

theorem IsInHalfPlaneHardy.integrable_sq_sub_boundary {F : ℂ → E} (hF : IsInHalfPlaneHardy F)
    {η : ℝ} (hη : 0 < η) :
    Integrable (fun ω : ℝ ↦ ‖F (↑η + I * (ω : ℂ)) - F (I * (ω : ℂ))‖ ^ 2) volume := by
  have := (integrable_sq_add_le (hF.continuous_vertical hη).aestronglyMeasurable
    hF.aestronglyMeasurable_boundary.neg (hF.integrable_sq_vertical hη)
    (by simpa [norm_neg] using hF.integrable_sq_boundary)).1
  simpa [sub_eq_add_neg] using this

/-- The zero function belongs to `H²(ℂ_+; E)`. -/
theorem isInHalfPlaneHardy_zero : IsInHalfPlaneHardy (fun _ : ℂ ↦ (0 : E)) :=
  ⟨differentiableOn_const _, ⟨0, fun _ _ ↦ ⟨by simp, by simp⟩⟩,
    ⟨aestronglyMeasurable_const, by simp⟩, by simp⟩

/-- `H²(ℂ_+; E)` is closed under addition. -/
theorem IsInHalfPlaneHardy.add {F G : ℂ → E} (hF : IsInHalfPlaneHardy F)
    (hG : IsInHalfPlaneHardy G) : IsInHalfPlaneHardy (fun s ↦ F s + G s) := by
  obtain ⟨MF, hMF⟩ := hF.exists_uniform_bound; obtain ⟨MG, hMG⟩ := hG.exists_uniform_bound
  refine ⟨hF.differentiableOn.add hG.differentiableOn, ⟨2 * MF + 2 * MG, fun η hη ↦ ?_⟩,
    ⟨hF.aestronglyMeasurable_boundary.add hG.aestronglyMeasurable_boundary,
      (integrable_sq_add_le hF.aestronglyMeasurable_boundary hG.aestronglyMeasurable_boundary
        hF.integrable_sq_boundary hG.integrable_sq_boundary).1⟩, ?_⟩
  · have ⟨hint, hle⟩ := integrable_sq_add_le (hF.continuous_vertical hη).aestronglyMeasurable
      (hG.continuous_vertical hη).aestronglyMeasurable (hMF η hη).1 (hMG η hη).1
    exact ⟨hint, by linarith [(hMF η hη).2, (hMG η hη).2]⟩
  · refine squeeze_zero'
      (g := fun η : ℝ ↦ 2 * (∫ ω : ℝ, ‖F (↑η + I * (ω : ℂ)) - F (I * (ω : ℂ))‖ ^ 2) +
        2 * (∫ ω : ℝ, ‖G (↑η + I * (ω : ℂ)) - G (I * (ω : ℂ))‖ ^ 2))
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
      (by simpa using (hF.tendsto_boundary.const_mul 2).add (hG.tendsto_boundary.const_mul 2))
    refine eventually_nhdsWithin_of_forall fun η (hη : 0 < η) ↦ ?_
    have hle := (integrable_sq_add_le
      (f := fun ω ↦ F (↑η + I * (ω : ℂ)) - F (I * (ω : ℂ)))
      (g := fun ω ↦ G (↑η + I * (ω : ℂ)) - G (I * (ω : ℂ)))
      ((hF.continuous_vertical hη).aestronglyMeasurable.sub hF.aestronglyMeasurable_boundary)
      ((hG.continuous_vertical hη).aestronglyMeasurable.sub hG.aestronglyMeasurable_boundary)
      (hF.integrable_sq_sub_boundary hη) (hG.integrable_sq_sub_boundary hη)).2
    exact le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun ω ↦
      congrArg (fun x : E ↦ ‖x‖ ^ 2) (add_sub_add_comm _ _ _ _)))) hle

/-- `H²(ℂ_+; E)` is closed under complex scalar multiplication. -/
theorem IsInHalfPlaneHardy.smul (c : ℂ) {F : ℂ → E} (hF : IsInHalfPlaneHardy F) :
    IsInHalfPlaneHardy (fun s ↦ c • F s) := by
  obtain ⟨M, hM⟩ := hF.exists_uniform_bound
  refine ⟨hF.differentiableOn.const_smul c, ⟨‖c‖ ^ 2 * M, fun η hη ↦ ?_⟩,
    ⟨hF.aestronglyMeasurable_boundary.const_smul c, ?_⟩, ?_⟩
  · simp only [norm_smul, mul_pow, integral_const_mul]
    exact ⟨(hM η hη).1.const_mul _, mul_le_mul_of_nonneg_left (hM η hη).2 (sq_nonneg _)⟩
  · simp only [norm_smul, mul_pow]; exact hF.integrable_sq_boundary.const_mul _
  · have h1 : (fun η : ℝ ↦ ∫ ω : ℝ, ‖c • F (↑η + I * (ω : ℂ)) - c • F (I * (ω : ℂ))‖ ^ 2) =
        fun η : ℝ ↦ ‖c‖ ^ 2 * ∫ ω : ℝ, ‖F (↑η + I * (ω : ℂ)) - F (I * (ω : ℂ))‖ ^ 2 := by
      ext η; simp only [← smul_sub, norm_smul, mul_pow, integral_const_mul]
    rw [h1]; simpa using hF.tendsto_boundary.const_mul (‖c‖ ^ 2)

/-- `H²(ℂ_+; E)` is closed under negation. -/
theorem IsInHalfPlaneHardy.neg {F : ℂ → E} (hF : IsInHalfPlaneHardy F) :
    IsInHalfPlaneHardy (fun s ↦ -F s) := by simpa using hF.smul (-1 : ℂ)

/-- `H²(ℂ_+; E)` is closed under subtraction. -/
theorem IsInHalfPlaneHardy.sub {F G : ℂ → E} (hF : IsInHalfPlaneHardy F)
    (hG : IsInHalfPlaneHardy G) : IsInHalfPlaneHardy (fun s ↦ F s - G s) := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

/-- Post-composition by a continuous `ℂ`-linear map preserves `H²(ℂ_+; ·)`. -/
theorem IsInHalfPlaneHardy.comp_clm {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F']
    (L : E →L[ℂ] F') {F : ℂ → E} (hF : IsInHalfPlaneHardy F) :
    IsInHalfPlaneHardy (fun s ↦ L (F s)) := by
  obtain ⟨M, hM⟩ := hF.exists_uniform_bound
  have hLsq : ∀ x : E, ‖L x‖ ^ 2 ≤ ‖L‖ ^ 2 * ‖x‖ ^ 2 := fun x ↦ by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm x) 2
  have hstep : ∀ {f : ℝ → E}, AEStronglyMeasurable f volume →
      Integrable (fun ω ↦ ‖f ω‖ ^ 2) volume →
      Integrable (fun ω ↦ ‖L (f ω)‖ ^ 2) volume ∧ ∫ ω, ‖L (f ω)‖ ^ 2 ≤ ‖L‖ ^ 2 * ∫ ω, ‖f ω‖ ^ 2 :=
    fun hf hf2 ↦ by
      have ⟨hi, hl⟩ := integrable_sq_of_le (L.continuous.comp_aestronglyMeasurable hf)
        (hf2.const_mul (‖L‖ ^ 2)) fun _ ↦ hLsq _
      rw [integral_const_mul] at hl; exact ⟨hi, hl⟩
  refine ⟨L.differentiable.comp_differentiableOn hF.differentiableOn,
    ⟨‖L‖ ^ 2 * M, fun η hη ↦ ?_⟩,
    ⟨L.continuous.comp_aestronglyMeasurable hF.aestronglyMeasurable_boundary,
      (hstep hF.aestronglyMeasurable_boundary hF.integrable_sq_boundary).1⟩, ?_⟩
  · have ⟨hi, hl⟩ := hstep (hF.continuous_vertical hη).aestronglyMeasurable (hM η hη).1
    exact ⟨hi, hl.trans (mul_le_mul_of_nonneg_left (hM η hη).2 (sq_nonneg _))⟩
  · refine squeeze_zero'
      (g := fun η : ℝ ↦ ‖L‖ ^ 2 * ∫ ω : ℝ, ‖F (↑η + I * (ω : ℂ)) - F (I * (ω : ℂ))‖ ^ 2)
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (eventually_nhdsWithin_of_forall fun η (hη : 0 < η) ↦ by
        simpa only [← map_sub] using (hstep (f := fun ω ↦ F (↑η + I * (ω : ℂ)) - F (I * (ω : ℂ)))
          ((hF.continuous_vertical hη).aestronglyMeasurable.sub hF.aestronglyMeasurable_boundary)
          (hF.integrable_sq_sub_boundary hη)).2)
      (by simpa using hF.tendsto_boundary.const_mul (‖L‖ ^ 2))

/-- `IsInHalfPlaneHardy` depends only on the values of `F` on `closedRightHalfPlane`. -/
theorem IsInHalfPlaneHardy.congr {F G : ℂ → E} (hF : IsInHalfPlaneHardy F)
    (hFG : EqOn F G closedRightHalfPlane) : IsInHalfPlaneHardy G := by
  have hbdry : ∀ ω : ℝ, F (I * (ω : ℂ)) = G (I * (ω : ℂ)) :=
    fun ω ↦ hFG (imagAxisParam_mem_closedRightHalfPlane ω)
  have hvert : ∀ η : ℝ, 0 < η → ∀ ω : ℝ, F (↑η + I * (ω : ℂ)) = G (↑η + I * (ω : ℂ)) :=
    fun η hη _ ↦ hFG (by simp [closedRightHalfPlane, le_of_lt hη])
  obtain ⟨M, hM⟩ := hF.exists_uniform_bound
  refine ⟨hF.differentiableOn.congr fun _ hs ↦
      (hFG (openRightHalfPlane_subset_closedRightHalfPlane hs)).symm,
    ⟨M, fun η hη ↦ by simpa only [← hvert η hη] using hM η hη⟩,
    ⟨by simpa only [← hbdry] using hF.aestronglyMeasurable_boundary,
      by simpa only [← hbdry] using hF.integrable_sq_boundary⟩,
    hF.tendsto_boundary.congr' (eventually_nhdsWithin_of_forall fun η (hη : 0 < η) ↦ by
      congr 1; ext ω; rw [hvert η hη ω, hbdry ω])⟩

/-- Sufficient decay criterion: if `F` is continuous on `closedRightHalfPlane`, holomorphic on
`openRightHalfPlane`, and satisfies `‖F s‖ ≤ C / (1 + ‖s‖)` on `closedRightHalfPlane`, then
`F ∈ H²(ℂ_+; E)`. -/
theorem isInHalfPlaneHardy_of_norm_le_div {F : ℂ → E}
    (hcont : ContinuousOn F closedRightHalfPlane) (hdiff : DifferentiableOn ℂ F openRightHalfPlane)
    (hbound : ∃ C : ℝ, ∀ s ∈ closedRightHalfPlane, ‖F s‖ ≤ C / (1 + ‖s‖)) :
    IsInHalfPlaneHardy F := by
  obtain ⟨C, hC⟩ := hbound
  have hC0 : 0 ≤ C := by
    have h0 := hC 0 (by simp [closedRightHalfPlane])
    simp only [norm_zero, add_zero, div_one] at h0; exact (norm_nonneg _).trans h0
  have hsq_le : ∀ (η ω : ℝ), 0 ≤ η →
      ‖F (↑η + I * (ω : ℂ))‖ ^ 2 ≤ C ^ 2 * (1 + ω ^ 2)⁻¹ := fun η ω hη ↦ by
    have him : |ω| ≤ ‖(↑η + I * (ω : ℂ))‖ := by simpa using Complex.abs_im_le_norm (↑η + I * ↑ω)
    have h1 : ‖F (↑η + I * (ω : ℂ))‖ ≤ C / (1 + |ω|) := (hC _ (by simp [hη])).trans
      (div_le_div_of_nonneg_left hC0 (by positivity) (by linarith))
    have h2 : 1 + ω ^ 2 ≤ (1 + |ω|) ^ 2 := by rw [add_sq, sq_abs]; nlinarith [abs_nonneg ω]
    calc ‖F (↑η + I * (ω : ℂ))‖ ^ 2 ≤ (C / (1 + |ω|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = C ^ 2 / (1 + |ω|) ^ 2 := div_pow _ _ _
      _ ≤ C ^ 2 / (1 + ω ^ 2) := div_le_div_of_nonneg_left (sq_nonneg C) (by positivity) h2
      _ = C ^ 2 * (1 + ω ^ 2)⁻¹ := div_eq_mul_inv _ _
  have hdom := integrable_inv_one_add_sq.const_mul (C ^ 2)
  have hbdry : Continuous (fun ω : ℝ ↦ F (I * (ω : ℂ))) := hcont.comp_continuous
    (continuous_const.mul continuous_ofReal) imagAxisParam_mem_closedRightHalfPlane
  have hvc : ∀ {η : ℝ}, 0 < η → Continuous (fun ω : ℝ ↦ F (↑η + I * (ω : ℂ))) := fun {η} hη ↦
    hcont.comp_continuous (continuous_const.add (continuous_const.mul continuous_ofReal))
      fun _ ↦ by simp [closedRightHalfPlane, hη.le]
  refine ⟨hdiff, ⟨C ^ 2 * Real.pi, fun η hη ↦ ?_⟩, ⟨hbdry.aestronglyMeasurable,
    (integrable_sq_of_le hbdry.aestronglyMeasurable hdom fun ω ↦ by
      simpa using hsq_le 0 ω le_rfl).1⟩, ?_⟩
  · have ⟨hi, hl⟩ := integrable_sq_of_le (hvc hη).aestronglyMeasurable hdom fun ω ↦ hsq_le η ω hη.le
    rw [integral_const_mul, integral_univ_inv_one_add_sq] at hl; exact ⟨hi, hl⟩
  · have ht := tendsto_integral_filter_of_dominated_convergence
      (F := fun (η ω : ℝ) ↦ ‖F (↑η + I * (ω : ℂ)) - F (I * (ω : ℂ))‖ ^ 2)
      (f := fun _ : ℝ ↦ (0 : ℝ)) (l := 𝓝[>] (0 : ℝ)) (fun ω : ℝ ↦ 4 * C ^ 2 * (1 + ω ^ 2)⁻¹)
      (eventually_nhdsWithin_of_forall fun η (hη : 0 < η) ↦
        (((hvc hη).sub hbdry).norm.pow 2).aestronglyMeasurable)
      (eventually_nhdsWithin_of_forall fun η (hη : 0 < η) ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 := hsq_le η ω hη.le
        have h2 : ‖F (I * (ω : ℂ))‖ ^ 2 ≤ C ^ 2 * (1 + ω ^ 2)⁻¹ := by simpa using hsq_le 0 ω le_rfl
        linarith [norm_sub_sq_le (u := F (↑η + I * (ω : ℂ))) (v := F (I * (ω : ℂ)))])
      (integrable_inv_one_add_sq.const_mul (4 * C ^ 2))
      (ae_of_all _ fun ω ↦ by
        have hmap : Tendsto (fun η : ℝ ↦ (↑η + I * (ω : ℂ))) (𝓝[>] (0 : ℝ))
            (𝓝[closedRightHalfPlane] (I * (ω : ℂ))) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa using ((Complex.continuous_ofReal.tendsto 0).add
              (tendsto_const_nhds (x := I * (ω : ℂ)))).mono_left nhdsWithin_le_nhds)
            (eventually_nhdsWithin_of_forall fun η (hη : 0 < η) ↦ by simp [hη.le])
        have hFt := (hcont _ (imagAxisParam_mem_closedRightHalfPlane ω)).tendsto.comp hmap
        simpa [imagAxisParam_def] using
          ((hFt.sub (tendsto_const_nhds (x := F (I * (ω : ℂ))))).norm).pow 2)
    simpa using ht

/-- For every pole `lam` in the open left half-plane, `s ↦ (s - lam)⁻¹` belongs to `H²(ℂ_+; ℂ)`. -/
theorem isInHalfPlaneHardy_inv_sub {lam : ℂ} (hlam : lam ∈ openLeftHalfPlane) :
    IsInHalfPlaneHardy (fun s : ℂ ↦ (s - lam)⁻¹) := by
  have ha : 0 < -lam.re := neg_pos.mpr hlam
  have hne : ∀ s ∈ closedRightHalfPlane, s - lam ≠ 0 := fun s hs h0 ↦ by
    have hre : (s - lam).re = 0 := by rw [h0]; rfl
    simp only [sub_re] at hre
    linarith [mem_closedRightHalfPlane_iff.mp hs, mem_openLeftHalfPlane_iff.mp hlam]
  refine isInHalfPlaneHardy_of_norm_le_div ((continuousOn_id.sub continuousOn_const).inv₀ hne)
    (fun s hs ↦ ((differentiableAt_id.sub (differentiableAt_const lam)).inv
      (hne s (openRightHalfPlane_subset_closedRightHalfPlane hs))).differentiableWithinAt)
    ⟨(1 + ‖lam‖) / (-lam.re) + 1, fun s hs ↦ ?_⟩
  have hre_le : -lam.re ≤ ‖s - lam‖ :=
    (show -lam.re ≤ (s - lam).re by simp; linarith [mem_closedRightHalfPlane_iff.mp hs]).trans
      (re_le_norm (s - lam))
  have htri : ‖s‖ ≤ ‖s - lam‖ + ‖lam‖ := by simpa [sub_add_cancel] using norm_add_le (s - lam) lam
  have hmul : 1 + ‖lam‖ ≤ (1 + ‖lam‖) / (-lam.re) * ‖s - lam‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]; nlinarith [norm_nonneg lam]
  rw [norm_inv, inv_eq_one_div]
  exact (div_le_div_iff₀ (ha.trans_le hre_le) (by positivity)).mpr (by linarith)

/-- For `lam ∈ openLeftHalfPlane` and any `v : E`, `s ↦ (s - lam)⁻¹ • v` belongs to `H²(ℂ_+; E)`. -/
theorem isInHalfPlaneHardy_inv_sub_smul {lam : ℂ} (hlam : lam ∈ openLeftHalfPlane) (v : E) :
    IsInHalfPlaneHardy (fun s : ℂ ↦ (s - lam)⁻¹ • v) :=
  (isInHalfPlaneHardy_inv_sub hlam).comp_clm
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v)

end HardySpaceDef

/-! ### Elementary Cauchy–Schwarz and `L²` kernel integrals on vertical lines -/

section KernelEstimates

private lemma continuous_inv_vertical {a : ℝ} {s₀ : ℂ} (ha : a ≠ s₀.re) :
    Continuous (fun ω : ℝ ↦ (↑a + I * (ω : ℂ) - s₀)⁻¹) :=
  ((continuous_const.add (continuous_const.mul continuous_ofReal)).sub continuous_const).inv₀
    fun _ h0 ↦ ha (by simpa [sub_eq_zero] using congrArg Complex.re h0)

private lemma inv_sq_vertical_eq {a : ℝ} {s₀ : ℂ} (ha : a ≠ s₀.re) :
    (fun ω : ℝ ↦ ‖(↑a + I * (ω : ℂ) - s₀)⁻¹‖ ^ 2) =
      fun ω : ℝ ↦ ((a - s₀.re) ^ 2)⁻¹ * (1 + ((ω - s₀.im) / (a - s₀.re)) ^ 2)⁻¹ := by
  ext ω
  have hnorm : ‖(↑a + I * (ω : ℂ) - s₀)‖ ^ 2 = (a - s₀.re) ^ 2 + (ω - s₀.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  rw [norm_inv, inv_pow, hnorm]; field_simp [pow_ne_zero 2 (sub_ne_zero.mpr ha)]

private lemma integrable_inv_sq_vertical {a : ℝ} {s₀ : ℂ} (ha : a ≠ s₀.re) :
    Integrable (fun ω : ℝ ↦ ‖(↑a + I * (ω : ℂ) - s₀)⁻¹‖ ^ 2) volume := by
  rw [inv_sq_vertical_eq ha]
  exact ((integrable_inv_one_add_sq.comp_div (sub_ne_zero.mpr ha)).comp_sub_right s₀.im).const_mul _

private lemma integral_inv_sq_vertical {a : ℝ} {s₀ : ℂ} (ha : a ≠ s₀.re) :
    ∫ ω : ℝ, ‖(↑a + I * (ω : ℂ) - s₀)⁻¹‖ ^ 2 = Real.pi / |a - s₀.re| := by
  set δ : ℝ := a - s₀.re
  rw [inv_sq_vertical_eq ha, integral_const_mul,
    integral_sub_right_eq_self (fun t : ℝ ↦ (1 + (t / δ) ^ 2)⁻¹) s₀.im,
    Measure.integral_comp_div (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) δ, smul_eq_mul,
    integral_univ_inv_one_add_sq, ← sq_abs δ]
  field_simp [abs_ne_zero.mpr (sub_ne_zero.mpr ha)]

private lemma kernel_boundary_l2 {s₀ : ℂ} (hs₀ : s₀ ∈ openRightHalfPlane) :
    Continuous (fun ω : ℝ ↦ (s₀ - I * (ω : ℂ))⁻¹) ∧
      Integrable (fun ω : ℝ ↦ ‖(s₀ - I * (ω : ℂ))⁻¹‖ ^ 2) volume ∧
      ∫ ω : ℝ, ‖(s₀ - I * (ω : ℂ))⁻¹‖ ^ 2 = Real.pi / s₀.re := by
  have hs0 : 0 < s₀.re := hs₀; have h0ne : (0 : ℝ) ≠ s₀.re := ne_of_lt hs0
  have hneg : (fun ω : ℝ ↦ ‖(s₀ - I * (ω : ℂ))⁻¹‖ ^ 2) =
      fun ω : ℝ ↦ ‖(I * (ω : ℂ) - s₀)⁻¹‖ ^ 2 := by
    ext ω; rw [← neg_sub s₀, inv_neg, norm_neg]
  refine ⟨(continuous_const.sub (continuous_const.mul continuous_ofReal)).inv₀ fun _ h0 ↦
      hs0.ne' (by simpa [sub_eq_zero] using congrArg Complex.re h0),
    by rw [hneg]; simpa using integrable_inv_sq_vertical h0ne, by
      rw [hneg]; simpa [abs_of_neg (neg_lt_zero.mpr hs0), abs_of_pos hs0] using
        integral_inv_sq_vertical h0ne⟩

private lemma integrable_mul_of_sq_integrable {f g : ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (hf2 : Integrable (fun x ↦ f x ^ 2) volume) (hg2 : Integrable (fun x ↦ g x ^ 2) volume) :
    Integrable (fun x ↦ f x * g x) volume :=
  ((hf2.add hg2).div_const 2).mono' (hf.mul hg) (ae_of_all _ fun x ↦ by
    change ‖f x * g x‖ ≤ (f x ^ 2 + g x ^ 2) / 2
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)])

private lemma integral_mul_le_sqrt_mul_sqrt {f g : ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (hf2 : Integrable (fun x ↦ f x ^ 2) volume) (hg2 : Integrable (fun x ↦ g x ^ 2) volume)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    ∫ x, f x * g x ≤ Real.sqrt (∫ x, f x ^ 2) * Real.sqrt (∫ x, g x ^ 2) := by
  set A : ℝ := ∫ x, f x ^ 2; set B : ℝ := ∫ x, g x ^ 2; set J : ℝ := ∫ x, f x * g x
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hJ : 0 ≤ J := integral_nonneg fun x ↦ mul_nonneg (hf0 x) (hg0 x)
  have hfg := integrable_mul_of_sq_integrable hf hg hf2 hg2
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * J + B := fun t ↦ by
    have h1 := hf2.const_mul (t ^ 2); have h2 := hfg.const_mul (2 * t)
    have h0 : 0 ≤ ∫ x, (t * f x - g x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    rw [show (fun x ↦ (t * f x - g x) ^ 2) =
        fun x ↦ (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) + g x ^ 2 by ext x; ring,
      integral_add (f := fun x ↦ t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) (h1.sub h2) hg2,
      integral_sub (f := fun x ↦ t ^ 2 * f x ^ 2) h1 h2,
      integral_const_mul, integral_const_mul] at h0; exact h0
  rw [← Real.sqrt_mul hA]; refine Real.le_sqrt_of_sq_le ?_
  rcases hA.eq_or_lt with hA0 | hApos
  · have hJ0 : J = 0 := by
      by_contra hne; have hpos : 0 < J := lt_of_le_of_ne hJ (Ne.symm hne)
      have ht := hquad ((B + 1) / (2 * J)); rw [← hA0, mul_zero, zero_sub] at ht
      have : 2 * ((B + 1) / (2 * J)) * J = B + 1 := by field_simp [hpos.ne']
      linarith
    simp [← hA0, hJ0]
  · have ht := hquad (J / A)
    rw [show (J / A) ^ 2 * A - 2 * (J / A) * J + B = B - J ^ 2 / A by
      field_simp [hApos.ne']; ring] at ht
    exact ((div_le_iff₀ hApos).mp (by linarith)).trans_eq (mul_comm B A)

private lemma integrable_smul_of_l2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c : ℝ → ℂ} {g : ℝ → E} (hc : AEStronglyMeasurable c volume)
    (hg : AEStronglyMeasurable g volume) (hc2 : Integrable (fun ω ↦ ‖c ω‖ ^ 2) volume)
    (hg2 : Integrable (fun ω ↦ ‖g ω‖ ^ 2) volume) : Integrable (fun ω ↦ c ω • g ω) volume :=
  (integrable_mul_of_sq_integrable hc.norm hg.norm hc2 hg2).mono' (hc.smul hg)
    (ae_of_all _ fun _ ↦ by rw [norm_smul])

private lemma norm_integral_smul_le_sqrt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c : ℝ → ℂ} {g : ℝ → E} (hc : AEStronglyMeasurable c volume)
    (hg : AEStronglyMeasurable g volume) (hc2 : Integrable (fun ω ↦ ‖c ω‖ ^ 2) volume)
    (hg2 : Integrable (fun ω ↦ ‖g ω‖ ^ 2) volume) :
    ‖∫ ω, c ω • g ω‖ ≤ Real.sqrt (∫ ω, ‖c ω‖ ^ 2) * Real.sqrt (∫ ω, ‖g ω‖ ^ 2) :=
  (norm_integral_le_integral_norm _).trans <| by
    simp only [norm_smul]
    exact integral_mul_le_sqrt_mul_sqrt hc.norm hg.norm hc2 hg2
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)

end KernelEstimates

/-! ### Elementary Cauchy integral formula on rectangles -/

section RectangleCauchy

private lemma hasDerivAt_log_arctan_pair {a b x : ℝ} (hb : b ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.log ((t - a) ^ 2 + b ^ 2) / 2)
        ((x - a) / ((x - a) ^ 2 + b ^ 2)) x ∧
      HasDerivAt (fun t : ℝ ↦ Real.arctan ((t - a) / b)) (b / ((x - a) ^ 2 + b ^ 2)) x := by
  have hpos : 0 < (x - a) ^ 2 + b ^ 2 := by positivity
  have hpoly : HasDerivAt (fun t : ℝ ↦ (t - a) ^ 2 + b ^ 2) (2 * (x - a)) x := by
    simpa using (((hasDerivAt_id x).sub_const a).pow 2).add_const (b ^ 2)
  have h1 : 0 < 1 + ((x - a) / b) ^ 2 := by positivity
  exact ⟨((hpoly.log hpos.ne').div_const 2).congr_deriv (by field_simp [hpos.ne']),
    (((hasDerivAt_id x).sub_const a).div_const b).arctan.congr_deriv
      (by simp only [id]; field_simp [hb, hpos.ne', h1.ne']; ring)⟩

private lemma hasDerivAt_horiz_antideriv {y₀ : ℝ} {s₀ : ℂ} (hy : y₀ ≠ s₀.im) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((Real.log ((t - s₀.re) ^ 2 + (y₀ - s₀.im) ^ 2) / 2 : ℝ) : ℂ) -
        I * ((Real.arctan ((t - s₀.re) / (y₀ - s₀.im)) : ℝ) : ℂ)) ((↑x + ↑y₀ * I - s₀)⁻¹) x := by
  have hpos : 0 < (x - s₀.re) ^ 2 + (y₀ - s₀.im) ^ 2 := by positivity
  obtain ⟨hlog, harc⟩ := hasDerivAt_log_arctan_pair (a := s₀.re) (x := x) (sub_ne_zero.mpr hy)
  refine (hlog.ofReal_comp.sub (harc.ofReal_comp.const_mul I)).congr_deriv ?_
  symm; apply inv_eq_of_mul_eq_one_right
  have hz : (↑x + ↑y₀ * I - s₀) = ((x - s₀.re : ℝ) : ℂ) + ((y₀ - s₀.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have hden : ((x : ℂ) - ↑s₀.re) ^ 2 + ((y₀ : ℂ) - ↑s₀.im) ^ 2 ≠ 0 := by exact_mod_cast hpos.ne'
  rw [hz]; push_cast; field_simp [hden]; ring_nf; simp [I_sq]; ring

private lemma hasDerivAt_vert_antideriv {x₀ : ℝ} {s₀ : ℂ} (hx : x₀ ≠ s₀.re) (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((Real.log ((t - s₀.im) ^ 2 + (x₀ - s₀.re) ^ 2) / 2 : ℝ) : ℂ) +
        I * ((Real.arctan ((t - s₀.im) / (x₀ - s₀.re)) : ℝ) : ℂ))
      (I * (↑x₀ + ↑y * I - s₀)⁻¹) y := by
  have hdx : x₀ - s₀.re ≠ 0 := sub_ne_zero.mpr hx
  have hpos : 0 < (y - s₀.im) ^ 2 + (x₀ - s₀.re) ^ 2 := by positivity
  obtain ⟨hlog, harc⟩ := hasDerivAt_log_arctan_pair (a := s₀.im) (x := y) hdx
  refine (hlog.ofReal_comp.add (harc.ofReal_comp.const_mul I)).congr_deriv ?_
  have hz : (↑x₀ + ↑y * I - s₀) = ((x₀ - s₀.re : ℝ) : ℂ) + ((y - s₀.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have hne : (↑x₀ + ↑y * I - s₀) ≠ 0 := fun h0 ↦ hdx (by simpa [sub_eq_zero] using congrArg re h0)
  have hden : ((y : ℂ) - ↑s₀.im) ^ 2 + ((x₀ : ℂ) - ↑s₀.re) ^ 2 ≠ 0 := by exact_mod_cast hpos.ne'
  rw [eq_comm, ← div_eq_mul_inv, div_eq_iff hne, hz]
  push_cast; field_simp [hden]; ring_nf; simp [I_sq]; ring

private lemma arctan_div_add {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.arctan (x / y) + Real.arctan (y / x) = Real.pi / 2 := by
  have h := Real.arctan_inv_of_pos (div_pos hx hy); rw [inv_div] at h; linarith

/-- Elementary evaluation of the counterclockwise boundary integral of `(z - s₀)⁻¹` around any
axis-aligned closed rectangle containing `s₀` in its interior: it equals `2πi`. -/
theorem integral_boundary_rect_inv_sub {a b c d : ℝ} {s₀ : ℂ}
    (ha : a < s₀.re) (hb : s₀.re < b) (hc : c < s₀.im) (hd : s₀.im < d) :
    (∫ x : ℝ in a..b, (↑x + ↑c * I - s₀)⁻¹) - (∫ x : ℝ in a..b, (↑x + ↑d * I - s₀)⁻¹) +
      I * (∫ y : ℝ in c..d, (↑b + ↑y * I - s₀)⁻¹) -
      I * (∫ y : ℝ in c..d, (↑a + ↑y * I - s₀)⁻¹) = 2 * (Real.pi : ℂ) * I := by
  have hint_h : ∀ y₀ : ℝ, y₀ ≠ s₀.im →
      IntervalIntegrable (fun x : ℝ ↦ (↑x + ↑y₀ * I - s₀)⁻¹) volume a b := fun y₀ hy ↦
    (((continuous_ofReal.add continuous_const).sub continuous_const).inv₀ fun _ h0 ↦
      hy (by simpa [sub_eq_zero] using congrArg Complex.im h0)).continuousOn.intervalIntegrable
  have hint_v : ∀ x₀ : ℝ, x₀ ≠ s₀.re →
      IntervalIntegrable (fun y : ℝ ↦ I * (↑x₀ + ↑y * I - s₀)⁻¹) volume c d := fun x₀ hx ↦
    (continuous_const.mul (((continuous_const.add (continuous_ofReal.mul continuous_const)).sub
      continuous_const).inv₀ fun _ h0 ↦
      hx (by simpa [sub_eq_zero] using congrArg Complex.re h0))).continuousOn.intervalIntegrable
  rw [← intervalIntegral.integral_const_mul I (f := fun y : ℝ ↦ (↑b + ↑y * I - s₀)⁻¹),
    ← intervalIntegral.integral_const_mul I (f := fun y : ℝ ↦ (↑a + ↑y * I - s₀)⁻¹),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_horiz_antideriv hc.ne x)
      (hint_h c hc.ne),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_horiz_antideriv hd.ne' x)
      (hint_h d hd.ne'),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hasDerivAt_vert_antideriv hb.ne' y)
      (hint_v b hb.ne'),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hasDerivAt_vert_antideriv ha.ne y)
      (hint_v a ha.ne)]
  apply Complex.ext
  · rw [show (2 * (Real.pi : ℂ) * I).re = 0 by simp]
    simp only [sub_re, add_re, ofReal_re, mul_re, I_re, zero_mul, ofReal_im, I_im,
      sub_zero, sub_self, mul_zero, add_zero, add_comm ((c - s₀.im) ^ 2),
      add_comm ((d - s₀.im) ^ 2)]; ring
  · set p : ℝ := s₀.re - a; set q : ℝ := b - s₀.re
    set u : ℝ := s₀.im - c; set v : ℝ := d - s₀.im
    have hp : 0 < p := sub_pos.mpr ha; have hq : 0 < q := sub_pos.mpr hb
    have hu : 0 < u := sub_pos.mpr hc; have hv : 0 < v := sub_pos.mpr hd
    have hap : a - s₀.re = -p := (by simp [p]); have hcu : c - s₀.im = -u := by simp [u]
    rw [show (2 * (Real.pi : ℂ) * I).im = 2 * Real.pi by simp]
    simp only [sub_im, add_im, ofReal_im, mul_im, I_re, ofReal_re, I_im, one_mul, zero_add,
      mul_zero]
    rw [hap, hcu]; simp only [div_neg, neg_div, neg_neg, Real.arctan_neg]
    linarith [arctan_div_add hq hu, arctan_div_add hp hu,
      arctan_div_add hq hv, arctan_div_add hp hv]

private lemma intervalIntegral_dslope_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {F : ℂ → E} {γ : ℝ → ℂ} {s₀ : ℂ} {u v : ℝ}
    (hγ : Continuous γ) (hne : ∀ t ∈ uIcc u v, γ t ≠ s₀)
    (hF : ContinuousOn (F ∘ γ) (uIcc u v)) :
    ∫ t in u..v, dslope F s₀ (γ t) =
      (∫ t in u..v, (γ t - s₀)⁻¹ • F (γ t)) - (∫ t in u..v, (γ t - s₀)⁻¹) • F s₀ := by
  have hcongr : EqOn (fun t ↦ dslope F s₀ (γ t))
      (fun t ↦ (γ t - s₀)⁻¹ • F (γ t) - (γ t - s₀)⁻¹ • F s₀) (uIcc u v) := fun t ht ↦ by
    dsimp only; rw [dslope_of_ne _ (hne t ht), slope_def_module, smul_sub]
  have hinv : ContinuousOn (fun t ↦ (γ t - s₀)⁻¹) (uIcc u v) :=
    (hγ.sub continuous_const).continuousOn.inv₀ fun t ht h0 ↦ hne t ht (sub_eq_zero.mp h0)
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_sub (f := fun t ↦ (γ t - s₀)⁻¹ • F (γ t))
      (g := fun t ↦ (γ t - s₀)⁻¹ • F s₀) (hinv.smul hF).intervalIntegrable
      (hinv.smul continuousOn_const).intervalIntegrable,
    intervalIntegral.integral_smul_const]

/-- **Cauchy integral formula on a rectangle** for a complex Banach space `E`: if `F : ℂ → E` is
holomorphic on `[a, b] × [c, d]` and `s₀ ∈ (a, b) × (c, d)`, then the counterclockwise boundary
integral of `(z - s₀)⁻¹ • F z` equals `(2πi) • F s₀`. -/
theorem integral_boundary_rect_sub_inv_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {F : ℂ → E} {a b c d : ℝ} {s₀ : ℂ}
    (ha : a < s₀.re) (hb : s₀.re < b) (hc : c < s₀.im) (hd : s₀.im < d)
    (hF : ∀ z ∈ (Icc a b) ×ℂ (Icc c d), DifferentiableAt ℂ F z) :
    (∫ x : ℝ in a..b, (↑x + ↑c * I - s₀)⁻¹ • F (↑x + ↑c * I)) -
      (∫ x : ℝ in a..b, (↑x + ↑d * I - s₀)⁻¹ • F (↑x + ↑d * I)) +
      I • (∫ y : ℝ in c..d, (↑b + ↑y * I - s₀)⁻¹ • F (↑b + ↑y * I)) -
      I • (∫ y : ℝ in c..d, (↑a + ↑y * I - s₀)⁻¹ • F (↑a + ↑y * I)) =
      (2 * (Real.pi : ℂ) * I) • F s₀ := by
  have hab : a ≤ b := (ha.trans hb).le; have hcd : c ≤ d := (hc.trans hd).le
  have hcont : ContinuousOn (dslope F s₀) ([[a, b]] ×ℂ [[c, d]]) := by
    rw [uIcc_of_le hab, uIcc_of_le hcd]; intro z hz
    by_cases hzs : z = s₀
    · subst hzs; exact (continuousAt_dslope_same.mpr (hF z hz)).continuousWithinAt
    · exact ((continuousAt_dslope_of_ne hzs).mpr (hF z hz).continuousAt).continuousWithinAt
  have hdiff : ∀ z ∈ (Ioo (min a b) (max a b) ×ℂ Ioo (min c d) (max c d)) \ {s₀},
      DifferentiableAt ℂ (dslope F s₀) z := by
    rintro z ⟨hz, hzs⟩
    rw [min_eq_left hab, max_eq_right hab, min_eq_left hcd, max_eq_right hcd] at hz
    exact (differentiableAt_dslope_of_ne (by simpa using hzs)).mpr
      (hF z ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩)
  have hzero := integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    (dslope F s₀) ⟨a, c⟩ ⟨b, d⟩ {s₀} (countable_singleton s₀) hcont hdiff
  have sh : ∀ y₀ ∈ Icc c d, y₀ ≠ s₀.im → ∫ x in a..b, dslope F s₀ (↑x + ↑y₀ * I) =
      (∫ x in a..b, (↑x + ↑y₀ * I - s₀)⁻¹ • F (↑x + ↑y₀ * I)) -
        (∫ x in a..b, (↑x + ↑y₀ * I - s₀)⁻¹) • F s₀ := fun y₀ hy₀ hne ↦
    intervalIntegral_dslope_split (continuous_ofReal.add continuous_const)
      (fun _ _ h0 ↦ hne (by simpa using congrArg Complex.im h0)) fun _ hx ↦
      (hF _ ⟨by simpa [uIcc_of_le hab] using hx, by simpa using hy₀⟩).continuousAt
        |>.comp_continuousWithinAt (continuous_ofReal.add continuous_const).continuousWithinAt
  have sv : ∀ x₀ ∈ Icc a b, x₀ ≠ s₀.re → ∫ y in c..d, dslope F s₀ (↑x₀ + ↑y * I) =
      (∫ y in c..d, (↑x₀ + ↑y * I - s₀)⁻¹ • F (↑x₀ + ↑y * I)) -
        (∫ y in c..d, (↑x₀ + ↑y * I - s₀)⁻¹) • F s₀ := fun x₀ hx₀ hne ↦
    intervalIntegral_dslope_split (continuous_const.add (continuous_ofReal.mul continuous_const))
      (fun _ _ h0 ↦ hne (by simpa using congrArg Complex.re h0)) fun _ hy ↦
      (hF _ ⟨by simpa using hx₀, by simpa [uIcc_of_le hcd] using hy⟩).continuousAt
        |>.comp_continuousWithinAt
        (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousWithinAt
  rw [sh c (left_mem_Icc.mpr hcd) hc.ne, sh d (right_mem_Icc.mpr hcd) hd.ne',
    sv b (right_mem_Icc.mpr hab) hb.ne', sv a (left_mem_Icc.mpr hab) ha.ne,
    smul_sub, smul_sub] at hzero
  rw [← integral_boundary_rect_inv_sub ha hb hc hd]
  simp only [sub_smul, add_smul, mul_smul]; exact sub_eq_zero.mp (by rw [← hzero]; abel)

end RectangleCauchy

/-! ### Cauchy reproducing kernel and derivative kernel on `H²(ℂ_+; E)` -/

section CauchyReproducing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma integrable_inv_sub_smul_vertical {F : ℂ → E} (hF : IsInHalfPlaneHardy F)
    {a : ℝ} (ha0 : 0 < a) {s₀ : ℂ} (ha : a ≠ s₀.re) :
    Integrable (fun ω : ℝ ↦ (↑a + I * (ω : ℂ) - s₀)⁻¹ • F (↑a + I * (ω : ℂ))) volume :=
  integrable_smul_of_l2 (continuous_inv_vertical ha).aestronglyMeasurable
    (hF.continuous_vertical ha0).aestronglyMeasurable
    (integrable_inv_sq_vertical ha) (hF.integrable_sq_vertical ha0)

private lemma integrable_inv_sub_smul_boundary {F : ℂ → E} (hF : IsInHalfPlaneHardy F)
    {s₀ : ℂ} (hs₀ : s₀ ∈ openRightHalfPlane) :
    Integrable (fun ω : ℝ ↦ (I * (ω : ℂ) - s₀)⁻¹ • F (I * (ω : ℂ))) volume := by
  have h0ne : (0 : ℝ) ≠ s₀.re := ne_of_lt hs₀
  simpa using integrable_smul_of_l2 (continuous_inv_vertical h0ne).aestronglyMeasurable
    hF.aestronglyMeasurable_boundary (integrable_inv_sq_vertical h0ne) hF.integrable_sq_boundary

private lemma exists_gt_lt_of_integrable_nonneg {φ : ℝ → ℝ}
    (hφ : Integrable φ volume) (hφ0 : ∀ y, 0 ≤ φ y) (M₀ : ℝ) : ∃ S > M₀, φ S < 1 := by
  by_contra h; push Not at h
  have hI0 : 0 ≤ ∫ y, φ y := integral_nonneg hφ0
  set L : ℝ := M₀ + (∫ y, φ y) + 1
  have hvol : ∫ _ in Ioc M₀ L, (1 : ℝ) = L - M₀ := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith)]
  have hle : L - M₀ ≤ ∫ y in Ioc M₀ L, φ y := hvol ▸ setIntegral_mono_on
    (integrableOn_const (by simp)) hφ.integrableOn measurableSet_Ioc fun y hy ↦ h y hy.1
  linarith [setIntegral_le_integral (s := Ioc M₀ L) hφ (ae_of_all _ hφ0)]

private lemma integrable_horizontal_energy {F : ℂ → E}
    (hF : IsInHalfPlaneHardy F) {η R : ℝ} (hη : 0 < η) :
    Integrable (fun y : ℝ ↦ ∫ x in Icc η R, ‖F (↑x + ↑y * I)‖ ^ 2) volume := by
  obtain ⟨M, hM⟩ := hF.exists_uniform_bound
  let g : ℝ × ℝ → ℝ := fun p ↦ ‖F (↑p.1 + ↑p.2 * I)‖ ^ 2
  have hcont : ContinuousOn g ((Icc η R) ×ˢ univ) :=
    ((hF.differentiableOn.continuousOn.comp
      ((continuous_ofReal.comp continuous_fst).add
        ((continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn fun _ hp ↦ by
        simpa [openRightHalfPlane] using hη.trans_le hp.1.1).norm).pow 2
  have haes : AEStronglyMeasurable g ((volume.restrict (Icc η R)).prod (volume : Measure ℝ)) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hcont.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  have hprod : Integrable g ((volume.restrict (Icc η R)).prod (volume : Measure ℝ)) := by
    refine ⟨haes, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _),
      lintegral_prod (fun p ↦ ENNReal.ofReal (g p))
        (ENNReal.continuous_ofReal.measurable.comp_aemeasurable haes.aemeasurable)]
    calc ∫⁻ x in Icc η R, ∫⁻ y : ℝ, ENNReal.ofReal (g (x, y))
        ≤ ∫⁻ _ in Icc η R, ENNReal.ofReal M := setLIntegral_mono_ae aemeasurable_const
          (ae_of_all _ fun x hx ↦ by
            have hx0 : 0 < x := hη.trans_le hx.1
            have : (fun y : ℝ ↦ ENNReal.ofReal (g (x, y))) =
                fun y : ℝ ↦ ENNReal.ofReal (‖F (↑x + I * (y : ℂ))‖ ^ 2) := by
              ext y; simp [g, mul_comm]
            rw [this, ← ofReal_integral_eq_lintegral_ofReal (hM x hx0).1
              (ae_of_all _ fun _ ↦ sq_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (hM x hx0).2)
      _ = ENNReal.ofReal M * volume (Icc η R) := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [Real.volume_Icc])
  exact hprod.integral_prod_right

private lemma vertical_strip_cauchy [CompleteSpace E] {F : ℂ → E} (hF : IsInHalfPlaneHardy F)
    {s₀ : ℂ} {η R : ℝ} (hη : 0 < η) (hηs : η < s₀.re) (hsR : s₀.re < R) :
    I • (∫ y : ℝ, (↑R + I * (y : ℂ) - s₀)⁻¹ • F (↑R + I * (y : ℂ))) -
      I • (∫ y : ℝ, (↑η + I * (y : ℂ) - s₀)⁻¹ • F (↑η + I * (y : ℂ))) =
      (2 * (Real.pi : ℂ) * I) • F s₀ := by
  have hηR : η ≤ R := (hηs.trans hsR).le; have hR0 : 0 < R := hη.trans (hηs.trans hsR)
  let hE : ℝ → ℝ := fun y ↦ ∫ x in Icc η R, ‖F (↑x + ↑y * I)‖ ^ 2
  have hhE : Integrable hE volume := integrable_horizontal_energy hF hη
  choose S hSgt hSφ using fun n : ℕ ↦ exists_gt_lt_of_integrable_nonneg (hhE.add hhE.comp_neg)
    (fun _ ↦ add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
    (max (n : ℝ) (|s₀.im| + 1))
  have hS_top : Tendsto S atTop atTop := tendsto_atTop_mono
    (fun n ↦ (le_max_left (n : ℝ) _).trans (hSgt n).le) tendsto_natCast_atTop_atTop
  have hnegS_bot := tendsto_neg_atTop_atBot.comp hS_top
  have hhoriz : ∀ (n : ℕ) (σ : ℝ), (σ = S n ∨ σ = -S n) →
      ‖∫ x : ℝ in η..R, (↑x + ↑σ * I - s₀)⁻¹ • F (↑x + ↑σ * I)‖ ≤
        (S n - |s₀.im|)⁻¹ * ((R - η + 1) / 2) := fun n σ hσ ↦ by
    have hSn : |s₀.im| + 1 < S n := (le_max_right _ _).trans_lt (hSgt n)
    have hden_pos : 0 < S n - |s₀.im| := by linarith
    have hσ_ne : σ ≠ s₀.im := by
      rcases hσ with rfl | rfl <;> linarith [le_abs_self s₀.im, neg_abs_le s₀.im]
    have hinv_le : ∀ x ∈ Icc η R, ‖(↑x + ↑σ * I - s₀)⁻¹‖ ≤ (S n - |s₀.im|)⁻¹ := fun x _ ↦ by
      have him : S n - |s₀.im| ≤ |(↑x + ↑σ * I - s₀).im| := by
        simp only [sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add]
        rcases hσ with rfl | rfl
        · exact (show _ ≤ S n - s₀.im by linarith [le_abs_self s₀.im]).trans (le_abs_self _)
        · exact (show _ ≤ -(-S n - s₀.im) by linarith [neg_abs_le s₀.im]).trans (neg_le_abs _)
      rw [norm_inv]; exact inv_anti₀ hden_pos (him.trans (Complex.abs_im_le_norm _))
    have hFc : ContinuousOn (fun x : ℝ ↦ F (↑x + ↑σ * I)) (Icc η R) :=
      hF.differentiableOn.continuousOn.comp (continuous_ofReal.add continuous_const).continuousOn
        fun _ hx ↦ by simpa [openRightHalfPlane] using hη.trans_le hx.1
    have hinv_c : ContinuousOn (fun x : ℝ ↦ ‖(↑x + ↑σ * I - s₀)⁻¹‖) (Icc η R) :=
      (((continuous_ofReal.add continuous_const).sub continuous_const).inv₀ fun _ h0 ↦
        hσ_ne (by simpa [sub_eq_zero] using congrArg Complex.im h0)).norm.continuousOn
    have hsq_c : ContinuousOn (fun x : ℝ ↦ ‖F (↑x + ↑σ * I)‖ ^ 2) (Icc η R) := hFc.norm.pow 2
    have hE_le : hE σ ≤ 1 := by
      have hlt : hE (S n) + hE (-S n) < 1 := hSφ n
      rcases hσ with rfl | rfl <;> linarith [show 0 ≤ hE (S n) from integral_nonneg fun _ ↦
        sq_nonneg _, show 0 ≤ hE (-S n) from integral_nonneg fun _ ↦ sq_nonneg _]
    have hvol : ∫ _ in Icc η R, (1 : ℝ) = R - η := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hηR)]
    calc ‖∫ x : ℝ in η..R, (↑x + ↑σ * I - s₀)⁻¹ • F (↑x + ↑σ * I)‖
        ≤ ∫ x : ℝ in η..R, ‖(↑x + ↑σ * I - s₀)⁻¹ • F (↑x + ↑σ * I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hηR
      _ = ∫ x in Icc η R, ‖(↑x + ↑σ * I - s₀)⁻¹‖ * ‖F (↑x + ↑σ * I)‖ := by
          rw [intervalIntegral.integral_of_le hηR, ← integral_Icc_eq_integral_Ioc]; simp [norm_smul]
      _ ≤ ∫ x in Icc η R, (S n - |s₀.im|)⁻¹ * ((1 + ‖F (↑x + ↑σ * I)‖ ^ 2) / 2) :=
          setIntegral_mono_on (hinv_c.mul hFc.norm).integrableOn_Icc
            (((continuousOn_const.add hsq_c).div_const 2).const_mul _).integrableOn_Icc
            measurableSet_Icc fun x hx ↦ mul_le_mul (hinv_le x hx)
              (by nlinarith [sq_nonneg (‖F (↑x + ↑σ * I)‖ - 1)]) (norm_nonneg _) (by positivity)
      _ = (S n - |s₀.im|)⁻¹ * ((R - η + hE σ) / 2) := by
          rw [integral_const_mul, integral_div,
            integral_add (integrableOn_const (by simp [Real.volume_Icc])) hsq_c.integrableOn_Icc,
            hvol]
      _ ≤ (S n - |s₀.im|)⁻¹ * ((R - η + 1) / 2) := by gcongr
  have hinv_t : Tendsto (fun n ↦ (S n - |s₀.im|)⁻¹ * ((R - η + 1) / 2)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n ↦ S n - |s₀.im|) atTop atTop := by
      simpa only [sub_eq_add_neg] using hS_top.atTop_add tendsto_const_nhds
    simpa using (tendsto_inv_atTop_zero.comp hsub).mul_const ((R - η + 1) / 2)
  have hR_int : Integrable (fun y : ℝ ↦ (↑R + ↑y * I - s₀)⁻¹ • F (↑R + ↑y * I)) volume := by
    simpa only [mul_comm _ I] using integrable_inv_sub_smul_vertical hF hR0 hsR.ne'
  have hη_int : Integrable (fun y : ℝ ↦ (↑η + ↑y * I - s₀)⁻¹ • F (↑η + ↑y * I)) volume := by
    simpa only [mul_comm _ I] using integrable_inv_sub_smul_vertical hF hη hηs.ne
  have htot := (((squeeze_zero_norm (fun n ↦ hhoriz n (-S n) (Or.inr rfl)) hinv_t).sub
      (squeeze_zero_norm (fun n ↦ hhoriz n (S n) (Or.inl rfl)) hinv_t)).add
    ((intervalIntegral_tendsto_integral hR_int hnegS_bot hS_top).const_smul I)).sub
    ((intervalIntegral_tendsto_integral hη_int hnegS_bot hS_top).const_smul I)
  have hrect_eq : ∀ n : ℕ, _ = (2 * (Real.pi : ℂ) * I) • F s₀ := fun n ↦ by
    have hSn : |s₀.im| + 1 < S n := (le_max_right _ _).trans_lt (hSgt n)
    exact integral_boundary_rect_sub_inv_smul (c := -S n) (d := S n) hηs hsR
      (by linarith [neg_abs_le s₀.im]) (by linarith [le_abs_self s₀.im]) fun _ hz ↦
      hF.differentiableOn.differentiableAt (isOpen_openRightHalfPlane.mem_nhds (hη.trans_le hz.1.1))
  have hlim_eq := tendsto_nhds_unique (htot.congr hrect_eq) tendsto_const_nhds
  simp only [sub_zero, zero_add] at hlim_eq; simpa only [mul_comm _ I] using hlim_eq

private lemma vertical_line_cauchy [CompleteSpace E] {F : ℂ → E} (hF : IsInHalfPlaneHardy F)
    {s₀ : ℂ} {η : ℝ} (hη : 0 < η) (hηs : η < s₀.re) :
    ∫ ω : ℝ, (↑η + I * (ω : ℂ) - s₀)⁻¹ • F (↑η + I * (ω : ℂ)) = -(2 * Real.pi) • F s₀ := by
  obtain ⟨M, hM⟩ := hF.exists_uniform_bound
  have hR_zero : Tendsto (fun R : ℝ ↦
      I • ∫ ω : ℝ, (↑R + I * (ω : ℂ) - s₀)⁻¹ • F (↑R + I * (ω : ℂ))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R ↦ Real.sqrt (Real.pi / (R - s₀.re)) * Real.sqrt M) ?_ ?_
    · filter_upwards [eventually_gt_atTop s₀.re] with R hR
      have hR0 : 0 < R := (hη.trans hηs).trans hR; rw [norm_smul, norm_I, one_mul]
      refine (norm_integral_smul_le_sqrt (continuous_inv_vertical hR.ne').aestronglyMeasurable
        (hF.continuous_vertical hR0).aestronglyMeasurable (integrable_inv_sq_vertical hR.ne')
        (hF.integrable_sq_vertical hR0)).trans ?_
      rw [integral_inv_sq_vertical hR.ne', abs_of_pos (sub_pos.mpr hR)]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hM R hR0).2) (Real.sqrt_nonneg _)
    · have hsub : Tendsto (fun R : ℝ ↦ R - s₀.re) atTop atTop :=
        ((tendsto_id (x := atTop)).atTop_add tendsto_const_nhds).congr fun _ ↦
          (sub_eq_add_neg _ _).symm
      simpa using ((tendsto_const_nhds.div_atTop hsub).sqrt).mul_const (Real.sqrt M)
  have hev := (eventually_gt_atTop s₀.re).mono fun R hR ↦
    eq_add_of_sub_eq' (vertical_strip_cauchy hF hη hηs hR)
  have hI : I • (∫ ω : ℝ, (↑η + I * (ω : ℂ) - s₀)⁻¹ • F (↑η + I * (ω : ℂ))) =
      -((2 * (Real.pi : ℂ) * I) • F s₀) :=
    eq_neg_of_add_eq_zero_left (tendsto_nhds_unique tendsto_const_nhds (hR_zero.congr' hev))
  have hmul := congrArg (fun v : E ↦ (-I) • v) hI
  simp only [smul_smul, neg_mul, I_mul_I, neg_neg, one_smul, smul_neg, neg_smul] at hmul
  have hcoeff : I * (2 * (Real.pi : ℂ) * I) = -(algebraMap ℝ ℂ (2 * Real.pi)) := by
    simp [Complex.coe_algebraMap]; ring_nf; simp [I_sq]
  rw [hmul, hcoeff, neg_smul, algebraMap_smul, neg_smul]

/-- Cauchy reproducing integral along the imaginary axis parameterized by `ω ∈ ℝ`: for any
`F ∈ H²(ℂ_+; E)` and `s₀ ∈ openRightHalfPlane`,
`∫ ω : ℝ, (iω - s₀)⁻¹ • F (iω) = -(2π) • F s₀`. -/
theorem integral_inv_sub_imagAxisMeasure_eq [CompleteSpace E] {F : ℂ → E}
    (hF : IsInHalfPlaneHardy F) {s₀ : ℂ} (hs₀ : s₀ ∈ openRightHalfPlane) :
    ∫ ω : ℝ, (I * (ω : ℂ) - s₀)⁻¹ • F (I * (ω : ℂ)) = -(2 * Real.pi) • F s₀ := by
  have hs0 : 0 < s₀.re := hs₀; have h0ne : (0 : ℝ) ≠ s₀.re := ne_of_lt hs0
  let K : ℝ → ℝ → ℂ := fun a ω ↦ (↑a + I * (ω : ℂ) - s₀)⁻¹
  let F0 : ℝ → E := fun ω ↦ F (I * (ω : ℂ))
  set B : ℝ := ∫ ω : ℝ, ‖F0 ω‖ ^ 2
  have hK0_eq : ∀ ω : ℝ, K 0 ω = (I * (ω : ℂ) - s₀)⁻¹ := fun ω ↦ by simp [K]
  have hK0_c : Continuous (K 0) := continuous_inv_vertical h0ne
  have hK0_sq : Integrable (fun ω : ℝ ↦ ‖K 0 ω‖ ^ 2) volume := integrable_inv_sq_vertical h0ne
  have hK0_val : ∫ ω : ℝ, ‖K 0 ω‖ ^ 2 = Real.pi / s₀.re := by
    simpa [K, abs_of_neg (neg_lt_zero.mpr hs0), abs_of_pos hs0] using integral_inv_sq_vertical h0ne
  have hdiff : Tendsto (fun η : ℝ ↦ (∫ ω : ℝ, K η ω • F (↑η + I * (ω : ℂ))) -
      (∫ ω : ℝ, K 0 ω • F0 ω)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun η : ℝ ↦ Real.sqrt (Real.pi / (s₀.re / 2)) *
          Real.sqrt (∫ ω : ℝ, ‖F (↑η + I * (ω : ℂ)) - F0 ω‖ ^ 2) +
          η * (s₀.re / 2)⁻¹ * (Real.sqrt (Real.pi / s₀.re) * Real.sqrt B)) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hs0)] with η ⟨hη0, hηhalf⟩
      have hηs : η < s₀.re := by linarith
      have hKη := continuous_inv_vertical (a := η) hηs.ne
      have hint1 := integrable_smul_of_l2 (g := fun ω : ℝ ↦ F (↑η + I * (ω : ℂ)) - F0 ω)
        hKη.aestronglyMeasurable
        ((hF.continuous_vertical hη0).aestronglyMeasurable.sub hF.aestronglyMeasurable_boundary)
        (integrable_inv_sq_vertical hηs.ne) (hF.integrable_sq_sub_boundary hη0)
      have hint0 : Integrable (fun ω : ℝ ↦ K 0 ω • F0 ω) volume := by
        simpa only [hK0_eq] using integrable_inv_sub_smul_boundary hF hs₀
      have hint2 : Integrable (fun ω : ℝ ↦ (K η ω - K 0 ω) • F0 ω) volume :=
        ((integrable_smul_of_l2 hKη.aestronglyMeasurable hF.aestronglyMeasurable_boundary
            (integrable_inv_sq_vertical hηs.ne) hF.integrable_sq_boundary).sub hint0).congr
          (ae_of_all _ fun _ ↦ (sub_smul _ _ _).symm)
      rw [← integral_sub (integrable_inv_sub_smul_vertical hF hη0 hηs.ne) hint0,
        show (fun ω : ℝ ↦ K η ω • F (↑η + I * (ω : ℂ)) - K 0 ω • F0 ω) =
          fun ω : ℝ ↦ K η ω • (F (↑η + I * (ω : ℂ)) - F0 ω) + (K η ω - K 0 ω) • F0 ω by
          ext ω; rw [smul_sub, sub_smul]; abel, integral_add hint1 hint2]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_integral_smul_le_sqrt (g := fun ω : ℝ ↦ F (↑η + I * (ω : ℂ)) - F0 ω)
          hKη.aestronglyMeasurable
          ((hF.continuous_vertical hη0).aestronglyMeasurable.sub hF.aestronglyMeasurable_boundary)
          (integrable_inv_sq_vertical hηs.ne) (hF.integrable_sq_sub_boundary hη0)).trans ?_
        rw [integral_inv_sq_vertical hηs.ne, abs_of_neg (sub_neg.mpr hηs), neg_sub]
        gcongr; linarith
      · have hKdiff : ∀ ω : ℝ, ‖K η ω - K 0 ω‖ ≤ η * (s₀.re / 2)⁻¹ * ‖K 0 ω‖ := fun ω ↦ by
          have ha_ne : (↑η + I * (ω : ℂ) - s₀) ≠ 0 := fun h0 ↦
            hηs.ne (by simpa [sub_eq_zero] using congrArg Complex.re h0)
          have hb_ne : (I * (ω : ℂ) - s₀) ≠ 0 := fun h0 ↦
            hs0.ne' (by simpa [sub_eq_zero] using congrArg Complex.re h0)
          rw [show K η ω - K 0 ω = -(↑η : ℂ) * K η ω * K 0 ω by
                simp only [K, ofReal_zero, zero_add]; field_simp [ha_ne, hb_ne]; ring,
            norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hη0.le]
          have : ‖K η ω‖ ≤ (s₀.re / 2)⁻¹ := by
            rw [norm_inv]; exact inv_anti₀ (half_pos hs0)
              ((show s₀.re / 2 ≤ -(↑η + I * (ω : ℂ) - s₀).re by simp; linarith).trans
                ((neg_le_abs _).trans (Complex.abs_re_le_norm _)))
          gcongr
        have hni := integrable_mul_of_sq_integrable hK0_c.norm.aestronglyMeasurable
          hF.aestronglyMeasurable_boundary.norm hK0_sq hF.integrable_sq_boundary
        calc ‖∫ ω : ℝ, (K η ω - K 0 ω) • F0 ω‖ ≤ ∫ ω : ℝ, ‖(K η ω - K 0 ω) • F0 ω‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ ω : ℝ, (η * (s₀.re / 2)⁻¹) * (‖K 0 ω‖ * ‖F0 ω‖) :=
              integral_mono hint2.norm (hni.const_mul _) fun ω ↦ by
                rw [norm_smul, ← mul_assoc]
                exact mul_le_mul_of_nonneg_right (hKdiff ω) (norm_nonneg _)
          _ = η * (s₀.re / 2)⁻¹ * ∫ ω : ℝ, ‖K 0 ω‖ * ‖F0 ω‖ := integral_const_mul _ _
          _ ≤ η * (s₀.re / 2)⁻¹ * (Real.sqrt (Real.pi / s₀.re) * Real.sqrt B) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity); rw [← hK0_val]
              exact integral_mul_le_sqrt_mul_sqrt hK0_c.norm.aestronglyMeasurable
                hF.aestronglyMeasurable_boundary.norm hK0_sq hF.integrable_sq_boundary
                (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    · have ht1 := (hF.tendsto_boundary.sqrt).const_mul (Real.sqrt (Real.pi / (s₀.re / 2)))
      have hid := (continuous_id.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using ht1.add ((hid.mul_const (s₀.re / 2)⁻¹).mul_const
        (Real.sqrt (Real.pi / s₀.re) * Real.sqrt B))
  have hev : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), (∫ ω : ℝ, K η ω • F (↑η + I * (ω : ℂ))) -
      (∫ ω : ℝ, K 0 ω • F0 ω) = -(2 * Real.pi) • F s₀ - (∫ ω : ℝ, K 0 ω • F0 ω) := by
    filter_upwards [Ioo_mem_nhdsGT hs0] with η ⟨hη0, hηs⟩; rw [vertical_line_cauchy hF hη0 hηs]
  simpa only [hK0_eq] using
    (sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds (hdiff.congr' hev))).symm

/-- Integrability of `(s₀ - s)⁻¹ • F s` against `imagAxisMeasure` for `F ∈ H²(ℂ_+; E)`. -/
theorem integrable_inv_sub_smul_imagAxisMeasure {F : ℂ → E} (hF : IsInHalfPlaneHardy F)
    {s₀ : ℂ} (hs₀ : s₀ ∈ openRightHalfPlane) :
    Integrable (fun s : ℂ ↦ (s₀ - s)⁻¹ • F s) imagAxisMeasure := by
  rw [integrable_imagAxisMeasure_iff]
  exact (integrable_inv_sub_smul_boundary hF hs₀).neg.congr
    (ae_of_all _ fun ω ↦ by rw [Pi.neg_apply, ← neg_smul, ← inv_neg, neg_sub])

/-- Cauchy reproducing kernel on `H²(ℂ_+; E)`: for `s₀ ∈ openRightHalfPlane`,
`∫ s, (s₀ - s)⁻¹ • F s ∂imagAxisMeasure = F s₀`. -/
theorem integral_inv_sub_smul_imagAxisMeasure [CompleteSpace E] {F : ℂ → E}
    (hF : IsInHalfPlaneHardy F) {s₀ : ℂ} (hs₀ : s₀ ∈ openRightHalfPlane) :
    ∫ s : ℂ, (s₀ - s)⁻¹ • F s ∂imagAxisMeasure = F s₀ := by
  rw [integral_imagAxisMeasure_eq]
  have heq : (fun ω : ℝ ↦ (s₀ - I * (ω : ℂ))⁻¹ • F (I * (ω : ℂ))) =
      fun ω : ℝ ↦ -((I * (ω : ℂ) - s₀)⁻¹ • F (I * (ω : ℂ))) := by
    ext ω; rw [← neg_sub (I * (ω : ℂ)) s₀, inv_neg, neg_smul]
  rw [heq, integral_neg, integral_inv_sub_imagAxisMeasure_eq hF hs₀, neg_smul, neg_neg, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul]

private lemma star_sub_eq_neg_star_sub {s lam : ℂ} (hs : s ∈ imagAxisSet) :
    star (s - lam) = (-star lam) - s := by
  have hs_star : star s = -s := by apply Complex.ext <;> simp [mem_imagAxisSet_iff.mp hs]
  rw [star_sub, hs_star]; ring

/-- Integrability of `(star (s - lam))⁻¹ • F s` against `imagAxisMeasure` for `F ∈ H²(ℂ_+; E)`
and `lam ∈ openLeftHalfPlane`. -/
theorem integrable_inv_star_sub_smul_imagAxisMeasure {F : ℂ → E} (hF : IsInHalfPlaneHardy F)
    {lam : ℂ} (hlam : lam ∈ openLeftHalfPlane) :
    Integrable (fun s : ℂ ↦ (star (s - lam))⁻¹ • F s) imagAxisMeasure :=
  (integrable_inv_sub_smul_imagAxisMeasure hF
    (neg_star_mem_openRightHalfPlane_iff.mpr hlam)).congr <| by
    filter_upwards [ae_mem_imagAxisSet] with s hs; rw [star_sub_eq_neg_star_sub hs]

/-- **Cauchy reproducing formula** for `H²(ℂ_+; E)` at the mirror image `-star lam` of a pole
`lam ∈ openLeftHalfPlane`. -/
theorem integral_inv_star_sub_smul_imagAxisMeasure [CompleteSpace E] {F : ℂ → E}
    (hF : IsInHalfPlaneHardy F) {lam : ℂ} (hlam : lam ∈ openLeftHalfPlane) :
    ∫ s : ℂ, (star (s - lam))⁻¹ • F s ∂imagAxisMeasure = F (-star lam) := by
  rw [← integral_inv_sub_smul_imagAxisMeasure hF (neg_star_mem_openRightHalfPlane_iff.mpr hlam)]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_imagAxisSet] with s hs; rw [star_sub_eq_neg_star_sub hs]

/-! ### Derivative reproducing kernel via differentiation under the integral sign -/

private lemma hasDerivAt_cauchy_integral_vertical {F : ℂ → E}
    (hF : IsInHalfPlaneHardy F) {s₀ : ℂ} (hs₀ : s₀ ∈ openRightHalfPlane) :
    Integrable (fun ω : ℝ ↦ -((s₀ - I * (ω : ℂ)) ^ 2)⁻¹ • F (I * (ω : ℂ))) volume ∧
      HasDerivAt (fun z : ℂ ↦ ∫ ω : ℝ, (z - I * (ω : ℂ))⁻¹ • F (I * (ω : ℂ)))
        (∫ ω : ℝ, -((s₀ - I * (ω : ℂ)) ^ 2)⁻¹ • F (I * (ω : ℂ))) s₀ := by
  have hs0 : 0 < s₀.re := hs₀; have hr : 0 < s₀.re / 2 := half_pos hs0
  have hre_gt : ∀ z ∈ ball s₀ (s₀.re / 2), s₀.re / 2 < z.re := fun z hz ↦ by
    have hre : |z.re - s₀.re| < s₀.re / 2 :=
      (Complex.abs_re_le_norm (z - s₀)).trans_lt (by simpa [Complex.dist_eq] using hz)
    linarith [(abs_lt.mp hre).1]
  have hne_z : ∀ z ∈ ball s₀ (s₀.re / 2), ∀ ω : ℝ, z - I * (ω : ℂ) ≠ 0 := fun z hz _ h0 ↦
    (hr.trans (hre_gt z hz)).ne' (by simpa [sub_eq_zero] using congrArg Complex.re h0)
  obtain ⟨hK0_cont, hK0_sq, _⟩ := kernel_boundary_l2 hs₀
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure ℝ))
    (F := fun z ω ↦ (z - I * (ω : ℂ))⁻¹ • F (I * (ω : ℂ)))
    (F' := fun z ω ↦ -((z - I * (ω : ℂ)) ^ 2)⁻¹ • F (I * (ω : ℂ)))
    (bound := fun ω ↦ (4 / s₀.re) * (‖(s₀ - I * (ω : ℂ))⁻¹‖ * ‖F (I * (ω : ℂ))‖))
    (ball_mem_nhds s₀ hr) ?_
    (integrable_imagAxisMeasure_iff.mp (integrable_inv_sub_smul_imagAxisMeasure hF hs₀)) ?_ ?_
    ((integrable_mul_of_sq_integrable hK0_cont.norm.aestronglyMeasurable
      hF.aestronglyMeasurable_boundary.norm hK0_sq hF.integrable_sq_boundary).const_mul _) ?_
  · filter_upwards [ball_mem_nhds s₀ hr] with z hz
    exact ((continuous_const.sub (continuous_const.mul continuous_ofReal)).inv₀
      (hne_z z hz)).aestronglyMeasurable.smul hF.aestronglyMeasurable_boundary
  · exact (((continuous_const.sub (continuous_const.mul continuous_ofReal)).pow 2).inv₀
      (fun ω h0 ↦ hne_z s₀ (mem_ball_self hr) ω (sq_eq_zero_iff.mp h0))
      |>.neg).aestronglyMeasurable.smul hF.aestronglyMeasurable_boundary
  · refine ae_of_all _ fun ω z hz ↦ ?_
    have hz_ge : s₀.re / 2 ≤ ‖z - I * (ω : ℂ)‖ :=
      (hre_gt z hz).le.trans (by simpa using Complex.re_le_norm (z - I * (ω : ℂ)))
    have hs_ge : s₀.re ≤ ‖s₀ - I * (ω : ℂ)‖ := by simpa using Complex.re_le_norm (s₀ - I * (ω : ℂ))
    have htri : ‖s₀ - I * (ω : ℂ)‖ ≤ 2 * ‖z - I * (ω : ℂ)‖ := by
      have h1 : ‖s₀ - z‖ < s₀.re / 2 := by simpa [Complex.dist_eq, norm_sub_rev] using hz
      have h2 := norm_add_le (s₀ - z) (z - I * (ω : ℂ)); rw [sub_add_sub_cancel] at h2; linarith
    have hinv_le : ‖(z - I * (ω : ℂ))⁻¹‖ ≤ 2 * ‖(s₀ - I * (ω : ℂ))⁻¹‖ := by
      rw [norm_inv, norm_inv, ← div_eq_mul_inv, inv_eq_one_div,
        div_le_div_iff₀ (hr.trans_le hz_ge) (hs0.trans_le hs_ge)]
      linarith
    have hK0_bound : ‖(s₀ - I * (ω : ℂ))⁻¹‖ ≤ s₀.re⁻¹ := by rw [norm_inv]; exact inv_anti₀ hs0 hs_ge
    rw [norm_smul, norm_neg, norm_inv, norm_pow, ← inv_pow, ← norm_inv]
    calc ‖(z - I * (ω : ℂ))⁻¹‖ ^ 2 * ‖F (I * (ω : ℂ))‖
        ≤ (2 * ‖(s₀ - I * (ω : ℂ))⁻¹‖) ^ 2 * ‖F (I * (ω : ℂ))‖ := by gcongr
      _ = 4 * ‖(s₀ - I * (ω : ℂ))⁻¹‖ * (‖(s₀ - I * (ω : ℂ))⁻¹‖ * ‖F (I * (ω : ℂ))‖) := by ring
      _ ≤ 4 * s₀.re⁻¹ * (‖(s₀ - I * (ω : ℂ))⁻¹‖ * ‖F (I * (ω : ℂ))‖) := by gcongr
      _ = (4 / s₀.re) * (‖(s₀ - I * (ω : ℂ))⁻¹‖ * ‖F (I * (ω : ℂ))‖) := by ring
  · refine ae_of_all _ fun ω z hz ↦
      ((((hasDerivAt_id z).sub_const (I * (ω : ℂ))).inv (hne_z z hz ω)).congr_deriv
        (by simp [div_eq_mul_inv])).smul_const (F (I * (ω : ℂ)))

/-- Integrability of `((s₀ - s) ^ 2)⁻¹ • F s` against `imagAxisMeasure` for `F ∈ H²(ℂ_+; E)`. -/
theorem integrable_inv_sub_sq_smul_imagAxisMeasure {F : ℂ → E}
    (hF : IsInHalfPlaneHardy F) {s₀ : ℂ} (hs₀ : s₀ ∈ openRightHalfPlane) :
    Integrable (fun s : ℂ ↦ ((s₀ - s) ^ 2)⁻¹ • F s) imagAxisMeasure := by
  rw [integrable_imagAxisMeasure_iff]
  exact (hasDerivAt_cauchy_integral_vertical hF hs₀).1.neg.congr
    (ae_of_all _ fun _ ↦ by simp [neg_smul])

/-- **Derivative Cauchy kernel** on `H²(ℂ_+; E)`: for `s₀ ∈ openRightHalfPlane`,
`∫ s, ((s₀ - s) ^ 2)⁻¹ • F s ∂imagAxisMeasure = -deriv F s₀`. -/
theorem integral_inv_sub_sq_smul_imagAxisMeasure [CompleteSpace E] {F : ℂ → E}
    (hF : IsInHalfPlaneHardy F) {s₀ : ℂ} (hs₀ : s₀ ∈ openRightHalfPlane) :
    ∫ s : ℂ, ((s₀ - s) ^ 2)⁻¹ • F s ∂imagAxisMeasure = -deriv F s₀ := by
  set c : ℝ := (2 * Real.pi)⁻¹
  have hF_eq : ∀ᶠ z in 𝓝 s₀,
      (algebraMap ℝ ℂ c) • (∫ ω : ℝ, (z - I * (ω : ℂ))⁻¹ • F (I * (ω : ℂ))) = F z := by
    filter_upwards [isOpen_openRightHalfPlane.mem_nhds hs₀] with z hz
    have h := integral_inv_sub_smul_imagAxisMeasure hF hz
    rw [integral_imagAxisMeasure_eq] at h; rwa [algebraMap_smul]
  have hdF := ((hasDerivAt_cauchy_integral_vertical hF hs₀).2.const_smul
    (algebraMap ℝ ℂ c)).congr_of_eventuallyEq (hF_eq.mono fun _ h ↦ h.symm)
  rw [hdF.deriv, algebraMap_smul, integral_imagAxisMeasure_eq]
  simp only [c, neg_smul, integral_neg, smul_neg, neg_neg]

/-- Integrability of `((star (s - lam)) ^ 2)⁻¹ • F s` against `imagAxisMeasure` for
`F ∈ H²(ℂ_+; E)` and `lam ∈ openLeftHalfPlane`. -/
theorem integrable_inv_star_sub_sq_smul_imagAxisMeasure {F : ℂ → E}
    (hF : IsInHalfPlaneHardy F) {lam : ℂ} (hlam : lam ∈ openLeftHalfPlane) :
    Integrable (fun s : ℂ ↦ ((star (s - lam)) ^ 2)⁻¹ • F s) imagAxisMeasure :=
  (integrable_inv_sub_sq_smul_imagAxisMeasure hF
    (neg_star_mem_openRightHalfPlane_iff.mpr hlam)).congr <| by
    filter_upwards [ae_mem_imagAxisSet] with s hs; rw [star_sub_eq_neg_star_sub hs]

/-- **Derivative Cauchy reproducing formula** for `H²(ℂ_+; E)` at the mirror image `-star lam`
of a pole `lam ∈ openLeftHalfPlane`. -/
theorem integral_inv_star_sub_sq_smul_imagAxisMeasure [CompleteSpace E] {F : ℂ → E}
    (hF : IsInHalfPlaneHardy F) {lam : ℂ} (hlam : lam ∈ openLeftHalfPlane) :
    ∫ s : ℂ, ((star (s - lam)) ^ 2)⁻¹ • F s ∂imagAxisMeasure = -deriv F (-star lam) := by
  rw [← integral_inv_sub_sq_smul_imagAxisMeasure hF (neg_star_mem_openRightHalfPlane_iff.mpr hlam)]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_imagAxisSet] with s hs; rw [star_sub_eq_neg_star_sub hs]

/-! ### Sharp pointwise bound, norm non-degeneracy, linear & antilinear variants -/

/-- **Sharp pointwise evaluation bound** on `H²(ℂ_+; E)`: for every `s₀ ∈ openRightHalfPlane`,
`‖F s₀‖ ≤ √(halfPlaneHardyNormSq F / (2 * s₀.re))`. Equality holds for `F(s) = (s + 1)⁻¹` at
`s₀ = 1`. -/
theorem IsInHalfPlaneHardy.norm_le_of_mem_openRightHalfPlane [CompleteSpace E] {F : ℂ → E}
    (hF : IsInHalfPlaneHardy F) {s₀ : ℂ} (hs₀ : s₀ ∈ openRightHalfPlane) :
    ‖F s₀‖ ≤ Real.sqrt (halfPlaneHardyNormSq F / (2 * s₀.re)) := by
  have hs0 : 0 < s₀.re := hs₀
  obtain ⟨hK0_cont, hK0_sq_int, hK0_sq_val⟩ := kernel_boundary_l2 hs₀
  have hrep := integral_inv_sub_smul_imagAxisMeasure hF hs₀
  rw [integral_imagAxisMeasure_eq] at hrep
  have hI0 : 0 ≤ ∫ ω : ℝ, ‖F (I * (ω : ℂ))‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hstep : ‖F s₀‖ ≤ (2 * Real.pi)⁻¹ *
      (Real.sqrt (Real.pi / s₀.re) * Real.sqrt (∫ ω : ℝ, ‖F (I * (ω : ℂ))‖ ^ 2)) := by
    rw [← hrep, norm_smul, Real.norm_of_nonneg (by positivity), ← hK0_sq_val]; gcongr
    exact norm_integral_smul_le_sqrt hK0_cont.aestronglyMeasurable
      hF.aestronglyMeasurable_boundary hK0_sq_int hF.integrable_sq_boundary
  refine hstep.trans_eq (Eq.symm ?_)
  rw [Real.sqrt_eq_iff_eq_sq (div_nonneg (halfPlaneHardyNormSq_nonneg F) (by positivity))
    (by positivity), halfPlaneHardyNormSq_eq_integral, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt hI0]
  field_simp [Real.pi_pos.ne', hs0.ne']

/-- Non-degeneracy of `halfPlaneHardyNormSq` on `H²(ℂ_+; E)`: if `halfPlaneHardyNormSq F = 0`,
then `F` vanishes identically on `openRightHalfPlane`. -/
theorem IsInHalfPlaneHardy.eq_zero_of_halfPlaneHardyNormSq_eq_zero [CompleteSpace E] {F : ℂ → E}
    (hF : IsInHalfPlaneHardy F) (h0 : halfPlaneHardyNormSq F = 0)
    {s₀ : ℂ} (hs₀ : s₀ ∈ openRightHalfPlane) : F s₀ = 0 := by
  have h := hF.norm_le_of_mem_openRightHalfPlane hs₀
  rw [h0, zero_div, Real.sqrt_zero] at h; exact norm_le_zero_iff.mp h

/-- Cauchy reproducing formula post-composed with a continuous `ℂ`-linear map `L : E →L[ℂ] F'`. -/
theorem integral_inv_star_sub_smul_comp_clm
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [CompleteSpace F']
    (L : E →L[ℂ] F') {F : ℂ → E} (hF : IsInHalfPlaneHardy F)
    {lam : ℂ} (hlam : lam ∈ openLeftHalfPlane) :
    ∫ s : ℂ, (star (s - lam))⁻¹ • L (F s) ∂imagAxisMeasure = L (F (-star lam)) :=
  integral_inv_star_sub_smul_imagAxisMeasure (hF.comp_clm L) hlam

/-- Derivative kernel post-composed with a continuous `ℂ`-linear map `L : E →L[ℂ] F'`. -/
theorem integral_inv_star_sub_sq_smul_comp_clm
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [CompleteSpace F']
    (L : E →L[ℂ] F') {F : ℂ → E} (hF : IsInHalfPlaneHardy F)
    {lam : ℂ} (hlam : lam ∈ openLeftHalfPlane) :
    ∫ s : ℂ, ((star (s - lam)) ^ 2)⁻¹ • L (F s) ∂imagAxisMeasure = -L (deriv F (-star lam)) := by
  have hdiff := hF.differentiableOn.differentiableAt
    (isOpen_openRightHalfPlane.mem_nhds (neg_star_mem_openRightHalfPlane_iff.mpr hlam))
  have hd : HasDerivAt (fun s ↦ L (F s)) (L (deriv F (-star lam))) (-star lam) :=
    L.hasFDerivAt.comp_hasDerivAt (-star lam) hdiff.hasDerivAt
  rw [integral_inv_star_sub_sq_smul_imagAxisMeasure (hF.comp_clm L) hlam, hd.deriv]

private def antilinearToRealCLM {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F']
    (A : E →SL[starRingEnd ℂ] F') : E →L[ℝ] F' where
  toFun := A; map_add' := A.map_add; cont := A.continuous
  map_smul' r x := by
    change A (r • x) = r • A x
    rw [← algebraMap_smul ℂ r x, A.map_smulₛₗ, Complex.coe_algebraMap, Complex.conj_ofReal,
      ← Complex.coe_algebraMap, algebraMap_smul]

private lemma integral_antilinear_smul [CompleteSpace E]
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [CompleteSpace F']
    (A : E →SL[starRingEnd ℂ] F') {c : ℂ → ℂ} {F : ℂ → E} {v : E}
    (hint : Integrable (fun s ↦ star (c s) • F s) imagAxisMeasure)
    (heval : ∫ s, star (c s) • F s ∂imagAxisMeasure = v) :
    ∫ s, c s • A (F s) ∂imagAxisMeasure = A v := by
  have hcomm := (antilinearToRealCLM A).integral_comp_comm hint
  rw [heval] at hcomm; change _ = (antilinearToRealCLM A) v; rw [← hcomm]
  exact integral_congr_ae (ae_of_all _ fun s ↦ by
    change c s • A (F s) = A (star (c s) • F s); rw [A.map_smulₛₗ]; simp)

/-- **Conjugate / antilinear reproducing formula** for any continuous `starRingEnd ℂ`-semilinear
map `A : E →SL[starRingEnd ℂ] F'` (instantiating to `star : ℂ → ℂ`, `Matrix.conjTranspose`,
and Hilbert-space adjoints). -/
theorem integral_inv_sub_smul_comp_antilinear [CompleteSpace E]
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [CompleteSpace F']
    (A : E →SL[starRingEnd ℂ] F') {F : ℂ → E} (hF : IsInHalfPlaneHardy F)
    {lam : ℂ} (hlam : lam ∈ openLeftHalfPlane) :
    ∫ s : ℂ, (s - lam)⁻¹ • A (F s) ∂imagAxisMeasure = A (F (-star lam)) :=
  integral_antilinear_smul A (c := fun s ↦ (s - lam)⁻¹)
    (by simpa [star_inv₀] using integrable_inv_star_sub_smul_imagAxisMeasure hF hlam)
    (by simpa [star_inv₀] using integral_inv_star_sub_smul_imagAxisMeasure hF hlam)

/-- **Conjugate / antilinear derivative reproducing formula** for any continuous
`starRingEnd ℂ`-semilinear map `A : E →SL[starRingEnd ℂ] F'`. -/
theorem integral_inv_sub_sq_smul_comp_antilinear [CompleteSpace E]
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [CompleteSpace F']
    (A : E →SL[starRingEnd ℂ] F') {F : ℂ → E} (hF : IsInHalfPlaneHardy F)
    {lam : ℂ} (hlam : lam ∈ openLeftHalfPlane) :
    ∫ s : ℂ, ((s - lam) ^ 2)⁻¹ • A (F s) ∂imagAxisMeasure = -A (deriv F (-star lam)) := by
  rw [← map_neg A]
  exact integral_antilinear_smul A (c := fun s ↦ ((s - lam) ^ 2)⁻¹)
    (by simpa [star_inv₀, star_pow] using integrable_inv_star_sub_sq_smul_imagAxisMeasure hF hlam)
    (by simpa [star_inv₀, star_pow] using integral_inv_star_sub_sq_smul_imagAxisMeasure hF hlam)

private def conjSemilinear : ℂ →SL[starRingEnd ℂ] ℂ where
  toFun := star; map_add' := star_add
  map_smul' _ _ := by simp
  cont := Complex.conjCLE.continuous

/-- Scalar conjugate reproducing formula for `F ∈ H²(ℂ_+; ℂ)` and `lam ∈ openLeftHalfPlane`. -/
theorem integral_inv_sub_mul_star {F : ℂ → ℂ} (hF : IsInHalfPlaneHardy F)
    {lam : ℂ} (hlam : lam ∈ openLeftHalfPlane) :
    ∫ s : ℂ, (s - lam)⁻¹ * star (F s) ∂imagAxisMeasure = star (F (-star lam)) :=
  integral_inv_sub_smul_comp_antilinear conjSemilinear hF hlam

/-- Scalar conjugate derivative reproducing formula for `F ∈ H²(ℂ_+; ℂ)`. -/
theorem integral_inv_sub_sq_mul_star {F : ℂ → ℂ} (hF : IsInHalfPlaneHardy F)
    {lam : ℂ} (hlam : lam ∈ openLeftHalfPlane) :
    ∫ s : ℂ, ((s - lam) ^ 2)⁻¹ * star (F s) ∂imagAxisMeasure = -star (deriv F (-star lam)) :=
  integral_inv_sub_sq_smul_comp_antilinear conjSemilinear hF hlam

end CauchyReproducing

/-! ### Concrete `[Nontrivial]` witnesses and sign checks -/

section Witnesses

/-- Concrete membership witness: `F(s) = (s + 1)⁻¹` belongs to `H²(ℂ_+; ℂ)`. -/
theorem isInHalfPlaneHardy_inv_add_one : IsInHalfPlaneHardy (fun s : ℂ ↦ (s + 1)⁻¹) := by
  simpa [sub_neg_eq_add] using isInHalfPlaneHardy_inv_sub (lam := -1) (by simp)

/-- Exact squared Hardy norm of `F(s) = (s + 1)⁻¹`: `‖(s + 1)⁻¹‖²_{H²} = 1 / 2`. -/
theorem halfPlaneHardyNormSq_inv_add_one :
    halfPlaneHardyNormSq (fun s : ℂ ↦ (s + 1)⁻¹) = (2 : ℝ)⁻¹ := by
  rw [halfPlaneHardyNormSq_eq_integral]
  have heq : (fun ω : ℝ ↦ ‖(I * (ω : ℂ) + 1)⁻¹‖ ^ 2) = fun ω : ℝ ↦ (1 + ω ^ 2)⁻¹ := by
    ext ω; rw [norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  rw [heq, integral_univ_inv_one_add_sq]; field_simp [Real.pi_pos.ne']

/-- Exact derivative value of `F(s) = (s + 1)⁻¹` at `s = 1`: `F'(1) = -1 / 4`. -/
theorem deriv_inv_add_one_at_one : deriv (fun s : ℂ ↦ (s + 1)⁻¹) (1 : ℂ) = -(4 : ℂ)⁻¹ := by
  have hd : HasDerivAt (fun s : ℂ ↦ (s + 1)⁻¹) (-1 / ((1 : ℂ) + 1) ^ 2) (1 : ℂ) :=
    ((hasDerivAt_id (1 : ℂ)).add_const (1 : ℂ)).inv (by norm_num)
  rw [hd.deriv]; norm_num

/-- Sign check of the Cauchy reproducing kernel on `F(s) = (s + 1)⁻¹`, `lam = -1`. -/
theorem integral_inv_star_sub_inv_add_one :
    ∫ s : ℂ, (star (s - (-1 : ℂ)))⁻¹ • (s + 1)⁻¹ ∂imagAxisMeasure = (2 : ℂ)⁻¹ := by
  rw [integral_inv_star_sub_smul_imagAxisMeasure isInHalfPlaneHardy_inv_add_one (by simp)]; norm_num

/-- Sign check of the derivative Cauchy kernel on `F(s) = (s + 1)⁻¹`, `lam = -1`. -/
theorem integral_inv_star_sub_sq_inv_add_one :
    ∫ s : ℂ, ((star (s - (-1 : ℂ))) ^ 2)⁻¹ • (s + 1)⁻¹ ∂imagAxisMeasure = (4 : ℂ)⁻¹ := by
  rw [integral_inv_star_sub_sq_smul_imagAxisMeasure isInHalfPlaneHardy_inv_add_one (by simp),
    show -star (-1 : ℂ) = 1 by simp, deriv_inv_add_one_at_one, neg_neg]

/-- The witness `F(s) = (s + 1)⁻¹` fails to be differentiable on `openLeftHalfPlane` due to its
pole at `s = -1`. -/
theorem not_differentiableOn_inv_add_one_openLeftHalfPlane :
    ¬ DifferentiableOn ℂ (fun s : ℂ ↦ (s + 1)⁻¹) openLeftHalfPlane := by
  intro hdiff
  have hc : ContinuousAt (fun s : ℂ ↦ (s + 1)⁻¹) (-1 : ℂ) :=
    (hdiff.differentiableAt (isOpen_openLeftHalfPlane.mem_nhds (by simp))).continuousAt
  have hr : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ht : Tendsto (fun n : ℕ ↦ (-1 : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (-1 : ℂ)) := by
    simpa [Function.comp_def] using
      tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp hr)
  have hcomp : Tendsto (fun n : ℕ ↦ ((-1 : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) + 1)⁻¹)
      atTop (𝓝 (0 : ℂ)) := by simpa [Function.comp_def] using hc.tendsto.comp ht
  have hlim : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1 : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
    hcomp.congr fun n ↦ by simp [add_comm (-1 : ℂ)]
  have hge : ∀ n : ℕ, (1 : ℝ) ≤ ‖(((n : ℝ) + 1 : ℝ) : ℂ)‖ := fun n ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  linarith [ge_of_tendsto' (by simpa using hlim.norm) hge]

/-- Non-membership witness: `s ↦ (1 : ℂ)` does not belong to `H²(ℂ_+; ℂ)`. -/
theorem not_isInHalfPlaneHardy_const_one : ¬ IsInHalfPlaneHardy (fun _ : ℂ ↦ (1 : ℂ)) := by
  intro h
  rcases integrable_const_iff.mp (by simpa using h.integrable_sq_boundary :
      Integrable (fun _ : ℝ ↦ (1 : ℝ)) volume) with h0 | hfin
  · norm_num at h0
  · have := hfin.measure_univ_lt_top; simp at this

end Witnesses

end Complex
