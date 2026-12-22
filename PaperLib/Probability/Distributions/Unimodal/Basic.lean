module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Unimodal Probability Densities and Measures on `ℝ`

This module defines unimodal and symmetric unimodal probability densities on `ℝ`, together with
unimodal probability measures on `ℝ` absolutely continuous with respect to Lebesgue measure, and
develops their foundational structural properties, affine invariance, and canonical examples.

## Main declarations

- `PaperLib.ProbabilityTheory.IsUnimodalPDF`, `isUnimodalPDF_def`, `isUnimodalPDF_iff`:
  nonnegative integrable functions `f : ℝ → ℝ` with `∫ x, f x = 1` that are monotone on `(-∞, m]`
  and antitone on `[m, ∞)`.
- `PaperLib.ProbabilityTheory.IsSymmUnimodalPDF`, `isSymmUnimodalPDF_def`,
  `isSymmUnimodalPDF_iff`: even unimodal probability densities on `ℝ` with mode `0`.
- `PaperLib.ProbabilityTheory.IsUnimodalMeasure`, `isUnimodalMeasure_def`,
  `isUnimodalMeasure_iff`: measures on `ℝ` of the form
  `volume.withDensity (fun x ↦ ENNReal.ofReal (f x))` for a unimodal density `f` with mode `m`.
- `PaperLib.ProbabilityTheory.ordConnected_superlevel_of_monotoneOn_antitoneOn`,
  `PaperLib.ProbabilityTheory.measurable_of_monotoneOn_Iic_antitoneOn_Ici`,
  `IsUnimodalPDF.ordConnected_superlevel`, `IsUnimodalPDF.measurable`,
  `IsUnimodalPDF.aemeasurable`: superlevel interval structure and Borel measurability.
- `IsUnimodalPDF.le_mode`, `IsUnimodalPDF.isMaxOn_univ`, `IsUnimodalPDF.mode_pos`,
  `IsUnimodalPDF.integrable_sq`: global mode maximization, strict positivity at the mode, and
  square-integrability.
- `IsUnimodalPDF.isProbabilityMeasure_withDensity`, `IsUnimodalMeasure.isProbabilityMeasure`,
  `IsUnimodalMeasure.nullSingletonClass`: induced atomless probability measure structure.
- `IsUnimodalPDF.affineTransform`, `map_withDensity_affine`, `IsUnimodalMeasure.map_affine`:
  preservation of unimodality under positive and negative nondegenerate affine maps `x ↦ a + b * x`
  (`b ≠ 0`), shifting the mode from `m` to `a + b * m`.
- `isUnimodalPDF_exponentialPDFReal`, `isUnimodalMeasure_expMeasure`,
  `isUnimodalMeasure_expMeasure_one`, `isUnimodalPDF_uniformPDFReal`,
  `isUnimodalMeasure_uniformMeasure`, `isUnimodalMeasure_uniformMeasure_zero_one`,
  `isUnimodalPDF_gaussianPDFReal`, `isSymmUnimodalPDF_gaussianPDFReal`,
  `isUnimodalMeasure_gaussianReal`: canonical exponential, uniform, and Gaussian witnesses.
- `PaperLib.ProbabilityTheory.bimodalGaussianDensity`,
  `not_isUnimodalPDF_bimodalGaussianDensity`,
  `not_isUnimodalMeasure_withDensity_bimodalGaussianDensity`: smooth balanced two-component
  Gaussian mixture probability density refuting unimodality at every candidate mode `m : ℝ`.

## References

* Li Tuobang, *Robust estimations from distribution structures: II. Central Moments*,
  arXiv:2403.14570 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Core definitions and unfolding APIs -/

/-- A function `f : ℝ → ℝ` is a **unimodal probability density** with mode `m : ℝ` if `f` is
everywhere nonnegative, integrable with respect to Lebesgue measure with total integral `1`,
monotone nondecreasing on `(-∞, m]`, and antitone nonincreasing on `[m, ∞)`. -/
def IsUnimodalPDF (f : ℝ → ℝ) (m : ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ Integrable f ∧ ∫ x, f x = 1 ∧
    MonotoneOn f (Set.Iic m) ∧ AntitoneOn f (Set.Ici m)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsUnimodalPDF`. -/
theorem isUnimodalPDF_def (f : ℝ → ℝ) (m : ℝ) :
    IsUnimodalPDF f m = ((∀ x, 0 ≤ f x) ∧ Integrable f ∧ ∫ x, f x = 1 ∧
      MonotoneOn f (Set.Iic m) ∧ AntitoneOn f (Set.Ici m)) := by
  rw [IsUnimodalPDF]

@[grind =]
theorem isUnimodalPDF_iff {f : ℝ → ℝ} {m : ℝ} :
    IsUnimodalPDF f m ↔ (∀ x, 0 ≤ f x) ∧ Integrable f ∧ ∫ x, f x = 1 ∧
      MonotoneOn f (Set.Iic m) ∧ AntitoneOn f (Set.Ici m) :=
  Iff.rfl

/-- A function `f : ℝ → ℝ` is a **symmetric unimodal probability density** if it is a unimodal
probability density with mode `0` and is even (`∀ x, f (-x) = f x`). -/
def IsSymmUnimodalPDF (f : ℝ → ℝ) : Prop :=
  IsUnimodalPDF f 0 ∧ ∀ x, f (-x) = f x

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsSymmUnimodalPDF`. -/
theorem isSymmUnimodalPDF_def (f : ℝ → ℝ) :
    IsSymmUnimodalPDF f = (IsUnimodalPDF f 0 ∧ ∀ x, f (-x) = f x) := by
  rw [IsSymmUnimodalPDF]

@[grind =]
theorem isSymmUnimodalPDF_iff {f : ℝ → ℝ} :
    IsSymmUnimodalPDF f ↔ IsUnimodalPDF f 0 ∧ ∀ x, f (-x) = f x :=
  Iff.rfl

/-- A measure `μ` on `ℝ` is a **unimodal probability measure** with mode `m : ℝ` if it admits a
unimodal probability density `f` with mode `m` with respect to Lebesgue measure. -/
def IsUnimodalMeasure (μ : Measure ℝ) (m : ℝ) : Prop :=
  ∃ f, IsUnimodalPDF f m ∧ μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsUnimodalMeasure`. -/
theorem isUnimodalMeasure_def (μ : Measure ℝ) (m : ℝ) :
    IsUnimodalMeasure μ m =
      (∃ f, IsUnimodalPDF f m ∧ μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  rw [IsUnimodalMeasure]

@[grind =]
theorem isUnimodalMeasure_iff {μ : Measure ℝ} {m : ℝ} :
    IsUnimodalMeasure μ m ↔
      ∃ f, IsUnimodalPDF f m ∧ μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) :=
  Iff.rfl

/-! ### Structural projections, measurability, and mode bounds -/

section Structural

variable {f : ℝ → ℝ} {m : ℝ}

/-- Pointwise nonnegativity of a unimodal probability density. -/
theorem IsUnimodalPDF.nonneg (hf : IsUnimodalPDF f m) (x : ℝ) : 0 ≤ f x :=
  hf.1 x

/-- Lebesgue integrability of a unimodal probability density. -/
theorem IsUnimodalPDF.integrable (hf : IsUnimodalPDF f m) : Integrable f :=
  hf.2.1

/-- Unit normalization `∫ x, f x = 1` of a unimodal probability density. -/
theorem IsUnimodalPDF.integral_eq_one (hf : IsUnimodalPDF f m) : ∫ x, f x = 1 :=
  hf.2.2.1

/-- Monotonicity of a unimodal probability density to the left of its mode `m`. -/
theorem IsUnimodalPDF.monotoneOn (hf : IsUnimodalPDF f m) : MonotoneOn f (Set.Iic m) :=
  hf.2.2.2.1

/-- Antitonicity of a unimodal probability density to the right of its mode `m`. -/
theorem IsUnimodalPDF.antitoneOn (hf : IsUnimodalPDF f m) : AntitoneOn f (Set.Ici m) :=
  hf.2.2.2.2

/-- Every superlevel set `{x | r ≤ f x}` of a function monotone on `(-∞, m]` and antitone on
`[m, ∞)` is order-connected. -/
theorem ordConnected_superlevel_of_monotoneOn_antitoneOn
    (hmono : MonotoneOn f (Set.Iic m)) (hanti : AntitoneOn f (Set.Ici m)) (r : ℝ) :
    {x : ℝ | r ≤ f x}.OrdConnected := by
  refine ⟨fun a ha b hb x hx ↦ ?_⟩
  rcases le_total x m with hxm | hmx
  · exact le_trans ha (hmono (hx.1.trans hxm) hxm hx.1)
  · exact le_trans hb (hanti hmx (hmx.trans hx.2) hx.2)

/-- Every real function that is monotone on `(-∞, m]` and antitone on `[m, ∞)` is Borel
measurable, since all of its closed superlevel sets `{x | r ≤ f x}` are order-connected. -/
theorem measurable_of_monotoneOn_Iic_antitoneOn_Ici
    (hmono : MonotoneOn f (Set.Iic m)) (hanti : AntitoneOn f (Set.Ici m)) :
    Measurable f :=
  measurable_of_Ici fun r ↦
    (ordConnected_superlevel_of_monotoneOn_antitoneOn hmono hanti r).measurableSet

/-- Every closed superlevel set `{x | r ≤ f x}` of a unimodal density is order-connected. -/
theorem IsUnimodalPDF.ordConnected_superlevel (hf : IsUnimodalPDF f m) (r : ℝ) :
    {x : ℝ | r ≤ f x}.OrdConnected :=
  ordConnected_superlevel_of_monotoneOn_antitoneOn hf.monotoneOn hf.antitoneOn r

/-- Every unimodal probability density on `ℝ` is Borel measurable. -/
theorem IsUnimodalPDF.measurable (hf : IsUnimodalPDF f m) : Measurable f :=
  measurable_of_monotoneOn_Iic_antitoneOn_Ici hf.monotoneOn hf.antitoneOn

/-- Every unimodal probability density on `ℝ` is `AEMeasurable` with respect to any measure on
`ℝ`. -/
theorem IsUnimodalPDF.aemeasurable (hf : IsUnimodalPDF f m) {μ : Measure ℝ} :
    AEMeasurable f μ :=
  hf.measurable.aemeasurable

/-- A unimodal probability density is bounded everywhere by its value at the mode `m`. -/
theorem IsUnimodalPDF.le_mode (hf : IsUnimodalPDF f m) (x : ℝ) : f x ≤ f m := by
  rcases le_total x m with hxm | hmx
  · exact hf.monotoneOn hxm le_rfl hxm
  · exact hf.antitoneOn le_rfl hmx hmx

/-- A unimodal probability density attains its global maximum on `ℝ` at its mode `m`. -/
theorem IsUnimodalPDF.isMaxOn_univ (hf : IsUnimodalPDF f m) : IsMaxOn f Set.univ m :=
  fun x _ ↦ hf.le_mode x

/-- The value of a unimodal probability density at its mode `m` is strictly positive. -/
theorem IsUnimodalPDF.mode_pos (hf : IsUnimodalPDF f m) : 0 < f m := by
  by_contra! hle
  have hzero : f = 0 := by
    funext x
    exact le_antisymm ((hf.le_mode x).trans hle) (hf.nonneg x)
  have hint := hf.integral_eq_one
  rw [hzero] at hint
  simp at hint

/-- Every unimodal probability density is square-integrable (`Integrable (fun x ↦ f x ^ 2)`). -/
theorem IsUnimodalPDF.integrable_sq (hf : IsUnimodalPDF f m) :
    Integrable (fun x ↦ f x ^ 2) := by
  refine (hf.integrable.const_mul (f m)).mono' (hf.measurable.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f x)), sq]
  exact mul_le_mul_of_nonneg_right (hf.le_mode x) (hf.nonneg x)

/-- Underlying mode-`0` unimodality of a symmetric unimodal density. -/
theorem IsSymmUnimodalPDF.isUnimodalPDF (hf : IsSymmUnimodalPDF f) :
    IsUnimodalPDF f 0 :=
  hf.1

/-- Even symmetry `f (-x) = f x` of a symmetric unimodal density. -/
theorem IsSymmUnimodalPDF.even (hf : IsSymmUnimodalPDF f) (x : ℝ) : f (-x) = f x :=
  hf.2 x

/-- Pointwise nonnegativity of a symmetric unimodal density. -/
theorem IsSymmUnimodalPDF.nonneg (hf : IsSymmUnimodalPDF f) (x : ℝ) : 0 ≤ f x :=
  hf.1.nonneg x

/-- Lebesgue integrability of a symmetric unimodal density. -/
theorem IsSymmUnimodalPDF.integrable (hf : IsSymmUnimodalPDF f) : Integrable f :=
  hf.1.integrable

/-- Unit normalization `∫ x, f x = 1` of a symmetric unimodal density. -/
theorem IsSymmUnimodalPDF.integral_eq_one (hf : IsSymmUnimodalPDF f) : ∫ x, f x = 1 :=
  hf.1.integral_eq_one

/-- Monotonicity on `(-∞, 0]` of a symmetric unimodal density. -/
theorem IsSymmUnimodalPDF.monotoneOn (hf : IsSymmUnimodalPDF f) :
    MonotoneOn f (Set.Iic 0) :=
  hf.1.monotoneOn

/-- Antitonicity on `[0, ∞)` of a symmetric unimodal density. -/
theorem IsSymmUnimodalPDF.antitoneOn (hf : IsSymmUnimodalPDF f) :
    AntitoneOn f (Set.Ici 0) :=
  hf.1.antitoneOn

/-- Borel measurability of a symmetric unimodal density. -/
theorem IsSymmUnimodalPDF.measurable (hf : IsSymmUnimodalPDF f) : Measurable f :=
  hf.1.measurable

/-- Global upper bound `f x ≤ f 0` of a symmetric unimodal density. -/
theorem IsSymmUnimodalPDF.le_zero (hf : IsSymmUnimodalPDF f) (x : ℝ) : f x ≤ f 0 :=
  hf.1.le_mode x

/-- Global maximum attainment at `0` of a symmetric unimodal density. -/
theorem IsSymmUnimodalPDF.isMaxOn_univ (hf : IsSymmUnimodalPDF f) :
    IsMaxOn f Set.univ 0 :=
  hf.1.isMaxOn_univ

/-- Strict positivity `0 < f 0` at the origin for a symmetric unimodal density. -/
theorem IsSymmUnimodalPDF.pos_zero (hf : IsSymmUnimodalPDF f) : 0 < f 0 :=
  hf.1.mode_pos

/-- Absolute-value invariance `f |x| = f x` of a symmetric unimodal density. -/
theorem IsSymmUnimodalPDF.apply_abs (hf : IsSymmUnimodalPDF f) (x : ℝ) : f |x| = f x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg hx, hf.even]

/-- Every symmetric unimodal density defines a unimodal probability measure with mode `0`. -/
theorem IsSymmUnimodalPDF.isUnimodalMeasure (hf : IsSymmUnimodalPDF f) :
    IsUnimodalMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) 0 :=
  ⟨f, hf.1, rfl⟩

end Structural

/-! ### Induced probability measure and atomlessness -/

section MeasureProperties

variable {f : ℝ → ℝ} {m : ℝ} {μ : Measure ℝ}

/-- The Lebesgue `lintegral` of `ENNReal.ofReal ∘ f` equals `1` for any unimodal density `f`. -/
theorem IsUnimodalPDF.lintegral_ofReal_eq_one (hf : IsUnimodalPDF f m) :
    ∫⁻ x, ENNReal.ofReal (f x) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal hf.integrable (Eventually.of_forall hf.nonneg),
    hf.integral_eq_one, ENNReal.ofReal_one]

/-- `volume.withDensity (fun x ↦ ENNReal.ofReal (f x))` is a probability measure whenever `f` is a
unimodal probability density. -/
theorem IsUnimodalPDF.isProbabilityMeasure_withDensity (hf : IsUnimodalPDF f m) :
    IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hf.lintegral_ofReal_eq_one]

/-- Every unimodal density induces a unimodal probability measure with the same mode. -/
theorem IsUnimodalPDF.isUnimodalMeasure (hf : IsUnimodalPDF f m) :
    IsUnimodalMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) m :=
  ⟨f, hf, rfl⟩

/-- Every unimodal measure on `ℝ` is a probability measure. -/
theorem IsUnimodalMeasure.isProbabilityMeasure (hμ : IsUnimodalMeasure μ m) :
    IsProbabilityMeasure μ := by
  rcases hμ with ⟨f, hf, rfl⟩
  exact hf.isProbabilityMeasure_withDensity

/-- Every measure of the form `volume.withDensity g` on `ℝ` has no atoms (`NullSingletonClass`). -/
theorem nullSingletonClass_volume_withDensity (g : ℝ → ℝ≥0∞) :
    NullSingletonClass (volume.withDensity g) :=
  inferInstance

/-- Every unimodal measure on `ℝ` is atomless (`NullSingletonClass`). -/
theorem IsUnimodalMeasure.nullSingletonClass (hμ : IsUnimodalMeasure μ m) :
    NullSingletonClass μ := by
  rcases hμ with ⟨_, _, rfl⟩
  infer_instance

end MeasureProperties

/-! ### Positive and negative affine pushforward invariance -/

section Affine

/-- Pushing `volume.withDensity (fun x ↦ ENNReal.ofReal (f x))` forward along a nondegenerate
affine map `x ↦ a + b * x` (`b ≠ 0`) produces the measure with Lebesgue density
`y ↦ |b|⁻¹ * f ((y - a) / b)`. -/
theorem map_withDensity_affine (f : ℝ → ℝ) (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).map (fun x ↦ a + b * x) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (|b|⁻¹ * f ((y - a) / b))) := by
  ext s hs
  have hmap_meas : Measurable (fun x : ℝ ↦ a + b * x) := by fun_prop
  rw [Measure.map_apply hmap_meas hs, withDensity_apply _ (hmap_meas hs),
    withDensity_apply _ hs]
  let Φ : ℝ → ℝ := fun y ↦ (y - a) / b
  have hΦ_img : Φ '' Set.univ = Set.univ := by
    ext x
    simp only [mem_image, mem_univ, true_and, iff_true, Φ]
    exact ⟨a + b * x, by field⟩
  have hΦ_inj : InjOn Φ Set.univ := by
    intro y₁ _ y₂ _ h
    dsimp only [Φ] at h
    have h' : y₁ - a = y₂ - a := (div_left_inj₀ hb).mp h
    linarith
  have hΦ_deriv : ∀ y ∈ (Set.univ : Set ℝ), HasDerivWithinAt Φ b⁻¹ Set.univ y := by
    intro y _
    have hd : HasDerivAt (fun y : ℝ ↦ (y - a) / b) (1 / b) y :=
      ((hasDerivAt_id y).sub_const a).div_const b
    rw [one_div] at hd
    exact hd.hasDerivWithinAt
  have h_ind_lhs :
      ∫⁻ x in (fun x ↦ a + b * x) ⁻¹' s, ENNReal.ofReal (f x) =
        ∫⁻ x in Set.univ, s.indicator 1 (a + b * x) * ENNReal.ofReal (f x) := by
    rw [Measure.restrict_univ, ← lintegral_indicator (hmap_meas hs)]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : a + b * x ∈ s <;> simp [hx]
  rw [h_ind_lhs, ← hΦ_img,
    lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hΦ_deriv hΦ_inj,
    Measure.restrict_univ, ← lintegral_indicator hs]
  refine lintegral_congr fun y ↦ ?_
  have hy : a + b * Φ y = y := by
    dsimp only [Φ]
    field
  rw [hy, abs_inv]
  by_cases hys : y ∈ s
  · dsimp only [Φ]
    simp only [hys, indicator_of_mem, Pi.one_apply, one_mul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg b))]
  · simp [hys]

/-- Unimodality is preserved under nondegenerate affine rescaling `x ↦ a + b * x` (`b ≠ 0`) of
either sign: if `f` has mode `m`, then `y ↦ |b|⁻¹ * f ((y - a) / b)` is a unimodal probability
density with mode `a + b * m`. -/
theorem IsUnimodalPDF.affineTransform {f : ℝ → ℝ} {m : ℝ} (hf : IsUnimodalPDF f m)
    (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    IsUnimodalPDF (fun y ↦ |b|⁻¹ * f ((y - a) / b)) (a + b * m) := by
  have hnonneg : ∀ y, 0 ≤ |b|⁻¹ * f ((y - a) / b) := fun y ↦
    mul_nonneg (inv_nonneg.mpr (abs_nonneg b)) (hf.nonneg _)
  have hint_shift : Integrable (fun y ↦ f ((y - a) / b)) :=
    (hf.integrable.comp_div hb).comp_sub_right a
  have hint : Integrable (fun y ↦ |b|⁻¹ * f ((y - a) / b)) :=
    hint_shift.const_mul |b|⁻¹
  have hint_eq : ∫ y, |b|⁻¹ * f ((y - a) / b) = 1 := by
    rw [integral_const_mul]
    have hsub : ∫ y, f ((y - a) / b) = ∫ z, f (z / b) :=
      integral_sub_right_eq_self (fun z ↦ f (z / b)) a
    rw [hsub, Measure.integral_comp_div f b, smul_eq_mul, hf.integral_eq_one, mul_one,
      inv_mul_cancel₀ (abs_ne_zero.mpr hb)]
  have hhm : ((a + b * m) - a) / b = m := by field
  rcases lt_or_gt_of_ne hb with hbn | hbp
  · refine ⟨hnonneg, hint, hint_eq, ?_, ?_⟩
    · intro y₁ hy₁ y₂ hy₂ hy₁₂
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg b))
      have h₂m : m ≤ (y₂ - a) / b := by
        rw [← hhm]
        exact div_le_div_of_nonpos_of_le hbn.le (sub_le_sub_right hy₂ a)
      have h₂₁ : (y₂ - a) / b ≤ (y₁ - a) / b :=
        div_le_div_of_nonpos_of_le hbn.le (sub_le_sub_right hy₁₂ a)
      exact hf.antitoneOn h₂m (h₂m.trans h₂₁) h₂₁
    · intro y₁ hy₁ y₂ hy₂ hy₁₂
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg b))
      have h₁m : (y₁ - a) / b ≤ m := by
        rw [← hhm]
        exact div_le_div_of_nonpos_of_le hbn.le (sub_le_sub_right hy₁ a)
      have h₂₁ : (y₂ - a) / b ≤ (y₁ - a) / b :=
        div_le_div_of_nonpos_of_le hbn.le (sub_le_sub_right hy₁₂ a)
      exact hf.monotoneOn (h₂₁.trans h₁m) h₁m h₂₁
  · refine ⟨hnonneg, hint, hint_eq, ?_, ?_⟩
    · intro y₁ hy₁ y₂ hy₂ hy₁₂
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg b))
      have h₂m : (y₂ - a) / b ≤ m := by
        rw [← hhm]
        exact div_le_div_of_nonneg_right (sub_le_sub_right hy₂ a) hbp.le
      have h₁₂ : (y₁ - a) / b ≤ (y₂ - a) / b :=
        div_le_div_of_nonneg_right (sub_le_sub_right hy₁₂ a) hbp.le
      exact hf.monotoneOn (h₁₂.trans h₂m) h₂m h₁₂
    · intro y₁ hy₁ y₂ hy₂ hy₁₂
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg b))
      have h₁m : m ≤ (y₁ - a) / b := by
        rw [← hhm]
        exact div_le_div_of_nonneg_right (sub_le_sub_right hy₁ a) hbp.le
      have h₁₂ : (y₁ - a) / b ≤ (y₂ - a) / b :=
        div_le_div_of_nonneg_right (sub_le_sub_right hy₁₂ a) hbp.le
      exact hf.antitoneOn h₁m (h₁m.trans h₁₂) h₁₂

/-- Pushing a unimodal measure with mode `m` forward along `x ↦ a + b * x` (`b ≠ 0`) produces a
unimodal measure with mode `a + b * m`. -/
theorem IsUnimodalMeasure.map_affine {μ : Measure ℝ} {m : ℝ} (hμ : IsUnimodalMeasure μ m)
    (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    IsUnimodalMeasure (μ.map (fun x ↦ a + b * x)) (a + b * m) := by
  rcases hμ with ⟨f, hf, rfl⟩
  exact ⟨fun y ↦ |b|⁻¹ * f ((y - a) / b), hf.affineTransform a hb,
    map_withDensity_affine f a hb⟩

end Affine

/-! ### Canonical positive and negative witnesses -/

section Witnesses

private lemma exponentialPDFReal_eq_ite (r x : ℝ) :
    exponentialPDFReal r x = if 0 ≤ x then r * Real.exp (-(r * x)) else 0 := by
  rw [exponentialPDFReal, gammaPDFReal]
  simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]

/-- For every positive rate `r > 0`, `exponentialPDFReal r` is a unimodal probability density with
mode `0`. -/
theorem isUnimodalPDF_exponentialPDFReal {r : ℝ} (hr : 0 < r) :
    IsUnimodalPDF (exponentialPDFReal r) 0 := by
  have hnn : ∀ x, 0 ≤ exponentialPDFReal r x := exponentialPDFReal_nonneg hr
  have hl : ∫⁻ x, ENNReal.ofReal (exponentialPDFReal r x) = 1 := lintegral_exponentialPDF_eq_one hr
  have hint : Integrable (exponentialPDFReal r) := by
    refine ⟨(measurable_exponentialPDFReal r).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn), hl]
    exact ENNReal.one_lt_top
  have hint_eq : ∫ x, exponentialPDFReal r x = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn)
      (measurable_exponentialPDFReal r).aestronglyMeasurable, hl, ENNReal.toReal_one]
  refine ⟨hnn, hint, hint_eq, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [exponentialPDFReal_eq_ite]
    by_cases hx0 : 0 ≤ x
    · have hx_eq : x = 0 := le_antisymm hx hx0
      have hy_eq : y = 0 := le_antisymm hy (hx0.trans hxy)
      subst hx_eq hy_eq
      exact le_rfl
    · rw [ite_eq_right hx0]
      split_ifs
      · positivity
      · exact le_rfl
  · intro x hx y hy hxy
    simp only [exponentialPDFReal_eq_ite, ite_eq_left (show 0 ≤ x from hx),
      ite_eq_left (show 0 ≤ y from hy)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hr.le
    nlinarith

/-- For every positive rate `r > 0`, `expMeasure r` is a unimodal probability measure with mode
`0`. -/
theorem isUnimodalMeasure_expMeasure {r : ℝ} (hr : 0 < r) :
    IsUnimodalMeasure (expMeasure r) 0 :=
  ⟨exponentialPDFReal r, isUnimodalPDF_exponentialPDFReal hr, rfl⟩

/-- The unit-rate exponential distribution `expMeasure 1` is unimodal with mode `0`. -/
theorem isUnimodalMeasure_expMeasure_one : IsUnimodalMeasure (expMeasure 1) 0 :=
  isUnimodalMeasure_expMeasure one_pos

/-- For `a < b` and any `m ∈ (a, b]`, `TauCeti.Probability.uniformPDFReal a b` is a unimodal
probability density with mode `m`. -/
theorem isUnimodalPDF_uniformPDFReal {a b m : ℝ} (hm : m ∈ Set.Ioc a b) :
    IsUnimodalPDF (TauCeti.Probability.uniformPDFReal a b) m := by
  have hab : a < b := lt_of_lt_of_le hm.1 hm.2
  have hba : 0 < b - a := sub_pos.mpr hab
  have hnn : ∀ x, 0 ≤ TauCeti.Probability.uniformPDFReal a b x := by
    intro x
    by_cases hx : x ∈ Set.Ioc a b
    · rw [TauCeti.Probability.uniformPDFReal_of_mem hx]
      positivity
    · rw [TauCeti.Probability.uniformPDFReal_of_notMem hx]
  have heq_ind : TauCeti.Probability.uniformPDFReal a b =
      (Set.Ioc a b).indicator (fun _ ↦ (b - a)⁻¹) := by
    funext x
    by_cases hx : x ∈ Set.Ioc a b
    · rw [TauCeti.Probability.uniformPDFReal_of_mem hx, indicator_of_mem hx]
    · rw [TauCeti.Probability.uniformPDFReal_of_notMem hx, indicator_of_notMem hx]
  have hint : Integrable (TauCeti.Probability.uniformPDFReal a b) := by
    rw [heq_ind, integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hint_eq : ∫ x, TauCeti.Probability.uniformPDFReal a b x = 1 := by
    rw [heq_ind, integral_indicator measurableSet_Ioc, setIntegral_const,
      Real.volume_real_Ioc_of_le hab.le, smul_eq_mul, mul_inv_cancel₀ hba.ne']
  refine ⟨hnn, hint, hint_eq, ?_, ?_⟩
  · intro x hx y hy hxy
    by_cases hy_mem : y ∈ Set.Ioc a b
    · rw [TauCeti.Probability.uniformPDFReal_of_mem hy_mem]
      by_cases hx_mem : x ∈ Set.Ioc a b
      · rw [TauCeti.Probability.uniformPDFReal_of_mem hx_mem]
      · rw [TauCeti.Probability.uniformPDFReal_of_notMem hx_mem]
        positivity
    · have hya : y ≤ a := not_lt.mp fun hay ↦ hy_mem ⟨hay, hy.trans hm.2⟩
      have hxa : x ≤ a := hxy.trans hya
      rw [TauCeti.Probability.uniformPDFReal_of_notMem fun h ↦ hxa.not_gt h.1,
        TauCeti.Probability.uniformPDFReal_of_notMem hy_mem]
  · intro x hx y hy hxy
    by_cases hx_mem : x ∈ Set.Ioc a b
    · rw [TauCeti.Probability.uniformPDFReal_of_mem hx_mem]
      by_cases hy_mem : y ∈ Set.Ioc a b
      · rw [TauCeti.Probability.uniformPDFReal_of_mem hy_mem]
      · rw [TauCeti.Probability.uniformPDFReal_of_notMem hy_mem]
        positivity
    · have hbx : b < x := lt_of_not_ge fun hxb ↦ hx_mem ⟨hm.1.trans_le hx, hxb⟩
      have hby : b < y := hbx.trans_le hxy
      rw [TauCeti.Probability.uniformPDFReal_of_notMem hx_mem,
        TauCeti.Probability.uniformPDFReal_of_notMem fun h ↦ hby.not_ge h.2]

/-- For `a < b`, the closed-interval uniform density `(Set.Icc a b).indicator (fun _ ↦ (b - a)⁻¹)`
is unimodal at every mode `m ∈ [a, b]`. -/
theorem isUnimodalPDF_indicator_Icc_uniform {a b m : ℝ} (hab : a < b) (hm : m ∈ Set.Icc a b) :
    IsUnimodalPDF ((Set.Icc a b).indicator (fun _ ↦ (b - a)⁻¹)) m := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hnn : ∀ x, 0 ≤ (Set.Icc a b).indicator (fun _ : ℝ ↦ (b - a)⁻¹) x := fun x ↦
    indicator_nonneg (fun _ _ ↦ by positivity) x
  have hint : Integrable ((Set.Icc a b).indicator (fun _ : ℝ ↦ (b - a)⁻¹)) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hint_eq : ∫ x, (Set.Icc a b).indicator (fun _ : ℝ ↦ (b - a)⁻¹) x = 1 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le hab.le,
      smul_eq_mul, mul_inv_cancel₀ hba.ne']
  refine ⟨hnn, hint, hint_eq, ?_, ?_⟩
  · intro x hx y hy hxy
    by_cases hy_mem : y ∈ Set.Icc a b
    · rw [indicator_of_mem hy_mem]
      by_cases hx_mem : x ∈ Set.Icc a b
      · rw [indicator_of_mem hx_mem]
      · rw [indicator_of_notMem hx_mem]; positivity
    · have hya : y < a := lt_of_not_ge fun hay ↦ hy_mem ⟨hay, hy.trans hm.2⟩
      rw [indicator_of_notMem (fun h : x ∈ Set.Icc a b ↦ (hxy.trans_lt hya).not_ge h.1),
        indicator_of_notMem hy_mem]
  · intro x hx y hy hxy
    by_cases hx_mem : x ∈ Set.Icc a b
    · rw [indicator_of_mem hx_mem]
      by_cases hy_mem : y ∈ Set.Icc a b
      · rw [indicator_of_mem hy_mem]
      · rw [indicator_of_notMem hy_mem]; positivity
    · have hbx : b < x := lt_of_not_ge fun hxb ↦ hx_mem ⟨hm.1.trans hx, hxb⟩
      rw [indicator_of_notMem hx_mem,
        indicator_of_notMem (fun h : y ∈ Set.Icc a b ↦ (hbx.trans_le hxy).not_ge h.2)]

/-- For `a < b` and any `m ∈ [a, b]`, `TauCeti.Probability.uniformMeasure a b` is a unimodal
probability measure with mode `m`. -/
theorem isUnimodalMeasure_uniformMeasure {a b m : ℝ} (hab : a < b) (hm : m ∈ Set.Icc a b) :
    IsUnimodalMeasure (TauCeti.Probability.uniformMeasure a b) m := by
  refine ⟨(Set.Icc a b).indicator (fun _ ↦ (b - a)⁻¹),
    isUnimodalPDF_indicator_Icc_uniform hab hm, ?_⟩
  rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
  refine withDensity_congr_ae ?_
  have hae : ∀ᵐ x : ℝ, x ≠ a := Measure.ae_ne volume a
  filter_upwards [hae] with x hxa
  rw [TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal]
  congr 1
  by_cases hx : x ∈ Set.Ioc a b
  · have hx_cc : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2⟩
    rw [TauCeti.Probability.uniformPDFReal_of_mem hx, indicator_of_mem hx_cc]
  · rw [TauCeti.Probability.uniformPDFReal_of_notMem hx, indicator_of_notMem]
    rintro (⟨hax, hxb⟩ : x ∈ Set.Icc a b)
    exact hx ⟨lt_of_le_of_ne hax (Ne.symm hxa), hxb⟩

/-- The standard uniform measure `TauCeti.Probability.uniformMeasure 0 1` is unimodal at every mode
`m ∈ [0, 1]`. -/
theorem isUnimodalMeasure_uniformMeasure_zero_one {m : ℝ} (hm : m ∈ Set.Icc 0 1) :
    IsUnimodalMeasure (TauCeti.Probability.uniformMeasure 0 1) m :=
  isUnimodalMeasure_uniformMeasure zero_lt_one hm

/-- For every mean `m : ℝ` and positive variance `0 < v`, `gaussianPDFReal m v` is a unimodal
probability density with mode `m`. -/
theorem isUnimodalPDF_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    IsUnimodalPDF (gaussianPDFReal m v) m := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr hv
  refine ⟨gaussianPDFReal_nonneg m v, integrable_gaussianPDFReal m v,
    integral_gaussianPDFReal_eq_one m hv.ne', ?_, ?_⟩
  · intro x hx y hy hxy
    rw [gaussianPDFReal, gaussianPDFReal]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hsq : (y - m) ^ 2 ≤ (x - m) ^ 2 := by nlinarith [show x ≤ m from hx, show y ≤ m from hy]
    have hneg : -(x - m) ^ 2 ≤ -(y - m) ^ 2 := neg_le_neg hsq
    exact div_le_div_of_nonneg_right hneg (by positivity)
  · intro x hx y hy hxy
    rw [gaussianPDFReal, gaussianPDFReal]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hsq : (x - m) ^ 2 ≤ (y - m) ^ 2 := by nlinarith [show m ≤ x from hx, show m ≤ y from hy]
    have hneg : -(y - m) ^ 2 ≤ -(x - m) ^ 2 := neg_le_neg hsq
    exact div_le_div_of_nonneg_right hneg (by positivity)

/-- For every positive variance `0 < v`, the centered Gaussian density `gaussianPDFReal 0 v` is a
symmetric unimodal probability density. -/
theorem isSymmUnimodalPDF_gaussianPDFReal {v : ℝ≥0} (hv : 0 < v) :
    IsSymmUnimodalPDF (gaussianPDFReal 0 v) := by
  refine ⟨isUnimodalPDF_gaussianPDFReal 0 hv, fun x ↦ ?_⟩
  simp only [gaussianPDFReal, sub_zero, neg_sq]

/-- For every mean `m : ℝ` and positive variance `0 < v`, `gaussianReal m v` is a unimodal
probability measure with mode `m`. -/
theorem isUnimodalMeasure_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    IsUnimodalMeasure (gaussianReal m v) m := by
  refine ⟨gaussianPDFReal m v, isUnimodalPDF_gaussianPDFReal m hv, ?_⟩
  rw [gaussianReal_of_var_ne_zero m hv.ne', gaussianPDF_def]

/-- Balanced two-component Gaussian mixture density
`(1 / 2) * gaussianPDFReal (-2) 1 x + (1 / 2) * gaussianPDFReal 2 1 x`, serving as a smooth
bimodal probability density counterexample that is not unimodal for any mode `m : ℝ`. -/
def bimodalGaussianDensity (x : ℝ) : ℝ :=
  (1 / 2) * gaussianPDFReal (-2) 1 x + (1 / 2) * gaussianPDFReal 2 1 x

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.bimodalGaussianDensity`. -/
theorem bimodalGaussianDensity_def :
    bimodalGaussianDensity =
      fun x ↦ (1 / 2) * gaussianPDFReal (-2) 1 x + (1 / 2) * gaussianPDFReal 2 1 x := by
  funext x
  rw [bimodalGaussianDensity]

@[simp, grind =]
theorem bimodalGaussianDensity_apply (x : ℝ) :
    bimodalGaussianDensity x =
      (1 / 2) * gaussianPDFReal (-2) 1 x + (1 / 2) * gaussianPDFReal 2 1 x := by
  rw [bimodalGaussianDensity]

/-- `bimodalGaussianDensity` is nonnegative, integrable, and integrates to `1` on `ℝ`. -/
theorem bimodalGaussianDensity_is_pdf :
    (∀ x, 0 ≤ bimodalGaussianDensity x) ∧ Integrable bimodalGaussianDensity ∧
      ∫ x, bimodalGaussianDensity x = 1 := by
  refine ⟨fun x ↦ add_nonneg (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg (-2) 1 x))
      (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg 2 1 x)),
    ((integrable_gaussianPDFReal (-2) 1).const_mul (1 / 2)).add
      ((integrable_gaussianPDFReal 2 1).const_mul (1 / 2)), ?_⟩
  rw [bimodalGaussianDensity_def, integral_add
    ((integrable_gaussianPDFReal (-2) 1).const_mul (1 / 2))
    ((integrable_gaussianPDFReal 2 1).const_mul (1 / 2)),
    integral_const_mul, integral_const_mul,
    integral_gaussianPDFReal_eq_one (-2) one_ne_zero,
    integral_gaussianPDFReal_eq_one 2 one_ne_zero]
  norm_num

private lemma bimodalGaussianDensity_zero_lt_two :
    bimodalGaussianDensity 0 < bimodalGaussianDensity 2 ∧
      bimodalGaussianDensity 0 < bimodalGaussianDensity (-2) := by
  have hc_pos : 0 < (Real.sqrt (2 * Real.pi * (1 : ℝ)))⁻¹ := by positivity
  have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by
    have h := Real.add_one_le_exp (2 : ℝ)
    linarith
  have hexp_neg2 : Real.exp (-2) < 1 / 2 := by
    rw [Real.exp_neg]
    have h3 : (3 : ℝ)⁻¹ < 1 / 2 := by norm_num
    exact (inv_anti₀ (by norm_num) hexp2).trans_lt h3
  have h0 : bimodalGaussianDensity 0 =
      (Real.sqrt (2 * Real.pi * (1 : ℝ)))⁻¹ * Real.exp (-2) := by
    simp only [bimodalGaussianDensity_apply, gaussianPDFReal, NNReal.coe_one]
    ring_nf
  have h2 : (1 / 2) * (Real.sqrt (2 * Real.pi * (1 : ℝ)))⁻¹ < bimodalGaussianDensity 2 := by
    simp only [bimodalGaussianDensity_apply, gaussianPDFReal, NNReal.coe_one]
    have hpos_tail :
        0 < (1 / 2) * ((Real.sqrt (2 * Real.pi * (1 : ℝ)))⁻¹ *
          Real.exp (-(2 - -2) ^ 2 / (2 * (1 : ℝ)))) := by positivity
    have hmain :
        (1 / 2) * ((Real.sqrt (2 * Real.pi * (1 : ℝ)))⁻¹ *
          Real.exp (-(2 - 2) ^ 2 / (2 * (1 : ℝ)))) =
          (1 / 2) * (Real.sqrt (2 * Real.pi * (1 : ℝ)))⁻¹ := by
      simp
    linarith
  have hsymm : bimodalGaussianDensity (-2) = bimodalGaussianDensity 2 := by
    simp only [bimodalGaussianDensity_apply, gaussianPDFReal, NNReal.coe_one]
    ring_nf
  have hlt2 : bimodalGaussianDensity 0 < bimodalGaussianDensity 2 := by
    rw [h0]
    calc (Real.sqrt (2 * Real.pi * (1 : ℝ)))⁻¹ * Real.exp (-2)
        < (Real.sqrt (2 * Real.pi * (1 : ℝ)))⁻¹ * (1 / 2) :=
          mul_lt_mul_of_pos_left hexp_neg2 hc_pos
      _ = (1 / 2) * (Real.sqrt (2 * Real.pi * (1 : ℝ)))⁻¹ := mul_comm _ _
      _ < bimodalGaussianDensity 2 := h2
  exact ⟨hlt2, hsymm ▸ hlt2⟩

/-- `bimodalGaussianDensity` is not a unimodal probability density for any mode `m : ℝ`. -/
theorem not_isUnimodalPDF_bimodalGaussianDensity (m : ℝ) :
    ¬ IsUnimodalPDF bimodalGaussianDensity m := by
  intro hf
  obtain ⟨hlt_pos, hlt_neg⟩ := bimodalGaussianDensity_zero_lt_two
  rcases le_total 0 m with hm | hm
  · have hle : bimodalGaussianDensity (-2) ≤ bimodalGaussianDensity 0 :=
      hf.monotoneOn (by linarith : (-2 : ℝ) ≤ m) hm (by norm_num)
    exact hlt_neg.not_ge hle
  · have hle : bimodalGaussianDensity 2 ≤ bimodalGaussianDensity 0 :=
      hf.antitoneOn hm (by linarith : m ≤ (2 : ℝ)) (by norm_num)
    exact hlt_pos.not_ge hle

/-- The probability measure with density `bimodalGaussianDensity` is not a unimodal measure for any
candidate mode `m : ℝ`, showing that `IsUnimodalMeasure` is not closed under convex mixtures. -/
theorem not_isUnimodalMeasure_withDensity_bimodalGaussianDensity (m : ℝ) :
    ¬ IsUnimodalMeasure
      (volume.withDensity (fun x ↦ ENNReal.ofReal (bimodalGaussianDensity x))) m := by
  rintro ⟨g, hg, hμ⟩
  have hcont : Continuous bimodalGaussianDensity := by
    rw [bimodalGaussianDensity_def]
    simp only [gaussianPDFReal_def]
    fun_prop
  obtain ⟨hlt_pos, hlt_neg⟩ := bimodalGaussianDensity_zero_lt_two
  have hae_ofReal : (fun x ↦ ENNReal.ofReal (bimodalGaussianDensity x)) =ᵐ[volume]
      (fun x ↦ ENNReal.ofReal (g x)) :=
    (withDensity_eq_iff_of_sigmaFinite
      hcont.measurable.ennreal_ofReal.aemeasurable
      hg.measurable.ennreal_ofReal.aemeasurable).mp hμ
  have hae : bimodalGaussianDensity =ᵐ[volume] g := by
    filter_upwards [hae_ofReal] with x hx
    exact (ENNReal.ofReal_eq_ofReal_iff (bimodalGaussianDensity_is_pdf.1 x) (hg.nonneg x)).mp hx
  have hexists_eq : ∀ a b : ℝ, a < b → ∃ x ∈ Set.Ioo a b, g x = bimodalGaussianDensity x := by
    intro a b hab
    by_contra! hne
    have hnull : volume (Set.Ioo a b) = 0 :=
      measure_mono_null (fun x hx ↦ (hne x hx).symm) (ae_iff.mp hae)
    rw [Real.volume_Ioo] at hnull
    have : b - a ≤ 0 := ENNReal.ofReal_eq_zero.mp hnull
    linarith
  rcases le_total 0 m with hm | hm
  · set δ := (bimodalGaussianDensity (-2) - bimodalGaussianDensity 0) / 3
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.continuousAt_iff.mp hcont.continuousAt δ hδ
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousAt_iff.mp hcont.continuousAt δ hδ
    set η := min (1 / 2) (min r₁ r₂)
    have hη : 0 < η := lt_min (by norm_num) (lt_min hr₁ hr₂)
    obtain ⟨x₁, hx₁, hgx₁⟩ := hexists_eq (-2 - η) (-2) (by linarith)
    obtain ⟨x₂, hx₂, hgx₂⟩ := hexists_eq (-η) 0 (by linarith)
    have hx₁_dist : dist x₁ (-2) < r₁ := by
      rw [Real.dist_eq, abs_lt]
      have : η ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
      exact ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩
    have hx₂_dist : dist x₂ 0 < r₂ := by
      rw [Real.dist_eq, abs_lt]
      have : η ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩
    have hb₁ := abs_lt.mp (Real.dist_eq (bimodalGaussianDensity x₁) (bimodalGaussianDensity (-2)) ▸
      hball₁ hx₁_dist)
    have hb₂ := abs_lt.mp (Real.dist_eq (bimodalGaussianDensity x₂) (bimodalGaussianDensity 0) ▸
      hball₂ hx₂_dist)
    have hle : g x₁ ≤ g x₂ :=
      hg.monotoneOn (by linarith [hx₁.2] : x₁ ≤ m) (by linarith [hx₂.2] : x₂ ≤ m)
        (by linarith [hx₁.2, hx₂.1, show η ≤ 1 / 2 from min_le_left _ _])
    rw [hgx₁, hgx₂] at hle
    dsimp only [δ] at hb₁ hb₂
    linarith
  · set δ := (bimodalGaussianDensity 2 - bimodalGaussianDensity 0) / 3
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.continuousAt_iff.mp hcont.continuousAt δ hδ
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousAt_iff.mp hcont.continuousAt δ hδ
    set η := min (1 / 2) (min r₁ r₂)
    have hη : 0 < η := lt_min (by norm_num) (lt_min hr₁ hr₂)
    obtain ⟨x₁, hx₁, hgx₁⟩ := hexists_eq 0 η (by linarith)
    obtain ⟨x₂, hx₂, hgx₂⟩ := hexists_eq 2 (2 + η) (by linarith)
    have hx₁_dist : dist x₁ 0 < r₁ := by
      rw [Real.dist_eq, abs_lt]
      have : η ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
      exact ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩
    have hx₂_dist : dist x₂ 2 < r₂ := by
      rw [Real.dist_eq, abs_lt]
      have : η ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩
    have hb₁ := abs_lt.mp (Real.dist_eq (bimodalGaussianDensity x₁) (bimodalGaussianDensity 0) ▸
      hball₁ hx₁_dist)
    have hb₂ := abs_lt.mp (Real.dist_eq (bimodalGaussianDensity x₂) (bimodalGaussianDensity 2) ▸
      hball₂ hx₂_dist)
    have hle : g x₂ ≤ g x₁ :=
      hg.antitoneOn (by linarith [hx₁.1] : m ≤ x₁) (by linarith [hx₂.1] : m ≤ x₂)
        (by linarith [hx₁.2, hx₂.1, show η ≤ 1 / 2 from min_le_left _ _])
    rw [hgx₁, hgx₂] at hle
    dsimp only [δ] at hb₁ hb₂
    linarith

end Witnesses

end PaperLib.ProbabilityTheory
