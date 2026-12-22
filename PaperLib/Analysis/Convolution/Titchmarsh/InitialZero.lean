module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Convolution.Basic
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Forward Convolution Bridges and Initial-Vanishing Length

This module develops the forward-convolution bridges and initial-vanishing calculus near `0` on
`(0, T)` for Mathlib's causal convolution `MeasureTheory.posConvolution`:

1. **Forward convolution bridges**: interval-integral evaluation, commutativity, whole-line
   convolution truncation identities, `L¹(0, T)` integrability, and `C([0, T])` continuity for
   `posConvolution f g (mul ℝ ℝ) volume`.
2. **Initial-vanishing set and length**: `MeasureTheory.initialZeroSet` and
   `MeasureTheory.initialZeroLen`, sharp almost-everywhere vanishing on `(0, initialZeroLen T f)`,
   order characterization `ℓ ≤ initialZeroLen T f ↔ f =ᵐ[...] 0`, multiplier invariance, horizon
   restriction, and causal sufficiency.
3. **Regularity criteria and witnesses**: step-function evaluation, right-hand iterated derivative
   and real-analytic vanishing criteria, and flat `C^∞` Cauchy witnesses realizing any prescribed
   initial-vanishing length and exact causal additivity.

## Main declarations

* `MeasureTheory.posConvolution_zero`, `MeasureTheory.posConvolution_apply_of_nonpos`,
  `MeasureTheory.posConvolution_apply_of_pos`, `MeasureTheory.posConvolution_mul_apply_of_pos`,
  `MeasureTheory.posConvolution_mul_eq_intervalIntegral_of_nonneg`,
  `MeasureTheory.posConvolution_mul_eq_intervalIntegral_swap_of_nonneg`,
  `MeasureTheory.posConvolution_mul_comm`,
  `MeasureTheory.posConvolution_mul_eq_convolution_of_nonpos`,
  `MeasureTheory.convolution_mul_eq_zero_of_nonpos`,
  `MeasureTheory.posConvolution_mul_eq_convolution_indicator_Ioo`,
  `MeasureTheory.continuous_convolution_mul_of_integrable_of_bdd`,
  `MeasureTheory.integrable_and_bdd_indicator_Ioo_of_continuousOn`,
  `MeasureTheory.integrableOn_posConvolution_Ioo`,
  `MeasureTheory.continuousOn_posConvolution_Icc`
* `MeasureTheory.initialZeroSet`, `MeasureTheory.initialZeroLen`,
  `MeasureTheory.ae_eq_zero_on_initialZeroLen`, `MeasureTheory.le_initialZeroLen_iff`,
  `MeasureTheory.min_le_initialZeroLen_posConvolution`,
  `MeasureTheory.initialZeroLen_indicator_Ioi`,
  `MeasureTheory.initialZeroLen_eq_zero_of_iteratedDerivWithin_ne_zero`,
  `MeasureTheory.initialZeroLen_eq_zero_of_analyticOnNhd_Ico`,
  `MeasureTheory.initialZeroLen_expNegInvGlue_sub`,
  `MeasureTheory.exists_contDiff_initialZeroLen_eq`,
  `MeasureTheory.posConvolution_expNegInvGlue_sub_pos`,
  `MeasureTheory.initialZeroLen_posConvolution_expNegInvGlue_sub`

## References

* Anani Kwassi, *Analytical approximations in short times of exact operational solutions to
  reaction diffusion problems on bounded intervals*, arXiv:2305.12911 (2023) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Set Filter ContinuousLinearMap
open scoped Topology Convolution ContDiff

/-! ### Forward Convolution Evaluation and Truncation Bridges -/

section PosConvolutionBasic

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E'] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ E'] [NormedSpace ℝ F]

/-- For `x ≤ 0`, the forward convolution `posConvolution f g L ν x` vanishes. -/
theorem posConvolution_apply_of_nonpos (f : ℝ → E) (g : ℝ → E') (L : E →L[ℝ] E' →L[ℝ] F)
    (ν : Measure ℝ) {x : ℝ} (hx : x ≤ 0) : posConvolution f g L ν x = 0 :=
  indicator_of_notMem (notMem_Ioi.mpr hx) _

/-- At `0`, the forward convolution `posConvolution f g L ν 0` vanishes. -/
@[simp]
theorem posConvolution_zero (f : ℝ → E) (g : ℝ → E') (L : E →L[ℝ] E' →L[ℝ] F) (ν : Measure ℝ) :
    posConvolution f g L ν 0 = 0 := posConvolution_apply_of_nonpos f g L ν le_rfl

/-- For `0 < x`, `posConvolution f g L ν x = ∫ t in 0..x, L (f t) (g (x - t)) ∂ν`. -/
theorem posConvolution_apply_of_pos (f : ℝ → E) (g : ℝ → E') (L : E →L[ℝ] E' →L[ℝ] F)
    (ν : Measure ℝ) {x : ℝ} (hx : 0 < x) :
    posConvolution f g L ν x = ∫ t in (0 : ℝ)..x, L (f t) (g (x - t)) ∂ν :=
  indicator_of_mem (mem_Ioi.mpr hx) _

end PosConvolutionBasic

section PosConvolutionReal

private lemma indicator_Ioo_eq_zero_of_nonpos (T : ℝ) (f : ℝ → ℝ) :
    ∀ x ≤ 0, (Ioo 0 T).indicator f x = 0 :=
  fun _ hx ↦ indicator_of_notMem (fun h : _ ∈ Ioo 0 T ↦ hx.not_gt h.1) f

/-- For `0 < τ`, `posConvolution f g (mul ℝ ℝ) volume τ = ∫ s in 0..τ, f s * g (τ - s)`. -/
theorem posConvolution_mul_apply_of_pos (f g : ℝ → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    posConvolution f g (mul ℝ ℝ) volume τ = ∫ s in (0 : ℝ)..τ, f s * g (τ - s) :=
  posConvolution_apply_of_pos f g (mul ℝ ℝ) volume hτ

/-- For `0 ≤ τ`, `posConvolution f g (mul ℝ ℝ) volume τ = ∫ s in 0..τ, f s * g (τ - s)`. -/
theorem posConvolution_mul_eq_intervalIntegral_of_nonneg (f g : ℝ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    posConvolution f g (mul ℝ ℝ) volume τ = ∫ s in (0 : ℝ)..τ, f s * g (τ - s) := by
  rcases eq_or_lt_of_le hτ with rfl | hpos; · simp
  exact posConvolution_mul_apply_of_pos f g hpos

/-- Reflected formula: for `0 ≤ τ`, `posConvolution f g (mul ℝ ℝ) volume τ` equals
`∫ s in 0..τ, f (τ - s) * g s`. -/
theorem posConvolution_mul_eq_intervalIntegral_swap_of_nonneg (f g : ℝ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    posConvolution f g (mul ℝ ℝ) volume τ = ∫ s in (0 : ℝ)..τ, f (τ - s) * g s := by
  rw [posConvolution_mul_eq_intervalIntegral_of_nonneg f g hτ]
  simpa only [sub_self, sub_zero, sub_sub_cancel] using
    (intervalIntegral.integral_comp_sub_left (fun u ↦ f u * g (τ - u)) τ (a := 0) (b := τ)).symm

/-- Commutativity of scalar forward convolution on `ℝ` with respect to Lebesgue measure. -/
theorem posConvolution_mul_comm (f g : ℝ → ℝ) :
    posConvolution f g (mul ℝ ℝ) volume = posConvolution g f (mul ℝ ℝ) volume := by
  ext τ; rcases le_or_gt τ 0 with hτ | hτ
  · rw [posConvolution_apply_of_nonpos _ _ _ _ hτ, posConvolution_apply_of_nonpos _ _ _ _ hτ]
  · rw [posConvolution_mul_eq_intervalIntegral_swap_of_nonneg f g hτ.le,
      posConvolution_mul_eq_intervalIntegral_of_nonneg g f hτ.le]
    exact intervalIntegral.integral_congr fun s _ ↦ mul_comm (f (τ - s)) (g s)

/-- If `f` and `g` vanish on `(-∞, 0]`, then their forward convolution agrees with their whole-line
convolution on `ℝ`. -/
theorem posConvolution_mul_eq_convolution_of_nonpos {f g : ℝ → ℝ}
    (hf : ∀ x ≤ 0, f x = 0) (hg : ∀ x ≤ 0, g x = 0) :
    posConvolution f g (mul ℝ ℝ) volume = f ⋆[mul ℝ ℝ, volume] g := by
  have h_ind : ∀ u : ℝ → ℝ, (∀ x ≤ 0, u x = 0) → (Ioi (0 : ℝ)).indicator u = u := fun u hu ↦ by
    ext x; by_cases hx : 0 < x
    · exact indicator_of_mem (mem_Ioi.mpr hx) u
    · exact (indicator_of_notMem (mem_Ioi.not.mpr hx) u).trans (hu x (not_lt.mp hx)).symm
  rw [posConvolution_eq_convolution_indicator f g (mul ℝ ℝ) volume, h_ind f hf, h_ind g hg]

/-- If `f` and `g` vanish on `(-∞, 0]`, then their whole-line convolution vanishes on `(-∞, 0]`. -/
theorem convolution_mul_eq_zero_of_nonpos {f g : ℝ → ℝ}
    (hf : ∀ x ≤ 0, f x = 0) (hg : ∀ x ≤ 0, g x = 0) {x : ℝ} (hx : x ≤ 0) :
    (f ⋆[mul ℝ ℝ, volume] g) x = 0 := by
  rw [← posConvolution_mul_eq_convolution_of_nonpos hf hg]
  exact posConvolution_apply_of_nonpos _ _ _ _ hx

/-- For `0 ≤ τ ≤ T`, the forward convolution of `f` and `g` at `τ` equals the whole-line
convolution of their `(0, T)`-truncations `(Set.Ioo 0 T).indicator f` and
`(Set.Ioo 0 T).indicator g`. -/
theorem posConvolution_mul_eq_convolution_indicator_Ioo {T : ℝ} (f g : ℝ → ℝ) {τ : ℝ}
    (h0 : 0 ≤ τ) (hT : τ ≤ T) :
    posConvolution f g (mul ℝ ℝ) volume τ =
      ((Ioo 0 T).indicator f ⋆[mul ℝ ℝ, volume] (Ioo 0 T).indicator g) τ := by
  rw [← posConvolution_mul_eq_convolution_of_nonpos (indicator_Ioo_eq_zero_of_nonpos T f)
    (indicator_Ioo_eq_zero_of_nonpos T g)]
  rcases eq_or_lt_of_le h0 with rfl | hpos; · simp
  rw [posConvolution_mul_apply_of_pos _ _ hpos, posConvolution_mul_apply_of_pos _ _ hpos,
    intervalIntegral.integral_of_le hpos.le, intervalIntegral.integral_of_le hpos.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le hT⟩
  have htsT : τ - s ∈ Ioo 0 T := ⟨sub_pos.mpr hs.2, (sub_lt_self τ hs.1).trans_le hT⟩
  rw [indicator_of_mem hsT, indicator_of_mem htsT]

/-- The scalar Lebesgue convolution of an `L¹` function and a uniformly bounded measurable function
on `ℝ` is continuous. -/
theorem continuous_convolution_mul_of_integrable_of_bdd {f g : ℝ → ℝ} {M : ℝ}
    (hf : Integrable f volume) (hg : AEStronglyMeasurable g volume) (hgM : ∀ x, ‖g x‖ ≤ M) :
    Continuous (f ⋆[mul ℝ ℝ, volume] g) := by
  rw [continuous_iff_continuousAt]; intro x₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) (by
    simpa only [zero_mul] using
      (hf.comp_neg.tendsto_integral_norm_translate_sub tendsto_id (b := x₀)).mul_const M)
  have hex (y : ℝ) : Integrable (fun t ↦ f (y - t) * g t) volume := by
    simpa only [mul_apply', sub_sub_cancel] using
      (convolutionExists_of_integrable_of_ae_norm_le (mul ℝ ℝ) hf hg (.of_forall hgM)
        y).integrable.comp_sub_left y
  rw [convolution_eq_swap, convolution_eq_swap]
  simp only [mul_apply']
  rw [← integral_sub (hex x) (hex x₀), ← integral_mul_const]
  refine norm_integral_le_of_norm_le (((hf.comp_neg.comp_sub_right x).sub
    (hf.comp_neg.comp_sub_right x₀)).norm.mul_const M) (.of_forall fun t ↦ ?_)
  simpa only [Function.comp_apply, id_eq, neg_sub, ← sub_mul, norm_mul] using
    mul_le_mul_of_nonneg_left (hgM t) (norm_nonneg _)

/-- The truncation `(Set.Ioo 0 T).indicator u` of a function continuous on `[0, T]` is integrable
and uniformly bounded on `ℝ`. -/
theorem integrable_and_bdd_indicator_Ioo_of_continuousOn {T : ℝ} {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 T)) :
    Integrable ((Ioo 0 T).indicator u) volume ∧
      ∃ M ≥ 0, ∀ x, ‖(Ioo 0 T).indicator u x‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine ⟨(integrable_indicator_iff measurableSet_Ioo).mpr
    ((hu.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self),
    max M₀ 0, le_max_right M₀ 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ Ioo 0 T
  · rw [indicator_of_mem hx]; exact (hM₀ x (Ioo_subset_Icc_self hx)).trans (le_max_left _ _)
  · simp [hx]

/-- If `f, g ∈ L¹(0, T)`, then `posConvolution f g (mul ℝ ℝ) volume ∈ L¹(0, T)`. -/
theorem integrableOn_posConvolution_Ioo {T : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 T)) (hg : IntegrableOn g (Ioo 0 T)) :
    IntegrableOn (posConvolution f g (mul ℝ ℝ) volume) (Ioo 0 T) :=
  ((((integrable_indicator_iff measurableSet_Ioo).mpr hf).integrable_convolution (mul ℝ ℝ)
    ((integrable_indicator_iff measurableSet_Ioo).mpr hg)).integrableOn).congr_fun
    (fun _ hτ ↦ (posConvolution_mul_eq_convolution_indicator_Ioo f g hτ.1.le hτ.2.le).symm)
    measurableSet_Ioo

/-- If `f` and `g` are continuous on `[0, T]`, then `posConvolution f g (mul ℝ ℝ) volume` is
continuous on `[0, T]`. -/
theorem continuousOn_posConvolution_Icc {T : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T)) :
    ContinuousOn (posConvolution f g (mul ℝ ℝ) volume) (Icc 0 T) := by
  obtain ⟨hA_int, _⟩ := integrable_and_bdd_indicator_Ioo_of_continuousOn hf
  obtain ⟨hB_int, _, _, hB_bdd⟩ := integrable_and_bdd_indicator_Ioo_of_continuousOn hg
  exact (continuous_convolution_mul_of_integrable_of_bdd hA_int hB_int.aestronglyMeasurable
    hB_bdd).continuousOn.congr fun _ hτ ↦
      posConvolution_mul_eq_convolution_indicator_Ioo f g hτ.1 hτ.2

end PosConvolutionReal

/-! ### Initial-Vanishing Set and Length -/

section InitialZeroLength

/-- Set of lengths `ℓ ∈ (0, T)` on which `f` vanishes Lebesgue-almost everywhere on `(0, ℓ)`. -/
def initialZeroSet (T : ℝ) (f : ℝ → ℝ) : Set ℝ :=
  {ℓ | ℓ ∈ Set.Ioo 0 T ∧ f =ᵐ[volume.restrict (Set.Ioo 0 ℓ)] 0}

/-- Definitional formula for `MeasureTheory.initialZeroSet`. -/
lemma initialZeroSet_def (T : ℝ) (f : ℝ → ℝ) :
    initialZeroSet T f = {ℓ | ℓ ∈ Set.Ioo 0 T ∧ f =ᵐ[volume.restrict (Set.Ioo 0 ℓ)] 0} := by
  rw [initialZeroSet]

/-- Membership characterization for `MeasureTheory.initialZeroSet`. -/
@[simp, grind =]
lemma mem_initialZeroSet_iff {T ℓ : ℝ} {f : ℝ → ℝ} :
    ℓ ∈ initialZeroSet T f ↔ ℓ ∈ Set.Ioo 0 T ∧ f =ᵐ[volume.restrict (Set.Ioo 0 ℓ)] 0 := by
  rw [initialZeroSet_def, mem_ofPred]

/-- Initial-vanishing length `ℓ_T(f)`: supremum of `initialZeroSet T f` (which equals `0` when
`initialZeroSet T f = ∅`). -/
noncomputable def initialZeroLen (T : ℝ) (f : ℝ → ℝ) : ℝ :=
  sSup (initialZeroSet T f)

/-- Definitional formula for `MeasureTheory.initialZeroLen`. -/
@[grind =]
lemma initialZeroLen_def (T : ℝ) (f : ℝ → ℝ) :
    initialZeroLen T f = sSup (initialZeroSet T f) := by
  rw [initialZeroLen]

private lemma initialZeroSet_bddAbove (T : ℝ) (f : ℝ → ℝ) : BddAbove (initialZeroSet T f) :=
  ⟨T, fun _ hℓ ↦ (mem_initialZeroSet_iff.mp hℓ).1.2.le⟩

/-- Whenever `T ≤ 0`, `initialZeroLen T f = 0`. -/
theorem initialZeroLen_of_nonpos {T : ℝ} (hT : T ≤ 0) (f : ℝ → ℝ) : initialZeroLen T f = 0 := by
  have hempty : initialZeroSet T f = ∅ := eq_empty_of_forall_notMem fun ℓ hℓ ↦ by
    obtain ⟨⟨h1, h2⟩, _⟩ := mem_initialZeroSet_iff.mp hℓ; linarith
  rw [initialZeroLen_def, hempty, Real.sSup_empty]

/-- At horizon `0`, `initialZeroLen 0 f = 0`. -/
@[simp]
theorem initialZeroLen_zero_left (f : ℝ → ℝ) : initialZeroLen 0 f = 0 :=
  initialZeroLen_of_nonpos le_rfl f

/-- Nonnegativity `0 ≤ initialZeroLen T f` for all `T` and `f`. -/
theorem initialZeroLen_nonneg (T : ℝ) (f : ℝ → ℝ) : 0 ≤ initialZeroLen T f := by
  rw [initialZeroLen_def]
  exact Real.sSup_nonneg fun _ hℓ ↦ (mem_initialZeroSet_iff.mp hℓ).1.1.le

/-- Upper bound `initialZeroLen T f ≤ T` for `0 ≤ T`. -/
theorem initialZeroLen_le {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) : initialZeroLen T f ≤ T := by
  rw [initialZeroLen_def]
  exact Real.sSup_le (fun _ hℓ ↦ (mem_initialZeroSet_iff.mp hℓ).1.2.le) hT

private lemma le_initialZeroLen_of_mem {T ℓ : ℝ} {f : ℝ → ℝ} (hℓ : ℓ ∈ initialZeroSet T f) :
    ℓ ≤ initialZeroLen T f :=
  initialZeroLen_def T f ▸ le_csSup (initialZeroSet_bddAbove T f) hℓ

/-- Sharp almost-everywhere vanishing: `f` vanishes Lebesgue-almost everywhere on
`(0, initialZeroLen T f)`. -/
theorem ae_eq_zero_on_initialZeroLen (T : ℝ) (f : ℝ → ℝ) :
    f =ᵐ[volume.restrict (Ioo 0 (initialZeroLen T f))] 0 := by
  by_cases h : (initialZeroSet T f).Nonempty
  · set L := initialZeroLen T f
    have h_union : Ioo 0 L = ⋃ n : ℕ, Ioo 0 (L - 1 / ((n : ℝ) + 1)) := by
      ext x; simp only [mem_Ioo, mem_iUnion]
      refine ⟨fun ⟨hx0, hxL⟩ ↦ ?_, fun ⟨n, hx0, hxn⟩ ↦ ⟨hx0, ?_⟩⟩
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hxL); exact ⟨n, hx0, by linarith⟩
      · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [EventuallyEq, h_union, ae_restrict_iUnion_iff]; intro n
    have h_lt : L - 1 / ((n : ℝ) + 1) < sSup (initialZeroSet T f) := by
      rw [← initialZeroLen_def]; have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨ℓ, hℓ_mem, hℓ_gt⟩ := exists_lt_of_lt_csSup h h_lt
    exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hℓ_gt.le)
      (mem_initialZeroSet_iff.mp hℓ_mem).2
  · rw [initialZeroLen_def, not_nonempty_iff_eq_empty.mp h, Real.sSup_empty, Ioo_self,
      Measure.restrict_empty]; simp [EventuallyEq]

/-- Order equivalence: for `ℓ ≤ T`, `ℓ ≤ initialZeroLen T f ↔ f =ᵐ[volume.restrict (Ioo 0 ℓ)] 0`. -/
theorem le_initialZeroLen_iff {T ℓ : ℝ} {f : ℝ → ℝ} (hℓT : ℓ ≤ T) :
    ℓ ≤ initialZeroLen T f ↔ f =ᵐ[volume.restrict (Ioo 0 ℓ)] 0 := by
  refine ⟨fun hle ↦ ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hle)
    (ae_eq_zero_on_initialZeroLen T f), fun hzero ↦ le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_⟩
  rcases le_or_gt x 0 with hx0 | hx0
  · exact hx0.trans (initialZeroLen_nonneg T f)
  · exact le_initialZeroLen_of_mem (mem_initialZeroSet_iff.mpr ⟨⟨hx0, hx.trans_le hℓT⟩,
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hx.le) hzero⟩)

/-- Full-interval vanishing characterization: for `0 ≤ T`, `initialZeroLen T f = T` iff `f`
vanishes almost everywhere on `(0, T)`. -/
theorem initialZeroLen_eq_self_iff {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) :
    initialZeroLen T f = T ↔ f =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
  rw [← le_initialZeroLen_iff le_rfl]
  exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (initialZeroLen_le hT f) h⟩

/-- For `0 ≤ T`, the identically zero function has `initialZeroLen T 0 = T`. -/
@[simp]
theorem initialZeroLen_zero_right {T : ℝ} (hT : 0 ≤ T) : initialZeroLen T 0 = T :=
  (initialZeroLen_eq_self_iff hT 0).mpr EventuallyEq.rfl

/-- Characterization of zero initial-vanishing length: `initialZeroLen T f = 0` iff `f` fails to
vanish almost everywhere on `(0, ℓ)` for every `ℓ ∈ (0, T)`. -/
theorem initialZeroLen_eq_zero_iff (T : ℝ) (f : ℝ → ℝ) :
    initialZeroLen T f = 0 ↔ ∀ ℓ ∈ Ioo 0 T, ¬ f =ᵐ[volume.restrict (Ioo 0 ℓ)] 0 := by
  refine ⟨fun h0 ℓ hℓ hzero ↦ ?_, fun hall ↦ ?_⟩
  · have hle := le_initialZeroLen_of_mem (mem_initialZeroSet_iff.mpr ⟨hℓ, hzero⟩)
    linarith [hℓ.1]
  · have hempty : initialZeroSet T f = ∅ := eq_empty_of_forall_notMem fun ℓ hℓ ↦
      hall ℓ (mem_initialZeroSet_iff.mp hℓ).1 (mem_initialZeroSet_iff.mp hℓ).2
    rw [initialZeroLen_def, hempty, Real.sSup_empty]

/-- Almost-everywhere congruence on `(0, T)` preserves `initialZeroLen`. -/
theorem initialZeroLen_congr_ae {T : ℝ} {f g : ℝ → ℝ} (h : f =ᵐ[volume.restrict (Ioo 0 T)] g) :
    initialZeroLen T f = initialZeroLen T g := by
  rw [initialZeroLen_def, initialZeroLen_def]; congr 1; ext ℓ
  simp only [mem_initialZeroSet_iff]; refine and_congr_right fun hℓ ↦ ?_
  have hsub : f =ᵐ[volume.restrict (Ioo 0 ℓ)] g :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hℓ.2.le) h
  exact ⟨fun hf0 ↦ hsub.symm.trans hf0, fun hg0 ↦ hsub.trans hg0⟩

/-- Multiplication by an almost-everywhere nonvanishing weight on `(0, T)` preserves
`initialZeroLen`. -/
theorem initialZeroLen_mul_of_ae_ne_zero {T : ℝ} {w f : ℝ → ℝ}
    (hw : ∀ᵐ x ∂volume.restrict (Ioo 0 T), w x ≠ 0) :
    initialZeroLen T (fun x ↦ w x * f x) = initialZeroLen T f := by
  rw [initialZeroLen_def, initialZeroLen_def]; congr 1; ext ℓ
  simp only [mem_initialZeroSet_iff]
  refine and_congr_right fun hℓ ↦ ⟨fun hwf ↦ ?_, fun hf0 ↦ ?_⟩
  · filter_upwards [hwf, ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hℓ.2.le) hw]
      with x hx hwx
    exact (mul_eq_zero.mp hx).resolve_left hwx
  · filter_upwards [hf0] with x hx; simp only [Pi.zero_apply] at hx ⊢; rw [hx, mul_zero]

/-- Multiplication by a nonzero scalar preserves `initialZeroLen`. -/
theorem initialZeroLen_const_mul {T c : ℝ} (hc : c ≠ 0) (f : ℝ → ℝ) :
    initialZeroLen T (fun x ↦ c * f x) = initialZeroLen T f :=
  initialZeroLen_mul_of_ae_ne_zero (Eventually.of_forall fun _ ↦ hc)

/-- Negation preserves `initialZeroLen`. -/
@[simp]
theorem initialZeroLen_neg (T : ℝ) (f : ℝ → ℝ) : initialZeroLen T (-f) = initialZeroLen T f := by
  have h : (-f : ℝ → ℝ) = fun x ↦ (-1 : ℝ) * f x := funext fun _ ↦ by simp
  rw [h]; exact initialZeroLen_const_mul (by norm_num) f

/-- Horizon restriction: for `0 ≤ T₁ ≤ T₂`, `initialZeroLen T₁ f = min T₁ (initialZeroLen T₂ f)`. -/
theorem initialZeroLen_of_le {T₁ T₂ : ℝ} (h0 : 0 ≤ T₁) (h12 : T₁ ≤ T₂) (f : ℝ → ℝ) :
    initialZeroLen T₁ f = min T₁ (initialZeroLen T₂ f) :=
  le_antisymm (le_min (initialZeroLen_le h0 f) ((le_initialZeroLen_iff
    ((initialZeroLen_le h0 f).trans h12)).mpr (ae_eq_zero_on_initialZeroLen T₁ f)))
    ((le_initialZeroLen_iff (min_le_left _ _)).mpr
      ((le_initialZeroLen_iff ((min_le_left _ _).trans h12)).mp (min_le_right _ _)))

/-- Pointwise addition bound: `min (initialZeroLen T f) (initialZeroLen T g) ≤ initialZeroLen T
(f + g)` for `0 ≤ T`. -/
theorem min_le_initialZeroLen_add {T : ℝ} (hT : 0 ≤ T) (f g : ℝ → ℝ) :
    min (initialZeroLen T f) (initialZeroLen T g) ≤ initialZeroLen T (f + g) := by
  have hmT : min (initialZeroLen T f) (initialZeroLen T g) ≤ T :=
    (min_le_left _ _).trans (initialZeroLen_le hT f)
  rw [le_initialZeroLen_iff hmT]
  filter_upwards [(le_initialZeroLen_iff hmT).mp (min_le_left _ _),
    (le_initialZeroLen_iff hmT).mp (min_le_right _ _)] with x hfx hgx
  simp only [Pi.add_apply, Pi.zero_apply] at hfx hgx ⊢; rw [hfx, hgx, add_zero]

/-- Pointwise causal sufficiency: whenever `τ ≤ initialZeroLen T f + initialZeroLen T g`,
`posConvolution f g (mul ℝ ℝ) volume τ = 0`. -/
theorem posConvolution_mul_eq_zero_of_le_add_initialZeroLen {τ T : ℝ} {f g : ℝ → ℝ}
    (hτ : τ ≤ initialZeroLen T f + initialZeroLen T g) :
    posConvolution f g (mul ℝ ℝ) volume τ = 0 := by
  rcases le_or_gt τ 0 with hτ0 | hτ0; · exact posConvolution_apply_of_nonpos _ _ _ _ hτ0
  set a := initialZeroLen T f; set b := initialZeroLen T g
  rw [posConvolution_mul_apply_of_pos f g hτ0, intervalIntegral.integral_of_le hτ0.le,
    integral_Ioc_eq_integral_Ioo]
  have hf0 : ∀ᵐ s ∂volume, s ∈ Ioo 0 a → f s = 0 :=
    (ae_restrict_iff' measurableSet_Ioo).mp (ae_eq_zero_on_initialZeroLen T f)
  have hg0 : ∀ᵐ u ∂volume, u ∈ Ioo 0 b → g u = 0 :=
    (ae_restrict_iff' measurableSet_Ioo).mp (ae_eq_zero_on_initialZeroLen T g)
  have hg_sub : ∀ᵐ s ∂volume, τ - s ∈ Ioo 0 b → g (τ - s) = 0 :=
    (volume.measurePreserving_sub_left τ).quasiMeasurePreserving.tendsto_ae.eventually hg0
  have h_ne : ∀ᵐ s ∂volume, s ≠ a := by rw [ae_iff]; simp
  refine setIntegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [hf0, hg_sub, h_ne] with s hfs hgs hs_ne hs_mem
  rcases lt_or_ge s a with hsa | has
  · rw [hfs ⟨hs_mem.1, hsa⟩, zero_mul]
  · have : a < s := lt_of_le_of_ne has hs_ne.symm
    rw [hgs ⟨sub_pos.mpr hs_mem.2, by linarith⟩, mul_zero]

/-- Causal sufficiency bound:
`min T (initialZeroLen T f + initialZeroLen T g) ≤ initialZeroLen T (posConvolution f g ...)`. -/
theorem min_le_initialZeroLen_posConvolution (T : ℝ) (f g : ℝ → ℝ) :
    min T (initialZeroLen T f + initialZeroLen T g) ≤
      initialZeroLen T (posConvolution f g (mul ℝ ℝ) volume) := by
  rw [le_initialZeroLen_iff (min_le_left _ _)]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  exact posConvolution_mul_eq_zero_of_le_add_initialZeroLen (hτ.2.le.trans (min_le_right _ _))

end InitialZeroLength

/-! ### Step Functions, Jets, Analyticity, and Smooth Witnesses -/

section InitialZeroRegularity

/-- Exact evaluation criterion: if `0 ≤ ℓ < T`, `f` vanishes almost everywhere on `(0, ℓ)`, and `f`
is almost everywhere nonzero on `(ℓ, T)`, then `initialZeroLen T f = ℓ`. -/
theorem initialZeroLen_eq_of_ae_eq_zero_of_ae_ne_zero {T ℓ : ℝ} {f : ℝ → ℝ}
    (h0ℓ : 0 ≤ ℓ) (hℓT : ℓ < T) (hzero : f =ᵐ[volume.restrict (Ioo 0 ℓ)] 0)
    (hne : ∀ᵐ x ∂volume.restrict (Ioo ℓ T), f x ≠ 0) : initialZeroLen T f = ℓ := by
  refine le_antisymm ?_ ((le_initialZeroLen_iff hℓT.le).mpr hzero)
  by_contra! hlt
  have h_false : ∀ᵐ _ ∂volume.restrict (Ioo ℓ (initialZeroLen T f)), False := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo h0ℓ le_rfl)
        (ae_eq_zero_on_initialZeroLen T f),
      ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo_right (initialZeroLen_le (h0ℓ.trans hℓT.le) f)) hne] with _ hx0 hx1
    exact hx1 hx0
  rw [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Real.volume_Ioo] at h_false
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)).ne' h_false

/-- Step-function evaluation: for `0 ≤ ℓ ≤ T` and `c ≠ 0`,
`initialZeroLen T ((Ioi ℓ).indicator fun _ ↦ c) = ℓ`. -/
theorem initialZeroLen_indicator_Ioi {T ℓ c : ℝ} (h0ℓ : 0 ≤ ℓ) (hℓT : ℓ ≤ T) (hc : c ≠ 0) :
    initialZeroLen T ((Ioi ℓ).indicator fun _ ↦ c) = ℓ := by
  rcases eq_or_lt_of_le hℓT with rfl | hlt
  · rw [initialZeroLen_eq_self_iff h0ℓ]; filter_upwards [ae_restrict_mem measurableSet_Ioo]
      with x hx; exact indicator_of_notMem (fun hx' ↦ hx.2.not_gt hx') _
  · refine initialZeroLen_eq_of_ae_eq_zero_of_ae_ne_zero h0ℓ hlt ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact indicator_of_notMem (fun hx' ↦ hx.2.not_gt hx') _
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [indicator_of_mem hx.1]; exact hc

private lemma exists_pos_eqOn_zero_Ioo_of_ne_zero {T : ℝ} {f : ℝ → ℝ}
    (hT : 0 < T) (hf : ContinuousOn f (Ico 0 T)) (hne : initialZeroLen T f ≠ 0) :
    ∃ δ > 0, δ ≤ T ∧ EqOn f 0 (Ioo 0 δ) :=
  ⟨min T (initialZeroLen T f), lt_min hT (lt_of_le_of_ne (initialZeroLen_nonneg T f) hne.symm),
    min_le_left _ _, Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_right (min_le_right _ _)) (ae_eq_zero_on_initialZeroLen T f)) isOpen_Ioo
      (hf.mono (Ioo_subset_Ico_self.trans (Ico_subset_Ico_right (min_le_left _ _))))
      continuousOn_const⟩

/-- Right-hand iterated derivative criterion: if `0 < T`, `S ⊆ [0, ∞)`, `f` is continuous on
`[0, T)`, and `iteratedDerivWithin k f S 0 ≠ 0`, then `initialZeroLen T f = 0`. -/
theorem initialZeroLen_eq_zero_of_iteratedDerivWithin_ne_zero {T : ℝ} {k : ℕ} {S : Set ℝ}
    {f : ℝ → ℝ} (hT : 0 < T) (hS : S ⊆ Ici 0) (hf : ContinuousOn f (Ico 0 T))
    (hderiv : iteratedDerivWithin k f S 0 ≠ 0) : initialZeroLen T f = 0 := by
  by_contra hne
  obtain ⟨δ, hδ_pos, hδT, h_open⟩ := exists_pos_eqOn_zero_Ioo_of_ne_zero hT hf hne
  have hf0 : f 0 = 0 := by
    have : (𝓝[Ioo 0 δ] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo hδ_pos.ne]; exact ⟨le_rfl, hδ_pos.le⟩)
    exact tendsto_nhds_unique ((hf 0 ⟨le_rfl, hT⟩).mono
      (Ioo_subset_Ico_self.trans (Ico_subset_Ico_right hδT)))
      (tendsto_const_nhds.congr' (eventuallyEq_nhdsWithin_iff.mpr (.of_forall h_open.symm)))
  have h_ev : f =ᶠ[𝓝[S] 0] 0 := eventuallyEq_nhdsWithin_iff.mpr <| by
    filter_upwards [Iio_mem_nhds hδ_pos] with x hx hx_mem
    rcases eq_or_lt_of_le (hS hx_mem) with rfl | hx_pos; · exact hf0
    exact h_open ⟨hx_pos, hx⟩
  exact hderiv ((h_ev.iteratedDerivWithin_eq hf0).trans iteratedDerivWithin_const_zero)

/-- Real-analytic criterion on `[0, T)`: if `0 < T`, `f` is real-analytic on a neighborhood of
each point of `[0, T)`, and `f` does not vanish almost everywhere on `(0, T)`, then
`initialZeroLen T f = 0`. -/
theorem initialZeroLen_eq_zero_of_analyticOnNhd_Ico {T : ℝ} {f : ℝ → ℝ}
    (hT : 0 < T) (hf : AnalyticOnNhd ℝ f (Ico 0 T))
    (hne : ¬ f =ᵐ[volume.restrict (Ioo 0 T)] 0) : initialZeroLen T f = 0 := by
  by_contra hlen_ne
  obtain ⟨δ, hδ_pos, _, hf_zero_Ioo⟩ :=
    exists_pos_eqOn_zero_Ioo_of_ne_zero hT hf.continuousOn hlen_ne
  have h_freq : ∃ᶠ z in 𝓝[≠] (0 : ℝ), f z = 0 := by
    rw [Filter.frequently_iff]; intro V hV
    obtain ⟨W, hW_nhds, hW_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hV
    obtain ⟨s, hs_pos, hs_ball⟩ := Metric.mem_nhds_iff.mp hW_nhds
    set z := min (δ / 2) (s / 2)
    have hz_pos : 0 < z := lt_min (half_pos hδ_pos) (half_pos hs_pos)
    refine ⟨z, hW_sub ⟨hs_ball ?_, hz_pos.ne'⟩,
      hf_zero_Ioo ⟨hz_pos, (min_le_left _ _).trans_lt (half_lt_self hδ_pos)⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hz_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hs_pos)
  have h_all := hf.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Ico ⟨le_rfl, hT⟩
    h_freq
  refine hne ?_; filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact h_all ⟨hx.1.le, hx.2⟩

/-- Flat smooth Cauchy shift evaluation: for `0 ≤ T` and `0 ≤ ε₀`,
`initialZeroLen T (fun x ↦ expNegInvGlue (x - ε₀)) = min T ε₀`. -/
theorem initialZeroLen_expNegInvGlue_sub {T ε₀ : ℝ} (hT : 0 ≤ T) (hε₀ : 0 ≤ ε₀) :
    initialZeroLen T (fun x ↦ expNegInvGlue (x - ε₀)) = min T ε₀ := by
  rcases le_or_gt T ε₀ with hle | hlt
  · rw [min_eq_left hle, initialZeroLen_eq_self_iff hT]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr (hx.2.le.trans hle))
  · rw [min_eq_right hlt.le]; refine initialZeroLen_eq_of_ae_eq_zero_of_ae_ne_zero hε₀ hlt ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hx.2.le)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact (expNegInvGlue.pos_of_pos (sub_pos.mpr hx.1)).ne'

/-- Smooth non-analytic witness realizing any prescribed initial-vanishing length `ε₀ ∈ [0, T]`. -/
theorem exists_contDiff_initialZeroLen_eq {T ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (hT : ε₀ ≤ T) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ ¬ AnalyticAt ℝ φ ε₀ ∧ initialZeroLen T φ = ε₀ := by
  refine ⟨fun x ↦ expNegInvGlue (x - ε₀),
    expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const), fun h_an ↦ ?_, ?_⟩
  · have h0 : AnalyticAt ℝ (fun y ↦ expNegInvGlue ((y + ε₀) - ε₀)) 0 :=
      h_an.comp_of_eq (analyticAt_id.add analyticAt_const) (zero_add ε₀)
    simp only [add_sub_cancel_right] at h0; exact expNegInvGlue.not_analyticAt_zero h0
  · rw [initialZeroLen_expNegInvGlue_sub (hε₀.trans hT) hε₀, min_eq_right hT]

/-- Strict positivity of the causal convolution of shifted Cauchy transitions beyond `ε₁ + ε₂`. -/
theorem posConvolution_expNegInvGlue_sub_pos {ε₁ ε₂ x : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hx : ε₁ + ε₂ < x) :
    0 < posConvolution (fun t ↦ expNegInvGlue (t - ε₁)) (fun t ↦ expNegInvGlue (t - ε₂))
      (mul ℝ ℝ) volume x := by
  have hx0 : 0 ≤ x := by linarith
  rw [posConvolution_mul_eq_intervalIntegral_of_nonneg _ _ hx0]
  have hglue_cont : Continuous expNegInvGlue := (expNegInvGlue.contDiff (n := 0)).continuous
  have hcont : Continuous fun t ↦ expNegInvGlue (t - ε₁) * expNegInvGlue (x - t - ε₂) :=
    (hglue_cont.comp (continuous_id.sub continuous_const)).mul
      (hglue_cont.comp ((continuous_const.sub continuous_id).sub continuous_const))
  let m : ℝ := (ε₁ + (x - ε₂)) / 2
  have hm_mem : m ∈ Icc 0 x := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hm_pos : 0 < expNegInvGlue (m - ε₁) * expNegInvGlue (x - m - ε₂) :=
    mul_pos (expNegInvGlue.pos_of_pos (by dsimp [m]; linarith))
      (expNegInvGlue.pos_of_pos (by dsimp [m]; linarith))
  exact intervalIntegral.integral_pos (by linarith) hcont.continuousOn
    (fun t _ ↦ mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)) ⟨m, hm_mem, hm_pos⟩

/-- Exact additivity `ℓ_T(γ_{ε₁} *_+ γ_{ε₂}) = min(T, ε₁ + ε₂)` for shifted Cauchy transitions. -/
theorem initialZeroLen_posConvolution_expNegInvGlue_sub {T ε₁ ε₂ : ℝ}
    (hT : 0 ≤ T) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) :
    initialZeroLen T (posConvolution (fun t ↦ expNegInvGlue (t - ε₁))
      (fun t ↦ expNegInvGlue (t - ε₂)) (mul ℝ ℝ) volume) = min T (ε₁ + ε₂) := by
  rcases le_or_gt T (ε₁ + ε₂) with hle | hlt
  · rw [min_eq_left hle]
    refine le_antisymm (initialZeroLen_le hT _) ?_
    have hmin := min_le_initialZeroLen_posConvolution T
      (fun t ↦ expNegInvGlue (t - ε₁)) (fun t ↦ expNegInvGlue (t - ε₂))
    rw [initialZeroLen_expNegInvGlue_sub hT hε₁, initialZeroLen_expNegInvGlue_sub hT hε₂] at hmin
    have hsum : min T (min T ε₁ + min T ε₂) = T := min_eq_left (by
      rcases le_total T ε₁ with h1 | h1
      · linarith [min_eq_left h1, le_min hT hε₂]
      · rcases le_total T ε₂ with h2 | h2
        · linarith [min_eq_left h2, le_min hT hε₁]
        · rw [min_eq_right h1, min_eq_right h2]; exact hle)
    rwa [hsum] at hmin
  · rw [min_eq_right hlt.le]
    refine initialZeroLen_eq_of_ae_eq_zero_of_ae_ne_zero (add_nonneg hε₁ hε₂) hlt ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact posConvolution_mul_eq_zero_of_le_add_initialZeroLen (T := T) (by
        rw [initialZeroLen_expNegInvGlue_sub hT hε₁, min_eq_right (by linarith),
          initialZeroLen_expNegInvGlue_sub hT hε₂, min_eq_right (by linarith)]
        exact hx.2.le)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact (posConvolution_expNegInvGlue_sub_pos hε₁ hε₂ hx.1).ne'

end InitialZeroRegularity

end MeasureTheory

end
