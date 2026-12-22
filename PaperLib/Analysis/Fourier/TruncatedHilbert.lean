module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.SineIntegral
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Fourier.LpSpace

/-!
# One-Dimensional Symmetric Cauchy Principal Value and Smoothly Truncated Hilbert Transform

This module develops three closely related tools in one-dimensional real and harmonic analysis:
1. the symmetric Cauchy principal value `MeasureTheory.HasCauchyPV` / `MeasureTheory.cauchyPV`
   of Bochner integrals around a point $x \in \mathbb{R}$, including linearity, congruence away
   from $x$, agreement with the Lebesgue integral for integrable functions, odd-kernel annulus
   cancellation, and the Lipschitz subtraction identity;
2. even smooth unit cutoffs `MeasureTheory.IsEvenUnitCutoff` (supported in $[-1, 1]$ and
   identically $1$ on $[-1/2, 1/2]$) together with their arbitrary positive rescalings
   `MeasureTheory.cutoffScale`;
3. the smoothly truncated Hilbert transform `MeasureTheory.truncatedHilbert` and its doubly
   truncated approximants `MeasureTheory.truncatedHilbertTrunc`, proving a scale- and
   truncation-uniform Fourier multiplier bound `‖𝓕 K_{r, η}(ξ)‖ ≤ 3` via the real sine integral
   and deducing the uniform-in-scale $L^2$ estimate
   `∫ (H_r G)^2 ≤ 9 * ∫ G^2` via Plancherel's theorem and Fatou's lemma.

## Main declarations

* `MeasureTheory.cauchyPVTrunc`, `MeasureTheory.HasCauchyPV`, `MeasureTheory.cauchyPV`,
  `MeasureTheory.HasCauchyPV.cauchyPV_eq`, `MeasureTheory.HasCauchyPV.unique`,
  `MeasureTheory.HasCauchyPV.add`, `MeasureTheory.HasCauchyPV.sub`,
  `MeasureTheory.HasCauchyPV.smul`, `MeasureTheory.HasCauchyPV.neg`,
  `MeasureTheory.HasCauchyPV.const_zero`, `MeasureTheory.HasCauchyPV.congr_ae`,
  `MeasureTheory.HasCauchyPV.congr_of_eventuallyEq`, `MeasureTheory.HasCauchyPV.of_integrable`,
  `MeasureTheory.cauchyPV_eq_integral_of_integrable`, `MeasureTheory.integral_inv_sub_annulus`,
  `MeasureTheory.integrableOn_sub_div_of_lipschitz`,
  `MeasureTheory.hasCauchyPV_div_sub_of_lipschitz`: 1D symmetric Cauchy principal values.
* `MeasureTheory.IsEvenUnitCutoff`, `MeasureTheory.isEvenUnitCutoff_def`,
  `MeasureTheory.isEvenUnitCutoff_iff`, `MeasureTheory.IsEvenUnitCutoff.continuous`,
  `MeasureTheory.IsEvenUnitCutoff.hasCompactSupport`, `MeasureTheory.IsEvenUnitCutoff.integrable`,
  `MeasureTheory.IsEvenUnitCutoff.exists_deriv_bound`, `MeasureTheory.exists_isEvenUnitCutoff`,
  `MeasureTheory.not_isEvenUnitCutoff_zero`, `MeasureTheory.cutoffScale`: even smooth unit cutoffs
  and their rescalings.
* `MeasureTheory.truncatedHilbertKernel`, `MeasureTheory.truncatedHilbertTrunc`,
  `MeasureTheory.truncatedHilbert`, `MeasureTheory.abs_integral_sin_div_le`,
  `MeasureTheory.norm_fourierIntegral_truncatedHilbertKernel_le`,
  `MeasureTheory.integrable_sq_truncatedHilbertTrunc`,
  `MeasureTheory.integral_sq_truncatedHilbertTrunc_le`,
  `MeasureTheory.hasCauchyPV_truncatedHilbert_of_lipschitz`,
  `MeasureTheory.hasCauchyPV_truncatedHilbert_of_contDiff`,
  `MeasureTheory.integrable_sq_truncatedHilbert_of_hasCauchyPV`,
  `MeasureTheory.integral_sq_truncatedHilbert_le_of_hasCauchyPV`,
  `MeasureTheory.integrable_sq_truncatedHilbert`,
  `MeasureTheory.integral_sq_truncatedHilbert_le`,
  `MeasureTheory.sqrt_integral_sq_truncatedHilbert_le`: smoothly truncated Hilbert transform,
  uniform Fourier multiplier bound, and uniform-in-scale $L^2$ boundedness.
* `MeasureTheory.not_exists_hasCauchyPV_indicator_inv_abs_zero`,
  `MeasureTheory.hasCauchyPV_indicator_inv_zero`,
  `MeasureTheory.not_integrable_indicator_inv`: positive and negative non-vacuity witnesses.

## References

* Xavier Tolsa, *Riesz transforms and the BAUPP and BWGL criteria for uniform rectifiability*,
  arXiv:2509.26547 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped Convolution ENNReal FourierTransform

namespace MeasureTheory

/-! ### 1D Symmetric Cauchy Principal Value -/

section CauchyPV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Symmetric excised-neighborhood truncation of a 1D integral around `x` at radius `η`:
$\int_{|x - y| > \eta} f(y)\,dy$. -/
noncomputable def cauchyPVTrunc (f : ℝ → E) (x η : ℝ) : E :=
  ∫ y in {y : ℝ | η < |x - y|}, f y

/-- Definitional expansion of `MeasureTheory.cauchyPVTrunc`. -/
theorem cauchyPVTrunc_def (f : ℝ → E) (x η : ℝ) :
    cauchyPVTrunc f x η = ∫ y in {y : ℝ | η < |x - y|}, f y :=
  rfl

/-- `HasCauchyPV f x L` holds when the symmetric Cauchy principal value of `f` at `x` exists and
equals `L`, i.e. $\lim_{\eta \to 0^+} \int_{|x - y| > \eta} f(y)\,dy = L$. -/
def HasCauchyPV (f : ℝ → E) (x : ℝ) (L : E) : Prop :=
  Tendsto (cauchyPVTrunc f x) (𝓝[>] 0) (𝓝 L)

/-- Definitional expansion of `MeasureTheory.HasCauchyPV`. -/
theorem hasCauchyPV_def (f : ℝ → E) (x : ℝ) (L : E) :
    HasCauchyPV f x L ↔ Tendsto (cauchyPVTrunc f x) (𝓝[>] 0) (𝓝 L) :=
  Iff.rfl

/-- The symmetric Cauchy principal value of `f` at `x`:
$\mathrm{p.v.}\int_{\mathbb{R}} f(y)\,dy = \lim_{\eta \to 0^+} \int_{|x - y| > \eta} f(y)\,dy$. -/
noncomputable def cauchyPV (f : ℝ → E) (x : ℝ) : E :=
  limUnder (𝓝[>] 0) (cauchyPVTrunc f x)

/-- Definitional expansion of `MeasureTheory.cauchyPV`. -/
theorem cauchyPV_def (f : ℝ → E) (x : ℝ) :
    cauchyPV f x = limUnder (𝓝[>] 0) (cauchyPVTrunc f x) :=
  rfl

@[simp]
theorem cauchyPVTrunc_const_zero (x η : ℝ) :
    cauchyPVTrunc (fun _ : ℝ ↦ (0 : E)) x η = 0 := by
  simp [cauchyPVTrunc_def]

@[simp]
theorem cauchyPVTrunc_neg (f : ℝ → E) (x η : ℝ) :
    cauchyPVTrunc (fun y ↦ -f y) x η = -cauchyPVTrunc f x η := by
  simp [cauchyPVTrunc_def, integral_neg]

@[simp]
theorem cauchyPVTrunc_smul (c : ℝ) (f : ℝ → E) (x η : ℝ) :
    cauchyPVTrunc (fun y ↦ c • f y) x η = c • cauchyPVTrunc f x η := by
  simp [cauchyPVTrunc_def, integral_smul]

/-- If `HasCauchyPV f x L`, then `cauchyPV f x = L`. -/
theorem HasCauchyPV.cauchyPV_eq {f : ℝ → E} {x : ℝ} {L : E} (h : HasCauchyPV f x L) :
    cauchyPV f x = L :=
  h.limUnder_eq

/-- Uniqueness of the symmetric Cauchy principal value. -/
theorem HasCauchyPV.unique {f : ℝ → E} {x : ℝ} {L₁ L₂ : E}
    (h₁ : HasCauchyPV f x L₁) (h₂ : HasCauchyPV f x L₂) : L₁ = L₂ :=
  tendsto_nhds_unique h₁ h₂

/-- The symmetric Cauchy principal value of the zero function is `0`. -/
theorem HasCauchyPV.const_zero (x : ℝ) : HasCauchyPV (fun _ : ℝ ↦ (0 : E)) x 0 := by
  rw [hasCauchyPV_def]
  exact tendsto_const_nhds.congr fun η ↦ (cauchyPVTrunc_const_zero x η).symm

@[simp]
theorem cauchyPV_const_zero (x : ℝ) : cauchyPV (fun _ : ℝ ↦ (0 : E)) x = 0 :=
  (HasCauchyPV.const_zero x).cauchyPV_eq

/-- Negation of a symmetric Cauchy principal value. -/
theorem HasCauchyPV.neg {f : ℝ → E} {x : ℝ} {L : E} (h : HasCauchyPV f x L) :
    HasCauchyPV (fun y ↦ -f y) x (-L) := by
  rw [hasCauchyPV_def] at h ⊢
  exact h.neg.congr fun η ↦ (cauchyPVTrunc_neg f x η).symm

/-- Scalar multiplication of a symmetric Cauchy principal value. -/
theorem HasCauchyPV.smul {f : ℝ → E} {x : ℝ} {L : E} (c : ℝ) (h : HasCauchyPV f x L) :
    HasCauchyPV (fun y ↦ c • f y) x (c • L) := by
  rw [hasCauchyPV_def] at h ⊢
  exact (h.const_smul c).congr fun η ↦ (cauchyPVTrunc_smul c f x η).symm

/-- Additivity of the symmetric Cauchy principal value under eventual integrability on the
excised sets `{y | η < |x - y|}`. -/
theorem HasCauchyPV.add {f g : ℝ → E} {x : ℝ} {L₁ L₂ : E}
    (hf : HasCauchyPV f x L₁) (hg : HasCauchyPV g x L₂)
    (hf_int : ∀ᶠ η in 𝓝[>] 0, IntegrableOn f {y : ℝ | η < |x - y|})
    (hg_int : ∀ᶠ η in 𝓝[>] 0, IntegrableOn g {y : ℝ | η < |x - y|}) :
    HasCauchyPV (fun y ↦ f y + g y) x (L₁ + L₂) := by
  rw [hasCauchyPV_def] at hf hg ⊢
  refine (hf.add hg).congr' ?_
  filter_upwards [hf_int, hg_int] with η hfi hgi
  exact (integral_add hfi hgi).symm

/-- Subtractivity of the symmetric Cauchy principal value under eventual integrability on the
excised sets `{y | η < |x - y|}`. -/
theorem HasCauchyPV.sub {f g : ℝ → E} {x : ℝ} {L₁ L₂ : E}
    (hf : HasCauchyPV f x L₁) (hg : HasCauchyPV g x L₂)
    (hf_int : ∀ᶠ η in 𝓝[>] 0, IntegrableOn f {y : ℝ | η < |x - y|})
    (hg_int : ∀ᶠ η in 𝓝[>] 0, IntegrableOn g {y : ℝ | η < |x - y|}) :
    HasCauchyPV (fun y ↦ f y - g y) x (L₁ - L₂) := by
  rw [hasCauchyPV_def] at hf hg ⊢
  refine (hf.sub hg).congr' ?_
  filter_upwards [hf_int, hg_int] with η hfi hgi
  exact (integral_sub hfi hgi).symm

/-- Congruence of `HasCauchyPV` under almost-everywhere equality. -/
theorem HasCauchyPV.congr_ae {f g : ℝ → E} {x : ℝ} {L : E}
    (hf : HasCauchyPV f x L) (hfg : f =ᵐ[volume] g) : HasCauchyPV g x L := by
  rw [hasCauchyPV_def] at hf ⊢
  exact hf.congr fun η ↦ integral_congr_ae (ae_restrict_of_ae hfg)

/-- Congruence of `HasCauchyPV` for functions agreeing everywhere away from `x`. -/
theorem HasCauchyPV.congr_of_eventuallyEq {f g : ℝ → E} {x : ℝ} {L : E}
    (hf : HasCauchyPV f x L) (hfg : ∀ y : ℝ, y ≠ x → f y = g y) : HasCauchyPV g x L := by
  refine hf.congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton x)] with y hy
  exact hfg y (by simpa using hy)

private lemma measurableSet_gt_abs_sub (x η : ℝ) : MeasurableSet {y : ℝ | η < |x - y|} :=
  (isOpen_lt continuous_const (continuous_abs.comp (continuous_const.sub continuous_id)))
    |>.measurableSet

private lemma measurableSet_le_abs_sub (x r : ℝ) : MeasurableSet {y : ℝ | |x - y| ≤ r} :=
  (isClosed_le (continuous_abs.comp (continuous_const.sub continuous_id)) continuous_const)
    |>.measurableSet

private lemma measurableSet_annulus_abs_sub (x η r : ℝ) :
    MeasurableSet {y : ℝ | η < |x - y| ∧ |x - y| ≤ r} :=
  (measurableSet_gt_abs_sub x η).inter (measurableSet_le_abs_sub x r)

/-- Every Lebesgue integrable function has symmetric Cauchy principal value equal to its
Lebesgue integral at every point `x : ℝ`. -/
theorem HasCauchyPV.of_integrable {f : ℝ → E} (hf : Integrable f volume) (x : ℝ) :
    HasCauchyPV f x (∫ y, f y) := by
  rw [hasCauchyPV_def]
  have hrew : cauchyPVTrunc f x =
      fun η ↦ ∫ y, ({y : ℝ | η < |x - y|}).indicator f y := by
    funext η
    rw [cauchyPVTrunc_def, integral_indicator (measurableSet_gt_abs_sub x η)]
  rw [hrew]
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖f y‖) ?_ ?_ hf.norm ?_
  · exact Eventually.of_forall fun η ↦
      hf.aestronglyMeasurable.indicator (measurableSet_gt_abs_sub x η)
  · refine Eventually.of_forall fun η ↦ Eventually.of_forall fun y ↦ ?_
    by_cases hy : y ∈ {y : ℝ | η < |x - y|}
    · simp [hy]
    · simp [hy, norm_nonneg]
  · filter_upwards [compl_mem_ae_iff.2 (measure_singleton x)] with y hy
    have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm (by simpa using hy)))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hpos] with η hη
    simp [hη.2]

/-- For an integrable function, `cauchyPV f x` agrees with the Lebesgue integral `∫ y, f y`. -/
theorem cauchyPV_eq_integral_of_integrable {f : ℝ → E} (hf : Integrable f volume) (x : ℝ) :
    cauchyPV f x = ∫ y, f y :=
  (HasCauchyPV.of_integrable hf x).cauchyPV_eq

end CauchyPV

/-! ### Odd-Kernel Annulus Cancellation and Lipschitz Subtraction Identity -/

section AnnulusAndLipschitz

/-- Odd-kernel cancellation over a symmetric annulus around `x`:
$\int_{\eta < |x - y| \le r} \frac{1}{x - y}\,dy = 0$. -/
theorem integral_inv_sub_annulus (x η r : ℝ) :
    ∫ y in {y : ℝ | η < |x - y| ∧ |x - y| ≤ r}, (1 : ℝ) / (x - y) = 0 := by
  set S : Set ℝ := {y : ℝ | η < |x - y| ∧ |x - y| ≤ r}
  have h_ind : ∫ y in S, (1 : ℝ) / (x - y) = ∫ y, S.indicator (fun y ↦ (1 : ℝ) / (x - y)) y :=
    (integral_indicator (measurableSet_annulus_abs_sub x η r)).symm
  have h_refl : ∫ y, S.indicator (fun y ↦ (1 : ℝ) / (x - y)) (2 * x - y) =
      ∫ y, S.indicator (fun y ↦ (1 : ℝ) / (x - y)) y :=
    integral_sub_left_eq_self (S.indicator fun y ↦ (1 : ℝ) / (x - y)) volume (2 * x)
  have h_odd : ∀ y : ℝ, S.indicator (fun y ↦ (1 : ℝ) / (x - y)) (2 * x - y) =
      -S.indicator (fun y ↦ (1 : ℝ) / (x - y)) y := fun y ↦ by
    have hsub : x - (2 * x - y) = -(x - y) := by ring
    have habs : |x - (2 * x - y)| = |x - y| := by rw [hsub, abs_neg]
    have hmem : (2 * x - y) ∈ S ↔ y ∈ S := by simp only [S, mem_ofPred_eq, habs]
    by_cases hy : y ∈ S
    · rw [indicator_of_mem (hmem.mpr hy), indicator_of_mem hy, hsub, div_neg]
    · rw [indicator_of_notMem (fun h ↦ hy (hmem.mp h)), indicator_of_notMem hy, neg_zero]
  have h_eq : ∫ y, S.indicator (fun y ↦ (1 : ℝ) / (x - y)) y =
      -(∫ y, S.indicator (fun y ↦ (1 : ℝ) / (x - y)) y) := by
    calc ∫ y, S.indicator (fun y ↦ (1 : ℝ) / (x - y)) y
        = ∫ y, S.indicator (fun y ↦ (1 : ℝ) / (x - y)) (2 * x - y) := h_refl.symm
      _ = ∫ y, -S.indicator (fun y ↦ (1 : ℝ) / (x - y)) y := by simp_rw [h_odd]
      _ = -(∫ y, S.indicator (fun y ↦ (1 : ℝ) / (x - y)) y) := integral_neg _
  rw [h_ind]
  linarith

private lemma setOf_abs_sub_le_eq_Icc (x r : ℝ) :
    {y : ℝ | |x - y| ≤ r} = Icc (x - r) (x + r) := by
  ext y
  simp only [mem_ofPred_eq, mem_Icc, abs_sub_le_iff]
  constructor <;> intro h <;> constructor <;> linarith

private lemma volume_le_abs_sub_lt_top (x r : ℝ) :
    volume {y : ℝ | |x - y| ≤ r} < ⊤ := by
  rw [setOf_abs_sub_le_eq_Icc]
  exact measure_Icc_lt_top

/-- If `f` is locally Lipschitz around `x` on `{y | |x - y| ≤ r}` and a.e. strongly measurable,
then the subtracted difference quotient `y ↦ (f y - f x) / (x - y)` is integrable on
`{y | |x - y| ≤ r}`. -/
theorem integrableOn_sub_div_of_lipschitz {f : ℝ → ℝ} {x r : ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_lip : ∃ M : ℝ, ∀ y : ℝ, |x - y| ≤ r → |f y - f x| ≤ M * |x - y|) :
    IntegrableOn (fun y : ℝ ↦ (f y - f x) / (x - y)) {y : ℝ | |x - y| ≤ r} := by
  obtain ⟨M, hM⟩ := hf_lip
  have hfin : IsFiniteMeasure (volume.restrict {y : ℝ | |x - y| ≤ r}) :=
    ⟨by simpa using volume_le_abs_sub_lt_top x r⟩
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ (f y - f x) / (x - y))
      (volume.restrict {y : ℝ | |x - y| ≤ r}) :=
    ((hf_meas.sub aestronglyMeasurable_const).aemeasurable.div
      (continuous_const.sub
        continuous_id).measurable.aemeasurable).aestronglyMeasurable.mono_measure
      Measure.restrict_le_self
  refine Integrable.of_bound hmeas (max M 0) ?_
  filter_upwards [ae_restrict_mem (measurableSet_le_abs_sub x r)] with y hy
  rw [Real.norm_eq_abs, abs_div]
  by_cases hxy : x - y = 0
  · rw [hxy, abs_zero, div_zero]
    exact le_max_right M 0
  · have hpos : 0 < |x - y| := abs_pos.mpr hxy
    rw [div_le_iff₀ hpos]
    calc |f y - f x|
        ≤ M * |x - y| := hM y hy
      _ ≤ max M 0 * |x - y| := mul_le_mul_of_nonneg_right (le_max_left M 0) hpos.le

/-- Subtraction identity for the symmetric Cauchy principal value of `y ↦ f y / (x - y)` when
`f` is locally Lipschitz around `x` and `y ↦ f y / (x - y)` is integrable away from `x`. -/
theorem hasCauchyPV_div_sub_of_lipschitz {f : ℝ → ℝ} {x r : ℝ} (hr : 0 < r)
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_lip : ∃ M : ℝ, ∀ y : ℝ, |x - y| ≤ r → |f y - f x| ≤ M * |x - y|)
    (hf_far : IntegrableOn (fun y : ℝ ↦ f y / (x - y)) {y : ℝ | r < |x - y|}) :
    HasCauchyPV (fun y : ℝ ↦ f y / (x - y)) x
      ((∫ y in {y : ℝ | |x - y| ≤ r}, (f y - f x) / (x - y)) +
        ∫ y in {y : ℝ | r < |x - y|}, f y / (x - y)) := by
  set g : ℝ → ℝ := fun y ↦ (f y - f x) / (x - y)
  set B : Set ℝ := {y : ℝ | |x - y| ≤ r}
  set Far : Set ℝ := {y : ℝ | r < |x - y|}
  have hB_meas : MeasurableSet B := measurableSet_le_abs_sub x r
  have hFar_meas : MeasurableSet Far := measurableSet_gt_abs_sub x r
  have hg_int : IntegrableOn g B := integrableOn_sub_div_of_lipschitz hf_meas hf_lip
  have hlim_near : Tendsto (cauchyPVTrunc (B.indicator g) x) (𝓝[>] 0) (𝓝 (∫ y in B, g y)) := by
    have h := HasCauchyPV.of_integrable ((integrable_indicator_iff hB_meas).2 hg_int) x
    rwa [integral_indicator hB_meas] at h
  rw [hasCauchyPV_def]
  refine (hlim_near.add_const (∫ y in Far, f y / (x - y))).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with η hη
  set A : Set ℝ := {y : ℝ | η < |x - y| ∧ |x - y| ≤ r}
  have hA_meas : MeasurableSet A := measurableSet_annulus_abs_sub x η r
  have hA_sub_B : A ⊆ B := fun _ hy ↦ hy.2
  have hunion : {y : ℝ | η < |x - y|} = A ∪ Far := by
    ext y
    simp only [A, Far, mem_ofPred_eq, mem_union]
    exact ⟨fun hy ↦ (le_or_gt |x - y| r).imp (fun h ↦ ⟨hy, h⟩) id,
      fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ hη.2.trans h)⟩
  have hdisj : Disjoint A Far := Set.disjoint_left.2 fun _ hyA hyFar ↦
    not_lt_of_ge hyA.2 hyFar
  have hinv_int : IntegrableOn (fun y : ℝ ↦ f x * (1 / (x - y))) A := by
    have hfinA : IsFiniteMeasure (volume.restrict A) :=
      ⟨by simpa using lt_of_le_of_lt (measure_mono hA_sub_B) (volume_le_abs_sub_lt_top x r)⟩
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (|f x| / η) ?_
    filter_upwards [ae_restrict_mem hA_meas] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_one, mul_one_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hη.1 hy.1.le
  have hdecomp : (fun y : ℝ ↦ f y / (x - y)) = fun y ↦ g y + f x * (1 / (x - y)) :=
    funext fun y ↦ by dsimp only [g]; ring
  have hfA_int : IntegrableOn (fun y : ℝ ↦ f y / (x - y)) A := by
    rw [hdecomp]; exact (hg_int.mono_set hA_sub_B).add hinv_int
  have hnear_eq : cauchyPVTrunc (B.indicator g) x η = ∫ y in A, g y := by
    rw [cauchyPVTrunc_def, setIntegral_indicator hB_meas]; rfl
  have hA_eq : ∫ y in A, f y / (x - y) = ∫ y in A, g y := by
    rw [hdecomp, integral_add (hg_int.mono_set hA_sub_B) hinv_int, integral_const_mul,
      integral_inv_sub_annulus, mul_zero, add_zero]
  rw [hnear_eq, ← hA_eq, cauchyPVTrunc_def, hunion,
    setIntegral_union hdisj hFar_meas hfA_int hf_far]

end AnnulusAndLipschitz

/-! ### Even Smooth Unit Cutoffs -/

section EvenUnitCutoff

/-- `IsEvenUnitCutoff ψ` states that `ψ : ℝ → ℝ` is an even $C^\infty$ bump function taking
values in `[0, 1]`, identically `1` on `[-1/2, 1/2]`, and vanishing for `|x| ≥ 1`. -/
def IsEvenUnitCutoff (ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ψ ∧
    (∀ x : ℝ, ψ (-x) = ψ x) ∧
    (∀ x : ℝ, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
    (∀ x : ℝ, |x| ≤ 1 / 2 → ψ x = 1) ∧
    (∀ x : ℝ, 1 ≤ |x| → ψ x = 0)

/-- Definitional expansion of `MeasureTheory.IsEvenUnitCutoff`. -/
theorem isEvenUnitCutoff_def (ψ : ℝ → ℝ) :
    IsEvenUnitCutoff ψ ↔
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧
        (∀ x : ℝ, ψ (-x) = ψ x) ∧
        (∀ x : ℝ, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
        (∀ x : ℝ, |x| ≤ 1 / 2 → ψ x = 1) ∧
        (∀ x : ℝ, 1 ≤ |x| → ψ x = 0) :=
  Iff.rfl

/-- Characterization of `MeasureTheory.IsEvenUnitCutoff`. -/
theorem isEvenUnitCutoff_iff {ψ : ℝ → ℝ} :
    IsEvenUnitCutoff ψ ↔
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧
        (∀ x : ℝ, ψ (-x) = ψ x) ∧
        (∀ x : ℝ, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
        (∀ x : ℝ, |x| ≤ 1 / 2 → ψ x = 1) ∧
        (∀ x : ℝ, 1 ≤ |x| → ψ x = 0) :=
  Iff.rfl

theorem IsEvenUnitCutoff.contDiff {ψ : ℝ → ℝ} (hψ : IsEvenUnitCutoff ψ) :
    ContDiff ℝ (⊤ : ℕ∞) ψ :=
  hψ.1

theorem IsEvenUnitCutoff.even {ψ : ℝ → ℝ} (hψ : IsEvenUnitCutoff ψ) (x : ℝ) :
    ψ (-x) = ψ x :=
  hψ.2.1 x

theorem IsEvenUnitCutoff.nonneg {ψ : ℝ → ℝ} (hψ : IsEvenUnitCutoff ψ) (x : ℝ) :
    0 ≤ ψ x :=
  (hψ.2.2.1 x).1

theorem IsEvenUnitCutoff.le_one {ψ : ℝ → ℝ} (hψ : IsEvenUnitCutoff ψ) (x : ℝ) :
    ψ x ≤ 1 :=
  (hψ.2.2.1 x).2

theorem IsEvenUnitCutoff.eq_one {ψ : ℝ → ℝ} (hψ : IsEvenUnitCutoff ψ) {x : ℝ}
    (hx : |x| ≤ 1 / 2) : ψ x = 1 :=
  hψ.2.2.2.1 x hx

theorem IsEvenUnitCutoff.eq_zero {ψ : ℝ → ℝ} (hψ : IsEvenUnitCutoff ψ) {x : ℝ}
    (hx : 1 ≤ |x|) : ψ x = 0 :=
  hψ.2.2.2.2 x hx

/-- Every even smooth unit cutoff is continuous on `ℝ`. -/
theorem IsEvenUnitCutoff.continuous {ψ : ℝ → ℝ} (hψ : IsEvenUnitCutoff ψ) :
    Continuous ψ :=
  hψ.contDiff.continuous

/-- Every even smooth unit cutoff has compact support contained in `[-1, 1]`. -/
theorem IsEvenUnitCutoff.hasCompactSupport {ψ : ℝ → ℝ} (hψ : IsEvenUnitCutoff ψ) :
    HasCompactSupport ψ := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  have hlt : |x| < 1 := by
    by_contra hge
    exact hx (hψ.eq_zero (not_lt.mp hge))
  exact abs_le.mp hlt.le

/-- Every even smooth unit cutoff is Lebesgue integrable on `ℝ`. -/
theorem IsEvenUnitCutoff.integrable {ψ : ℝ → ℝ} (hψ : IsEvenUnitCutoff ψ) :
    Integrable ψ volume :=
  hψ.continuous.integrable_of_hasCompactSupport hψ.hasCompactSupport

/-- Every even smooth unit cutoff has a globally bounded first derivative on `ℝ`. -/
theorem IsEvenUnitCutoff.exists_deriv_bound {ψ : ℝ → ℝ} (hψ : IsEvenUnitCutoff ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |deriv ψ x| ≤ C := by
  have hcd1 : ContDiff ℝ 1 ψ := hψ.contDiff.of_le (by simp)
  have hcont : Continuous (fun x : ℝ ↦ |deriv ψ x|) :=
    continuous_abs.comp (hcd1.continuous_deriv le_rfl)
  obtain ⟨x₀, -, hx₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, by norm_num⟩ hcont.continuousOn
  refine ⟨max |deriv ψ x₀| 0, le_max_right _ _, fun x ↦ ?_⟩
  rcases le_or_gt |x| 1 with hx | hx
  · exact (hx₀ (abs_le.mp hx)).trans (le_max_left _ _)
  · have hev : ψ =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
      exact hψ.eq_zero hy.le
    rw [hev.deriv_eq]
    simp

/-- Existence witness: there exists an even smooth unit cutoff on `ℝ`, constructed from
Mathlib's `ContDiffBump`. -/
theorem exists_isEvenUnitCutoff : ∃ ψ : ℝ → ℝ, IsEvenUnitCutoff ψ := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨b, b.contDiff, b.neg, fun x ↦ ⟨b.nonneg, b.le_one⟩, ?_, ?_⟩
  · intro x hx
    exact b.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, b] using hx)
  · intro x hx
    exact b.zero_of_le_dist (by simpa [Real.dist_eq, b] using hx)

/-- Non-tautology witness: the constant zero function is not an even unit cutoff. -/
theorem not_isEvenUnitCutoff_zero : ¬ IsEvenUnitCutoff (fun _ : ℝ ↦ (0 : ℝ)) := by
  intro h
  have h0 := h.eq_one (x := 0) (by norm_num)
  norm_num at h0

/-- Rescaling of a cutoff function `ψ` to scale `r`: `cutoffScale ψ r x = ψ (x / r)`. -/
noncomputable def cutoffScale (ψ : ℝ → ℝ) (r x : ℝ) : ℝ :=
  ψ (x / r)

/-- Definitional expansion of `MeasureTheory.cutoffScale`. -/
theorem cutoffScale_def (ψ : ℝ → ℝ) (r x : ℝ) : cutoffScale ψ r x = ψ (x / r) :=
  rfl

@[simp, grind =]
theorem cutoffScale_neg {ψ : ℝ → ℝ} (hψ : IsEvenUnitCutoff ψ) (r x : ℝ) :
    cutoffScale ψ r (-x) = cutoffScale ψ r x := by
  rw [cutoffScale_def, cutoffScale_def, neg_div, hψ.even]

theorem cutoffScale_eq_one {ψ : ℝ → ℝ} (hψ : IsEvenUnitCutoff ψ) {r x : ℝ} (hr : 0 < r)
    (hx : |x| ≤ r / 2) : cutoffScale ψ r x = 1 := by
  rw [cutoffScale_def]
  apply hψ.eq_one
  rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
  linarith

theorem cutoffScale_eq_zero {ψ : ℝ → ℝ} (hψ : IsEvenUnitCutoff ψ) {r x : ℝ} (hr : 0 < r)
    (hx : r ≤ |x|) : cutoffScale ψ r x = 0 := by
  rw [cutoffScale_def]
  apply hψ.eq_zero
  rw [abs_div, abs_of_pos hr, one_le_div hr]
  exact hx

theorem cutoffScale_nonneg {ψ : ℝ → ℝ} (hψ : IsEvenUnitCutoff ψ) (r x : ℝ) :
    0 ≤ cutoffScale ψ r x :=
  hψ.nonneg (x / r)

theorem cutoffScale_le_one {ψ : ℝ → ℝ} (hψ : IsEvenUnitCutoff ψ) (r x : ℝ) :
    cutoffScale ψ r x ≤ 1 :=
  hψ.le_one (x / r)

theorem cutoffScale_contDiff {ψ : ℝ → ℝ} (hψ : IsEvenUnitCutoff ψ) (r : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (cutoffScale ψ r) :=
  hψ.contDiff.comp (contDiff_id.div_const r)

theorem cutoffScale_continuous {ψ : ℝ → ℝ} (hψ : IsEvenUnitCutoff ψ) (r : ℝ) :
    Continuous (cutoffScale ψ r) :=
  (cutoffScale_contDiff hψ r).continuous

theorem cutoffScale_hasCompactSupport {ψ : ℝ → ℝ} (hψ : IsEvenUnitCutoff ψ) {r : ℝ}
    (hr : 0 < r) : HasCompactSupport (cutoffScale ψ r) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -r) (b := r))
    fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  have hlt : |x| < r := by
    by_contra hge
    exact hx (cutoffScale_eq_zero hψ hr (not_lt.mp hge))
  exact abs_le.mp hlt.le

end EvenUnitCutoff

/-! ### Smoothly Truncated Hilbert Transform and Uniform Multiplier Bound -/

section TruncatedHilbert

/-- Smoothly and symmetrically truncated Hilbert kernel at outer scale `r` and inner cutoff `η`:
$K_{r, \eta}(\rho) = \mathbf{1}_{|\rho| > \eta} \frac{1}{2\pi} \frac{\psi(\rho / r)}{\rho}$. -/
noncomputable def truncatedHilbertKernel (ψ : ℝ → ℝ) (r η ρ : ℝ) : ℝ :=
  if η < |ρ| then (1 / (2 * Real.pi)) * (cutoffScale ψ r ρ / ρ) else 0

/-- Definitional expansion of `MeasureTheory.truncatedHilbertKernel`. -/
theorem truncatedHilbertKernel_def (ψ : ℝ → ℝ) (r η ρ : ℝ) :
    truncatedHilbertKernel ψ r η ρ =
      if η < |ρ| then (1 / (2 * Real.pi)) * (cutoffScale ψ r ρ / ρ) else 0 :=
  rfl

/-- Doubly truncated Hilbert transform obtained by convolving `G` with `truncatedHilbertKernel`:
$(H_{r, \eta} G)(\alpha) = \int_{\mathbb{R}} K_{r, \eta}(\alpha - \beta) G(\beta)\,d\beta$. -/
noncomputable def truncatedHilbertTrunc (ψ : ℝ → ℝ) (r η : ℝ) (G : ℝ → ℝ) (α : ℝ) : ℝ :=
  ∫ β : ℝ, truncatedHilbertKernel ψ r η (α - β) * G β

/-- Definitional expansion of `MeasureTheory.truncatedHilbertTrunc`. -/
theorem truncatedHilbertTrunc_def (ψ : ℝ → ℝ) (r η : ℝ) (G : ℝ → ℝ) (α : ℝ) :
    truncatedHilbertTrunc ψ r η G α =
      ∫ β : ℝ, truncatedHilbertKernel ψ r η (α - β) * G β :=
  rfl

/-- Smoothly truncated Hilbert transform at scale `r`, defined as the symmetric Cauchy principal
value:
$(H_r G)(\alpha) = \mathrm{p.v.}\int_{\mathbb{R}} \frac{1}{2\pi}
\frac{\psi((\alpha - \beta)/r)}{\alpha - \beta} G(\beta)\,d\beta$. -/
noncomputable def truncatedHilbert (ψ : ℝ → ℝ) (r : ℝ) (G : ℝ → ℝ) (α : ℝ) : ℝ :=
  cauchyPV (fun β ↦ (1 / (2 * Real.pi)) * (cutoffScale ψ r (α - β) / (α - β)) * G β) α

/-- Definitional expansion of `MeasureTheory.truncatedHilbert`. -/
theorem truncatedHilbert_def (ψ : ℝ → ℝ) (r : ℝ) (G : ℝ → ℝ) (α : ℝ) :
    truncatedHilbert ψ r G α =
      cauchyPV (fun β ↦ (1 / (2 * Real.pi)) * (cutoffScale ψ r (α - β) / (α - β)) * G β) α :=
  rfl

/-- `truncatedHilbertTrunc` agrees with the symmetric Cauchy principal value truncation
`cauchyPVTrunc` of the smoothly truncated Hilbert integrand. -/
theorem truncatedHilbertTrunc_eq_cauchyPVTrunc (ψ : ℝ → ℝ) (r η : ℝ) (G : ℝ → ℝ) (α : ℝ) :
    truncatedHilbertTrunc ψ r η G α =
      cauchyPVTrunc
        (fun β ↦ (1 / (2 * Real.pi)) * (cutoffScale ψ r (α - β) / (α - β)) * G β) α η := by
  rw [truncatedHilbertTrunc_def, cauchyPVTrunc_def,
    ← integral_indicator (measurableSet_gt_abs_sub α η)]
  congr 1
  funext β
  by_cases h : η < |α - β| <;> simp [truncatedHilbertKernel_def, h]

@[simp, grind =]
theorem truncatedHilbertKernel_neg {ψ : ℝ → ℝ} (hψ : IsEvenUnitCutoff ψ) (r η ρ : ℝ) :
    truncatedHilbertKernel ψ r η (-ρ) = -truncatedHilbertKernel ψ r η ρ := by
  rw [truncatedHilbertKernel_def, truncatedHilbertKernel_def, abs_neg]
  split_ifs
  · rw [cutoffScale_neg hψ, div_neg, mul_neg]
  · simp

theorem truncatedHilbertKernel_eq_zero_of_le (ψ : ℝ → ℝ) (r η ρ : ℝ) (h : |ρ| ≤ η) :
    truncatedHilbertKernel ψ r η ρ = 0 := by
  simp [truncatedHilbertKernel_def, not_lt.mpr h]

theorem truncatedHilbertKernel_eq_zero_of_ge {ψ : ℝ → ℝ} (hψ : IsEvenUnitCutoff ψ)
    {r η ρ : ℝ} (hr : 0 < r) (h : r ≤ |ρ|) :
    truncatedHilbertKernel ψ r η ρ = 0 := by
  rw [truncatedHilbertKernel_def]
  split_ifs
  · rw [cutoffScale_eq_zero hψ hr h, zero_div, mul_zero]
  · rfl

theorem abs_truncatedHilbertKernel_le {ψ : ℝ → ℝ} (hψ : IsEvenUnitCutoff ψ)
    {r η : ℝ} (hη : 0 < η) (ρ : ℝ) :
    |truncatedHilbertKernel ψ r η ρ| ≤ 1 / (2 * Real.pi * η) := by
  rw [truncatedHilbertKernel_def]
  split_ifs with h
  · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi)),
      abs_div, abs_of_nonneg (cutoffScale_nonneg hψ r ρ)]
    calc (1 / (2 * Real.pi)) * (cutoffScale ψ r ρ / |ρ|)
        ≤ (1 / (2 * Real.pi)) * (1 / η) := by
          gcongr
          exact cutoffScale_le_one hψ r ρ
      _ = 1 / (2 * Real.pi * η) := by ring
  · rw [abs_zero]
    positivity

/-- The doubly truncated Hilbert kernel is Lebesgue integrable on `ℝ` for every `r > 0` and
`η > 0`. -/
theorem integrable_truncatedHilbertKernel {ψ : ℝ → ℝ} (hψ : IsEvenUnitCutoff ψ)
    {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    Integrable (truncatedHilbertKernel ψ r η) volume := by
  have hmeas : AEStronglyMeasurable (truncatedHilbertKernel ψ r η) volume := by
    have hm1 : Measurable (fun ρ : ℝ ↦ (1 / (2 * Real.pi)) * (cutoffScale ψ r ρ / ρ)) :=
      measurable_const.mul ((cutoffScale_continuous hψ r).measurable.div measurable_id)
    have hopen : MeasurableSet {ρ : ℝ | η < |ρ|} :=
      (isOpen_lt continuous_const continuous_abs).measurableSet
    exact (hm1.indicator hopen).aestronglyMeasurable.congr (Eventually.of_forall fun ρ ↦ by
      by_cases h : η < |ρ| <;> simp [truncatedHilbertKernel_def, h])
  have hsupp : IntegrableOn (truncatedHilbertKernel ψ r η) (Icc (-r) r) :=
    Integrable.of_bound hmeas.restrict (1 / (2 * Real.pi * η))
      (Eventually.of_forall fun ρ ↦ by
        simpa [Real.norm_eq_abs] using abs_truncatedHilbertKernel_le hψ hη ρ)
  rw [← integrable_indicator_iff measurableSet_Icc] at hsupp
  refine hsupp.congr (Eventually.of_forall fun ρ ↦ ?_)
  by_cases hρ : ρ ∈ Icc (-r) r
  · simp [hρ]
  · rw [indicator_of_notMem hρ]
    have hge : r ≤ |ρ| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hρ
      rcases hρ with hlt | hgt
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact (truncatedHilbertKernel_eq_zero_of_ge hψ hr hge).symm

/-- Uniform Dirichlet sine integral bound on any real interval `[a, b]`:
$\left|\int_a^b \frac{\sin u}{u}\,du\right| \le \pi + 4$. -/
theorem abs_integral_sin_div_le (a b : ℝ) :
    |∫ u in a..b, Real.sin u / u| ≤ Real.pi + 4 := by
  have hcongr : ∫ u in a..b, Real.sin u / u = ∫ u in a..b, Real.sinc u := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with u hu _
    exact (Real.sinc_of_ne_zero (by simpa using hu)).symm
  have hsub : ∫ u in a..b, Real.sin u / u = Real.sineIntegral b - Real.sineIntegral a := by
    rw [hcongr, Real.sineIntegral_def, Real.sineIntegral_def]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (Real.continuous_sinc.intervalIntegrable (μ := volume) 0 a)
      (Real.continuous_sinc.intervalIntegrable (μ := volume) a b)
    linarith
  rw [hsub]
  calc |Real.sineIntegral b - Real.sineIntegral a|
      ≤ |Real.sineIntegral b| + |Real.sineIntegral a| := abs_sub _ _
    _ ≤ (Real.pi / 2 + 2) + (Real.pi / 2 + 2) :=
        add_le_add (Real.abs_sineIntegral_le b) (Real.abs_sineIntegral_le a)
    _ = Real.pi + 4 := by ring

private lemma abs_integral_sin_mul_div_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (ω : ℝ) :
    |∫ t in a..b, Real.sin (ω * t) / t| ≤ Real.pi + 4 := by
  by_cases hω : ω = 0
  · subst hω
    simp only [zero_mul, Real.sin_zero, zero_div, intervalIntegral.integral_zero, abs_zero]
    positivity
  · have hsub := intervalIntegral.integral_comp_mul_left (a := a) (b := b)
      (fun u : ℝ ↦ Real.sin u / u) hω
    simp only [smul_eq_mul] at hsub
    have hrew : ∫ u in (ω * a)..(ω * b), Real.sin u / u =
        ∫ t in a..b, Real.sin (ω * t) / t := by
      have h1 : ∫ u in (ω * a)..(ω * b), Real.sin u / u =
          ω * ∫ t in a..b, Real.sin (ω * t) / (ω * t) := by
        rw [hsub, ← mul_assoc, mul_inv_cancel₀ hω, one_mul]
      rw [h1, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hab] at ht
      have ht0 : t ≠ 0 := (ha.trans_le ht.1).ne'
      field_simp [hω, ht0]
    rw [← hrew]
    exact abs_integral_sin_div_le (ω * a) (ω * b)

private lemma fourier_ofReal_odd {K : ℝ → ℝ} (hK_int : Integrable K volume)
    (hK_odd : ∀ ρ : ℝ, K (-ρ) = -K ρ) (ξ : ℝ) :
    𝓕 (fun ρ : ℝ ↦ (K ρ : ℂ)) ξ =
      -Complex.I * ((∫ ρ : ℝ, Real.sin (2 * Real.pi * (ρ * ξ)) * K ρ : ℝ) : ℂ) := by
  rw [Real.fourier_eq']
  set F : ℝ → ℂ := fun ρ ↦
    Complex.exp (↑(-2 * Real.pi * (ρ * ξ)) * Complex.I) * (K ρ : ℂ)
  have hF_eq : (fun ρ : ℝ ↦ Complex.exp (↑(-2 * Real.pi * inner ℝ ρ ξ) * Complex.I) •
      (K ρ : ℂ)) = F := funext fun ρ ↦ by
    simp [F, RCLike.inner_apply, mul_comm]
  rw [hF_eq]
  have hF_int : Integrable F volume := by
    refine hK_int.norm.mono'
      (((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hK_int.aestronglyMeasurable)) ?_
    refine Eventually.of_forall fun ρ ↦ ?_
    dsimp only [F]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  have hsum : (2 : ℂ) * ∫ ρ : ℝ, F ρ = ∫ ρ : ℝ, (F ρ + F (-ρ)) := by
    rw [two_mul, integral_add hF_int hF_int.comp_neg, integral_neg_eq_self]
  have hpt : ∀ ρ : ℝ, F ρ + F (-ρ) =
      (-2 * Complex.I) * ((Real.sin (2 * Real.pi * (ρ * ξ)) * K ρ : ℝ) : ℂ) := fun ρ ↦ by
    set θ : ℝ := 2 * Real.pi * (ρ * ξ)
    have h1 : (-2 * Real.pi * (ρ * ξ) : ℝ) = -θ := by dsimp [θ]; ring
    have h2 : (-2 * Real.pi * (-ρ * ξ) : ℝ) = θ := by dsimp [θ]; ring
    have hsin : Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I) =
        (-2 * Complex.I) * Complex.sin (θ : ℂ) := by
      rw [Complex.sin]
      have hne : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      field_simp [hne]
      rw [Complex.I_sq]
      ring
    calc F ρ + F (-ρ)
        = (Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) *
            (K ρ : ℂ) := by
          dsimp [F]; rw [h1, h2, hK_odd ρ]; push_cast; ring
      _ = (-2 * Complex.I) * Complex.sin (θ : ℂ) * (K ρ : ℂ) := by rw [hsin]
      _ = (-2 * Complex.I) * ((Real.sin θ * K ρ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_sin, Complex.ofReal_mul]; ring
  simp_rw [hpt] at hsum
  rw [integral_const_mul] at hsum
  have hof : (∫ a : ℝ, ((Real.sin (2 * Real.pi * (a * ξ)) * K a : ℝ) : ℂ)) =
      ((∫ a : ℝ, Real.sin (2 * Real.pi * (a * ξ)) * K a : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ)
  rw [hof] at hsum
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [hsum]
  ring

private lemma abs_integral_unit_cutoff_sin_div_le {ψ : ℝ → ℝ} (hψ : IsEvenUnitCutoff ψ)
    {δ : ℝ} (hδ : 0 < δ) (ω : ℝ) :
    |∫ t in (0 : ℝ)..1,
      (if δ < t then Real.sin (ω * t) * (ψ t / t) else 0)| ≤ Real.pi + 5 := by
  set h : ℝ → ℝ := fun t ↦ if δ < t then Real.sin (ω * t) * (ψ t / t) else 0
  have hint_half : ∀ a b : ℝ, 1 / 2 ≤ a → a ≤ b → b ≤ 1 →
      IntervalIntegrable h volume a b ∧ |∫ t in a..b, h t| ≤ 1 := by
    intro a b ha hab hb
    have hm1 : Measurable (fun t : ℝ ↦ Real.sin (ω * t) * (ψ t / t)) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable.mul
        (hψ.continuous.measurable.div measurable_id)
    have hmeas : AEStronglyMeasurable h (volume.restrict (Ioc a b)) :=
      (hm1.ite (isOpen_lt continuous_const continuous_id).measurableSet
        measurable_const).aestronglyMeasurable
    have hbd : ∀ t ∈ Icc a b, ‖h t‖ ≤ 2 := fun t ht ↦ by
      have ht_pos : 0 < t := by linarith [ht.1]
      rw [Real.norm_eq_abs]
      dsimp only [h]
      split_ifs
      · rw [abs_mul, abs_div, abs_of_nonneg (hψ.nonneg t), abs_of_pos ht_pos]
        calc |Real.sin (ω * t)| * (ψ t / t)
            ≤ 1 * (1 / (1 / 2)) :=
              mul_le_mul (Real.abs_sin_le_one _)
                (div_le_div₀ zero_le_one (hψ.le_one t) (by norm_num) (ha.trans ht.1))
                (div_nonneg (hψ.nonneg t) ht_pos.le) zero_le_one
          _ = 2 := by norm_num
      · rw [abs_zero]; norm_num
    have hint : IntervalIntegrable h volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      refine Integrable.of_bound hmeas 2 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hbd t (Ioc_subset_Icc_self ht)
    refine ⟨hint, ?_⟩
    calc |∫ t in a..b, h t|
        = ‖∫ t in a..b, h t‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in a..b, ‖h t‖ := intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ t in a..b, (2 : ℝ) :=
          intervalIntegral.integral_mono_on hab hint.norm intervalIntegrable_const hbd
      _ = 2 * (b - a) := by simp [mul_comm]
      _ ≤ 1 := by linarith
  have hzero_on : ∀ c : ℝ, 0 ≤ c → c ≤ δ →
      IntervalIntegrable h volume 0 c ∧ ∫ t in (0 : ℝ)..c, h t = 0 := fun c hc0 hcδ ↦ by
    have hcongr : ∀ t ∈ uIoc 0 c, h t = 0 := fun t ht ↦ by
      rw [uIoc_of_le hc0] at ht
      simp [h, not_lt.mpr (ht.2.trans hcδ)]
    refine ⟨(intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      exact (hcongr t ht).symm
    · rw [intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ hcongr t ht)]
      simp
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · rw [(hzero_on 1 zero_le_one hδ1).2, abs_zero]; positivity
  · rcases le_or_gt (1 / 2) δ with hδ_half | hδ_half
    · obtain ⟨hint1, hzero1⟩ := hzero_on δ hδ.le le_rfl
      obtain ⟨hint2, hbd2⟩ := hint_half δ 1 hδ_half hδ1.le le_rfl
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hzero1, zero_add]
      linarith [Real.pi_pos]
    · obtain ⟨hint0, hzero0⟩ := hzero_on δ hδ.le le_rfl
      obtain ⟨hint2, hbd2⟩ := hint_half (1 / 2) 1 le_rfl (by norm_num) le_rfl
      have hmid_eq : ∀ t ∈ Ioc δ (1 / 2), h t = Real.sin (ω * t) / t := fun t ht ↦ by
        have hψ1 : ψ t = 1 := hψ.eq_one (by rw [abs_of_pos (hδ.trans ht.1)]; exact ht.2)
        simp [h, ht.1, hψ1, div_eq_mul_inv]
      have hint_sin : IntervalIntegrable (fun t : ℝ ↦ Real.sin (ω * t) / t) volume δ (1 / 2) :=
        ContinuousOn.intervalIntegrable <|
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn.div
            continuousOn_id fun t ht ↦ (hδ.trans_le (uIcc_of_le hδ_half.le ▸ ht).1).ne'
      have hint1 : IntervalIntegrable h volume δ (1 / 2) := by
        refine hint_sin.congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
        exact (hmid_eq t (uIoc_of_le hδ_half.le ▸ ht)).symm
      have hmid_int : ∫ t in δ..(1 / 2), h t = ∫ t in δ..(1 / 2), Real.sin (ω * t) / t :=
        intervalIntegral.integral_congr_ae <|
          Eventually.of_forall fun t ht ↦ hmid_eq t (uIoc_of_le hδ_half.le ▸ ht)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint0.trans hint1) hint2,
        ← intervalIntegral.integral_add_adjacent_intervals hint0 hint1, hzero0, zero_add, hmid_int]
      calc |(∫ t in δ..(1 / 2), Real.sin (ω * t) / t) + ∫ t in (1 / 2 : ℝ)..1, h t|
          ≤ |∫ t in δ..(1 / 2), Real.sin (ω * t) / t| + |∫ t in (1 / 2 : ℝ)..1, h t| :=
            abs_add_le _ _
        _ ≤ (Real.pi + 4) + 1 :=
            add_le_add (abs_integral_sin_mul_div_le hδ hδ_half.le ω) hbd2
        _ = Real.pi + 5 := by ring

/-- Scale- and truncation-uniform Fourier multiplier bound for the doubly truncated Hilbert kernel:
for every even smooth unit cutoff `ψ`, outer scale `r > 0`, inner cutoff `η > 0`, and frequency
`ξ : ℝ`, `‖𝓕 K_{r, η}(ξ)‖ ≤ 3`. -/
theorem norm_fourierIntegral_truncatedHilbertKernel_le {ψ : ℝ → ℝ} (hψ : IsEvenUnitCutoff ψ)
    {r η : ℝ} (hr : 0 < r) (hη : 0 < η) (ξ : ℝ) :
    ‖𝓕 (fun ρ : ℝ ↦ (truncatedHilbertKernel ψ r η ρ : ℂ)) ξ‖ ≤ 3 := by
  have hK_int : Integrable (truncatedHilbertKernel ψ r η) volume :=
    integrable_truncatedHilbertKernel hψ hr hη
  rw [fourier_ofReal_odd hK_int (truncatedHilbertKernel_neg hψ r η) ξ,
    norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  set f : ℝ → ℝ := fun ρ ↦ Real.sin (2 * Real.pi * (ρ * ξ)) * truncatedHilbertKernel ψ r η ρ
  have hf_int : Integrable f volume := by
    refine hK_int.norm.mono'
      ((Real.continuous_sin.comp (by fun_prop)).aestronglyMeasurable.mul
        hK_int.aestronglyMeasurable) (Eventually.of_forall fun ρ ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  have hf_even : ∀ ρ : ℝ, f (-ρ) = f ρ := fun ρ ↦ by
    dsimp only [f]
    rw [show 2 * Real.pi * (-ρ * ξ) = -(2 * Real.pi * (ρ * ξ)) by ring, Real.sin_neg,
      truncatedHilbertKernel_neg hψ, neg_mul_neg]
  have hsplit : ∫ ρ : ℝ, f ρ = 2 * ∫ ρ in Ioi (0 : ℝ), f ρ := by
    have hadd := integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hf_int
    rw [Set.compl_Ioi] at hadd
    have hIic : ∫ ρ in Iic (0 : ℝ), f ρ = ∫ ρ in Ioi (0 : ℝ), f ρ := by
      rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
        ← integral_indicator measurableSet_Ioi,
        ← integral_neg_eq_self ((Iio (0 : ℝ)).indicator f)]
      congr 1
      funext ρ
      by_cases hρ : 0 < ρ
      · rw [indicator_of_mem (show -ρ ∈ Iio (0 : ℝ) by simp [hρ]), indicator_of_mem hρ, hf_even]
      · rw [indicator_of_notMem (show -ρ ∉ Iio (0 : ℝ) by simp; linarith), indicator_of_notMem hρ]
    rw [← hadd, hIic, two_mul]
  have hIoi_eq : ∫ ρ in Ioi (0 : ℝ), f ρ = ∫ ρ in (0 : ℝ)..r, f ρ := by
    rw [intervalIntegral.integral_of_le hr.le, ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioc]
    congr 1
    funext ρ
    by_cases h1 : 0 < ρ
    · by_cases h2 : ρ ≤ r
      · simp [h1, h2]
      · have hge : r ≤ |ρ| := by rw [abs_of_pos h1]; linarith
        simp [f, h1, h2, truncatedHilbertKernel_eq_zero_of_ge hψ hr hge]
    · simp [h1]
  have hscale : 2 * ∫ ρ in (0 : ℝ)..r, f ρ =
      (1 / Real.pi) * ∫ t in (0 : ℝ)..1,
        (if η / r < t then Real.sin (2 * Real.pi * r * ξ * t) * (ψ t / t) else 0) := by
    have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) f hr.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hsub
    have h1 : ∫ ρ in (0 : ℝ)..r, f ρ = r * ∫ t in (0 : ℝ)..1, f (r * t) := by
      rw [hsub, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    rw [h1, ← mul_assoc, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
    rw [uIoc_of_le zero_le_one] at ht
    have hiff : η < |r * t| ↔ η / r < t := by
      rw [abs_of_pos (mul_pos hr ht.1), div_lt_iff₀ hr, mul_comm]
    dsimp only [f]
    rw [truncatedHilbertKernel_def, if_congr hiff rfl rfl]
    split_ifs
    · rw [cutoffScale_def, mul_div_cancel_left₀ t hr.ne',
        show 2 * Real.pi * (r * t * ξ) = 2 * Real.pi * r * ξ * t by ring]
      field_simp [hr.ne', ht.1.ne', Real.pi_ne_zero]
    · ring
  rw [hsplit, hIoi_eq, hscale, abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
  calc (1 / Real.pi) *
        |∫ t in (0 : ℝ)..1,
          if η / r < t then Real.sin (2 * Real.pi * r * ξ * t) * (ψ t / t) else 0|
      ≤ (1 / Real.pi) * (Real.pi + 5) :=
        mul_le_mul_of_nonneg_left
          (abs_integral_unit_cutoff_sin_div_le hψ (div_pos hη hr) (2 * Real.pi * r * ξ))
          (one_div_pos.mpr Real.pi_pos).le
    _ ≤ 3 := by
        rw [one_div_mul_eq_div, div_le_iff₀ Real.pi_pos]
        linarith [Real.pi_gt_three]

end TruncatedHilbert

/-! ### Uniform-in-Scale $L^2$ Boundedness via Plancherel and Fatou -/

section L2Bounds

private lemma truncatedHilbertTrunc_eq_convolution_complex (ψ : ℝ → ℝ) (r η : ℝ) (G : ℝ → ℝ)
    (α : ℝ) :
    ((truncatedHilbertTrunc ψ r η G α : ℝ) : ℂ) =
      ((fun ρ : ℝ ↦ (truncatedHilbertKernel ψ r η ρ : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        (fun β : ℝ ↦ (G β : ℂ))) α := by
  rw [MeasureTheory.convolution_def, truncatedHilbertTrunc_def]
  have hof : ((∫ β : ℝ, truncatedHilbertKernel ψ r η (α - β) * G β : ℝ) : ℂ) =
      ∫ β : ℝ, ((truncatedHilbertKernel ψ r η (α - β) * G β : ℝ) : ℂ) :=
    (integral_ofReal (𝕜 := ℂ)).symm
  rw [hof]
  simp only [ContinuousLinearMap.mul_apply', Complex.ofReal_mul]
  have hsub := integral_sub_left_eq_self
    (fun β : ℝ ↦ (truncatedHilbertKernel ψ r η β : ℂ) * (G (α - β) : ℂ)) volume α
  simpa only [sub_sub_cancel] using hsub

private lemma lintegral_sq_eq_eLpNorm_sq {f : ℝ → ℝ} (hf2 : MemLp f 2 volume) :
    ENNReal.ofReal (∫ x : ℝ, (f x) ^ 2) = (eLpNorm (fun x : ℝ ↦ (f x : ℂ)) 2 volume) ^ (2 : ℝ) := by
  have hf_int : Integrable (fun x : ℝ ↦ (f x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hf2.aestronglyMeasurable).mp hf2
  have hf_c_meas : AEStronglyMeasurable (fun x : ℝ ↦ (f x : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hf2.aestronglyMeasurable
  rw [ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall fun _ ↦ sq_nonneg _),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf_c_meas,
    ← ENNReal.rpow_mul]
  norm_num
  refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

private lemma memLp_two_ofReal {f : ℝ → ℝ} (hf2 : MemLp f 2 volume) :
    MemLp (fun x : ℝ ↦ (f x : ℂ)) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hf2.aestronglyMeasurable)).mpr ?_
  have hsq := (memLp_two_iff_integrable_sq hf2.aestronglyMeasurable).mp hf2
  exact hsq.congr (Eventually.of_forall fun x ↦ by
    dsimp only
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs])

private lemma integrable_truncatedHilbertTrunc {ψ : ℝ → ℝ} (hψ : IsEvenUnitCutoff ψ)
    {r η : ℝ} (hr : 0 < r) (hη : 0 < η) {G : ℝ → ℝ} (hG1 : Integrable G volume) :
    Integrable (truncatedHilbertTrunc ψ r η G) volume := by
  have hconv1 : Integrable (fun α : ℝ ↦ (truncatedHilbertTrunc ψ r η G α : ℂ)) volume :=
    ((integrable_truncatedHilbertKernel hψ hr hη).ofReal.integrable_convolution
      (ContinuousLinearMap.mul ℂ ℂ) hG1.ofReal).congr (Eventually.of_forall fun α ↦
        (truncatedHilbertTrunc_eq_convolution_complex ψ r η G α).symm)
  simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hconv1.re

/-- Square integrability of the doubly truncated Hilbert transform `truncatedHilbertTrunc`
for `G ∈ L¹`. -/
theorem integrable_sq_truncatedHilbertTrunc {ψ : ℝ → ℝ} (hψ : IsEvenUnitCutoff ψ)
    {r η : ℝ} (hr : 0 < r) (hη : 0 < η) {G : ℝ → ℝ} (hG1 : Integrable G volume) :
    Integrable (fun α : ℝ ↦ (truncatedHilbertTrunc ψ r η G α) ^ 2) volume := by
  have htrunc1 : Integrable (truncatedHilbertTrunc ψ r η G) volume :=
    integrable_truncatedHilbertTrunc hψ hr hη hG1
  set M : ℝ := (1 / (2 * Real.pi * η)) * ∫ β : ℝ, |G β|
  have hbd : ∀ α : ℝ, |truncatedHilbertTrunc ψ r η G α| ≤ M := fun α ↦ by
    rw [truncatedHilbertTrunc_def, ← Real.norm_eq_abs]
    calc ‖∫ β : ℝ, truncatedHilbertKernel ψ r η (α - β) * G β‖
        ≤ ∫ β : ℝ, ‖truncatedHilbertKernel ψ r η (α - β) * G β‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ β : ℝ, (1 / (2 * Real.pi * η)) * |G β| := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hG1.norm.const_mul _) (Eventually.of_forall fun β ↦ ?_)
          change ‖truncatedHilbertKernel ψ r η (α - β) * G β‖ ≤ (1 / (2 * Real.pi * η)) * |G β|
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (abs_truncatedHilbertKernel_le hψ hη (α - β))
            (abs_nonneg _)
      _ = M := integral_const_mul _ _
  refine (htrunc1.norm.const_mul M).mono' (htrunc1.aestronglyMeasurable.pow 2)
    (Eventually.of_forall fun α ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, ← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (hbd α) (abs_nonneg _)

/-- Scale- and truncation-uniform $L^2$ bound for `truncatedHilbertTrunc`:
for any even smooth unit cutoff `ψ`, `r > 0`, `η > 0`, and `G ∈ L¹ ∩ L²`,
$\int_{\mathbb{R}} (H_{r, \eta} G(\alpha))^2\,d\alpha
\le 9 \int_{\mathbb{R}} G(\alpha)^2\,d\alpha$. -/
theorem integral_sq_truncatedHilbertTrunc_le {ψ : ℝ → ℝ} (hψ : IsEvenUnitCutoff ψ)
    {r η : ℝ} (hr : 0 < r) (hη : 0 < η) {G : ℝ → ℝ}
    (hG1 : Integrable G volume) (hG2 : MemLp G 2 volume) :
    ∫ α : ℝ, (truncatedHilbertTrunc ψ r η G α) ^ 2 ≤ 9 * ∫ α : ℝ, (G α) ^ 2 := by
  set K_c : ℝ → ℂ := fun ρ ↦ (truncatedHilbertKernel ψ r η ρ : ℂ)
  set G_c : ℝ → ℂ := fun β ↦ (G β : ℂ)
  set conv : ℝ → ℂ := K_c ⋆[ContinuousLinearMap.mul ℂ ℂ] G_c
  have hK_c1 : Integrable K_c volume := (integrable_truncatedHilbertKernel hψ hr hη).ofReal
  have hG_c1 : Integrable G_c volume := hG1.ofReal
  have hG_c2 : MemLp G_c 2 volume := memLp_two_ofReal hG2
  have hconv_eq : conv = fun α ↦ (truncatedHilbertTrunc ψ r η G α : ℂ) :=
    funext fun α ↦ (truncatedHilbertTrunc_eq_convolution_complex ψ r η G α).symm
  have hconv1 : Integrable conv volume :=
    hK_c1.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hG_c1
  have htrunc2 : MemLp (truncatedHilbertTrunc ψ r η G) 2 volume :=
    (memLp_two_iff_integrable_sq
      (integrable_truncatedHilbertTrunc hψ hr hη hG1).aestronglyMeasurable).mpr
      (integrable_sq_truncatedHilbertTrunc hψ hr hη hG1)
  have hconv2 : MemLp conv 2 volume := by
    rw [hconv_eq]; exact memLp_two_ofReal htrunc2
  have hplanch : eLpNorm conv 2 volume ≤ (3 : ℝ≥0∞) * eLpNorm G_c 2 volume := by
    rw [← hconv1.eLpNorm_fourier_two_eq hconv2, ← hG_c1.eLpNorm_fourier_two_eq hG_c2]
    have hpt : ∀ ξ : ℝ, ‖𝓕 conv ξ‖ ≤ ‖((3 : ℂ) • 𝓕 G_c) ξ‖ := fun ξ ↦ by
      rw [Real.fourier_mul_convolution_eq hK_c1 hG_c1 ξ, Pi.smul_apply, norm_mul, norm_smul,
        show ‖(3 : ℂ)‖ = 3 by norm_num]
      exact mul_le_mul_of_nonneg_right
        (norm_fourierIntegral_truncatedHilbertKernel_le hψ hr hη ξ) (norm_nonneg _)
    calc eLpNorm (𝓕 conv) 2 volume
        ≤ eLpNorm ((3 : ℂ) • 𝓕 G_c) 2 volume :=
          eLpNorm_mono (hconv1.memLp_fourier_two hconv2).aestronglyMeasurable hpt
      _ = (3 : ℝ≥0∞) * eLpNorm (𝓕 G_c) 2 volume := by
          rw [eLpNorm_const_smul]
          congr 1
          rw [← ofReal_norm, show ‖(3 : ℂ)‖ = 3 by norm_num]
          norm_num
  have hsq : ENNReal.ofReal (∫ α : ℝ, (truncatedHilbertTrunc ψ r η G α) ^ 2) ≤
      ENNReal.ofReal (9 * ∫ α : ℝ, (G α) ^ 2) := by
    rw [lintegral_sq_eq_eLpNorm_sq htrunc2, ← hconv_eq,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9), lintegral_sq_eq_eLpNorm_sq hG2]
    calc (eLpNorm conv 2 volume) ^ (2 : ℝ)
        ≤ ((3 : ℝ≥0∞) * eLpNorm G_c 2 volume) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow hplanch zero_le_two
      _ = (3 : ℝ≥0∞) ^ (2 : ℝ) * (eLpNorm G_c 2 volume) ^ (2 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ zero_le_two
      _ = ENNReal.ofReal 9 * (eLpNorm G_c 2 volume) ^ (2 : ℝ) := by
          congr 1; norm_cast
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))).mp hsq

/-- Pointwise existence of the smoothly truncated Hilbert transform for a locally Lipschitz
integrable function `G`. -/
theorem hasCauchyPV_truncatedHilbert_of_lipschitz {ψ : ℝ → ℝ} (hψ : IsEvenUnitCutoff ψ)
    {r : ℝ} (hr : 0 < r) {G : ℝ → ℝ} (hG_meas : AEStronglyMeasurable G volume)
    {α : ℝ} (hG_lip : ∃ M : ℝ, ∀ β : ℝ, |α - β| ≤ r / 2 → |G β - G α| ≤ M * |α - β|)
    (hG_far : IntegrableOn G {β : ℝ | r / 2 < |α - β| ∧ |α - β| ≤ r}) :
    HasCauchyPV
      (fun β ↦ (1 / (2 * Real.pi)) * (cutoffScale ψ r (α - β) / (α - β)) * G β)
      α (truncatedHilbert ψ r G α) := by
  set f : ℝ → ℝ := fun β ↦ (1 / (2 * Real.pi)) * cutoffScale ψ r (α - β) * G β
  have hf_eq : (fun β ↦ (1 / (2 * Real.pi)) * (cutoffScale ψ r (α - β) / (α - β)) * G β) =
      fun β ↦ f β / (α - β) := funext fun β ↦ by dsimp only [f]; ring
  have hf_meas : AEStronglyMeasurable f volume :=
    (aestronglyMeasurable_const.mul
      ((cutoffScale_continuous hψ r).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable).mul hG_meas
  obtain ⟨M, hM⟩ := hG_lip
  have hf_lip : ∃ M' : ℝ, ∀ β : ℝ, |α - β| ≤ r / 2 → |f β - f α| ≤ M' * |α - β| := by
    refine ⟨M / (2 * Real.pi), fun β hβ ↦ ?_⟩
    have hψβ : cutoffScale ψ r (α - β) = 1 := cutoffScale_eq_one hψ hr hβ
    have hψα : cutoffScale ψ r (α - α) = 1 :=
      cutoffScale_eq_one hψ hr (by rw [sub_self, abs_zero]; linarith)
    dsimp only [f]
    rw [hψβ, hψα, mul_one, ← mul_sub, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
    calc (1 / (2 * Real.pi)) * |G β - G α|
        ≤ (1 / (2 * Real.pi)) * (M * |α - β|) :=
          mul_le_mul_of_nonneg_left (hM β hβ) (by positivity)
      _ = M / (2 * Real.pi) * |α - β| := by ring
  have hf_far : IntegrableOn (fun β ↦ f β / (α - β)) {β : ℝ | r / 2 < |α - β|} := by
    set A : Set ℝ := {β : ℝ | r / 2 < |α - β| ∧ |α - β| ≤ r}
    have hA_meas : MeasurableSet A := measurableSet_annulus_abs_sub α (r / 2) r
    have hFar_meas : MeasurableSet {β : ℝ | r / 2 < |α - β|} :=
      measurableSet_gt_abs_sub α (r / 2)
    have hfA : IntegrableOn (fun β ↦ f β / (α - β)) A := by
      refine (hG_far.norm.const_mul (1 / (Real.pi * r))).mono'
        ((hf_meas.aemeasurable.div
          (continuous_const.sub
            continuous_id).measurable.aemeasurable).aestronglyMeasurable.mono_measure
          Measure.restrict_le_self) ?_
      filter_upwards [ae_restrict_mem hA_meas] with β hβ
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div]
      dsimp only [f]
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi)),
        abs_of_nonneg (cutoffScale_nonneg hψ r (α - β))]
      calc (1 / (2 * Real.pi)) * cutoffScale ψ r (α - β) * |G β| / |α - β|
          ≤ (1 / (2 * Real.pi)) * 1 * |G β| / (r / 2) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (cutoffScale_le_one hψ r (α - β)) (by positivity))
                (abs_nonneg _))
              (half_pos hr) hβ.1.le
        _ = 1 / (Real.pi * r) * |G β| := by field_simp [Real.pi_ne_zero, hr.ne']
    rw [← integrable_indicator_iff hFar_meas]
    rw [← integrable_indicator_iff hA_meas] at hfA
    refine hfA.congr (Eventually.of_forall fun β ↦ ?_)
    by_cases h1 : r / 2 < |α - β|
    · by_cases h2 : |α - β| ≤ r
      · simp [A, h1, h2]
      · have hzero : cutoffScale ψ r (α - β) = 0 :=
          cutoffScale_eq_zero hψ hr (le_of_not_ge h2)
        simp [A, f, h1, h2, hzero]
    · simp [A, h1]
  have hpv := hasCauchyPV_div_sub_of_lipschitz (half_pos hr) hf_meas hf_lip hf_far
  rw [← hf_eq] at hpv
  rwa [truncatedHilbert_def, hpv.cauchyPV_eq]

/-- Every `C¹` function admits the smoothly truncated Hilbert transform as a symmetric Cauchy
principal value at every point `α : ℝ`. -/
theorem hasCauchyPV_truncatedHilbert_of_contDiff {ψ : ℝ → ℝ} (hψ : IsEvenUnitCutoff ψ)
    {r : ℝ} (hr : 0 < r) {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) (α : ℝ) :
    HasCauchyPV
      (fun β ↦ (1 / (2 * Real.pi)) * (cutoffScale ψ r (α - β) / (α - β)) * G β)
      α (truncatedHilbert ψ r G α) := by
  have hG_cont : Continuous G := hG.continuous
  have hG_lip : ∃ M : ℝ, ∀ β : ℝ, |α - β| ≤ r / 2 → |G β - G α| ≤ M * |α - β| := by
    have hd_cont : Continuous (fun x : ℝ ↦ ‖deriv G x‖) :=
      continuous_norm.comp (hG.continuous_deriv le_rfl)
    obtain ⟨x₀, -, hx₀⟩ := (isCompact_Icc (a := α - r / 2) (b := α + r / 2)).exists_isMaxOn
      ⟨α, by constructor <;> linarith⟩ hd_cont.continuousOn
    refine ⟨‖deriv G x₀‖, fun β hβ ↦ ?_⟩
    have hβ_mem : β ∈ Icc (α - r / 2) (α + r / 2) := by
      rw [← setOf_abs_sub_le_eq_Icc]; exact hβ
    have hα_mem : α ∈ Icc (α - r / 2) (α + r / 2) := by constructor <;> linarith
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := G)
      (s := Icc (α - r / 2) (α + r / 2))
      (fun x _ ↦ (hG.differentiable one_ne_zero).differentiableAt)
      (fun x hx ↦ hx₀ hx) (convex_Icc _ _) hα_mem hβ_mem
    simpa only [Real.norm_eq_abs, abs_sub_comm] using hmv
  have hG_far : IntegrableOn G {β : ℝ | r / 2 < |α - β| ∧ |α - β| ≤ r} := by
    refine (hG_cont.continuousOn.integrableOn_Icc (a := α - r) (b := α + r)).mono_set ?_
    intro β hβ
    rw [← setOf_abs_sub_le_eq_Icc]
    exact hβ.2
  exact hasCauchyPV_truncatedHilbert_of_lipschitz hψ hr hG_cont.aestronglyMeasurable hG_lip hG_far

private lemma lintegral_sq_truncatedHilbert_le_of_hasCauchyPV {ψ : ℝ → ℝ}
    (hψ : IsEvenUnitCutoff ψ) {r : ℝ} (hr : 0 < r) {G : ℝ → ℝ}
    (hG1 : Integrable G volume) (hG2 : MemLp G 2 volume)
    (hPV : ∀ᵐ α ∂volume, ∃ L : ℝ,
      HasCauchyPV (fun β ↦ (1 / (2 * Real.pi)) * (cutoffScale ψ r (α - β) / (α - β)) * G β) α L) :
    AEStronglyMeasurable (truncatedHilbert ψ r G) volume ∧
      ∫⁻ α : ℝ, ENNReal.ofReal ((truncatedHilbert ψ r G α) ^ 2) ≤
        ENNReal.ofReal (9 * ∫ α : ℝ, (G α) ^ 2) := by
  let η : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hη_pos : ∀ n : ℕ, 0 < η n := fun n ↦ by positivity
  have hη_tendsto : Tendsto η atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hη_pos)
  let fn : ℕ → ℝ → ℝ := fun n ↦ truncatedHilbertTrunc ψ r (η n) G
  have hfn_meas : ∀ n : ℕ, AEStronglyMeasurable (fn n) volume := fun n ↦
    (integrable_truncatedHilbertTrunc hψ hr (hη_pos n) hG1).aestronglyMeasurable
  have hfn_tendsto :
      ∀ᵐ α ∂volume, Tendsto (fun n ↦ fn n α) atTop (𝓝 (truncatedHilbert ψ r G α)) := by
    filter_upwards [hPV] with α ⟨L, hL⟩
    rw [truncatedHilbert_def, hL.cauchyPV_eq]
    exact (hL.comp hη_tendsto).congr fun n ↦
      (truncatedHilbertTrunc_eq_cauchyPVTrunc ψ r (η n) G α).symm
  have hH_meas : AEStronglyMeasurable (truncatedHilbert ψ r G) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop hfn_meas hfn_tendsto
  refine ⟨hH_meas, ?_⟩
  have hfn_enorm : ∀ n : ℕ, AEMeasurable (fun α : ℝ ↦ ENNReal.ofReal ((fn n α) ^ 2)) volume :=
    fun n ↦ (ENNReal.continuous_ofReal.comp (continuous_pow 2)).measurable.comp_aemeasurable
      (hfn_meas n).aemeasurable
  have hliminf_eq : (fun α : ℝ ↦ ENNReal.ofReal ((truncatedHilbert ψ r G α) ^ 2)) =ᵐ[volume]
      fun α ↦ liminf (fun n ↦ ENNReal.ofReal ((fn n α) ^ 2)) atTop := by
    filter_upwards [hfn_tendsto] with α hα
    exact ((ENNReal.continuous_ofReal.comp (continuous_pow 2)).continuousAt.tendsto.comp
      hα).liminf_eq.symm
  calc ∫⁻ α : ℝ, ENNReal.ofReal ((truncatedHilbert ψ r G α) ^ 2)
      = ∫⁻ α : ℝ, liminf (fun n ↦ ENNReal.ofReal ((fn n α) ^ 2)) atTop :=
        lintegral_congr_ae hliminf_eq
    _ ≤ liminf (fun n ↦ ∫⁻ α : ℝ, ENNReal.ofReal ((fn n α) ^ 2)) atTop :=
        lintegral_liminf_le' hfn_enorm
    _ ≤ ENNReal.ofReal (9 * ∫ α : ℝ, (G α) ^ 2) := by
        refine liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦ ?_).frequently
        have hsq_int := integrable_sq_truncatedHilbertTrunc hψ hr (hη_pos n) hG1
        rw [← ofReal_integral_eq_lintegral_ofReal hsq_int
          (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal
          (integral_sq_truncatedHilbertTrunc_le hψ hr (hη_pos n) hG1 hG2)

/-- Square integrability of the smoothly truncated Hilbert transform `truncatedHilbert` for
`G ∈ L¹ ∩ L²` whose principal value exists almost everywhere. -/
theorem integrable_sq_truncatedHilbert_of_hasCauchyPV {ψ : ℝ → ℝ} (hψ : IsEvenUnitCutoff ψ)
    {r : ℝ} (hr : 0 < r) {G : ℝ → ℝ} (hG1 : Integrable G volume) (hG2 : MemLp G 2 volume)
    (hPV : ∀ᵐ α ∂volume, ∃ L : ℝ,
      HasCauchyPV (fun β ↦ (1 / (2 * Real.pi)) * (cutoffScale ψ r (α - β) / (α - β)) * G β) α L) :
    Integrable (fun α : ℝ ↦ (truncatedHilbert ψ r G α) ^ 2) volume := by
  obtain ⟨hH_meas, hlint⟩ := lintegral_sq_truncatedHilbert_le_of_hasCauchyPV hψ hr hG1 hG2 hPV
  refine ⟨hH_meas.pow 2, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (∫⁻ α : ℝ, ‖(truncatedHilbert ψ r G α) ^ 2‖ₑ) =
      ∫⁻ α : ℝ, ENNReal.ofReal ((truncatedHilbert ψ r G α) ^ 2) :=
    lintegral_congr fun α ↦ Real.eNorm_eq_ofReal (sq_nonneg _)
  rw [heq]
  exact hlint.trans_lt ENNReal.ofReal_lt_top

/-- Scale-uniform $L^2$ bound for `truncatedHilbert` via Fatou's lemma for `G ∈ L¹ ∩ L²` whose
principal value exists almost everywhere:
$\int_{\mathbb{R}} (H_r G(\alpha))^2\,d\alpha \le 9 \int_{\mathbb{R}} G(\alpha)^2\,d\alpha$. -/
theorem integral_sq_truncatedHilbert_le_of_hasCauchyPV {ψ : ℝ → ℝ} (hψ : IsEvenUnitCutoff ψ)
    {r : ℝ} (hr : 0 < r) {G : ℝ → ℝ} (hG1 : Integrable G volume) (hG2 : MemLp G 2 volume)
    (hPV : ∀ᵐ α ∂volume, ∃ L : ℝ,
      HasCauchyPV (fun β ↦ (1 / (2 * Real.pi)) * (cutoffScale ψ r (α - β) / (α - β)) * G β) α L) :
    ∫ α : ℝ, (truncatedHilbert ψ r G α) ^ 2 ≤ 9 * ∫ α : ℝ, (G α) ^ 2 := by
  have hint := integrable_sq_truncatedHilbert_of_hasCauchyPV hψ hr hG1 hG2 hPV
  obtain ⟨_, hlint⟩ := lintegral_sq_truncatedHilbert_le_of_hasCauchyPV hψ hr hG1 hG2 hPV
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ sq_nonneg _)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))).mp hlint

/-- Square integrability of `truncatedHilbert ψ r G` for every compactly supported `C¹` function
`G`. -/
theorem integrable_sq_truncatedHilbert {ψ : ℝ → ℝ} (hψ : IsEvenUnitCutoff ψ)
    {r : ℝ} (hr : 0 < r) {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) (hG_supp : HasCompactSupport G) :
    Integrable (fun α : ℝ ↦ (truncatedHilbert ψ r G α) ^ 2) volume :=
  integrable_sq_truncatedHilbert_of_hasCauchyPV hψ hr
    (hG.continuous.integrable_of_hasCompactSupport hG_supp)
    (hG.continuous.memLp_of_hasCompactSupport hG_supp)
    (Eventually.of_forall fun α ↦ ⟨truncatedHilbert ψ r G α,
      hasCauchyPV_truncatedHilbert_of_contDiff hψ hr hG α⟩)

/-- Scale-uniform $L^2$ bound for `truncatedHilbert ψ r G` on compactly supported `C¹` functions:
$\int_{\mathbb{R}} (H_r G(\alpha))^2\,d\alpha \le 9 \int_{\mathbb{R}} G(\alpha)^2\,d\alpha$. -/
theorem integral_sq_truncatedHilbert_le {ψ : ℝ → ℝ} (hψ : IsEvenUnitCutoff ψ)
    {r : ℝ} (hr : 0 < r) {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) (hG_supp : HasCompactSupport G) :
    ∫ α : ℝ, (truncatedHilbert ψ r G α) ^ 2 ≤ 9 * ∫ α : ℝ, (G α) ^ 2 :=
  integral_sq_truncatedHilbert_le_of_hasCauchyPV hψ hr
    (hG.continuous.integrable_of_hasCompactSupport hG_supp)
    (hG.continuous.memLp_of_hasCompactSupport hG_supp)
    (Eventually.of_forall fun α ↦ ⟨truncatedHilbert ψ r G α,
      hasCauchyPV_truncatedHilbert_of_contDiff hψ hr hG α⟩)

/-- Square-root $L^2$ norm form of the scale-uniform bound for `truncatedHilbert`:
$\|H_r G\|_{L^2} \le 3 \|G\|_{L^2}$ for every compactly supported `C¹` function `G`. -/
theorem sqrt_integral_sq_truncatedHilbert_le {ψ : ℝ → ℝ} (hψ : IsEvenUnitCutoff ψ)
    {r : ℝ} (hr : 0 < r) {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) (hG_supp : HasCompactSupport G) :
    Real.sqrt (∫ α : ℝ, (truncatedHilbert ψ r G α) ^ 2) ≤
      3 * Real.sqrt (∫ α : ℝ, (G α) ^ 2) := by
  have h := integral_sq_truncatedHilbert_le hψ hr hG hG_supp
  calc Real.sqrt (∫ α : ℝ, (truncatedHilbert ψ r G α) ^ 2)
      ≤ Real.sqrt (9 * ∫ α : ℝ, (G α) ^ 2) := Real.sqrt_le_sqrt h
    _ = Real.sqrt 9 * Real.sqrt (∫ α : ℝ, (G α) ^ 2) := Real.sqrt_mul (by norm_num) _
    _ = 3 * Real.sqrt (∫ α : ℝ, (G α) ^ 2) := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end L2Bounds

/-! ### Positive and Negative Principal-Value Witnesses -/

section Witnesses

/-- Negative principal-value witness: `y ↦ if |y| ≤ 1 then 1 / |y| else 0` does not admit a
symmetric Cauchy principal value at `0`. -/
theorem not_exists_hasCauchyPV_indicator_inv_abs_zero :
    ¬ ∃ L : ℝ, HasCauchyPV (fun y : ℝ ↦ if |y| ≤ 1 then 1 / |y| else 0) 0 L := by
  rintro ⟨L, hL⟩
  set g : ℝ → ℝ := fun y ↦ if |y| ≤ 1 then 1 / |y| else 0
  have heval : ∀ᶠ η in 𝓝[>] (0 : ℝ), cauchyPVTrunc g 0 η = 2 * (-Real.log η) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η hη
    rw [cauchyPVTrunc_def]
    have hrew : ∫ y in {y : ℝ | η < |0 - y|}, g y =
        ∫ y in {y : ℝ | η < |0 - y| ∧ |0 - y| ≤ 1}, (1 / |y|) := by
      rw [← integral_indicator (measurableSet_gt_abs_sub 0 η),
        ← integral_indicator (measurableSet_annulus_abs_sub 0 η 1)]
      congr 1
      funext y
      set S0 : Set ℝ := {y : ℝ | η < |0 - y| ∧ |0 - y| ≤ 1}
      by_cases h1 : η < |0 - y|
      · by_cases h2 : |y| ≤ 1
        · have h2' : |0 - y| ≤ 1 := by simpa using h2
          rw [indicator_of_mem h1, indicator_of_mem (show y ∈ S0 from ⟨h1, h2'⟩)]
          simp [g, h2]
        · have h2' : ¬ |0 - y| ≤ 1 := by simpa using h2
          rw [indicator_of_mem h1, indicator_of_notMem (show y ∉ S0 from fun h ↦ h2' h.2)]
          simp [g, h2]
      · rw [indicator_of_notMem h1, indicator_of_notMem (show y ∉ S0 from fun h ↦ h1 h.1)]
    rw [hrew]
    set S_neg : Set ℝ := Ico (-1 : ℝ) (-η)
    set S_pos : Set ℝ := Ioc η 1
    have hset : {y : ℝ | η < |0 - y| ∧ |0 - y| ≤ 1} = S_neg ∪ S_pos := by
      ext y
      simp only [S_neg, S_pos, mem_ofPred_eq, mem_union, mem_Ico, mem_Ioc, zero_sub, abs_neg]
      rcases le_or_gt 0 y with hy | hy
      · rw [abs_of_nonneg hy]
        exact ⟨Or.inr, fun h ↦ h.elim (fun h ↦ by linarith [hη.1]) id⟩
      · rw [abs_of_neg hy]
        exact ⟨fun ⟨h1, h2⟩ ↦ Or.inl ⟨by linarith, by linarith⟩,
          fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩)
            (fun ⟨h1, _⟩ ↦ by linarith [hη.1])⟩
    have hdisj : Disjoint S_neg S_pos := Set.disjoint_left.2 fun _ h1 h2 ↦ by
      linarith [h1.2, h2.1, hη.1]
    have hpos_int : IntegrableOn (fun y : ℝ ↦ 1 / |y|) S_pos :=
      (ContinuousOn.integrableOn_Icc (a := η) (b := 1)
        (continuousOn_const.div continuous_abs.continuousOn fun y hy ↦
          (abs_pos.mpr (hη.1.trans_le hy.1).ne').ne')).mono_set Ioc_subset_Icc_self
    have hneg_int : IntegrableOn (fun y : ℝ ↦ 1 / |y|) S_neg :=
      (ContinuousOn.integrableOn_Icc (a := -1) (b := -η)
        (continuousOn_const.div continuous_abs.continuousOn fun y hy ↦
          (abs_pos.mpr (by linarith [hy.2, hη.1] : y ≠ 0)).ne')).mono_set Ico_subset_Icc_self
    have hpos_val : ∫ y in S_pos, (1 / |y|) = -Real.log η := by
      have hc : ∫ y in S_pos, (1 / |y|) = ∫ y in S_pos, y⁻¹ :=
        setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ by
          rw [abs_of_pos (hη.1.trans hy.1), one_div]
      rw [hc, ← intervalIntegral.integral_of_le hη.2.le,
        integral_inv_of_pos hη.1 zero_lt_one, Real.log_div one_ne_zero hη.1.ne', Real.log_one,
        zero_sub]
    have hneg_val : ∫ y in S_neg, (1 / |y|) = ∫ y in S_pos, (1 / |y|) := by
      rw [← integral_indicator measurableSet_Ico, ← integral_indicator measurableSet_Ioc,
        ← integral_neg_eq_self (S_neg.indicator fun y : ℝ ↦ 1 / |y|)]
      congr 1
      funext y
      by_cases hy : y ∈ S_pos
      · rw [indicator_of_mem (show -y ∈ S_neg from ⟨by linarith [hy.2], by linarith [hy.1]⟩),
          indicator_of_mem hy, abs_neg]
      · rw [indicator_of_notMem (show -y ∉ S_neg from fun h ↦ hy ⟨by linarith [h.2],
          by linarith [h.1]⟩), indicator_of_notMem hy]
    rw [hset, setIntegral_union hdisj measurableSet_Ioc hneg_int hpos_int, hneg_val, hpos_val,
      two_mul]
  have htop : Tendsto (cauchyPVTrunc g 0) (𝓝[>] 0) atTop :=
    ((tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).const_mul_atTop zero_lt_two).congr'
      (heval.mono fun _ hη ↦ hη.symm)
  exact not_tendsto_nhds_of_tendsto_atTop htop L hL

/-- Positive principal-value witness: the odd truncated reciprocal
`y ↦ if |y| ≤ 1 then 1 / y else 0` has symmetric Cauchy principal value `0` at `0`. -/
theorem hasCauchyPV_indicator_inv_zero :
    HasCauchyPV (fun y : ℝ ↦ if |y| ≤ 1 then 1 / y else 0) 0 0 := by
  rw [hasCauchyPV_def]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η _
  rw [cauchyPVTrunc_def]
  have heq : ∫ y in {y : ℝ | η < |0 - y|}, (if |y| ≤ 1 then (1 : ℝ) / y else 0) =
      -(∫ y in {y : ℝ | η < |0 - y| ∧ |0 - y| ≤ 1}, (1 : ℝ) / (0 - y)) := by
    rw [← integral_neg, ← integral_indicator (measurableSet_gt_abs_sub 0 η),
      ← integral_indicator (measurableSet_annulus_abs_sub 0 η 1)]
    congr 1
    funext y
    set S0 : Set ℝ := {y : ℝ | η < |0 - y| ∧ |0 - y| ≤ 1}
    by_cases h1 : η < |0 - y|
    · by_cases h2 : |y| ≤ 1
      · have h2' : |0 - y| ≤ 1 := by simpa using h2
        rw [indicator_of_mem h1, indicator_of_mem (show y ∈ S0 from ⟨h1, h2'⟩)]
        simp [h2, zero_sub, div_neg]
      · have h2' : ¬ |0 - y| ≤ 1 := by simpa using h2
        rw [indicator_of_mem h1, indicator_of_notMem (show y ∉ S0 from fun h ↦ h2' h.2)]
        simp [h2]
    · rw [indicator_of_notMem h1, indicator_of_notMem (show y ∉ S0 from fun h ↦ h1 h.1)]
  rw [heq, integral_inv_sub_annulus, neg_zero]

/-- Non-integrability of the odd truncated reciprocal `y ↦ if |y| ≤ 1 then 1 / y else 0`,
demonstrating that `HasCauchyPV` strictly extends Lebesgue integrability. -/
theorem not_integrable_indicator_inv :
    ¬ Integrable (fun y : ℝ ↦ if |y| ≤ 1 then (1 : ℝ) / y else 0) volume := by
  intro h
  have hnorm : Integrable (fun y : ℝ ↦ if |y| ≤ 1 then (1 : ℝ) / |y| else 0) volume := by
    refine h.norm.congr (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : |y| ≤ 1 <;> simp [hy]
  exact not_exists_hasCauchyPV_indicator_inv_abs_zero ⟨_, HasCauchyPV.of_integrable hnorm 0⟩

end Witnesses

end MeasureTheory
