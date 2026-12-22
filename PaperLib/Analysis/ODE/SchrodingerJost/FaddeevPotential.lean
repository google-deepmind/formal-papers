/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Faddeev–Marchenko `L_{1,1}(ℝ)` Potential Class

Faddeev–Marchenko potentials `Q : ℝ → ℂ` with `(1 + |x|) • Q x` Bochner integrable on `ℝ`,
their right tail `ODE.faddeevTailRight Q x = ∫_{x}^{∞} ‖Q(s)‖ ds`, and their first right
moment `ODE.faddeevMomentRight Q x = ∫_{x}^{∞} (s - x) ‖Q(s)‖ ds`, proved under standard Lean
axioms.

## Main declarations

- `ODE.IsFaddeevPotential`, `ODE.isFaddeevPotential_def`, `ODE.isFaddeevPotential_iff`,
  `ODE.isFaddeevPotential_zero`, and closure under `+`, `-`, `•`, `star`, `x ↦ Q (-x)`,
  `x ↦ Q (x - x₀)`, and global `L¹(ℝ)` integrability.
- `ODE.faddeevTailRight`, `ODE.faddeevMomentRight`, nonnegativity, monotonicity, `atTop` decay,
  continuity, `d/dx faddeevMomentRight Q x = -faddeevTailRight Q x`, and tail integrability.

## References

* Vladislav V. Kravchenko, *Spectral parameter power series for Zakharov-Shabat direct and
  inverse scattering problems*, arXiv:2505.02169 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace ODE

open Filter MeasureTheory Metric Set Topology

private lemma continuousAt_setIntegral_Ioi_of_dom {X E : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p₀ : X} {a : X → ℝ} {F : X → ℝ → E} {bound : ℝ → ℝ} (ha : ContinuousAt a p₀)
    (hmeas : ∀ᶠ p in 𝓝 p₀, AEStronglyMeasurable (F p) (volume.restrict (Ioi (a p))))
    (hbound : ∀ᶠ p in 𝓝 p₀, ∀ᵐ s ∂volume, a p < s → ‖F p s‖ ≤ bound s)
    (hbn : ∀ᵐ s ∂volume, 0 ≤ bound s) (hint : Integrable bound volume)
    (hpt : ∀ᵐ s ∂volume, a p₀ < s → ContinuousAt (fun p ↦ F p s) p₀) :
    ContinuousAt (fun p ↦ ∫ s in Ioi (a p), F p s) p₀ := by
  have hrew : (fun p ↦ ∫ s in Ioi (a p), F p s) = fun p ↦ ∫ s, (Ioi (a p)).indicator (F p) s :=
    funext fun _ ↦ (integral_indicator measurableSet_Ioi).symm
  rw [hrew]; refine continuousAt_of_dominated ?_ ?_ hint ?_
  · filter_upwards [hmeas] with p hp
    exact (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr hp
  · filter_upwards [hbound] with p hp
    filter_upwards [hp, hbn] with s hs h0
    by_cases hlt : a p < s
    · simpa [hlt] using hs hlt
    · simpa [hlt] using h0
  · filter_upwards [hpt, compl_mem_ae_iff.mpr (measure_singleton (a p₀))] with s hs hne
    rcases Ne.lt_or_gt hne with hlt | hgt
    · refine (continuousAt_const : ContinuousAt (fun _ : X ↦ (0 : E)) p₀).congr ?_
      filter_upwards [ha.preimage_mem_nhds (Ioi_mem_nhds hlt)] with p hp
      simp [not_lt.mpr (mem_Ioi.mp hp).le]
    · refine (hs hgt).congr ?_
      filter_upwards [ha.preimage_mem_nhds (Iio_mem_nhds hgt)] with p hp; simp [mem_Iio.mp hp]

private lemma continuous_setIntegral_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Integrable f volume) : Continuous (fun x : ℝ ↦ ∫ s in Ioi x, f s) :=
  continuous_iff_continuousAt.mpr fun _ ↦ continuousAt_setIntegral_Ioi_of_dom continuousAt_id
    (Filter.Eventually.of_forall fun _ ↦ hf.aestronglyMeasurable.restrict)
    (Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun _ _ ↦ le_rfl)
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hf.norm
    (Filter.Eventually.of_forall fun _ _ ↦ continuousAt_const)

private lemma tendsto_setIntegral_Ioi_atTop {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Integrable f volume) :
    Tendsto (fun x : ℝ ↦ ∫ s in Ioi x, f s) atTop (𝓝 0) := by
  rw [show (fun x : ℝ ↦ ∫ s in Ioi x, f s) = fun x : ℝ ↦ ∫ s, (Ioi x).indicator f s from
    funext fun _ ↦ (integral_indicator measurableSet_Ioi).symm,
    show (0 : E) = ∫ _ : ℝ, (0 : E) from by simp]
  exact tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖f s‖)
    (Filter.Eventually.of_forall fun _ ↦ hf.aestronglyMeasurable.indicator measurableSet_Ioi)
    (Filter.Eventually.of_forall fun x ↦ Filter.Eventually.of_forall fun s ↦ by
      by_cases hs : x < s <;> simp [hs]) hf.norm
    (Filter.Eventually.of_forall fun s ↦ tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_ge_atTop s] with x hx; simp [not_lt.mpr hx])

/-- A potential `Q : ℝ → ℂ` belongs to the **Faddeev–Marchenko class** `L_{1,1}(ℝ)` if
`(1 + |x|) • Q x` is Bochner integrable with respect to Lebesgue measure. -/
def IsFaddeevPotential (Q : ℝ → ℂ) : Prop := Integrable (fun x : ℝ ↦ (1 + |x|) • Q x) volume

/-- Definitional formula for `ODE.IsFaddeevPotential`. -/
theorem isFaddeevPotential_def (Q : ℝ → ℂ) :
    IsFaddeevPotential Q = Integrable (fun x : ℝ ↦ (1 + |x|) • Q x) volume := by rfl

@[simp, grind =] theorem isFaddeevPotential_iff {Q : ℝ → ℂ} :
    IsFaddeevPotential Q ↔
      AEStronglyMeasurable Q volume ∧ Integrable (fun x : ℝ ↦ (1 + |x|) * ‖Q x‖) volume := by
  rw [isFaddeevPotential_def]
  have hpos : ∀ x : ℝ, 0 < 1 + |x| := fun x ↦ by positivity
  have hnorm : ∀ x : ℝ, ‖(1 + |x|) • Q x‖ = (1 + |x|) * ‖Q x‖ := fun x ↦ by
    rw [norm_smul, Real.norm_of_nonneg (hpos x).le]
  refine ⟨fun h ↦ ⟨?_, h.norm.congr (Filter.Eventually.of_forall hnorm)⟩, fun ⟨hm, hi⟩ ↦ ?_⟩
  · have hc : Continuous (fun x : ℝ ↦ (1 + |x|)⁻¹) :=
      (continuous_const.add continuous_abs).inv₀ fun x ↦ (hpos x).ne'
    exact (hc.aestronglyMeasurable.smul h.aestronglyMeasurable).congr (Filter.Eventually.of_forall
      fun x ↦ by
        simp only [Pi.smul_apply']; rw [← mul_smul, inv_mul_cancel₀ (hpos x).ne', one_smul])
  · exact (integrable_norm_iff
      ((continuous_const.add continuous_abs).aestronglyMeasurable.smul hm)).mp
      (hi.congr (Filter.Eventually.of_forall fun x ↦ (hnorm x).symm))

/-- The zero potential belongs to `ODE.IsFaddeevPotential`. -/
theorem isFaddeevPotential_zero : IsFaddeevPotential 0 :=
  isFaddeevPotential_def 0 ▸
    (integrable_zero ℝ ℂ volume).congr (Filter.Eventually.of_forall fun _ ↦ by simp)

/-- Addition closure of `ODE.IsFaddeevPotential`. -/
theorem IsFaddeevPotential.add {Q₁ Q₂ : ℝ → ℂ} (h₁ : IsFaddeevPotential Q₁)
    (h₂ : IsFaddeevPotential Q₂) : IsFaddeevPotential (fun x ↦ Q₁ x + Q₂ x) := by
  rw [isFaddeevPotential_def] at h₁ h₂ ⊢
  exact (h₁.add h₂).congr (Filter.Eventually.of_forall fun _ ↦ by simp [smul_add])

/-- Negation closure of `ODE.IsFaddeevPotential`. -/
theorem IsFaddeevPotential.neg {Q : ℝ → ℂ} (h : IsFaddeevPotential Q) :
    IsFaddeevPotential (fun x ↦ -Q x) := by
  rw [isFaddeevPotential_def] at h ⊢
  exact h.neg.congr (Filter.Eventually.of_forall fun _ ↦ by simp [smul_neg])

/-- Subtraction closure of `ODE.IsFaddeevPotential`. -/
theorem IsFaddeevPotential.sub {Q₁ Q₂ : ℝ → ℂ} (h₁ : IsFaddeevPotential Q₁)
    (h₂ : IsFaddeevPotential Q₂) : IsFaddeevPotential (fun x ↦ Q₁ x - Q₂ x) := by
  rw [isFaddeevPotential_def] at h₁ h₂ ⊢
  exact (h₁.sub h₂).congr (Filter.Eventually.of_forall fun _ ↦ by simp [smul_sub])

/-- Complex scalar-multiplication closure of `ODE.IsFaddeevPotential`. -/
theorem IsFaddeevPotential.smul {Q : ℝ → ℂ} (h : IsFaddeevPotential Q) (c : ℂ) :
    IsFaddeevPotential (fun x ↦ c • Q x) := by
  rw [isFaddeevPotential_def] at h ⊢
  exact (h.const_mul c).congr
    (Filter.Eventually.of_forall fun _ ↦ by simp [Complex.real_smul, mul_left_comm])

/-- Complex conjugation closure of `ODE.IsFaddeevPotential`. -/
theorem IsFaddeevPotential.star {Q : ℝ → ℂ} (h : IsFaddeevPotential Q) :
    IsFaddeevPotential (fun x ↦ Star.star (Q x)) := by
  rw [isFaddeevPotential_iff] at h ⊢
  exact ⟨Complex.conjCLE.continuous.comp_aestronglyMeasurable h.1, by simpa [norm_star] using h.2⟩

/-- Spatial reflection closure `x ↦ Q (-x)` of `ODE.IsFaddeevPotential`. -/
theorem IsFaddeevPotential.comp_neg {Q : ℝ → ℂ} (h : IsFaddeevPotential Q) :
    IsFaddeevPotential (fun x ↦ Q (-x)) := by
  rw [isFaddeevPotential_def] at h ⊢; simpa [abs_neg] using h.comp_neg

/-- Spatial translation closure `x ↦ Q (x - x₀)` of `ODE.IsFaddeevPotential`. -/
theorem IsFaddeevPotential.comp_sub_const {Q : ℝ → ℂ} (h : IsFaddeevPotential Q) (x₀ : ℝ) :
    IsFaddeevPotential (fun x ↦ Q (x - x₀)) := by
  rw [isFaddeevPotential_iff] at h ⊢
  have hmp := (measurePreserving_sub_right volume x₀).quasiMeasurePreserving
  refine ⟨h.1.comp_quasiMeasurePreserving hmp, ((h.2.comp_sub_right x₀).const_mul (1 + |x₀|)).mono'
    ((continuous_const.add continuous_abs).aestronglyMeasurable.mul
      (h.1.comp_quasiMeasurePreserving hmp).norm) (Filter.Eventually.of_forall fun x ↦ ?_)⟩
  rw [Real.norm_of_nonneg (by positivity)]
  have habs : |x| ≤ |x - x₀| + |x₀| := by simpa [sub_add_cancel] using abs_add_le (x - x₀) x₀
  exact (mul_le_mul_of_nonneg_right (show 1 + |x| ≤ (1 + |x₀|) * (1 + |x - x₀|) by
    nlinarith [abs_nonneg x₀, abs_nonneg (x - x₀)]) (norm_nonneg _)).trans_eq (mul_assoc _ _ _)

/-- Every Faddeev–Marchenko potential has integrable norm on `ℝ`. -/
theorem IsFaddeevPotential.integrable_norm {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q) :
    Integrable (fun x : ℝ ↦ ‖Q x‖) volume := by
  obtain ⟨hmeas, hint⟩ := isFaddeevPotential_iff.mp hQ
  exact hint.mono' hmeas.norm (Filter.Eventually.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [abs_nonneg x]))

/-- Every Faddeev–Marchenko potential is globally Bochner integrable on `ℝ`. -/
theorem IsFaddeevPotential.integrable {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q) :
    Integrable Q volume :=
  (integrable_norm_iff (isFaddeevPotential_iff.mp hQ).1).mp hQ.integrable_norm

/-- The **right Faddeev tail** `σ(x) = ∫_{x}^{∞} ‖Q(s)‖ ds`. -/
noncomputable def faddeevTailRight (Q : ℝ → ℂ) (x : ℝ) : ℝ := ∫ s in Ioi x, ‖Q s‖

/-- Definitional formula for `ODE.faddeevTailRight`. -/
theorem faddeevTailRight_def (Q : ℝ → ℂ) :
    faddeevTailRight Q = fun x : ℝ ↦ ∫ s in Ioi x, ‖Q s‖ := by rfl

/-- Evaluation formula for `ODE.faddeevTailRight`. -/
theorem faddeevTailRight_apply (Q : ℝ → ℂ) (x : ℝ) :
    faddeevTailRight Q x = ∫ s in Ioi x, ‖Q s‖ := by rfl

/-- Evaluation of `ODE.faddeevTailRight` on `Q = 0`. -/
@[simp] theorem faddeevTailRight_zero (x : ℝ) : faddeevTailRight 0 x = 0 := by
  simp [faddeevTailRight_apply]

/-- The **first right Faddeev moment** `σ₁(x) = ∫_{x}^{∞} (s - x) ‖Q(s)‖ ds`. -/
noncomputable def faddeevMomentRight (Q : ℝ → ℂ) (x : ℝ) : ℝ := ∫ s in Ioi x, (s - x) * ‖Q s‖

/-- Definitional formula for `ODE.faddeevMomentRight`. -/
theorem faddeevMomentRight_def (Q : ℝ → ℂ) :
    faddeevMomentRight Q = fun x : ℝ ↦ ∫ s in Ioi x, (s - x) * ‖Q s‖ := by rfl

/-- Evaluation formula for `ODE.faddeevMomentRight`. -/
theorem faddeevMomentRight_apply (Q : ℝ → ℂ) (x : ℝ) :
    faddeevMomentRight Q x = ∫ s in Ioi x, (s - x) * ‖Q s‖ := by rfl

/-- Evaluation of `ODE.faddeevMomentRight` on `Q = 0`. -/
@[simp] theorem faddeevMomentRight_zero (x : ℝ) : faddeevMomentRight 0 x = 0 := by
  simp [faddeevMomentRight_apply]

/-- Nonnegativity of `ODE.faddeevTailRight`. -/
theorem faddeevTailRight_nonneg (Q : ℝ → ℂ) (x : ℝ) : 0 ≤ faddeevTailRight Q x :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _

/-- Nonnegativity of `ODE.faddeevMomentRight`. -/
theorem faddeevMomentRight_nonneg (Q : ℝ → ℂ) (x : ℝ) : 0 ≤ faddeevMomentRight Q x :=
  setIntegral_nonneg measurableSet_Ioi fun _ hs ↦
    mul_nonneg (sub_nonneg.mpr (mem_Ioi.mp hs).le) (norm_nonneg _)

private lemma integrable_max_sub_norm {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q) (x : ℝ) :
    Integrable (fun s : ℝ ↦ max (s - x) 0 * ‖Q s‖) volume := by
  obtain ⟨hmeas, hint⟩ := isFaddeevPotential_iff.mp hQ
  refine (hint.const_mul (1 + |x|)).mono'
    (((continuous_id.sub continuous_const).max continuous_const).aestronglyMeasurable.mul
      hmeas.norm) (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (norm_nonneg _))]
  have h1 : s - x ≤ |s| + |x| := (le_abs_self _).trans (abs_sub s x)
  exact (mul_le_mul_of_nonneg_right (max_le (by nlinarith [abs_nonneg s, abs_nonneg x])
    (by positivity) : max (s - x) 0 ≤ (1 + |x|) * (1 + |s|)) (norm_nonneg _)).trans_eq
    (mul_assoc _ _ _)

/-- Integrability of `s ↦ (s - x) * ‖Q s‖` on `(x, ∞)` for `Q ∈ L_{1,1}(ℝ)`. -/
theorem IsFaddeevPotential.integrableOn_sub_mul_norm_Ioi {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q)
    (x : ℝ) : IntegrableOn (fun s : ℝ ↦ (s - x) * ‖Q s‖) (Ioi x) volume :=
  (integrable_max_sub_norm hQ x).integrableOn.congr_fun
    (fun _ hs ↦ by dsimp; rw [max_eq_left (sub_nonneg.mpr (mem_Ioi.mp hs).le)]) measurableSet_Ioi

private lemma faddeevMomentRight_eq_integral_max (Q : ℝ → ℂ) (x : ℝ) :
    faddeevMomentRight Q x = ∫ s : ℝ, max (s - x) 0 * ‖Q s‖ := by
  rw [faddeevMomentRight_apply, ← integral_indicator measurableSet_Ioi]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by
    by_cases hs : x < s
    · simp [hs, max_eq_left (sub_nonneg.mpr hs.le)]
    · simp [hs, max_eq_right (sub_nonpos.mpr (not_lt.mp hs))])

/-- `ODE.faddeevTailRight Q` is antitone on `ℝ` for `Q ∈ L_{1,1}(ℝ)`. -/
theorem IsFaddeevPotential.antitone_faddeevTailRight {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q) :
    Antitone (faddeevTailRight Q) := fun _ _ hx ↦
  setIntegral_mono_set hQ.integrable_norm.integrableOn
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (Ioi_subset_Ioi hx).eventuallySubset

/-- `ODE.faddeevMomentRight Q` is antitone on `ℝ` for `Q ∈ L_{1,1}(ℝ)`. -/
theorem IsFaddeevPotential.antitone_faddeevMomentRight {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q) :
    Antitone (faddeevMomentRight Q) := fun x₁ x₂ hx ↦ by
  rw [faddeevMomentRight_eq_integral_max, faddeevMomentRight_eq_integral_max]
  exact integral_mono (integrable_max_sub_norm hQ x₂) (integrable_max_sub_norm hQ x₁) fun s ↦
    mul_le_mul_of_nonneg_right (max_le_max_right 0 (sub_le_sub_left hx s)) (norm_nonneg _)

/-- `ODE.faddeevTailRight Q x → 0` as `x → ∞` for `Q ∈ L_{1,1}(ℝ)`. -/
theorem IsFaddeevPotential.tendsto_faddeevTailRight_atTop {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q) :
    Tendsto (faddeevTailRight Q) atTop (𝓝 0) := tendsto_setIntegral_Ioi_atTop hQ.integrable_norm

/-- `ODE.faddeevMomentRight Q x → 0` as `Q ∈ L_{1,1}(ℝ)` and `x → ∞`. -/
theorem IsFaddeevPotential.tendsto_faddeevMomentRight_atTop {Q : ℝ → ℂ}
    (hQ : IsFaddeevPotential Q) : Tendsto (faddeevMomentRight Q) atTop (𝓝 0) := by
  obtain ⟨_, hint⟩ := isFaddeevPotential_iff.mp hQ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_setIntegral_Ioi_atTop hint)
    (Filter.Eventually.of_forall (faddeevMomentRight_nonneg Q)) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact setIntegral_mono_on (hQ.integrableOn_sub_mul_norm_Ioi x) hint.integrableOn measurableSet_Ioi
    fun s hs ↦ mul_le_mul_of_nonneg_right
      (by linarith [abs_of_nonneg (hx.trans (mem_Ioi.mp hs).le)]) (norm_nonneg _)

/-- Continuity of `ODE.faddeevTailRight Q` on `ℝ` for `Q ∈ L_{1,1}(ℝ)`. -/
theorem IsFaddeevPotential.continuous_faddeevTailRight {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q) :
    Continuous (faddeevTailRight Q) := continuous_setIntegral_Ioi hQ.integrable_norm

/-- Exact derivative `d/dx faddeevMomentRight Q x = -faddeevTailRight Q x` at every `x : ℝ`. -/
theorem IsFaddeevPotential.hasDerivAt_faddeevMomentRight {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q)
    (x : ℝ) : HasDerivAt (faddeevMomentRight Q) (-faddeevTailRight Q x) x := by
  rw [funext (faddeevMomentRight_eq_integral_max Q),
    show -faddeevTailRight Q x = ∫ s : ℝ, -(Ioi x).indicator (fun s ↦ ‖Q s‖) s from by
      rw [integral_neg, integral_indicator measurableSet_Ioi, faddeevTailRight_apply]]
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (s := univ) univ_mem
    (Filter.Eventually.of_forall fun y ↦ (integrable_max_sub_norm hQ y).aestronglyMeasurable)
    (integrable_max_sub_norm hQ x)
    (hQ.integrable_norm.aestronglyMeasurable.indicator measurableSet_Ioi).neg
    (Filter.Eventually.of_forall fun s ↦ ?_) hQ.integrable_norm ?_).2
  · refine (LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_).lipschitzOnWith
    rw [Real.coe_nnabs, abs_of_nonneg (norm_nonneg _), Real.dist_eq, Real.dist_eq, ← sub_mul,
      abs_mul, abs_of_nonneg (norm_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_abs (s - y₁) (s - y₂) 0).trans_eq
      (by rw [sub_sub_sub_cancel_left, abs_sub_comm])) (norm_nonneg _)
  · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with s hs
    rcases Ne.lt_or_gt hs with hlt | hgt
    · rw [Pi.neg_apply, indicator_of_notMem (by simp [not_lt.mpr hlt.le]), neg_zero]
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hlt] with y hy
      simp [max_eq_right (sub_nonpos.mpr (mem_Ioi.mp hy).le)]
    · rw [Pi.neg_apply, indicator_of_mem (mem_Ioi.mpr hgt)]
      have hd : HasDerivAt (fun y : ℝ ↦ (s - y) * ‖Q s‖) (-‖Q s‖) x := by
        simpa using ((hasDerivAt_const x s).sub (hasDerivAt_id x)).mul_const ‖Q s‖
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hgt] with y hy
      simp [max_eq_left (sub_nonneg.mpr (mem_Iio.mp hy).le)]

/-- Continuity of `ODE.faddeevMomentRight Q` on `ℝ` for `Q ∈ L_{1,1}(ℝ)`. -/
theorem IsFaddeevPotential.continuous_faddeevMomentRight {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q) :
    Continuous (faddeevMomentRight Q) :=
  Differentiable.continuous fun x ↦ (hQ.hasDerivAt_faddeevMomentRight x).differentiableAt

/-- `ODE.faddeevTailRight Q` is integrable on `Set.Ioi x` for every `x : ℝ`. -/
theorem IsFaddeevPotential.integrableOn_faddeevTailRight_Ioi {Q : ℝ → ℂ}
    (hQ : IsFaddeevPotential Q) (x : ℝ) : IntegrableOn (faddeevTailRight Q) (Ioi x) volume :=
  integrableOn_Ioi_deriv_of_nonneg' (g := -faddeevMomentRight Q) (l := 0)
    (fun t _ ↦ by simpa only [neg_neg] using (hQ.hasDerivAt_faddeevMomentRight t).neg)
    (fun t _ ↦ faddeevTailRight_nonneg Q t) (by
      change Tendsto (fun t ↦ -faddeevMomentRight Q t) atTop (𝓝 0)
      simpa only [neg_zero] using hQ.tendsto_faddeevMomentRight_atTop.neg)

/-- `∫_{x}^{∞} faddeevTailRight Q t dt = faddeevMomentRight Q x` for `Q ∈ L_{1,1}(ℝ)`. -/
theorem IsFaddeevPotential.setIntegral_faddeevTailRight_Ioi {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q)
    (x : ℝ) : ∫ t in Ioi x, faddeevTailRight Q t = faddeevMomentRight Q x := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (g := -faddeevMomentRight Q)
    (g' := faddeevTailRight Q) (a := x) (l := 0)
    (fun t _ ↦ by simpa only [neg_neg] using (hQ.hasDerivAt_faddeevMomentRight t).neg)
    (fun t _ ↦ faddeevTailRight_nonneg Q t) (by
      change Tendsto (fun t ↦ -faddeevMomentRight Q t) atTop (𝓝 0)
      simpa only [neg_zero] using hQ.tendsto_faddeevMomentRight_atTop.neg)
  rw [Pi.neg_apply] at h; linarith

/-- Integrability and exact evaluation of `(1/2) * faddeevTailRight Q ((x + t) / 2)` on
`Set.Ioi x`. -/
theorem IsFaddeevPotential.integrableOn_half_tail_avg_Ioi {Q : ℝ → ℂ}
    (hQ : IsFaddeevPotential Q) (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (1 / 2) * faddeevTailRight Q ((x + t) / 2)) (Ioi x) volume ∧
      (∫ t in Ioi x, (1 / 2) * faddeevTailRight Q ((x + t) / 2)) = faddeevMomentRight Q x := by
  let g : ℝ → ℝ := fun t ↦ -faddeevMomentRight Q ((x + t) / 2)
  have hderiv : ∀ t ∈ Ici x, HasDerivAt g ((1 / 2) * faddeevTailRight Q ((x + t) / 2)) t := by
    intro t _
    have haff : HasDerivAt (fun s : ℝ ↦ (x + s) / 2) ((0 + 1) / 2) t :=
      ((hasDerivAt_const t x).add (hasDerivAt_id t)).div_const 2
    exact (((hQ.hasDerivAt_faddeevMomentRight ((x + t) / 2)).comp t haff).neg).congr_deriv
      (show -(-faddeevTailRight Q ((x + t) / 2) * ((0 + 1) / 2)) =
        (1 / 2) * faddeevTailRight Q ((x + t) / 2) by ring)
  have hpos : ∀ t ∈ Ioi x, 0 ≤ (1 / 2) * faddeevTailRight Q ((x + t) / 2) :=
    fun _ _ ↦ mul_nonneg (by positivity) (faddeevTailRight_nonneg Q _)
  have htend : Tendsto g atTop (𝓝 0) := by
    have htend_aff : Tendsto (fun t : ℝ ↦ (x + t) / 2) atTop atTop :=
      (tendsto_atTop_add_const_left atTop x tendsto_id).atTop_div_const (by positivity)
    simpa only [g, Function.comp_def, neg_zero] using
      (hQ.tendsto_faddeevMomentRight_atTop.comp htend_aff).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hpos htend, ?_⟩
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos htend
  dsimp [g] at hval; rw [add_self_div_two] at hval; linarith

end ODE
