module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Probability.BanachRegularVariation.HomogeneousMeasure
public import PaperLib.Statistics.Survival.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
public import Mathlib.Probability.Distributions.Pareto

import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Distributions.Pareto.Scaling

/-!
# Regular Variation of Random Elements on Normed and Banach Spaces

This module develops regular variation of random elements in arbitrary real normed and Banach
spaces via $M_0$-convergence of scaled tail measures, building on
`PaperLib.Probability.BanachRegularVariation.HomogeneousMeasure`:

1. **Regularly varying random elements (`IsRegularlyVaryingAlong`, `IsRegularlyVarying`)**:
   automatic eventual a.e. measurability, radial power-law limits, and unit-ball normalization.
2. **Karamata norm-tail regular variation and uniqueness**:
   Karamata regular variation of the survival function of $\|X\|$, index uniqueness, and
   asymptotic scale equivalence and Borel limit uniqueness under unit-ball normalization.
3. **Light-tail and $L^p$-perturbation stability, marginals, and witnesses**:
   polynomial scale decay $n b_n^{-q} \to 0$ ($q > \alpha$), additive light-tail and $L^p$
   perturbation stability ($p > \alpha$), product marginals, and Pareto and constant witnesses.

## References

* Mihyun Kim, Piotr Kokoszka, *Extremal correlation coefficient for functional data*,
  arXiv:2405.17318 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise Topology

namespace ProbabilityTheory

section RegularVariation
/-- A random element `X : Ω → E` under `P` is *regularly varying* of index `α` along `(b, μ)` if
`0 < α`, `μ ≠ 0`, `μ` is finite and homogeneous of index `α` away from zero, `b n → ∞`, and
`scaledTailMeasure P X n (b n) →_{M₀} μ`. -/
def IsRegularlyVaryingAlong {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] (P : Measure Ω) (X : Ω → E) (α : ℝ) (b : ℕ → ℝ)
    (μ : Measure E) : Prop :=
  0 < α ∧ μ ≠ 0 ∧ IsFiniteAwayFromZero μ ∧ IsHomogeneousAwayFromZero μ α ∧
    Tendsto b atTop atTop ∧ TendstoM0 (fun n : ℕ ↦ scaledTailMeasure P X n (b n)) atTop μ

/-- Definitional unfolding of `ProbabilityTheory.IsRegularlyVaryingAlong`. -/
theorem isRegularlyVaryingAlong_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] (P : Measure Ω) (X : Ω → E) (α : ℝ) (b : ℕ → ℝ)
    (μ : Measure E) : IsRegularlyVaryingAlong P X α b μ = (0 < α ∧ μ ≠ 0 ∧
      IsFiniteAwayFromZero μ ∧ IsHomogeneousAwayFromZero μ α ∧ Tendsto b atTop atTop ∧
      TendstoM0 (fun n : ℕ ↦ scaledTailMeasure P X n (b n)) atTop μ) := by rfl

/-- `simp` / `grind` characterization of `ProbabilityTheory.IsRegularlyVaryingAlong`. -/
@[simp, grind =]
theorem isRegularlyVaryingAlong_iff {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] {P : Measure Ω} {X : Ω → E} {α : ℝ} {b : ℕ → ℝ}
    {μ : Measure E} : IsRegularlyVaryingAlong P X α b μ ↔ 0 < α ∧ μ ≠ 0 ∧
      IsFiniteAwayFromZero μ ∧ IsHomogeneousAwayFromZero μ α ∧ Tendsto b atTop atTop ∧
      TendstoM0 (fun n : ℕ ↦ scaledTailMeasure P X n (b n)) atTop μ := by rfl

/-- A random element `X : Ω → E` under `P` is *regularly varying* of index `α` if there exist `b`
and `μ` with `IsRegularlyVaryingAlong P X α b μ`. -/
def IsRegularlyVarying {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] (P : Measure Ω) (X : Ω → E) (α : ℝ) : Prop :=
  ∃ (b : ℕ → ℝ) (μ : Measure E), IsRegularlyVaryingAlong P X α b μ

/-- Definitional unfolding of `ProbabilityTheory.IsRegularlyVarying`. -/
theorem isRegularlyVarying_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] (P : Measure Ω) (X : Ω → E) (α : ℝ) :
    IsRegularlyVarying P X α =
      ∃ (b : ℕ → ℝ) (μ : Measure E), IsRegularlyVaryingAlong P X α b μ := by rfl

/-- `simp` / `grind` characterization of `ProbabilityTheory.IsRegularlyVarying`. -/
@[simp, grind =]
theorem isRegularlyVarying_iff {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] {P : Measure Ω} {X : Ω → E} {α : ℝ} :
    IsRegularlyVarying P X α ↔
      ∃ (b : ℕ → ℝ) (μ : Measure E), IsRegularlyVaryingAlong P X α b μ := by rfl

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E]
/-- Regular variation along `(b, μ)` implies `IsRegularlyVarying`. -/
theorem IsRegularlyVaryingAlong.isRegularlyVarying {P : Measure Ω} {X : Ω → E} {α : ℝ}
    {b : ℕ → ℝ} {μ : Measure E} (h : IsRegularlyVaryingAlong P X α b μ) :
    IsRegularlyVarying P X α := isRegularlyVarying_iff.mpr ⟨b, μ, h⟩

/-- The regular-variation index `α` is strictly positive. -/
theorem IsRegularlyVaryingAlong.alpha_pos {P : Measure Ω} {X : Ω → E} {α : ℝ} {b : ℕ → ℝ}
    {μ : Measure E} (h : IsRegularlyVaryingAlong P X α b μ) : 0 < α :=
  (isRegularlyVaryingAlong_iff.mp h).1

/-- The limit measure in `IsRegularlyVaryingAlong` is nonzero. -/
theorem IsRegularlyVaryingAlong.limit_ne_zero {P : Measure Ω} {X : Ω → E} {α : ℝ} {b : ℕ → ℝ}
    {μ : Measure E} (h : IsRegularlyVaryingAlong P X α b μ) : μ ≠ 0 :=
  (isRegularlyVaryingAlong_iff.mp h).2.1

/-- The limit measure in `IsRegularlyVaryingAlong` is finite away from zero. -/
theorem IsRegularlyVaryingAlong.isFiniteAwayFromZero_limit {P : Measure Ω} {X : Ω → E} {α : ℝ}
    {b : ℕ → ℝ} {μ : Measure E} (h : IsRegularlyVaryingAlong P X α b μ) :
    IsFiniteAwayFromZero μ := (isRegularlyVaryingAlong_iff.mp h).2.2.1

/-- The limit measure in `IsRegularlyVaryingAlong` is homogeneous away from zero. -/
theorem IsRegularlyVaryingAlong.isHomogeneousAwayFromZero_limit {P : Measure Ω} {X : Ω → E}
    {α : ℝ} {b : ℕ → ℝ} {μ : Measure E} (h : IsRegularlyVaryingAlong P X α b μ) :
    IsHomogeneousAwayFromZero μ α := (isRegularlyVaryingAlong_iff.mp h).2.2.2.1

/-- The normalizing sequence in `IsRegularlyVaryingAlong` tends to `+∞`. -/
theorem IsRegularlyVaryingAlong.tendsto_scale {P : Measure Ω} {X : Ω → E} {α : ℝ} {b : ℕ → ℝ}
    {μ : Measure E} (h : IsRegularlyVaryingAlong P X α b μ) : Tendsto b atTop atTop :=
  (isRegularlyVaryingAlong_iff.mp h).2.2.2.2.1

/-- The scaled tail measures converge in $M_0$ to the limit measure. -/
theorem IsRegularlyVaryingAlong.tendstoM0 {P : Measure Ω} {X : Ω → E} {α : ℝ} {b : ℕ → ℝ}
    {μ : Measure E} (h : IsRegularlyVaryingAlong P X α b μ) :
    TendstoM0 (fun n : ℕ ↦ scaledTailMeasure P X n (b n)) atTop μ :=
  (isRegularlyVaryingAlong_iff.mp h).2.2.2.2.2

/-- Any regularly varying random element has strictly positive index `0 < α`. -/
theorem IsRegularlyVarying.alpha_pos {P : Measure Ω} {X : Ω → E} {α : ℝ}
    (h : IsRegularlyVarying P X α) : 0 < α :=
  let ⟨_, _, hAlong⟩ := isRegularlyVarying_iff.mp h; hAlong.alpha_pos

/-- Regular variation along `(b, μ)` forces `fun ω ↦ (b n)⁻¹ • X ω` to be `AEMeasurable`
eventually in `n`. -/
theorem IsRegularlyVaryingAlong.aemeasurable_inv_smul [OpensMeasurableSpace E]
    {P : Measure Ω} {X : Ω → E} {α : ℝ} {b : ℕ → ℝ} {μ : Measure E}
    (h : IsRegularlyVaryingAlong P X α b μ) :
    ∀ᶠ n : ℕ in atTop, AEMeasurable (fun ω ↦ (b n)⁻¹ • X ω) P := by
  have hc_pos : 0 < μ {x : E | 1 < ‖x‖} :=
    h.isHomogeneousAwayFromZero_limit.measure_gt_one_pos h.limit_ne_zero
      h.isFiniteAwayFromZero_limit
  have hfront1 := h.isHomogeneousAwayFromZero_limit.measure_frontier_gt_eq_zero
    h.isFiniteAwayFromZero_limit one_pos
  have hev1 := (h.tendstoM0.tendsto_measure_of_null_frontier_of_away
    ⟨1, one_pos, fun _ hx ↦ le_of_lt hx⟩ hfront1).eventually (Ioi_mem_nhds hc_pos)
  by_cases hP0 : P = 0; · exact Eventually.of_forall fun n ↦ by simp [hP0]
  let x₀ : E := @Classical.ofNonempty E ⟨0⟩
  by_cases hx₀ : x₀ = 0
  · filter_upwards [hev1] with n hn; by_contra hnot
    have hmap := Measure.map_of_not_aemeasurable_of_ne_zero hnot hP0
    have hzero : scaledTailMeasure P X n (b n) {x : E | 1 < ‖x‖} = 0 := by
      rw [scaledTailMeasure_def, smul_apply, smul_eq_mul, hmap]
      have heq : (Measure.dirac x₀).restrict ({0}ᶜ) = 0 := by
        rw [hx₀, Measure.restrict_eq_zero.mpr (by simp)]
      rw [heq, FunLike.coe_zero, Pi.zero_apply, mul_zero]
    exact hn.ne' hzero
  · let r₀ : ℝ := ‖x₀‖ / 2
    have hr₀ : 0 < r₀ := half_pos (norm_pos_iff.mpr hx₀)
    have hlim₀ := h.tendstoM0.tendsto_measureReal_of_null_frontier_of_away
      ⟨r₀, hr₀, fun _ hx ↦ le_of_lt hx⟩
      (h.isHomogeneousAwayFromZero_limit.measure_frontier_gt_eq_zero
        h.isFiniteAwayFromZero_limit hr₀)
    filter_upwards [hlim₀.eventually (Iio_mem_nhds (lt_add_one (μ.real {x : E | r₀ < ‖x‖}))),
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (μ.real {x : E | r₀ < ‖x‖} + 1))]
      with n hbd hgt
    by_contra hnot
    have hmap := Measure.map_of_not_aemeasurable_of_ne_zero hnot hP0
    have hB : MeasurableSet {x : E | r₀ < ‖x‖} :=
      (isOpen_lt continuous_const continuous_norm).measurableSet
    have hx₀_mem : x₀ ∈ {x : E | r₀ < ‖x‖} ∩ ({0} : Set E)ᶜ :=
      ⟨by dsimp only [r₀, mem_ofPred_eq]; linarith [norm_pos_iff.mpr hx₀], hx₀⟩
    have hval : scaledTailMeasure P X n (b n) {x : E | r₀ < ‖x‖} = n := by
      rw [scaledTailMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply hB, hmap,
        Measure.dirac_apply' _ (hB.inter (measurableSet_singleton 0).compl),
        indicator_of_mem hx₀_mem, Pi.one_apply, mul_one]
    rw [Measure.real, hval, ENNReal.toReal_natCast] at hbd; exact (hbd.trans hgt).false

/-- Radial tail-probability convergence of `n * P.real {b n * r < ‖X ω‖}`. -/
theorem IsRegularlyVaryingAlong.tendsto_mul_measureReal_norm_gt [OpensMeasurableSpace E]
    {P : Measure Ω} {X : Ω → E} {α : ℝ} {b : ℕ → ℝ} {μ : Measure E}
    (h : IsRegularlyVaryingAlong P X α b μ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | b n * r < ‖X ω‖}) atTop
      (𝓝 (μ.real {x : E | 1 < ‖x‖} * r ^ (-α))) := by
  have hfront := h.isHomogeneousAwayFromZero_limit.measure_frontier_gt_eq_zero
    h.isFiniteAwayFromZero_limit hr
  have hlim_real := h.tendstoM0.tendsto_measureReal_of_null_frontier_of_away
    ⟨r, hr, fun _ hx ↦ le_of_lt hx⟩ hfront
  have hμr : μ.real {x : E | r < ‖x‖} = μ.real {x : E | 1 < ‖x‖} * r ^ (-α) := by
    rw [Measure.real, h.isHomogeneousAwayFromZero_limit.measure_gt_eq_rpow_mul hr,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _), mul_comm]; rfl
  rw [hμr] at hlim_real; refine hlim_real.congr' ?_
  filter_upwards [h.aemeasurable_inv_smul,
    h.tendsto_scale.eventually (eventually_gt_atTop (0 : ℝ))] with n hAEm hb_pos
  have hA : MeasurableSet {x : E | r < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  rw [Measure.real, scaledTailMeasure_apply_of_notMem hAEm hA (by simp [hr.not_gt]),
    ENNReal.toReal_mul, ENNReal.toReal_natCast]
  congr 1
  have hpre : (fun ω ↦ (b n)⁻¹ • X ω) ⁻¹' {x : E | r < ‖x‖} = {ω | b n * r < ‖X ω‖} := by
    ext ω; simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le),
      inv_mul_eq_div, lt_div_iff₀ hb_pos, mul_comm r (b n)]
  rw [hpre, Measure.real]

/-- **Canonical unit-ball normalization** setting `μ̃ {x : E | 1 < ‖x‖} = 1`. -/
theorem IsRegularlyVaryingAlong.normalize [OpensMeasurableSpace E] [MeasurableConstSMul ℝ E]
    {P : Measure Ω} {X : Ω → E} {α : ℝ} {b : ℕ → ℝ} {μ : Measure E}
    (h : IsRegularlyVaryingAlong P X α b μ) :
    IsRegularlyVaryingAlong P X α
        (fun n ↦ (μ.real {x : E | 1 < ‖x‖}) ^ α⁻¹ * b n)
        (ENNReal.ofReal (μ.real {x : E | 1 < ‖x‖})⁻¹ • μ) ∧
      (ENNReal.ofReal (μ.real {x : E | 1 < ‖x‖})⁻¹ • μ) {x : E | 1 < ‖x‖} = 1 ∧
      ∀ r : ℝ, 0 < r →
        Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | (μ.real {x : E | 1 < ‖x‖}) ^ α⁻¹ * b n * r <
          ‖X ω‖}) atTop (𝓝 (r ^ (-α))) := by
  let c : ℝ := μ.real {x : E | 1 < ‖x‖}
  have hc_pos : 0 < c := ENNReal.toReal_pos
    (h.isHomogeneousAwayFromZero_limit.measure_gt_one_pos h.limit_ne_zero
      h.isFiniteAwayFromZero_limit).ne' h.isFiniteAwayFromZero_limit.measure_gt_one_lt_top.ne
  have hμ1 : μ {x : E | 1 < ‖x‖} = ENNReal.ofReal c :=
    (ENNReal.ofReal_toReal h.isFiniteAwayFromZero_limit.measure_gt_one_lt_top.ne).symm
  let μ' : Measure E := ENNReal.ofReal c⁻¹ • μ; let b' : ℕ → ℝ := fun n ↦ c ^ α⁻¹ * b n
  have hμ'1 : μ' {x : E | 1 < ‖x‖} = 1 := by
    simp only [μ', smul_apply, smul_eq_mul, hμ1,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le), inv_mul_cancel₀ hc_pos.ne',
      ENNReal.ofReal_one]
  have hμ'_ne : μ' ≠ 0 := fun h0 ↦ by simp [h0] at hμ'1
  have ha_pos : 0 < c ^ (-α⁻¹) := Real.rpow_pos_of_pos hc_pos _
  have hmap_lim : μ.map (fun x : E ↦ c ^ (-α⁻¹) • x) = μ' := by
    have hm : Measurable (fun x : E ↦ c ^ (-α⁻¹) • x) := measurable_const_smul _
    ext A hA; rw [Measure.map_apply hm hA, smul_apply, smul_eq_mul]
    have hpre : (fun x : E ↦ c ^ (-α⁻¹) • x) ⁻¹' A = (c ^ (-α⁻¹))⁻¹ • A := by
      ext x; rw [mem_preimage, ← inv_inv (c ^ (-α⁻¹)),
        ← mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero ha_pos.ne'), inv_inv]
    rw [hpre, h.isHomogeneousAwayFromZero_limit.measure_smul_set_of_isFiniteAwayFromZero
      h.isFiniteAwayFromZero_limit (inv_pos.mpr ha_pos) hA]
    congr 1; rw [← Real.rpow_neg hc_pos.le, neg_neg, ← Real.rpow_mul hc_pos.le, mul_neg,
      inv_mul_cancel₀ h.alpha_pos.ne', Real.rpow_neg_one]
  have htm0 : TendstoM0 (fun n : ℕ ↦ scaledTailMeasure P X n (b' n)) atTop μ' := by
    have hsc := h.tendstoM0.map_smul ha_pos.ne'; rw [hmap_lim] at hsc; refine hsc.congr ?_
    filter_upwards [h.aemeasurable_inv_smul] with n hAEm; symm
    simpa [b', Real.rpow_neg hc_pos.le] using
      scaledTailMeasure_eq_map_smul n (Real.rpow_pos_of_pos hc_pos α⁻¹).ne' hAEm
  have hAlong' : IsRegularlyVaryingAlong P X α b' μ' :=
    ⟨h.alpha_pos, hμ'_ne, h.isFiniteAwayFromZero_limit.smul ENNReal.ofReal_ne_top,
      h.isHomogeneousAwayFromZero_limit.smul (ENNReal.ofReal c⁻¹),
      (tendsto_id.const_mul_atTop (Real.rpow_pos_of_pos hc_pos _)).comp h.tendsto_scale, htm0⟩
  refine ⟨hAlong', hμ'1, fun r hr ↦ ?_⟩
  have hrad := hAlong'.tendsto_mul_measureReal_norm_gt hr
  rwa [Measure.real, hμ'1, ENNReal.toReal_one, one_mul] at hrad

/-- Existence of a unit-ball normalized `(b, μ)` witnessing `IsRegularlyVarying P X α`. -/
theorem IsRegularlyVarying.exists_normalized [OpensMeasurableSpace E] [MeasurableConstSMul ℝ E]
    {P : Measure Ω} {X : Ω → E} {α : ℝ} (h : IsRegularlyVarying P X α) :
    ∃ (b : ℕ → ℝ) (μ : Measure E), IsRegularlyVaryingAlong P X α b μ ∧
      μ {x : E | 1 < ‖x‖} = 1 ∧ ∀ r : ℝ, 0 < r →
        Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | b n * r < ‖X ω‖}) atTop (𝓝 (r ^ (-α))) :=
  let ⟨_, _, hAlong⟩ := isRegularlyVarying_iff.mp h; ⟨_, _, hAlong.normalize⟩
end RegularVariation

section SurvivalHelpers
private lemma survivalFun_norm_eq_measureReal {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E} (hX : AEMeasurable X P) (t : ℝ) :
    survivalFun (P.map fun ω ↦ ‖X ω‖) t = P.real {ω | t < ‖X ω‖} := by
  have hXn : AEMeasurable (fun ω ↦ ‖X ω‖) P := continuous_norm.measurable.comp_aemeasurable hX
  let _ : IsProbabilityMeasure (P.map fun ω ↦ ‖X ω‖) :=
    (Measure.isProbabilityMeasure_map_iff hXn).mpr inferInstance
  rw [survivalFun_eq_measureReal_Ioi, Measure.real,
    Measure.map_apply_of_aemeasurable hXn measurableSet_Ioi]; rfl

private lemma tendsto_nat_succ_div :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  rw [add_zero] at hinv; refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  push_cast; field_simp [Nat.cast_ne_zero.mpr hn.ne']

private lemma tendsto_div_of_antitone_rpow {S : ℝ → ℝ} (hS_anti : Antitone S)
    {w b₁ b₂ : ℕ → ℝ} (hw : ∀ᶠ n in atTop, 0 ≤ w n) (hb₂ : ∀ᶠ n in atTop, 0 < b₂ n)
    {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (h₁ : Tendsto (fun n ↦ w n * S (b₁ n)) atTop (𝓝 c))
    (h₂ : ∀ r : ℝ, 0 < r → Tendsto (fun n ↦ w n * S (b₂ n * r)) atTop (𝓝 (c * r ^ (-α)))) :
    Tendsto (fun n ↦ b₁ n / b₂ n) atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let η : ℝ := min (ε / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hε) (by norm_num)
  have hη_lt1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hη_ltε : η < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  let s₁ : ℝ := 1 + η; let s₂ : ℝ := 1 - η
  have hs₁_gt1 : 1 < s₁ := by dsimp [s₁]; linarith
  have hs₂_pos : 0 < s₂ := by dsimp [s₂]; linarith
  have hs₂_lt1 : s₂ < 1 := by dsimp [s₂]; linarith
  have hp₁ : c * s₁ ^ (-α) < c := by
    nlinarith [Real.rpow_lt_one_of_one_lt_of_neg hs₁_gt1 (neg_neg_of_pos hα)]
  have hp₂ : c < c * s₂ ^ (-α) := by
    nlinarith [Real.one_lt_rpow_of_pos_of_lt_one_of_neg hs₂_pos hs₂_lt1 (neg_neg_of_pos hα)]
  filter_upwards [hw, hb₂,
    h₁.eventually (Ioo_mem_nhds (show (c * s₁ ^ (-α) + c) / 2 < c by linarith)
      (show c < (c + c * s₂ ^ (-α)) / 2 by linarith)),
    (h₂ s₁ (zero_lt_one.trans hs₁_gt1)).eventually
      (Iio_mem_nhds (show c * s₁ ^ (-α) < (c * s₁ ^ (-α) + c) / 2 by linarith)),
    (h₂ s₂ hs₂_pos).eventually
      (Ioi_mem_nhds (show (c + c * s₂ ^ (-α)) / 2 < c * s₂ ^ (-α) by linarith))]
    with n hwn hb₂_pos ⟨h1_lo, h1_hi⟩ hs₁_lt hs₂_gt
  have hS1 : S (b₂ n * s₁) < S (b₁ n) := lt_of_mul_lt_mul_left (hs₁_lt.trans h1_lo) hwn
  have hS2 : S (b₁ n) < S (b₂ n * s₂) := lt_of_mul_lt_mul_left (h1_hi.trans hs₂_gt) hwn
  have hb_hi : b₁ n < b₂ n * s₁ := by
    by_contra hle; exact (hS_anti (not_lt.mp hle)).not_gt hS1
  have hb_lo : b₂ n * s₂ < b₁ n := by
    by_contra hle; exact (hS_anti (not_lt.mp hle)).not_gt hS2
  rw [Real.dist_eq, abs_lt]; constructor
  · have hlo : s₂ < b₁ n / b₂ n := (lt_div_iff₀ hb₂_pos).mpr (by linarith)
    dsimp [s₂] at hlo; linarith
  · have hhi : b₁ n / b₂ n < s₁ := (div_lt_iff₀ hb₂_pos).mpr (by linarith)
    dsimp [s₁] at hhi; linarith
end SurvivalHelpers

section SurvivalUniquenessAndPerturbation
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E]
/-- Strict positivity of the survival function of `‖X‖` on all of `ℝ`. -/
theorem IsRegularlyVarying.norm_survivalFun_pos {P : Measure Ω} [IsProbabilityMeasure P]
    [OpensMeasurableSpace E] {X : Ω → E} {α : ℝ} (hX : AEMeasurable X P)
    (h : IsRegularlyVarying P X α) : ∀ t : ℝ, 0 < survivalFun (P.map fun ω ↦ ‖X ω‖) t := by
  obtain ⟨b, μ, hAlong⟩ := isRegularlyVarying_iff.mp h
  have hrad := hAlong.tendsto_mul_measureReal_norm_gt one_pos
  have hc_pos : 0 < μ.real {x : E | 1 < ‖x‖} * (1 : ℝ) ^ (-α) := by
    rw [Real.one_rpow, mul_one]; exact ENNReal.toReal_pos
      (hAlong.isHomogeneousAwayFromZero_limit.measure_gt_one_pos hAlong.limit_ne_zero
        hAlong.isFiniteAwayFromZero_limit).ne'
      hAlong.isFiniteAwayFromZero_limit.measure_gt_one_lt_top.ne
  intro t
  obtain ⟨n, ht_le, hpos⟩ := ((hAlong.tendsto_scale.eventually (eventually_ge_atTop t)).and
    (hrad.eventually (Ioi_mem_nhds hc_pos))).exists
  have hpos_real : 0 < P.real {ω | b n * 1 < ‖X ω‖} := pos_of_mul_pos_right hpos (Nat.cast_nonneg n)
  rw [mul_one, ← survivalFun_norm_eq_measureReal hX (b n)] at hpos_real
  exact hpos_real.trans_le (antitone_survivalFun _ ht_le)

/-- The survival function of `‖X‖` is Karamata regularly varying of index `-α`. -/
theorem IsRegularlyVarying.norm_isRegularlyVarying {P : Measure Ω} [IsProbabilityMeasure P]
    [OpensMeasurableSpace E] {X : Ω → E} {α : ℝ} (hX : AEMeasurable X P)
    (h : IsRegularlyVarying P X α) :
    Asymptotics.IsRegularlyVarying (survivalFun (P.map fun ω ↦ ‖X ω‖)) (-α) := by
  let S : ℝ → ℝ := survivalFun (P.map fun ω ↦ ‖X ω‖)
  have hS_pos : ∀ t : ℝ, 0 < S t := h.norm_survivalFun_pos hX
  have hS_anti : Antitone S := antitone_survivalFun _
  obtain ⟨b, μ, hAlong⟩ := isRegularlyVarying_iff.mp h; have hα : 0 < α := hAlong.alpha_pos
  let c : ℝ := μ.real {x : E | 1 < ‖x‖}
  have hc_pos : 0 < c := ENNReal.toReal_pos
    (hAlong.isHomogeneousAwayFromZero_limit.measure_gt_one_pos hAlong.limit_ne_zero
      hAlong.isFiniteAwayFromZero_limit).ne'
    hAlong.isFiniteAwayFromZero_limit.measure_gt_one_lt_top.ne
  have hlim : ∀ r : ℝ, 0 < r →
      Tendsto (fun n : ℕ ↦ (n : ℝ) * S (b n * r)) atTop (𝓝 (c * r ^ (-α))) := fun r hr ↦ by
    simpa [S, survivalFun_norm_eq_measureReal hX] using hAlong.tendsto_mul_measureReal_norm_gt hr
  have hlim1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * S (b (n + 1))) atTop (𝓝 c) := by
    have hcomp := (hlim 1 one_pos).comp (tendsto_add_atTop_nat 1)
    rw [Real.one_rpow, mul_one] at hcomp; exact hcomp.congr fun n ↦ by simp [mul_one]
  have hratio : Tendsto (fun n : ℕ ↦ b (n + 1) / b n) atTop (𝓝 1) :=
    tendsto_div_of_antitone_rpow hS_anti (Eventually.of_forall fun n ↦ Nat.cast_nonneg (n + 1))
      (hAlong.tendsto_scale.eventually (eventually_gt_atTop (0 : ℝ))) hα hc_pos hlim1 fun r hr ↦ by
        have hp : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * ((n : ℝ) * S (b n * r)))
            atTop (𝓝 (c * r ^ (-α))) := by
          simpa [one_mul] using tendsto_nat_succ_div.mul (hlim r hr)
        refine hp.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
        field_simp [Nat.cast_ne_zero.mpr hn.ne']
  refine Asymptotics.isRegularlyVarying_iff.mpr
    ⟨Eventually.of_forall hS_pos, fun r hr ↦ Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_⟩
  have hcont : ContinuousAt (fun u : ℝ ↦ (r * u) ^ (-α)) 1 :=
    (ContinuousAt.rpow continuousAt_id continuousAt_const
      (Or.inl (mul_ne_zero hr.ne' one_ne_zero))).comp (continuous_const_mul r).continuousAt
  obtain ⟨η, hη_pos, hη_ball⟩ := Metric.mem_nhds_iff.mp
    (hcont.eventually (Metric.ball_mem_nhds _ (show 0 < δ / 3 by positivity)))
  let η' : ℝ := min (η / 2) (1 / 2)
  have hη'_pos : 0 < η' := lt_min (half_pos hη_pos) (by norm_num)
  have hpow_close : r ^ (-α) - δ / 3 < (r * (1 + η')) ^ (-α) := by
    have hdist : dist ((r * (1 + η')) ^ (-α)) ((r * 1) ^ (-α)) < δ / 3 := hη_ball <| by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hη'_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hη_pos)
    rw [Real.dist_eq, mul_one, abs_lt] at hdist; linarith
  have hdiv_hi_lim : Tendsto (fun n : ℕ ↦
      ((n : ℝ) * S (b n * r)) / ((n + 1 : ℕ) : ℝ) / S (b (n + 1)) *
        (((n + 1 : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 (r ^ (-α))) := by
    have hp := ((hlim r hr).div hlim1 hc_pos.ne').mul tendsto_nat_succ_div
    rw [show (c * r ^ (-α)) / c * 1 = r ^ (-α) by field_simp [hc_pos.ne']] at hp
    exact hp.congr fun n ↦ by dsimp only [Pi.div_apply]; ring
  have hdiv_lo_lim : Tendsto (fun n : ℕ ↦
      ((n : ℝ) * S (b n * (r * (1 + η')))) / ((n : ℝ) * S (b n * 1))) atTop
      (𝓝 ((r * (1 + η')) ^ (-α))) := by
    have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) * S (b n * 1)) atTop (𝓝 c) := by
      simpa [Real.one_rpow] using hlim 1 one_pos
    have hq := (hlim (r * (1 + η')) (by positivity)).div h2 hc_pos.ne'
    rwa [show (c * (r * (1 + η')) ^ (-α)) / c = (r * (1 + η')) ^ (-α) by field_simp [hc_pos.ne']]
      at hq
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    (eventually_gt_atTop (0 : ℕ)).and <|
    (hAlong.tendsto_scale.eventually (eventually_gt_atTop (0 : ℝ))).and <|
    (hratio.eventually (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + η'))).and <|
    (hdiv_hi_lim.eventually (Iio_mem_nhds (by linarith : r ^ (-α) < r ^ (-α) + δ))).and
    (hdiv_lo_lim.eventually (Ioi_mem_nhds (by linarith : r ^ (-α) - δ < (r * (1 + η')) ^ (-α))))
  refine eventually_atTop.mpr ⟨b N + 1, fun t ht ↦ ?_⟩
  classical
  have hex : ∃ n : ℕ, N ≤ n ∧ t < b n :=
    ((eventually_ge_atTop N).and (hAlong.tendsto_scale.eventually (eventually_gt_atTop t))).exists
  let k : ℕ := Nat.find hex; have hk_ge : N ≤ k := (Nat.find_spec hex).1
  have htk : t < b k := (Nat.find_spec hex).2
  have hk_gt : N < k := (eq_or_lt_of_le hk_ge).elim
    (fun heq ↦ False.elim (by rw [← heq] at htk; linarith)) id
  let m : ℕ := k - 1; have hm_ge : N ≤ m := Nat.le_sub_one_of_lt hk_gt
  have hmk : m + 1 = k := Nat.sub_add_cancel (by omega)
  have hmt : b m ≤ t := by
    by_contra hlt; exact Nat.find_min hex (Nat.sub_lt (by omega) one_pos) ⟨hm_ge, not_le.mp hlt⟩
  obtain ⟨hm0, hbm_pos, hrat_m, hhi_m, hlo_m⟩ := hN m hm_ge
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  have hbk_le : b k ≤ b m * (1 + η') :=
    hmk ▸ ((div_lt_iff₀ hbm_pos).mp hrat_m).le.trans_eq (mul_comm _ _)
  have hrt_hi : r * t ≤ b m * (r * (1 + η')) :=
    (mul_le_mul_of_nonneg_left (htk.le.trans hbk_le) hr.le).trans_eq (by ring)
  have hSbk_pos : 0 < S (b k) := hS_pos (b k)
  have hupper : S (r * t) / S t < r ^ (-α) + δ := by
    have h1 : S (r * t) / S t ≤ S (b m * r) / S (b k) := div_le_div₀ (hS_pos _).le
      (hS_anti (by linarith [mul_le_mul_of_nonneg_left hmt hr.le])) hSbk_pos (hS_anti htk.le)
    have h2 : S (b m * r) / S (b k) = ((m : ℝ) * S (b m * r)) / ((m + 1 : ℕ) : ℝ) /
        S (b (m + 1)) * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
      rw [hmk]; field_simp [hmR, (Nat.cast_ne_zero.mpr (by omega) : (k : ℝ) ≠ 0), hSbk_pos.ne']
    exact h1.trans_lt (h2 ▸ hhi_m)
  have hlower : r ^ (-α) - δ < S (r * t) / S t := by
    have h1 : S (b m * (r * (1 + η'))) / S (b m * 1) ≤ S (r * t) / S t :=
      div_le_div₀ (hS_pos _).le (hS_anti hrt_hi) (hS_pos t) (by rw [mul_one]; exact hS_anti hmt)
    have h2 : S (b m * (r * (1 + η'))) / S (b m * 1) =
        ((m : ℝ) * S (b m * (r * (1 + η')))) / ((m : ℝ) * S (b m * 1)) := by field_simp [hmR]
    exact (hlo_m.trans_eq h2.symm).trans_le h1
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- **Uniqueness of the regular-variation index** on a probability space. -/
theorem IsRegularlyVarying.index_unique {P : Measure Ω} [IsProbabilityMeasure P]
    [OpensMeasurableSpace E] {X : Ω → E} {α₁ α₂ : ℝ} (hX : AEMeasurable X P)
    (h₁ : IsRegularlyVarying P X α₁) (h₂ : IsRegularlyVarying P X α₂) : α₁ = α₂ :=
  neg_inj.mp ((h₁.norm_isRegularlyVarying hX).index_unique (h₂.norm_isRegularlyVarying hX))

/-- **Uniqueness of unit-ball normalized scale and limit measure** on a Borel normed space. -/
theorem IsRegularlyVaryingAlong.eq_of_measure_gt_one_eq_one {P : Measure Ω} [IsProbabilityMeasure P]
    [BorelSpace E] {X : Ω → E} {α : ℝ} {b₁ b₂ : ℕ → ℝ} {μ₁ μ₂ : Measure E}
    (hX : AEMeasurable X P)
    (h₁ : IsRegularlyVaryingAlong P X α b₁ μ₁) (h₂ : IsRegularlyVaryingAlong P X α b₂ μ₂)
    (hμ₁ : μ₁ {x : E | 1 < ‖x‖} = 1) (hμ₂ : μ₂ {x : E | 1 < ‖x‖} = 1) :
    Tendsto (fun n ↦ b₁ n / b₂ n) atTop (𝓝 1) ∧ μ₁ = μ₂ := by
  let S : ℝ → ℝ := survivalFun (P.map fun ω ↦ ‖X ω‖)
  have hlim₁ : Tendsto (fun n : ℕ ↦ (n : ℝ) * S (b₁ n)) atTop (𝓝 1) := by
    simpa [S, survivalFun_norm_eq_measureReal hX, Measure.real, hμ₁, mul_one, Real.one_rpow] using
      h₁.tendsto_mul_measureReal_norm_gt one_pos
  have hlim₂ : ∀ r : ℝ, 0 < r →
      Tendsto (fun n : ℕ ↦ (n : ℝ) * S (b₂ n * r)) atTop (𝓝 (1 * r ^ (-α))) := fun r hr ↦ by
    simpa [S, survivalFun_norm_eq_measureReal hX, Measure.real, hμ₂] using
      h₂.tendsto_mul_measureReal_norm_gt hr
  have hrat : Tendsto (fun n ↦ b₁ n / b₂ n) atTop (𝓝 1) :=
    tendsto_div_of_antitone_rpow (antitone_survivalFun _)
      (Eventually.of_forall fun n ↦ Nat.cast_nonneg n)
      (h₂.tendsto_scale.eventually (eventually_gt_atTop (0 : ℝ))) h₁.alpha_pos one_pos hlim₁ hlim₂
  refine ⟨hrat, ?_⟩
  have hsc := h₁.tendstoM0.map_smul_of_tendsto hrat one_ne_zero
  have hid : μ₁.map (fun x : E ↦ (1 : ℝ) • x) = μ₁ := by simp [one_smul]
  rw [hid] at hsc
  have hev_eq : (fun n : ℕ ↦ (scaledTailMeasure P X n (b₁ n)).map (fun x : E ↦ (b₁ n / b₂ n) • x))
      =ᶠ[atTop] fun n : ℕ ↦ scaledTailMeasure P X n (b₂ n) := by
    filter_upwards [h₁.tendsto_scale.eventually (eventually_gt_atTop (0 : ℝ)),
      h₂.tendsto_scale.eventually (eventually_gt_atTop (0 : ℝ))] with n hb₁ hb₂
    have hXb₁ : AEMeasurable (fun ω ↦ (b₁ n)⁻¹ • X ω) P := hX.const_smul (b₁ n)⁻¹
    symm; simpa [div_mul_cancel₀ (b₂ n) hb₁.ne', inv_div] using
      scaledTailMeasure_eq_map_smul n (div_pos hb₂ hb₁).ne' hXb₁
  exact (hsc.congr hev_eq).unique h₂.tendstoM0

/-- Polynomial scale decay `(n : ℝ) * (b n) ^ (-q) → 0` whenever `α < q`. -/
theorem IsRegularlyVaryingAlong.tendsto_mul_rpow_neg_of_gt {P : Measure Ω} [IsProbabilityMeasure P]
    [OpensMeasurableSpace E] {X : Ω → E} {α : ℝ} {b : ℕ → ℝ} {μ : Measure E}
    (hX : AEMeasurable X P) (h : IsRegularlyVaryingAlong P X α b μ) {q : ℝ} (hαq : α < q) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (b n) ^ (-q)) atTop (𝓝 0) := by
  let S : ℝ → ℝ := survivalFun (P.map fun ω ↦ ‖X ω‖)
  have hL : Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ x ^ α * S x) := by
    simpa [neg_neg] using Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp
      (h.isRegularlyVarying.norm_isRegularlyVarying hX)
  have hLinv_meas : Measurable (fun x : ℝ ↦ (x ^ α * S x)⁻¹) :=
    ((measurable_id.pow_const α).mul (measurable_survivalFun _)).inv
  have hzero := (hL.inv.tendsto_rpow_neg_mul_nhds_zero hLinv_meas (sub_pos.mpr hαq)).comp
    h.tendsto_scale
  have hlim1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * S (b n)) atTop (𝓝 (μ.real {x : E | 1 < ‖x‖})) := by
    simpa [S, survivalFun_norm_eq_measureReal hX, mul_one, Real.one_rpow] using
      h.tendsto_mul_measureReal_norm_gt one_pos
  have hprod := hlim1.mul hzero; rw [mul_zero] at hprod; refine hprod.congr' ?_
  filter_upwards [h.tendsto_scale.eventually (eventually_gt_atTop (0 : ℝ))] with n hb_pos
  have hS_pos : 0 < S (b n) := h.isRegularlyVarying.norm_survivalFun_pos hX (b n)
  dsimp only [Function.comp_def]; rw [mul_inv, ← Real.rpow_neg hb_pos.le]
  calc ((n : ℝ) * S (b n)) * ((b n) ^ (-(q - α)) * ((b n) ^ (-α) * (S (b n))⁻¹))
      = (n : ℝ) * (S (b n) * (S (b n))⁻¹) * ((b n) ^ (-(q - α)) * (b n) ^ (-α)) := by ring
    _ = (n : ℝ) * ((b n) ^ (-(q - α) + -α)) := by
        rw [mul_inv_cancel₀ hS_pos.ne', mul_one, ← Real.rpow_add hb_pos]
    _ = (n : ℝ) * (b n) ^ (-q) := by congr 2; ring

/-- **Light-tail additive perturbation stability** (Meinguet & Segers 2010, Proposition 7.1). -/
theorem IsRegularlyVaryingAlong.add_of_light_tail {P : Measure Ω} [IsFiniteMeasure P]
    [OpensMeasurableSpace E] [MeasurableConstSMul ℝ E]
    {X W : Ω → E} {α : ℝ} {b : ℕ → ℝ} {μ : Measure E}
    (hX : AEMeasurable X P) (hXW : AEMeasurable (fun ω ↦ X ω + W ω) P)
    (h : IsRegularlyVaryingAlong P X α b μ)
    (hW : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | b n * ε < ‖W ω‖})
      atTop (𝓝 0)) :
    IsRegularlyVaryingAlong P (fun ω ↦ X ω + W ω) α b μ := by
  refine ⟨h.alpha_pos, h.limit_ne_zero, h.isFiniteAwayFromZero_limit,
    h.isHomogeneousAwayFromZero_limit, h.tendsto_scale, ?_⟩
  let μs : ℕ → Measure E := fun n ↦ scaledTailMeasure P (fun ω ↦ X ω + W ω) n (b n)
  let μsX : ℕ → Measure E := fun n ↦ scaledTailMeasure P X n (b n)
  have hW_enn : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞) * P {ω | b n * ε < ‖W ω‖}) atTop (𝓝 0) := fun ε hε ↦ by
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hW ε hε)
    rw [ENNReal.ofReal_zero] at ht; refine ht.congr fun n ↦ ?_
    dsimp only [Function.comp_def, Measure.real]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal (measure_ne_top P _)]
  have hclosed_up : ∀ F : Set E, IsClosed F → (∃ r : ℝ, 0 < r ∧ ∀ x ∈ F, r ≤ ‖x‖) →
      atTop.limsup (fun n ↦ μs n F) ≤ μ F := fun F hF ⟨r, hr, hFr⟩ ↦ by
    have _ : SigmaFinite μ := h.isFiniteAwayFromZero_limit.sigmaFinite
    have hth_away : ∀ δ : ℝ, 0 < δ → δ ≤ r / 2 →
        ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x ∈ Metric.thickening δ F, r₀ ≤ ‖x‖ := fun δ _ hδr ↦
      ⟨r / 2, half_pos hr, fun x hx ↦ by
        obtain ⟨y, hyF, hyd⟩ := Metric.mem_thickening_iff.mp hx
        have htri : ‖y‖ ≤ ‖x‖ + dist x y := by
          simpa [dist_eq_norm] using (show ‖y‖ ≤ ‖x‖ + ‖x - y‖ by
            simpa [sub_sub_cancel] using norm_sub_le x (x - y))
        linarith [hFr y hyF]⟩
    have htend_th := tendsto_measure_thickening_of_isClosed ⟨r / 2, half_pos hr,
      h.isFiniteAwayFromZero_limit.measure_ne_top_of_away (hth_away (r / 2) (half_pos hr) le_rfl)⟩
      hF
    refine ENNReal.le_of_forall_pos_le_add fun η hη hμF_lt ↦ ?_
    let η' : ℝ≥0∞ := (η : ℝ≥0∞) / 2
    have hη' : 0 < η' := ENNReal.half_pos (ENNReal.coe_pos.mpr hη).ne'
    obtain ⟨s₀, hs₀_pos, hs₀_ball⟩ := Metric.eventually_nhds_iff.mp <|
      eventually_nhdsWithin_iff.mp <| (tendsto_order.mp htend_th).2 (μ F + η')
        (ENNReal.lt_add_right hμF_lt.ne hη'.ne')
    obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hfront_th⟩ :=
      exists_null_frontier_thickening μ F (lt_min hs₀_pos (half_pos hr))
    have hδ_le : δ ≤ r / 2 := hδ_lt.le.trans (min_le_right _ _)
    have hμ_th : μ (Metric.thickening δ F) ≤ μ F + η' := (hs₀_ball (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact hδ_lt.trans_le (min_le_left _ _)) hδ_pos).le
    have h0_F : (0 : E) ∉ F := fun h0 ↦ hr.not_ge (by simpa using hFr 0 h0)
    have h0_th : (0 : E) ∉ Metric.thickening δ F := fun h0 ↦ by
      have hge := (hth_away δ hδ_pos hδ_le).choose_spec.2 0 h0
      linarith [(hth_away δ hδ_pos hδ_le).choose_spec.1, show ‖(0 : E)‖ = 0 from norm_zero]
    have hlimX := h.tendstoM0.tendsto_measure_of_null_frontier_of_away
      (hth_away δ hδ_pos hδ_le) hfront_th
    have hη2 : 0 < η' / 2 := ENNReal.half_pos hη'.ne'
    have hevX := hlimX.eventually (Iio_mem_nhds
      (ENNReal.lt_add_right (hμ_th.trans_lt (ENNReal.add_lt_top.mpr
        ⟨hμF_lt, ENNReal.div_lt_top ENNReal.coe_ne_top (by norm_num)⟩)).ne hη2.ne'))
    have hevW := (hW_enn (δ / 2) (half_pos hδ_pos)).eventually (Iio_mem_nhds hη2)
    have hev_all : ∀ᶠ n : ℕ in atTop, μs n F ≤ μ F + η := by
      filter_upwards [h.tendsto_scale.eventually (eventually_gt_atTop (0 : ℝ)), hevX, hevW]
        with n hb_pos hXi hWi
      have hXWb : AEMeasurable (fun ω ↦ (b n)⁻¹ • (X ω + W ω)) P := hXW.const_smul (b n)⁻¹
      have hXb : AEMeasurable (fun ω ↦ (b n)⁻¹ • X ω) P := hX.const_smul (b n)⁻¹
      rw [show μs n F = _ from scaledTailMeasure_apply_of_notMem hXWb hF.measurableSet h0_F]
      have hX_apply : μsX n (Metric.thickening δ F) =
          (n : ℝ≥0∞) * P ((fun ω ↦ (b n)⁻¹ • X ω) ⁻¹' Metric.thickening δ F) :=
        scaledTailMeasure_apply_of_notMem hXb Metric.isOpen_thickening.measurableSet h0_th
      have hsub : (fun ω ↦ (b n)⁻¹ • (X ω + W ω)) ⁻¹' F ⊆
          (fun ω ↦ (b n)⁻¹ • X ω) ⁻¹' Metric.thickening δ F ∪ {ω | b n * (δ / 2) < ‖W ω‖} :=
        fun ω hωF ↦ by
          by_cases hWgt : b n * (δ / 2) < ‖W ω‖; · exact Or.inr hWgt
          · left; rw [mem_preimage, Metric.mem_thickening_iff]
            refine ⟨(b n)⁻¹ • (X ω + W ω), hωF, ?_⟩
            rw [dist_eq_norm, show (b n)⁻¹ • X ω - (b n)⁻¹ • (X ω + W ω) = -((b n)⁻¹ • W ω) by
              rw [smul_add, sub_add_cancel_left], norm_neg, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le)]
            exact ((inv_mul_le_iff₀ hb_pos).mpr (not_lt.mp hWgt)).trans_lt (half_lt_self hδ_pos)
      have hmul_le : (n : ℝ≥0∞) * P ((fun ω ↦ (b n)⁻¹ • (X ω + W ω)) ⁻¹' F) ≤
          (n : ℝ≥0∞) * (P ((fun ω ↦ (b n)⁻¹ • X ω) ⁻¹' Metric.thickening δ F) +
            P {ω | b n * (δ / 2) < ‖W ω‖}) := by
        gcongr; exact (measure_mono hsub).trans (measure_union_le _ _)
      calc (n : ℝ≥0∞) * P ((fun ω ↦ (b n)⁻¹ • (X ω + W ω)) ⁻¹' F)
          ≤ μsX n (Metric.thickening δ F) + (n : ℝ≥0∞) * P {ω | b n * (δ / 2) < ‖W ω‖} := by
            simpa [mul_add, hX_apply] using hmul_le
        _ ≤ (μ (Metric.thickening δ F) + η' / 2) + η' / 2 := add_le_add hXi.le hWi.le
        _ ≤ (μ F + η' + η' / 2) + η' / 2 := by gcongr
        _ = μ F + (η' + (η' / 2 + η' / 2)) := by ac_rfl
        _ = μ F + η := by rw [ENNReal.add_halves, ENNReal.add_halves]
    exact (limsup_le_limsup hev_all).trans_eq (limsup_const _)
  refine tendstoM0_of_limsup_isClosed_of_tendsto_norm_gt h.isFiniteAwayFromZero_limit
    (Eventually.of_forall fun n ↦
      isFiniteAwayFromZero_scaledTailMeasure P _ (ENNReal.natCast_ne_top n) (b n))
    hclosed_up fun s hs _ ↦ ?_
  have hs_sub : {x : E | s < ‖x‖} ⊆ {x : E | s ≤ ‖x‖} := fun x (hx : s < ‖x‖) ↦ (hx.le : s ≤ ‖x‖)
  have hlimsup : atTop.limsup (fun n ↦ μs n {x : E | s < ‖x‖}) ≤ μ {x : E | s < ‖x‖} :=
    (limsup_le_limsup (Eventually.of_forall fun _ ↦ measure_mono hs_sub)).trans
      ((hclosed_up {x : E | s ≤ ‖x‖} (isClosed_le continuous_const continuous_norm)
        ⟨s, hs, fun _ hx ↦ hx⟩).trans_eq
        (h.isHomogeneousAwayFromZero_limit.measure_ge_eq_measure_gt h.isFiniteAwayFromZero_limit s))
  have hliminf : μ {x : E | s < ‖x‖} ≤ atTop.liminf (fun n ↦ μs n {x : E | s < ‖x‖}) := by
    let V : ℕ → Set E := fun m ↦ {x : E | s + 1 / ((m : ℝ) + 1) < ‖x‖}
    have hV_mono : Monotone V := fun j k hjk x (hx : s + 1 / ((j : ℝ) + 1) < ‖x‖) ↦ by
      have h1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hjk 1)
      exact (show s + 1 / ((k : ℝ) + 1) ≤ s + 1 / ((j : ℝ) + 1) by linarith).trans_lt hx
    have hV_union : (⋃ m : ℕ, V m) = {x : E | s < ‖x‖} := by
      ext x; simp only [mem_iUnion, mem_ofPred_eq, V]
      refine ⟨fun ⟨m, hm⟩ ↦ by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity],
        fun hsx ↦ let ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hsx); ⟨m, by linarith⟩⟩
    conv_lhs => rw [← hV_union, hV_mono.measure_iUnion]
    refine iSup_le fun m ↦ ?_
    let ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε_pos : 0 < ε := by positivity
    have hsε_pos : 0 < s + ε := add_pos hs hε_pos
    have hVm_ne_top : μ (V m) ≠ ∞ := (h.isFiniteAwayFromZero_limit.measure_gt_lt_top hsε_pos).ne
    by_cases hVm0 : μ (V m) = 0; · rw [hVm0]; exact bot_le
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
    let η' : ℝ≥0∞ := (η : ℝ≥0∞) / 2
    have hη' : 0 < η' := ENNReal.half_pos (ENNReal.coe_pos.mpr hη).ne'
    have hX_tend := h.tendstoM0.tendsto_measure_of_null_frontier_of_away
      ⟨s + ε, hsε_pos, fun _ hx ↦ le_of_lt hx⟩
      (h.isHomogeneousAwayFromZero_limit.measure_frontier_gt_eq_zero h.isFiniteAwayFromZero_limit
        hsε_pos)
    have hevX := hX_tend.eventually (Ioi_mem_nhds (ENNReal.sub_lt_self hVm_ne_top hVm0 hη'.ne'))
    have hevW := (hW_enn ε hε_pos).eventually (Iio_mem_nhds hη')
    have hev_lo : ∀ᶠ n : ℕ in atTop, μ (V m) - η ≤ μs n {x : E | s < ‖x‖} := by
      filter_upwards [h.tendsto_scale.eventually (eventually_gt_atTop (0 : ℝ)), hevX, hevW]
        with n hb_pos hXi hWi
      have hXWb : AEMeasurable (fun ω ↦ (b n)⁻¹ • (X ω + W ω)) P := hXW.const_smul (b n)⁻¹
      have hXb : AEMeasurable (fun ω ↦ (b n)⁻¹ • X ω) P := hX.const_smul (b n)⁻¹
      have hsub : (fun ω ↦ (b n)⁻¹ • X ω) ⁻¹' V m ⊆
          (fun ω ↦ (b n)⁻¹ • (X ω + W ω)) ⁻¹' {x : E | s < ‖x‖} ∪ {ω | b n * ε < ‖W ω‖} :=
        fun ω hω ↦ by
          by_cases hWgt : b n * ε < ‖W ω‖; · exact Or.inr hWgt
          · left; change s < ‖(b n)⁻¹ • (X ω + W ω)‖; change s + ε < ‖(b n)⁻¹ • X ω‖ at hω
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le),
              lt_inv_mul_iff₀ hb_pos] at hω ⊢
            have htri : ‖X ω‖ ≤ ‖X ω + W ω‖ + ‖W ω‖ := by
              simpa [add_sub_cancel_right] using norm_sub_le (X ω + W ω) (W ω)
            linarith [not_lt.mp hWgt]
      have h0_Vm : (0 : E) ∉ V m := fun h0 ↦ hsε_pos.not_gt (by simpa [V, ε] using h0)
      have h0_s : (0 : E) ∉ {x : E | s < ‖x‖} := fun h0 ↦ hs.not_gt (by simpa using h0)
      have hle_sum : μsX n (V m) ≤ μs n {x : E | s < ‖x‖} +
          (n : ℝ≥0∞) * P {ω | b n * ε < ‖W ω‖} := by
        rw [show μsX n (V m) = _ from scaledTailMeasure_apply_of_notMem hXb
          (isOpen_lt continuous_const continuous_norm).measurableSet h0_Vm,
          show μs n {x : E | s < ‖x‖} = _ from scaledTailMeasure_apply_of_notMem hXWb
          (isOpen_lt continuous_const continuous_norm).measurableSet h0_s, ← mul_add]
        gcongr; exact (measure_mono hsub).trans (measure_union_le _ _)
      refine tsub_le_iff_right.mpr ?_
      calc μ (V m) ≤ μsX n (V m) + η' := tsub_le_iff_right.mp hXi.le
        _ ≤ (μs n {x : E | s < ‖x‖} + (n : ℝ≥0∞) * P {ω | b n * ε < ‖W ω‖}) + η' := by gcongr
        _ ≤ (μs n {x : E | s < ‖x‖} + η') + η' := by gcongr
        _ = μs n {x : E | s < ‖x‖} + (η' + η') := by ac_rfl
        _ = μs n {x : E | s < ‖x‖} + η := by rw [ENNReal.add_halves]
    exact tsub_le_iff_right.mp
      ((liminf_const (f := atTop) (μ (V m) - η)).symm.trans_le (liminf_le_liminf hev_lo))
  exact tendsto_of_le_liminf_of_limsup_le hliminf hlimsup

/-- **$L^p$-perturbation stability of regular variation** for `W ∈ L^p(P)` with `α < p < ∞`. -/
theorem IsRegularlyVaryingAlong.add_of_memLp {P : Measure Ω} [IsProbabilityMeasure P]
    [OpensMeasurableSpace E] [MeasurableConstSMul ℝ E]
    {X W : Ω → E} {α : ℝ} {b : ℕ → ℝ} {μ : Measure E} {p : ℝ≥0∞}
    (hX : AEMeasurable X P) (hXW : AEMeasurable (fun ω ↦ X ω + W ω) P)
    (h : IsRegularlyVaryingAlong P X α b μ)
    (hp_top : p ≠ ∞) (hαp : ENNReal.ofReal α < p) (hW : MemLp W p P) :
    IsRegularlyVaryingAlong P (fun ω ↦ X ω + W ω) α b μ := by
  have hp_pos : 0 < p := (ENNReal.ofReal_pos.mpr h.alpha_pos).trans hαp
  have hα_lt : α < p.toReal := (ENNReal.ofReal_lt_iff_lt_toReal h.alpha_pos.le hp_top).mp hαp
  have hp_real_pos : 0 < p.toReal := h.alpha_pos.trans hα_lt
  refine h.add_of_light_tail hX hXW fun ε hε ↦ ?_
  let C : ℝ := (eLpNorm W p P).toReal ^ p.toReal * ε ^ (-p.toReal)
  have hlim_C : Tendsto (fun n : ℕ ↦ C * ((n : ℝ) * (b n) ^ (-p.toReal))) atTop (𝓝 0) := by
    simpa [mul_zero] using (h.tendsto_mul_rpow_neg_of_gt hX hα_lt).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg n)
    ENNReal.toReal_nonneg) ?_ hlim_C
  filter_upwards [h.tendsto_scale.eventually (eventually_gt_atTop (0 : ℝ))] with n hb_pos
  have hbε_pos : 0 < b n * ε := mul_pos hb_pos hε
  let δ : ℝ≥0∞ := ENNReal.ofReal (b n * ε)
  have hδ_pos : 0 < δ := ENNReal.ofReal_pos.mpr hbε_pos
  have hsub : {ω | b n * ε < ‖W ω‖} ⊆ {ω | δ ≤ ‖W ω‖ₑ} := fun ω hω ↦
    (ENNReal.ofReal_le_ofReal (le_of_lt hω)).trans_eq (ofReal_norm (W ω))
  have hmarkov : P {ω | b n * ε < ‖W ω‖} ≤ δ⁻¹ ^ p.toReal * eLpNorm W p P ^ p.toReal :=
    (measure_mono hsub).trans (meas_ge_le_mul_pow_eLpNorm_eNorm P hp_pos.ne' hp_top hδ_pos.ne'
      fun htop ↦ (ENNReal.ofReal_ne_top htop).elim)
  have hrhs_ne_top : δ⁻¹ ^ p.toReal * eLpNorm W p P ^ p.toReal ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hp_real_pos.le (ENNReal.inv_ne_top.mpr hδ_pos.ne'))
      (ENNReal.rpow_ne_top_of_nonneg hp_real_pos.le hW.eLpNorm_lt_top.ne)
  have hreal_le : P.real {ω | b n * ε < ‖W ω‖} ≤ C * (b n) ^ (-p.toReal) := by
    calc P.real {ω | b n * ε < ‖W ω‖}
        ≤ (δ⁻¹ ^ p.toReal * eLpNorm W p P ^ p.toReal).toReal :=
          ENNReal.toReal_mono hrhs_ne_top hmarkov
      _ = ((ENNReal.ofReal (b n * ε))⁻¹.toReal) ^ p.toReal *
            (eLpNorm W p P).toReal ^ p.toReal := by
          rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow]
      _ = ((b n * ε)⁻¹) ^ p.toReal * (eLpNorm W p P).toReal ^ p.toReal := by
          rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hbε_pos.le]
      _ = C * (b n) ^ (-p.toReal) := by
          dsimp only [C]; rw [Real.inv_rpow hbε_pos.le, ← Real.rpow_neg hbε_pos.le,
            Real.mul_rpow hb_pos.le hε.le]; ring
  calc (n : ℝ) * P.real {ω | b n * ε < ‖W ω‖}
      ≤ (n : ℝ) * (C * (b n) ^ (-p.toReal)) :=
        mul_le_mul_of_nonneg_left hreal_le (Nat.cast_nonneg n)
    _ = C * ((n : ℝ) * (b n) ^ (-p.toReal)) := by ring
end SurvivalUniquenessAndPerturbation

section ProductMarginals
variable {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [MeasurableSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [MeasurableSpace E₂]
/-- Karamata regular variation of `t ↦ P(max ‖X‖ ‖Y‖ > t)` on `E₁ × E₂`. -/
theorem IsRegularlyVarying.prod_max_norm_isRegularlyVarying [OpensMeasurableSpace (E₁ × E₂)]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E₁} {Y : Ω → E₂} {α : ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (h : IsRegularlyVarying P (fun ω ↦ (X ω, Y ω)) α) :
    Asymptotics.IsRegularlyVarying (survivalFun (P.map fun ω ↦ max ‖X ω‖ ‖Y ω‖)) (-α) := by
  simpa only [Prod.norm_mk] using h.norm_isRegularlyVarying (hX.prodMk hY)

/-- First-coordinate punctured $M_0$-convergence of scaled tail measures on `E₁ × E₂`. -/
theorem IsRegularlyVaryingAlong.fst_tendstoM0 [OpensMeasurableSpace E₁] [MeasurableConstSMul ℝ E₁]
    [MeasurableConstSMul ℝ E₂] {P : Measure Ω} {X : Ω → E₁} {Y : Ω → E₂} {α : ℝ} {b : ℕ → ℝ}
    {μ : Measure (E₁ × E₂)} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (h : IsRegularlyVaryingAlong P (fun ω ↦ (X ω, Y ω)) α b μ) :
    TendstoM0 (fun n : ℕ ↦ scaledTailMeasure P X n (b n)) atTop
      ((μ.map Prod.fst).restrict ({0}ᶜ)) := by
  simpa only [scaledTailMeasure_prod_map_fst_restrict hX hY] using h.tendstoM0.fst_marginal

/-- Second-coordinate punctured $M_0$-convergence of scaled tail measures on `E₁ × E₂`. -/
theorem IsRegularlyVaryingAlong.snd_tendstoM0 [MeasurableConstSMul ℝ E₁] [OpensMeasurableSpace E₂]
    [MeasurableConstSMul ℝ E₂] {P : Measure Ω} {X : Ω → E₁} {Y : Ω → E₂} {α : ℝ} {b : ℕ → ℝ}
    {μ : Measure (E₁ × E₂)} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (h : IsRegularlyVaryingAlong P (fun ω ↦ (X ω, Y ω)) α b μ) :
    TendstoM0 (fun n : ℕ ↦ scaledTailMeasure P Y n (b n)) atTop
      ((μ.map Prod.snd).restrict ({0}ᶜ)) := by
  simpa only [scaledTailMeasure_prod_map_snd_restrict hX hY] using h.tendstoM0.snd_marginal

/-- First-coordinate `IsRegularlyVaryingAlong` when the punctured first marginal is nonzero. -/
theorem IsRegularlyVaryingAlong.fst [OpensMeasurableSpace E₁] [MeasurableConstSMul ℝ E₁]
    [MeasurableConstSMul ℝ E₂] {P : Measure Ω} {X : Ω → E₁} {Y : Ω → E₂} {α : ℝ} {b : ℕ → ℝ}
    {μ : Measure (E₁ × E₂)} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (h : IsRegularlyVaryingAlong P (fun ω ↦ (X ω, Y ω)) α b μ)
    (h_ne : (μ.map Prod.fst).restrict ({0}ᶜ) ≠ 0) :
    IsRegularlyVaryingAlong P X α b ((μ.map Prod.fst).restrict ({0}ᶜ)) :=
  ⟨h.alpha_pos, h_ne, h.isFiniteAwayFromZero_limit.fst, h.isHomogeneousAwayFromZero_limit.fst,
    h.tendsto_scale, h.fst_tendstoM0 hX hY⟩

/-- Second-coordinate `IsRegularlyVaryingAlong` when the punctured second marginal is nonzero. -/
theorem IsRegularlyVaryingAlong.snd [MeasurableConstSMul ℝ E₁] [OpensMeasurableSpace E₂]
    [MeasurableConstSMul ℝ E₂] {P : Measure Ω} {X : Ω → E₁} {Y : Ω → E₂} {α : ℝ} {b : ℕ → ℝ}
    {μ : Measure (E₁ × E₂)} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (h : IsRegularlyVaryingAlong P (fun ω ↦ (X ω, Y ω)) α b μ)
    (h_ne : (μ.map Prod.snd).restrict ({0}ᶜ) ≠ 0) :
    IsRegularlyVaryingAlong P Y α b ((μ.map Prod.snd).restrict ({0}ᶜ)) :=
  ⟨h.alpha_pos, h_ne, h.isFiniteAwayFromZero_limit.snd, h.isHomogeneousAwayFromZero_limit.snd,
    h.tendsto_scale, h.snd_tendstoM0 hX hY⟩

/-- Marginal `IsRegularlyVarying` for the first coordinate. -/
theorem IsRegularlyVaryingAlong.fst_isRegularlyVarying [OpensMeasurableSpace E₁]
    [MeasurableConstSMul ℝ E₁] [MeasurableConstSMul ℝ E₂] {P : Measure Ω} {X : Ω → E₁}
    {Y : Ω → E₂} {α : ℝ} {b : ℕ → ℝ} {μ : Measure (E₁ × E₂)} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (h : IsRegularlyVaryingAlong P (fun ω ↦ (X ω, Y ω)) α b μ)
    (h_ne : (μ.map Prod.fst).restrict ({0}ᶜ) ≠ 0) : IsRegularlyVarying P X α :=
  (h.fst hX hY h_ne).isRegularlyVarying

/-- Marginal `IsRegularlyVarying` for the second coordinate. -/
theorem IsRegularlyVaryingAlong.snd_isRegularlyVarying [MeasurableConstSMul ℝ E₁]
    [OpensMeasurableSpace E₂] [MeasurableConstSMul ℝ E₂] {P : Measure Ω} {X : Ω → E₁}
    {Y : Ω → E₂} {α : ℝ} {b : ℕ → ℝ} {μ : Measure (E₁ × E₂)} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (h : IsRegularlyVaryingAlong P (fun ω ↦ (X ω, Y ω)) α b μ)
    (h_ne : (μ.map Prod.snd).restrict ({0}ᶜ) ≠ 0) : IsRegularlyVarying P Y α :=
  (h.snd hX hY h_ne).isRegularlyVarying
end ProductMarginals

section Witnesses
/-- `paretoMeasure x₀ α` is regularly varying of index `α` along `b n = x₀ * (n : ℝ) ^ α⁻¹`. -/
theorem isRegularlyVaryingAlong_paretoMeasure {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 0 < α) :
    IsRegularlyVaryingAlong (paretoMeasure x₀ α) id α (fun n : ℕ ↦ x₀ * (n : ℝ) ^ α⁻¹)
      (paretoTailMeasure α) := by
  have hscale : Tendsto (fun n : ℕ ↦ x₀ * (n : ℝ) ^ α⁻¹) atTop atTop :=
    ((tendsto_rpow_atTop (inv_pos.mpr hα)).comp tendsto_natCast_atTop_atTop).const_mul_atTop hx₀
  refine ⟨hα, paretoTailMeasure_ne_zero hα, isFiniteAwayFromZero_paretoTailMeasure hα,
    isHomogeneousAwayFromZero_paretoTailMeasure α, hscale,
    isFiniteAwayFromZero_paretoTailMeasure hα, ?_, fun f ⟨r, hr, hzero⟩ ↦ ?_⟩
  · refine Eventually.of_forall fun n ↦ ?_
    let _ := isProbabilityMeasure_paretoMeasure hx₀ hα
    exact isFiniteAwayFromZero_scaledTailMeasure (paretoMeasure x₀ α) id (ENNReal.natCast_ne_top n)
      (x₀ * (n : ℝ) ^ α⁻¹)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      hscale.eventually (eventually_ge_atTop (x₀ / r))] with n hn0 hbn_ge
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hbn_pos : 0 < x₀ * (n : ℝ) ^ α⁻¹ := mul_pos hx₀ (Real.rpow_pos_of_pos hnR _)
    have hinv_le : (n : ℝ) ^ (-α⁻¹) ≤ r := by
      rw [Real.rpow_neg hnR.le, inv_eq_one_div, div_le_iff₀ (Real.rpow_pos_of_pos hnR _)]
      have h1 := mul_le_mul_of_nonneg_right hbn_ge hr.le
      rw [div_mul_cancel₀ _ hr.ne', mul_assoc, mul_comm ((n : ℝ) ^ α⁻¹) r] at h1
      exact le_of_mul_le_mul_left (show x₀ * 1 ≤ x₀ * (r * (n : ℝ) ^ α⁻¹) by linarith) hx₀
    have hmap_eq : (paretoMeasure x₀ α).map (fun x : ℝ ↦ (x₀ * (n : ℝ) ^ α⁻¹)⁻¹ • x) =
        paretoMeasure ((n : ℝ) ^ (-α⁻¹)) α := by
      have hsmul : (fun x : ℝ ↦ (x₀ * (n : ℝ) ^ α⁻¹)⁻¹ • x) =
          fun x : ℝ ↦ (x₀ * (n : ℝ) ^ α⁻¹)⁻¹ * x := rfl
      rw [hsmul, TauCeti.Probability.paretoMeasure_map_const_mul hx₀ hα (inv_pos.mpr hbn_pos)]
      congr 1; rw [Real.rpow_neg hnR.le]; field_simp [hx₀.ne', (Real.rpow_pos_of_pos hnR α⁻¹).ne']
    let B : Set ℝ := {x : ℝ | r ≤ ‖x‖}
    have hB : MeasurableSet B := (isClosed_le continuous_const continuous_norm).measurableSet
    have hB0 : B ⊆ ({0} : Set ℝ)ᶜ := fun x hx hx0 ↦ by
      rw [mem_ofPred_eq, hx0, norm_zero] at hx; exact hr.not_ge hx
    have hrest : (scaledTailMeasure (paretoMeasure x₀ α) id n (x₀ * (n : ℝ) ^ α⁻¹)).restrict B =
        (paretoTailMeasure α).restrict B := by
      rw [scaledTailMeasure_def, Measure.restrict_smul, Measure.restrict_restrict hB,
        inter_eq_left.mpr hB0]
      change ((n : ℝ≥0∞) • ((paretoMeasure x₀ α).map
        (fun x : ℝ ↦ (x₀ * (n : ℝ) ^ α⁻¹)⁻¹ • x)).restrict B) = (paretoTailMeasure α).restrict B
      rw [hmap_eq, TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal, paretoTailMeasure_def]
      ext s hs
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs, Measure.restrict_apply hs,
        withDensity_apply _ (hs.inter hB), withDensity_apply _ (hs.inter hB),
        ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top n)]
      refine setLIntegral_congr_fun (hs.inter hB) fun x hx ↦ ?_
      rcases le_or_gt x 0 with hx_nonpos | hx_pos
      · have hx_lt : x < (n : ℝ) ^ (-α⁻¹) := hx_nonpos.trans_lt (Real.rpow_pos_of_pos hnR _)
        rw [ite_eq_right_iff.mpr (fun h ↦ ((not_lt.mpr hx_nonpos) h).elim)]
        change (n : ℝ≥0∞) * paretoPDF ((n : ℝ) ^ (-α⁻¹)) α x = 0
        rw [paretoPDF_of_lt hx_lt, mul_zero]
      · have hrx : r ≤ x := by
          have hnorm := hx.2; rwa [mem_ofPred_eq, Real.norm_eq_abs, abs_of_pos hx_pos] at hnorm
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hx_pos).elim)]
        change (n : ℝ≥0∞) * paretoPDF ((n : ℝ) ^ (-α⁻¹)) α x = ENNReal.ofReal (α * x ^ (-(α + 1)))
        rw [paretoPDF_of_le (hinv_le.trans hrx), ← ENNReal.ofReal_natCast n,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
        congr 1; rw [← Real.rpow_mul hnR.le, neg_mul, inv_mul_cancel₀ hα.ne', Real.rpow_neg_one]
        field_simp [hnR.ne']
    have hint_eq (ρ : Measure ℝ) : ∫ x, f x ∂(ρ.restrict B) = ∫ x, f x ∂ρ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hzero x (not_le.mp hx)
    rw [← hint_eq (scaledTailMeasure (paretoMeasure x₀ α) id n (x₀ * (n : ℝ) ^ α⁻¹)),
      ← hint_eq (paretoTailMeasure α), hrest]

/-- For `0 < x₀` and `0 < α`, `paretoMeasure x₀ α` is regularly varying of index `α`. -/
theorem isRegularlyVarying_paretoMeasure {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 0 < α) :
    IsRegularlyVarying (paretoMeasure x₀ α) id α :=
  (isRegularlyVaryingAlong_paretoMeasure hx₀ hα).isRegularlyVarying

/-- For `0 < α`, `paretoMeasure 1 α` is regularly varying of index `α`. -/
theorem isRegularlyVarying_paretoMeasure_one {α : ℝ} (hα : 0 < α) :
    IsRegularlyVarying (paretoMeasure 1 α) id α := isRegularlyVarying_paretoMeasure one_pos hα

private noncomputable def unitCutoffBCF {E : Type*} [NormedAddCommGroup E] (r : ℝ) : E →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : E ↦ min 1 (max 0 ((‖x‖ - r / 2) / (r / 2))))
    (continuous_const.min <| continuous_const.max <|
      (continuous_norm.sub continuous_const).div_const _)
    1 fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
      exact min_le_left _ _

private lemma unitCutoffBCF_nonneg {E : Type*} [NormedAddCommGroup E] {r : ℝ} (x : E) :
    0 ≤ unitCutoffBCF r x := le_min zero_le_one (le_max_left _ _)

private lemma unitCutoffBCF_eq_zero_of_lt {E : Type*} [NormedAddCommGroup E]
    {r : ℝ} (hr : 0 < r) {x : E} (hx : ‖x‖ < r / 2) : unitCutoffBCF r x = 0 := by
  have hle : (‖x‖ - r / 2) / (r / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (half_pos hr).le
  change min 1 (max 0 ((‖x‖ - r / 2) / (r / 2))) = 0; simp [max_eq_left hle]

private lemma unitCutoffBCF_vanishesNearZero {E : Type*} [NormedAddCommGroup E]
    {r : ℝ} (hr : 0 < r) : VanishesNearZero (unitCutoffBCF (E := E) r) :=
  ⟨r / 2, half_pos hr, fun _ hx ↦ unitCutoffBCF_eq_zero_of_lt hr hx⟩

private lemma unitCutoffBCF_eq_one_of_le {E : Type*} [NormedAddCommGroup E]
    {r : ℝ} (hr : 0 < r) {x : E} (hx : r ≤ ‖x‖) : unitCutoffBCF r x = 1 := by
  have hge : 1 ≤ (‖x‖ - r / 2) / (r / 2) := (one_le_div (half_pos hr)).mpr (by linarith)
  change min 1 (max 0 ((‖x‖ - r / 2) / (r / 2))) = 1
  simp [min_eq_left (hge.trans (le_max_right _ _))]

/-- No constant random element `X ω = x₀` is regularly varying of any index `α`. -/
theorem not_isRegularlyVarying_const {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (P : Measure Ω) (x₀ : E) (α : ℝ) : ¬ IsRegularlyVarying P (fun _ : Ω ↦ x₀) α := by
  intro h; obtain ⟨b, μ, hAlong⟩ := isRegularlyVarying_iff.mp h
  let A : ℕ → Set E := fun m ↦ {x : E | 1 / ((m : ℝ) + 1) ≤ ‖x‖}
  have hunion : (⋃ m : ℕ, A m) = ({0} : Set E)ᶜ := by
    ext x; simp only [mem_iUnion, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff, A]
    refine ⟨fun ⟨m, hm⟩ hx0 ↦ ?_, fun hx0 ↦
      let ⟨m, hm⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hx0); ⟨m, hm.le⟩⟩
    rw [hx0, norm_zero] at hm; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
  have hsub_u : (univ : Set E) ⊆ ({0} : Set E)ᶜ ∪ {0} := fun x _ ↦ by
    by_cases hx0 : x = 0; · exact Or.inr hx0
    · exact Or.inl hx0
  have hcompl_ne : μ ({0} : Set E)ᶜ ≠ 0 := fun hzero ↦
    hAlong.limit_ne_zero <| Measure.measure_univ_eq_zero.mp <| le_antisymm
      ((measure_mono hsub_u).trans ((measure_union_le _ _).trans_eq
        (by rw [hzero, hAlong.isFiniteAwayFromZero_limit.measure_singleton_zero, add_zero]))) bot_le
  have hex : ∃ m : ℕ, μ (A m) ≠ 0 := by
    by_contra hall; push Not at hall; exact hcompl_ne (hunion ▸ measure_iUnion_null hall)
  obtain ⟨m, hm_ne⟩ := hex
  let r : ℝ := 1 / ((m : ℝ) + 1); have hr : 0 < r := by positivity
  let f : E →ᵇ ℝ := unitCutoffBCF r
  have hf_van : VanishesNearZero f := unitCutoffBCF_vanishesNearZero hr
  have hf_pos : 0 < ∫ x, f x ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg fun x ↦ unitCutoffBCF_nonneg x) fun h0 ↦ ?_
    have hae0 : (f : E → ℝ) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x ↦ unitCutoffBCF_nonneg x)
        (hf_van.integrable_of_isFiniteAwayFromZero hAlong.isFiniteAwayFromZero_limit)).mp h0.symm
    have hsub : A m ⊆ {x : E | f x ≠ 0} := fun x (hx : r ≤ ‖x‖) ↦ by
      rw [mem_ofPred_eq, unitCutoffBCF_eq_one_of_le hr hx]; exact one_ne_zero
    exact hm_ne (measure_mono_null hsub (ae_iff.mp hae0))
  have hlim_zero : Tendsto (fun n : ℕ ↦ ∫ x, f x ∂scaledTailMeasure P (fun _ : Ω ↦ x₀) n (b n))
      atTop (𝓝 (0 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hAlong.tendsto_scale.eventually (eventually_gt_atTop (2 * ‖x₀‖ / r)),
      hAlong.tendsto_scale.eventually (eventually_gt_atTop (0 : ℝ))] with n hgt hb_pos
    have hy_norm : ‖(b n)⁻¹ • x₀‖ < r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le), inv_mul_lt_iff₀ hb_pos]
      have hmul := mul_lt_mul_of_pos_right hgt hr; rw [div_mul_cancel₀ _ hr.ne'] at hmul; linarith
    have hfy0 : f ((b n)⁻¹ • x₀) = 0 := unitCutoffBCF_eq_zero_of_lt hr hy_norm
    have hae_tail : ∀ᵐ x ∂scaledTailMeasure P (fun _ : Ω ↦ x₀) n (b n), f x = 0 := by
      rw [ae_iff, scaledTailMeasure_def, smul_apply, smul_eq_mul]
      have hdirac0 : Measure.dirac ((b n)⁻¹ • x₀) {x : E | f x ≠ 0} = 0 := by
        rw [Measure.dirac_apply' _ (isOpen_ne_fun f.continuous continuous_const).measurableSet,
          indicator_of_notMem]; simp [hfy0]
      have hrest0 : ((P.map fun _ : Ω ↦ (b n)⁻¹ • x₀).restrict ({0}ᶜ)) {x : E | f x ≠ 0} = 0 :=
        le_antisymm ((Measure.restrict_apply_le _ _).trans_eq
          (by simp [Measure.map_const, hdirac0])) bot_le
      rw [hrest0, mul_zero]
    exact (integral_eq_zero_of_ae hae_tail).symm
  exact hf_pos.ne' (tendsto_nhds_unique (hAlong.tendstoM0.2.2 f hf_van) hlim_zero)

/-- The zero random element is not regularly varying of any index `α`. -/
theorem not_isRegularlyVarying_zero {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (P : Measure Ω) (α : ℝ) : ¬ IsRegularlyVarying P (fun _ : Ω ↦ (0 : E)) α :=
  not_isRegularlyVarying_const P 0 α
end Witnesses

end ProbabilityTheory
