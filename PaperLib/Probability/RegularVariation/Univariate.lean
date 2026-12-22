module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Probability.RegularVariation.Basic
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.IdentDistrib

import PaperLib.Analysis.Asymptotics.KaramataInverse
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Univariate Regular Variation and Karamata's Truncated Variance Theorem

Tail-balanced univariate regular variation bridged to `ProbabilityTheory.HasRegularlyVaryingTail`,
absolute moment thresholds under dominated regularly varying tails, and Karamata's truncated
variance theorem across $\alpha > 2$ and $0 < \alpha \le 2$.

## Main declarations

- `ProbabilityTheory.HasTailBalancedRegularVariation`, `ProbabilityTheory.IsRegularlyVaryingRV`,
  `ProbabilityTheory.HasDominatedRegularlyVaryingTail`, `ProbabilityTheory.truncAbs`.
- `ProbabilityTheory.HasRegularlyVaryingTail.hasTailBalancedRegularVariation`,
  `ProbabilityTheory.HasRegularlyVaryingTail.isRegularlyVaryingRV`,
  `ProbabilityTheory.HasTailBalancedRegularVariation.hasRegularlyVaryingTail`,
  `ProbabilityTheory.hasTailBalancedRegularVariation_iff_hasRegularlyVaryingTail`,
  `ProbabilityTheory.isRegularlyVaryingRV_iff_exists_hasRegularlyVaryingTail`.
- `ProbabilityTheory.isRegularlyVaryingRV_iff_tail_balance`,
  `ProbabilityTheory.HasRegularlyVaryingTail.hasDominatedRegularlyVaryingTail`,
  `ProbabilityTheory.IsRegularlyVaryingRV.hasDominatedRegularlyVaryingTail`,
  `ProbabilityTheory.HasDominatedRegularlyVaryingTail.integrable_abs_rpow`,
  `ProbabilityTheory.HasRegularlyVaryingTail.integrable_abs_rpow`,
  `ProbabilityTheory.hasRegularlyVaryingTail_id_paretoMeasure`,
  `ProbabilityTheory.isRegularlyVaryingRV_id_paretoMeasure`,
  `ProbabilityTheory.not_isRegularlyVaryingRV_of_ae_abs_le`.
- `ProbabilityTheory.integral_sq_truncAbs_eq`,
  `ProbabilityTheory.HasRegularlyVaryingTail.variance_truncAbs_le_integral_sq`,
  `ProbabilityTheory.IsRegularlyVaryingRV.variance_truncAbs_le_integral_sq`,
  `ProbabilityTheory.HasRegularlyVaryingTail.isRegularlyVarying_variance_truncAbs`,
  `ProbabilityTheory.IsRegularlyVaryingRV.isRegularlyVarying_variance_truncAbs`,
  `ProbabilityTheory.HasDominatedRegularlyVaryingTail.exists_variance_truncAbs_le`.

## References

* Jiaqi Wang, Gennady Samorodnitsky, *Clustering of large deviations events in heavy-tailed
  moving average processes: The catastrophe principle in the short-memory case*,
  arXiv:2506.10256 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Tail-Balanced Regular Variation and Symmetric Truncation -/

section Definitions
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Tail-balanced regular variation of $Z : \Omega \to \mathbb{R}$ under $P$ with index
$\alpha > 0$, skewness $p \in [0, 1]$, and Borel measurable slowly varying $L$. -/
def HasTailBalancedRegularVariation (Z : Ω → ℝ) (P : Measure Ω) (α p : ℝ) (L : ℝ → ℝ) : Prop :=
  0 < α ∧ p ∈ Set.Icc 0 1 ∧ Asymptotics.IsSlowlyVarying L ∧ Measurable L ∧
    Tendsto (fun z ↦ P.real {ω | z < Z ω} / (z ^ (-α) * L z)) atTop (𝓝 p) ∧
    Tendsto (fun z ↦ P.real {ω | Z ω < -z} / (z ^ (-α) * L z)) atTop (𝓝 (1 - p))

/-- Definitional unfolding of `HasTailBalancedRegularVariation`. -/
theorem hasTailBalancedRegularVariation_def (Z : Ω → ℝ) (P : Measure Ω) (α p : ℝ) (L : ℝ → ℝ) :
    HasTailBalancedRegularVariation Z P α p L =
      (0 < α ∧ p ∈ Set.Icc 0 1 ∧ Asymptotics.IsSlowlyVarying L ∧ Measurable L ∧
        Tendsto (fun z ↦ P.real {ω | z < Z ω} / (z ^ (-α) * L z)) atTop (𝓝 p) ∧
        Tendsto (fun z ↦ P.real {ω | Z ω < -z} / (z ^ (-α) * L z)) atTop (𝓝 (1 - p))) := by rfl

/-- Characterization of `HasTailBalancedRegularVariation`. -/
@[simp, grind =]
theorem hasTailBalancedRegularVariation_iff {Z : Ω → ℝ} {P : Measure Ω} {α p : ℝ} {L : ℝ → ℝ} :
    HasTailBalancedRegularVariation Z P α p L ↔
      0 < α ∧ p ∈ Set.Icc 0 1 ∧ Asymptotics.IsSlowlyVarying L ∧ Measurable L ∧
        Tendsto (fun z ↦ P.real {ω | z < Z ω} / (z ^ (-α) * L z)) atTop (𝓝 p) ∧
        Tendsto (fun z ↦ P.real {ω | Z ω < -z} / (z ^ (-α) * L z)) atTop (𝓝 (1 - p)) := by
  rw [hasTailBalancedRegularVariation_def]

/-- Existential tail-balanced regular variation of $Z : \Omega \to \mathbb{R}$ under $P$ of index
$\alpha > 0$. -/
def IsRegularlyVaryingRV (Z : Ω → ℝ) (P : Measure Ω) (α : ℝ) : Prop :=
  ∃ p L, HasTailBalancedRegularVariation Z P α p L

/-- Definitional unfolding of `IsRegularlyVaryingRV`. -/
theorem isRegularlyVaryingRV_def (Z : Ω → ℝ) (P : Measure Ω) (α : ℝ) :
    IsRegularlyVaryingRV Z P α = (∃ p L, HasTailBalancedRegularVariation Z P α p L) := by rfl

/-- Characterization of `IsRegularlyVaryingRV`. -/
@[simp, grind =]
theorem isRegularlyVaryingRV_iff {Z : Ω → ℝ} {P : Measure Ω} {α : ℝ} :
    IsRegularlyVaryingRV Z P α ↔ ∃ p L, HasTailBalancedRegularVariation Z P α p L := by
  rw [isRegularlyVaryingRV_def]

/-- Upper-dominated regularly varying tail of index $\alpha > 0$ with Borel measurable regularly
varying majorant $h$ of index $-\alpha$. -/
def HasDominatedRegularlyVaryingTail (Y : Ω → ℝ) (P : Measure Ω) (h : ℝ → ℝ) (α : ℝ) : Prop :=
  0 < α ∧ Asymptotics.IsRegularlyVarying h (-α) ∧ Measurable h ∧
    ∀ᶠ z in atTop, P.real {ω | z < |Y ω|} ≤ h z

/-- Definitional unfolding of `HasDominatedRegularlyVaryingTail`. -/
theorem hasDominatedRegularlyVaryingTail_def (Y : Ω → ℝ) (P : Measure Ω) (h : ℝ → ℝ) (α : ℝ) :
    HasDominatedRegularlyVaryingTail Y P h α =
      (0 < α ∧ Asymptotics.IsRegularlyVarying h (-α) ∧ Measurable h ∧
        ∀ᶠ z in atTop, P.real {ω | z < |Y ω|} ≤ h z) := by rfl

/-- Characterization of `HasDominatedRegularlyVaryingTail`. -/
@[simp, grind =]
theorem hasDominatedRegularlyVaryingTail_iff {Y : Ω → ℝ} {P : Measure Ω} {h : ℝ → ℝ} {α : ℝ} :
    HasDominatedRegularlyVaryingTail Y P h α ↔
      0 < α ∧ Asymptotics.IsRegularlyVarying h (-α) ∧ Measurable h ∧
        ∀ᶠ z in atTop, P.real {ω | z < |Y ω|} ≤ h z := by
  rw [hasDominatedRegularlyVaryingTail_def]

end Definitions

section TruncAbs

/-- Symmetric absolute truncation $Z_x^*(\omega) = Z(\omega) \mathbf{1}_{|Z(\omega)| \le x}$. -/
noncomputable def truncAbs {Ω : Type*} (Z : Ω → ℝ) (x : ℝ) (ω : Ω) : ℝ :=
  Set.indicator {ω' | |Z ω'| ≤ x} Z ω

/-- Definitional unfolding of `truncAbs`. -/
theorem truncAbs_def {Ω : Type*} (Z : Ω → ℝ) (x : ℝ) :
    truncAbs Z x = Set.indicator {ω' | |Z ω'| ≤ x} Z := by rfl

/-- Pointwise evaluation of `truncAbs`. -/
@[simp, grind =]
theorem truncAbs_apply {Ω : Type*} (Z : Ω → ℝ) (x : ℝ) (ω : Ω) :
    truncAbs Z x ω = Set.indicator {ω' | |Z ω'| ≤ x} Z ω := by rfl

/-- Symmetric truncation factors through `Set.indicator (Set.Icc (-x) x) id`. -/
theorem truncAbs_eq_comp_indicator {Ω : Type*} (Z : Ω → ℝ) (x : ℝ) :
    truncAbs Z x = Set.indicator (Set.Icc (-x) x) id ∘ Z := by
  ext ω; simp [truncAbs_apply, Set.indicator, abs_le]

/-- Pointwise cap bound `|truncAbs Z x ω| ≤ x` for $x \ge 0$. -/
theorem abs_truncAbs_le {Ω : Type*} (Z : Ω → ℝ) {x : ℝ} (hx : 0 ≤ x) (ω : Ω) :
    |truncAbs Z x ω| ≤ x := by
  rw [truncAbs_apply, Set.indicator_apply]
  split_ifs with h
  · exact h
  · rw [abs_zero]
    exact hx

/-- Pointwise domination `|truncAbs Z x ω| ≤ |Z ω|`. -/
theorem abs_truncAbs_le_abs {Ω : Type*} (Z : Ω → ℝ) (x : ℝ) (ω : Ω) :
    |truncAbs Z x ω| ≤ |Z ω| := by
  rw [truncAbs_apply, Set.indicator_apply]; split_ifs <;> simp

/-- Measurability of `truncAbs Z x`. -/
theorem measurable_truncAbs {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → ℝ}
    (hZ : Measurable Z) (x : ℝ) : Measurable (truncAbs Z x) :=
  truncAbs_eq_comp_indicator Z x ▸ (measurable_id.indicator measurableSet_Icc).comp hZ

/-- Almost-everywhere measurability of `truncAbs Z x`. -/
theorem aemeasurable_truncAbs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} (hZ : AEMeasurable Z P) (x : ℝ) :
    AEMeasurable (truncAbs Z x) P :=
  truncAbs_eq_comp_indicator Z x ▸ (measurable_id.indicator measurableSet_Icc).comp_aemeasurable hZ

/-- Identical distribution is preserved by `truncAbs`. -/
theorem IdentDistrib.truncAbs {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {Z₁ : Ω₁ → ℝ} {Z₂ : Ω₂ → ℝ}
    (h : IdentDistrib Z₁ Z₂ P₁ P₂) (x : ℝ) :
    IdentDistrib (truncAbs Z₁ x) (truncAbs Z₂ x) P₁ P₂ := by
  rw [truncAbs_eq_comp_indicator, truncAbs_eq_comp_indicator]
  exact h.comp (measurable_id.indicator measurableSet_Icc)

/-- On a finite measure space, `truncAbs Z x` belongs to $\mathcal{L}^p(P)$ for all $p$ and $x$. -/
theorem memLp_truncAbs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    (x : ℝ) (p : ℝ≥0∞) : MemLp (truncAbs Z x) p P := by
  refine MemLp.of_bound (aemeasurable_truncAbs hZ x).aestronglyMeasurable (max x 0)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, truncAbs_apply, Set.indicator_apply]; split_ifs with h
  · exact (mem_ofPred_eq ▸ h).trans (le_max_left x 0)
  · simp

end TruncAbs

/-! ### 2. Tail-Balance Characterization, Absolute Moments, and Witnesses -/

section TailBalanceAndMoments
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The absolute tail function $z \mapsto P(|Z| > z)$ is Borel measurable because it is antitone. -/
theorem measurable_measureReal_abs_gt (Z : Ω → ℝ) (P : Measure Ω) :
    Measurable fun z : ℝ ↦ P.real {ω | z < |Z ω|} :=
  (Antitone.measurable fun _ _ h ↦ measure_mono fun _ hω ↦ h.trans_lt hω).ennreal_toReal

private lemma measureReal_abs_gt_eq_add [IsFiniteMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    {z : ℝ} (hz : 0 ≤ z) :
    P.real {ω | z < |Z ω|} = P.real {ω | z < Z ω} + P.real {ω | Z ω < -z} := by
  have hset : {ω | z < |Z ω|} = {ω | z < Z ω} ∪ {ω | Z ω < -z} := by
    ext ω; simp only [mem_ofPred_eq, mem_union, lt_abs, lt_neg]
  exact hset ▸ measureReal_union₀ (hZ.nullMeasurable measurableSet_Iio)
    (disjoint_left.mpr (fun _ (h1 : z < _) (h2 : _ < -z) ↦ by linarith)).aedisjoint

private lemma tail_balance_of_hasTailBalancedRegularVariation [IsFiniteMeasure P]
    {Z : Ω → ℝ} (hZ : AEMeasurable Z P) {α p : ℝ} {L : ℝ → ℝ}
    (h : HasTailBalancedRegularVariation Z P α p L) :
    0 < α ∧ p ∈ Set.Icc 0 1 ∧
      Asymptotics.IsRegularlyVarying (fun z ↦ P.real {ω | z < |Z ω|}) (-α) ∧
      Tendsto (fun z ↦ P.real {ω | z < Z ω} / P.real {ω | z < |Z ω|}) atTop (𝓝 p) ∧
      Tendsto (fun z ↦ P.real {ω | Z ω < -z} / P.real {ω | z < |Z ω|}) atTop (𝓝 (1 - p)) := by
  rcases h with ⟨hα, hp, hL, _, hpos, hneg⟩
  have hsum : Tendsto (fun z ↦ P.real {ω | z < |Z ω|} / (z ^ (-α) * L z)) atTop (𝓝 1) := by
    have hadd := hpos.add hneg; rw [add_sub_cancel] at hadd
    refine hadd.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun z hz ↦ ?_)
    change P.real {ω | z < Z ω} / (z ^ (-α) * L z) +
        P.real {ω | Z ω < -z} / (z ^ (-α) * L z) = P.real {ω | z < |Z ω|} / (z ^ (-α) * L z)
    rw [← add_div, measureReal_abs_gt_eq_add hZ hz]
  have hrv_base := hL.rpow_mul (-α)
  refine ⟨hα, hp, hrv_base.of_isEquivalent (Asymptotics.isEquivalent_of_tendsto_one hsum), ?_, ?_⟩
  · have hquot := hpos.div hsum one_ne_zero; rw [div_one] at hquot
    exact hquot.congr' (hrv_base.eventually_ne_zero.mono fun z hb ↦
      div_div_div_cancel_right₀ hb (P.real {ω | z < Z ω}) (P.real {ω | z < |Z ω|}))
  · have hquot := hneg.div hsum one_ne_zero; rw [div_one] at hquot
    exact hquot.congr' (hrv_base.eventually_ne_zero.mono fun z hb ↦
      div_div_div_cancel_right₀ hb (P.real {ω | Z ω < -z}) (P.real {ω | z < |Z ω|}))

/-- Equivalence between `IsRegularlyVaryingRV Z P α`, regular variation of $z \mapsto P(|Z| > z)$
of index $-\alpha$ ($\alpha > 0$), and asymptotic tail balance. -/
theorem isRegularlyVaryingRV_iff_tail_balance [IsFiniteMeasure P] {Z : Ω → ℝ}
    (hZ : AEMeasurable Z P) {α : ℝ} :
    IsRegularlyVaryingRV Z P α ↔
      0 < α ∧ Asymptotics.IsRegularlyVarying (fun z ↦ P.real {ω | z < |Z ω|}) (-α) ∧
        ∃ p ∈ Set.Icc 0 1,
          Tendsto (fun z ↦ P.real {ω | z < Z ω} / P.real {ω | z < |Z ω|}) atTop (𝓝 p) := by
  constructor
  · rintro ⟨p, L, h⟩
    obtain ⟨hα, hp, hrv, hpos, _⟩ := tail_balance_of_hasTailBalancedRegularVariation hZ h
    exact ⟨hα, hrv, p, hp, hpos⟩
  · rintro ⟨hα, hrv, p, hp, hbal⟩
    let L : ℝ → ℝ := fun z ↦ z ^ α * P.real {ω | z < |Z ω|}
    have hL : Asymptotics.IsSlowlyVarying L := by
      simpa only [L, neg_neg] using
        Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hrv
    have hident : ∀ z > 0, z ^ (-α) * L z = P.real {ω | z < |Z ω|} := fun z hz ↦ by
      dsimp only [L]; rw [← mul_assoc, ← Real.rpow_add hz, neg_add_cancel, Real.rpow_zero, one_mul]
    refine ⟨p, L, hα, hp, hL, (measurable_id.pow_const α).mul (measurable_measureReal_abs_gt Z P),
      hbal.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun z hz ↦ by
        change P.real {ω | z < Z ω} / P.real {ω | z < |Z ω|} = _ / (z ^ (-α) * L z)
        rw [hident z hz]), (tendsto_const_nhds.sub hbal).congr' ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ), hrv.eventually_ne_zero] with z hz htail
    have hsplit := measureReal_abs_gt_eq_add hZ hz.le
    change 1 - P.real {ω | z < Z ω} / P.real {ω | z < |Z ω|} = _ / (z ^ (-α) * L z)
    rw [hident z hz, show P.real {ω | Z ω < -z} =
      P.real {ω | z < |Z ω|} - P.real {ω | z < Z ω} by linarith, sub_div, div_self htail]

/-- A random variable satisfying `HasRegularlyVaryingTail Z P α pPos pNeg` satisfies
`HasTailBalancedRegularVariation Z P α pPos` with slowly varying factor
$L(z) = z^\alpha \mathbb{P}(|Z| > z)$. -/
theorem HasRegularlyVaryingTail.hasTailBalancedRegularVariation {Z : Ω → ℝ} {P : Measure Ω}
    {α pPos pNeg : ℝ} (h : HasRegularlyVaryingTail Z P α pPos pNeg) :
    HasTailBalancedRegularVariation Z P α pPos
      (fun z ↦ z ^ α * P.real {ω | z < |Z ω|}) := by
  refine ⟨h.alpha_pos, ⟨h.pPos_nonneg, by linarith [h.pNeg_nonneg, h.pPos_add_pNeg]⟩,
    h.isSlowlyVarying_rpow_mul, (measurable_id.pow_const α).mul (measurable_measureReal_abs_gt Z P),
    ?_, ?_⟩
  · refine h.tendsto_Ioi_div_abs.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun z hz ↦ ?_)
    dsimp only
    rw [← mul_assoc, ← Real.rpow_add hz, neg_add_cancel, Real.rpow_zero, one_mul]
  · rw [show 1 - pPos = pNeg by linarith [h.pPos_add_pNeg]]
    refine h.tendsto_Iio_div_abs.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun z hz ↦ ?_)
    dsimp only
    rw [← mul_assoc, ← Real.rpow_add hz, neg_add_cancel, Real.rpow_zero, one_mul]

/-- Every random variable with `HasRegularlyVaryingTail Z P α pPos pNeg` satisfies
`IsRegularlyVaryingRV Z P α`. -/
theorem HasRegularlyVaryingTail.isRegularlyVaryingRV {Z : Ω → ℝ} {P : Measure Ω}
    {α pPos pNeg : ℝ} (h : HasRegularlyVaryingTail Z P α pPos pNeg) :
    IsRegularlyVaryingRV Z P α :=
  ⟨pPos, _, h.hasTailBalancedRegularVariation⟩

/-- On a probability space, an a.e. measurable random variable satisfying
`HasTailBalancedRegularVariation Z P α p L` satisfies `HasRegularlyVaryingTail Z P α p (1 - p)`. -/
theorem HasTailBalancedRegularVariation.hasRegularlyVaryingTail [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : AEMeasurable Z P) {α p : ℝ} {L : ℝ → ℝ}
    (h : HasTailBalancedRegularVariation Z P α p L) :
    HasRegularlyVaryingTail Z P α p (1 - p) := by
  obtain ⟨hα, hp, hrv, hpos, hneg⟩ := tail_balance_of_hasTailBalancedRegularVariation hZ h
  exact hasRegularlyVaryingTail_iff_measureReal.mpr
    ⟨hZ, inferInstance, hα, hp.1, sub_nonneg.mpr hp.2, add_sub_cancel p 1, hrv, hpos, hneg⟩

/-- On a probability space, existence of a slowly varying factor `L` witnessing
`HasTailBalancedRegularVariation Z P α p L` is equivalent to
`HasRegularlyVaryingTail Z P α p (1 - p)`. -/
theorem hasTailBalancedRegularVariation_iff_hasRegularlyVaryingTail [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : AEMeasurable Z P) {α p : ℝ} :
    (∃ L, HasTailBalancedRegularVariation Z P α p L) ↔
      HasRegularlyVaryingTail Z P α p (1 - p) :=
  ⟨fun ⟨_, h⟩ ↦ h.hasRegularlyVaryingTail hZ, fun h ↦ ⟨_, h.hasTailBalancedRegularVariation⟩⟩

/-- On a probability space, `IsRegularlyVaryingRV Z P α` holds for an a.e. measurable random
variable iff `HasRegularlyVaryingTail Z P α pPos pNeg` holds for some `(pPos, pNeg)`. -/
theorem isRegularlyVaryingRV_iff_exists_hasRegularlyVaryingTail [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : AEMeasurable Z P) {α : ℝ} :
    IsRegularlyVaryingRV Z P α ↔ ∃ pPos pNeg, HasRegularlyVaryingTail Z P α pPos pNeg :=
  ⟨fun ⟨p, _, h⟩ ↦ ⟨p, 1 - p, h.hasRegularlyVaryingTail hZ⟩,
    fun ⟨_, _, h⟩ ↦ h.isRegularlyVaryingRV⟩

/-- A regularly varying random variable has strictly positive index $\alpha > 0$. -/
theorem IsRegularlyVaryingRV.pos {Z : Ω → ℝ} {P : Measure Ω} {α : ℝ}
    (h : IsRegularlyVaryingRV Z P α) : 0 < α := by rcases h with ⟨_, _, hα, _⟩; exact hα

/-- Under `IsRegularlyVaryingRV Z P α`, $z \mapsto P(|Z| > z)$ is regularly varying of index
$-\alpha$. -/
theorem IsRegularlyVaryingRV.isRegularlyVarying_tail [IsFiniteMeasure P] {Z : Ω → ℝ} {α : ℝ}
    (h : IsRegularlyVaryingRV Z P α) (hZ : AEMeasurable Z P) :
    Asymptotics.IsRegularlyVarying (fun z ↦ P.real {ω | z < |Z ω|}) (-α) :=
  ((isRegularlyVaryingRV_iff_tail_balance hZ).mp h).2.1

/-- Every `HasRegularlyVaryingTail Z P α pPos pNeg` satisfies `HasDominatedRegularlyVaryingTail`
with its own two-sided tail $z \mapsto P(|Z| > z)$. -/
theorem HasRegularlyVaryingTail.hasDominatedRegularlyVaryingTail {Z : Ω → ℝ} {P : Measure Ω}
    {α pPos pNeg : ℝ} (h : HasRegularlyVaryingTail Z P α pPos pNeg) :
    HasDominatedRegularlyVaryingTail Z P (fun z ↦ P.real {ω | z < |Z ω|}) α :=
  ⟨h.alpha_pos, h.isRegularlyVarying_abs, measurable_measureReal_abs_gt Z P,
    Eventually.of_forall fun _ ↦ le_rfl⟩

/-- Every `IsRegularlyVaryingRV Z P α` satisfies `HasDominatedRegularlyVaryingTail` with its own
two-sided tail $z \mapsto P(|Z| > z)$. -/
theorem IsRegularlyVaryingRV.hasDominatedRegularlyVaryingTail [IsFiniteMeasure P] {Z : Ω → ℝ}
    {α : ℝ} (h : IsRegularlyVaryingRV Z P α) (hZ : AEMeasurable Z P) :
    HasDominatedRegularlyVaryingTail Z P (fun z ↦ P.real {ω | z < |Z ω|}) α :=
  ⟨h.pos, h.isRegularlyVarying_tail hZ, measurable_measureReal_abs_gt Z P,
    Eventually.of_forall fun _ ↦ le_rfl⟩

/-- **Absolute moment finiteness**: under `HasDominatedRegularlyVaryingTail Y P h α` on a finite
measure space, $|Y|^r \in L^1(P)$ for every $r \in [0, \alpha)$. -/
theorem HasDominatedRegularlyVaryingTail.integrable_abs_rpow [IsFiniteMeasure P] {Y : Ω → ℝ}
    {h : ℝ → ℝ} {α r : ℝ} (hdom : HasDominatedRegularlyVaryingTail Y P h α)
    (hY : AEMeasurable Y P) (hr0 : 0 ≤ r) (hrα : r < α) :
    Integrable (fun ω ↦ |Y ω| ^ r) P := by
  rcases hr0.eq_or_lt with rfl | hr_pos
  · simpa only [Real.rpow_zero] using integrable_const (1 : ℝ)
  · rcases hdom with ⟨_, hrv_h, hmeas_h, hdom_ev⟩
    have hcrit := TauCeti.integrable_rpow_iff_integrableAtFilter_weighted_tail
      (continuous_abs.measurable.comp_aemeasurable hY) (ae_of_all _ fun _ ↦ abs_nonneg _) hr_pos
    change Integrable (fun ω ↦ |Y ω| ^ r) P ↔ _ at hcrit; rw [hcrit]
    let L : ℝ → ℝ := fun t ↦ t ^ α * h t
    have hL : Asymptotics.IsSlowlyVarying L := by
      simpa only [L, neg_neg] using
        Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hrv_h
    obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hdom_ev
    obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp (hL.eventually_integrableOn_Ioi_rpow_mul
      ((measurable_id.pow_const α).mul hmeas_h) (by linarith : r - α - 1 < -1))
    let x₀ : ℝ := max 1 (max X₁ X₂)
    refine ⟨Ioi x₀, Ioi_mem_atTop x₀, (hX₂ x₀ ((le_max_right _ _).trans
      (le_max_right _ _))).mono' (TauCeti.measurable_weighted_tail (μ := P)
      (fun ω ↦ |Y ω|) r).aestronglyMeasurable ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := (zero_lt_one.trans_le (le_max_left _ _)).trans ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg measureReal_nonneg (Real.rpow_nonneg
      ht_pos.le _))]
    refine (mul_le_mul_of_nonneg_right (hX₁ t (((le_max_left _ _).trans (le_max_right _ _)).trans
      ht.le)) (Real.rpow_nonneg ht_pos.le _)).trans_eq ?_
    dsimp only [L]
    rw [show t ^ (r - α - 1) * (t ^ α * h t) = h t * (t ^ (r - α - 1) * t ^ α) by ring,
      ← Real.rpow_add ht_pos, show r - α - 1 + α = r - 1 by ring]

/-- First-moment finiteness $Y \in L^1(P)$ when $\alpha > 1$ under
`HasDominatedRegularlyVaryingTail`. -/
theorem HasDominatedRegularlyVaryingTail.integrable [IsFiniteMeasure P] {Y : Ω → ℝ}
    {h : ℝ → ℝ} {α : ℝ} (hdom : HasDominatedRegularlyVaryingTail Y P h α)
    (hY : AEMeasurable Y P) (hα : 1 < α) : Integrable Y P := by
  simpa only [Real.rpow_one, ← integrable_norm_iff hY.aestronglyMeasurable, Real.norm_eq_abs] using
    hdom.integrable_abs_rpow hY zero_le_one hα

/-- Second-moment finiteness $Y \in \mathcal{L}^2(P)$ when $\alpha > 2$ under
`HasDominatedRegularlyVaryingTail`. -/
theorem HasDominatedRegularlyVaryingTail.memLp_two [IsFiniteMeasure P] {Y : Ω → ℝ}
    {h : ℝ → ℝ} {α : ℝ} (hdom : HasDominatedRegularlyVaryingTail Y P h α)
    (hY : AEMeasurable Y P) (hα : 2 < α) : MemLp Y 2 P := by
  rw [memLp_two_iff_integrable_sq hY.aestronglyMeasurable]
  simpa only [Real.rpow_two, sq_abs] using hdom.integrable_abs_rpow hY two_pos.le hα

/-- Absolute moment finiteness $|Z|^r \in L^1(P)$ for $0 \le r < \alpha$ under
`HasRegularlyVaryingTail`. -/
theorem HasRegularlyVaryingTail.integrable_abs_rpow {Z : Ω → ℝ} {P : Measure Ω}
    {α pPos pNeg r : ℝ} (h : HasRegularlyVaryingTail Z P α pPos pNeg)
    (hr0 : 0 ≤ r) (hrα : r < α) :
    Integrable (fun ω ↦ |Z ω| ^ r) P :=
  let _ := h.isProbabilityMeasure
  h.hasDominatedRegularlyVaryingTail.integrable_abs_rpow h.aemeasurable hr0 hrα

/-- First-moment finiteness $Z \in L^1(P)$ when $\alpha > 1$ under `HasRegularlyVaryingTail`. -/
theorem HasRegularlyVaryingTail.integrable {Z : Ω → ℝ} {P : Measure Ω}
    {α pPos pNeg : ℝ} (h : HasRegularlyVaryingTail Z P α pPos pNeg) (hα : 1 < α) :
    Integrable Z P :=
  let _ := h.isProbabilityMeasure
  h.hasDominatedRegularlyVaryingTail.integrable h.aemeasurable hα

/-- Second-moment finiteness $Z \in \mathcal{L}^2(P)$ when $\alpha > 2$ under
`HasRegularlyVaryingTail`. -/
theorem HasRegularlyVaryingTail.memLp_two {Z : Ω → ℝ} {P : Measure Ω}
    {α pPos pNeg : ℝ} (h : HasRegularlyVaryingTail Z P α pPos pNeg) (hα : 2 < α) :
    MemLp Z 2 P :=
  let _ := h.isProbabilityMeasure
  h.hasDominatedRegularlyVaryingTail.memLp_two h.aemeasurable hα

/-- Absolute moment finiteness $|Z|^r \in L^1(P)$ for $0 \le r < \alpha$ under
`IsRegularlyVaryingRV`. -/
theorem IsRegularlyVaryingRV.integrable_abs_rpow [IsFiniteMeasure P] {Z : Ω → ℝ} {α r : ℝ}
    (hrv : IsRegularlyVaryingRV Z P α) (hZ : AEMeasurable Z P) (hr0 : 0 ≤ r) (hrα : r < α) :
    Integrable (fun ω ↦ |Z ω| ^ r) P :=
  (hrv.hasDominatedRegularlyVaryingTail hZ).integrable_abs_rpow hZ hr0 hrα

/-- First-moment finiteness $Z \in L^1(P)$ when $\alpha > 1$ under `IsRegularlyVaryingRV`. -/
theorem IsRegularlyVaryingRV.integrable [IsFiniteMeasure P] {Z : Ω → ℝ} {α : ℝ}
    (hrv : IsRegularlyVaryingRV Z P α) (hZ : AEMeasurable Z P) (hα : 1 < α) : Integrable Z P :=
  (hrv.hasDominatedRegularlyVaryingTail hZ).integrable hZ hα

/-- Second-moment finiteness $Z \in \mathcal{L}^2(P)$ when $\alpha > 2$ under
`IsRegularlyVaryingRV`. -/
theorem IsRegularlyVaryingRV.memLp_two [IsFiniteMeasure P] {Z : Ω → ℝ} {α : ℝ}
    (hrv : IsRegularlyVaryingRV Z P α) (hZ : AEMeasurable Z P) (hα : 2 < α) : MemLp Z 2 P :=
  (hrv.hasDominatedRegularlyVaryingTail hZ).memLp_two hZ hα

/-- Under `paretoMeasure 1 α` ($\alpha > 0$), `id` satisfies `HasRegularlyVaryingTail` with
balance `(1, 0)`. -/
theorem hasRegularlyVaryingTail_id_paretoMeasure {α : ℝ} (hα : 0 < α) :
    HasRegularlyVaryingTail id (paretoMeasure 1 α) α 1 0 :=
  ⟨measurable_id.aemeasurable,
    by simpa only [Measure.map_id] using hasRegularlyVaryingTail_paretoMeasure zero_lt_one hα⟩

/-- Under `paretoMeasure 1 α` ($\alpha > 0$), `id` satisfies `HasTailBalancedRegularVariation` with
$p = 1$ and $L \equiv 1$. -/
theorem hasTailBalancedRegularVariation_id_paretoMeasure {α : ℝ} (hα : 0 < α) :
    HasTailBalancedRegularVariation id (paretoMeasure 1 α) α 1 (fun _ ↦ 1) := by
  let _ := isProbabilityMeasure_paretoMeasure zero_lt_one hα
  refine ⟨hα, ⟨zero_le_one, le_rfl⟩, Asymptotics.isSlowlyVarying_const zero_lt_one,
    measurable_const, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun z hz ↦ ?_)
    have hz_pos : 0 < z := zero_lt_one.trans_le hz
    have hcdf := TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hα z
    rw [ite_eq_right (not_lt.mpr hz), cdf_eq_real] at hcdf
    have hcompl : (paretoMeasure 1 α).real {x : ℝ | z < id x} =
        1 - (paretoMeasure 1 α).real (Iic z) := by
      rw [show {x : ℝ | z < id x} = (Iic z)ᶜ by ext x; simp,
        measureReal_compl measurableSet_Iic, probReal_univ]
    change 1 = (paretoMeasure 1 α).real {x : ℝ | z < id x} / (z ^ (-α) * 1)
    rw [hcompl, hcdf, sub_sub_cancel, one_div, Real.inv_rpow hz_pos.le, ← Real.rpow_neg hz_pos.le,
      mul_one, div_self (Real.rpow_pos_of_pos hz_pos (-α)).ne']
  · rw [sub_self]
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun z hz ↦ ?_)
    have hle : (paretoMeasure 1 α).real {x : ℝ | id x < -z} ≤
        (paretoMeasure 1 α).real (Iic (-z)) := measureReal_mono fun _ (hx : _ < -z) ↦ hx.le
    have hcdf := TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hα (-z)
    rw [ite_eq_left (by linarith : -z < 1), cdf_eq_real] at hcdf
    change 0 = (paretoMeasure 1 α).real {x : ℝ | id x < -z} / (z ^ (-α) * 1)
    rw [le_antisymm (hle.trans_eq hcdf) measureReal_nonneg, zero_div]

/-- For every $\alpha > 0$, `id` under `paretoMeasure 1 α` satisfies `IsRegularlyVaryingRV`. -/
theorem isRegularlyVaryingRV_id_paretoMeasure {α : ℝ} (hα : 0 < α) :
    IsRegularlyVaryingRV id (paretoMeasure 1 α) α :=
  (hasRegularlyVaryingTail_id_paretoMeasure hα).isRegularlyVaryingRV

/-- Any a.e. bounded random variable on a finite measure space is not regularly varying of any
index $\alpha \in \mathbb{R}$. -/
theorem not_isRegularlyVaryingRV_of_ae_abs_le [IsFiniteMeasure P] {Z : Ω → ℝ}
    (hZ : AEMeasurable Z P) {M : ℝ} (hbdd : ∀ᵐ ω ∂P, |Z ω| ≤ M) (α : ℝ) :
    ¬ IsRegularlyVaryingRV Z P α := by
  intro hrv
  obtain ⟨z, _, hz_pos⟩ :=
    ((eventually_gt_atTop M).and (hrv.isRegularlyVarying_tail hZ).eventually_pos).exists
  have hnull : P {ω | z < |Z ω|} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]; filter_upwards [hbdd] with _ hω (hlt : z < _); linarith
  rw [measureReal_def, hnull, ENNReal.toReal_zero] at hz_pos; exact lt_irrefl 0 hz_pos

/-- Non-vacuity witness for `HasTailBalancedRegularVariation`. -/
theorem exists_hasTailBalancedRegularVariation :
    ∃ (Z : ℝ → ℝ) (P : Measure ℝ) (α p : ℝ) (L : ℝ → ℝ),
      IsProbabilityMeasure P ∧ HasTailBalancedRegularVariation Z P α p L :=
  ⟨id, paretoMeasure 1 2, 2, 1, fun _ ↦ 1, isProbabilityMeasure_paretoMeasure zero_lt_one two_pos,
    hasTailBalancedRegularVariation_id_paretoMeasure two_pos⟩

/-- Non-tautology witness for `HasTailBalancedRegularVariation`. -/
theorem exists_not_hasTailBalancedRegularVariation :
    ∃ (Z : ℝ → ℝ) (P : Measure ℝ), IsProbabilityMeasure P ∧
      ∀ α p L, ¬ HasTailBalancedRegularVariation Z P α p L := by
  let _ := isProbabilityMeasure_paretoMeasure zero_lt_one two_pos
  exact ⟨fun _ ↦ 0, paretoMeasure 1 2, inferInstance, fun α p L h ↦
    not_isRegularlyVaryingRV_of_ae_abs_le aemeasurable_const
      (M := 0) (Eventually.of_forall fun _ ↦ by simp) α ⟨p, L, h⟩⟩

/-- Non-vacuity witness for `IsRegularlyVaryingRV`. -/
theorem exists_isRegularlyVaryingRV {α : ℝ} (hα : 0 < α) :
    ∃ (Z : ℝ → ℝ) (P : Measure ℝ), IsProbabilityMeasure P ∧ IsRegularlyVaryingRV Z P α :=
  ⟨id, paretoMeasure 1 α, isProbabilityMeasure_paretoMeasure zero_lt_one hα,
    isRegularlyVaryingRV_id_paretoMeasure hα⟩

/-- Non-tautology witness for `IsRegularlyVaryingRV` via the Rademacher law. -/
theorem exists_not_isRegularlyVaryingRV :
    ∃ (Z : ℝ → ℝ) (P : Measure ℝ), IsProbabilityMeasure P ∧
      ∀ α, ¬ IsRegularlyVaryingRV Z P α := by
  refine ⟨id, TauCeti.Probability.rademacherMeasure, inferInstance, fun α ↦
    not_isRegularlyVaryingRV_of_ae_abs_le measurable_id.aemeasurable (M := 1) ?_ α⟩
  filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (Measure.map_id (μ := TauCeti.Probability.rademacherMeasure))] with x hx
  rcases hx with rfl | rfl <;> simp

/-- Non-vacuity witness for `HasDominatedRegularlyVaryingTail`. -/
theorem exists_hasDominatedRegularlyVaryingTail {α : ℝ} (hα : 0 < α) :
    ∃ (Y : ℝ → ℝ) (P : Measure ℝ) (h : ℝ → ℝ),
      IsProbabilityMeasure P ∧ HasDominatedRegularlyVaryingTail Y P h α := by
  let _ := isProbabilityMeasure_paretoMeasure zero_lt_one hα
  exact ⟨id, paretoMeasure 1 α, _, inferInstance,
    (isRegularlyVaryingRV_id_paretoMeasure hα).hasDominatedRegularlyVaryingTail
      measurable_id.aemeasurable⟩

/-- Non-tautology witness for `HasDominatedRegularlyVaryingTail`. -/
theorem exists_not_hasDominatedRegularlyVaryingTail :
    ∃ (Y : ℝ → ℝ) (P : Measure ℝ), IsProbabilityMeasure P ∧
      ∀ h, ¬ HasDominatedRegularlyVaryingTail Y P h 2 := by
  let _ := isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one
  exact ⟨id, paretoMeasure 1 1, inferInstance, fun _ hdom ↦
    TauCeti.Probability.not_integrable_id_paretoMeasure zero_lt_one zero_lt_one le_rfl
      (hdom.integrable measurable_id.aemeasurable one_lt_two)⟩

end TailBalanceAndMoments

/-! ### 3. Karamata's Truncated Variance Theorem -/

section KaramataTruncatedVariance
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma probReal_le_one [IsProbabilityMeasure P] (s : Set Ω) : P.real s ≤ 1 :=
  (measureReal_mono (subset_univ s)).trans_eq probReal_univ

private lemma locallyIntegrableOn_Ici_of_eq {f g : ℝ → ℝ} {x₀ : ℝ}
    (h : ∀ b ≥ x₀, IntervalIntegrable f volume x₀ b) (heq : ∀ t ≥ x₀, f t = g t) :
    LocallyIntegrableOn g (Ici x₀) volume := fun y _ ↦
  ⟨Icc x₀ (max x₀ (y + 1)), mem_nhdsWithin.mpr ⟨Iio (max x₀ (y + 1)), isOpen_Iio,
    mem_Iio.mpr ((lt_add_one y).trans_le (le_max_right x₀ (y + 1))), fun _ hz ↦ ⟨hz.2, hz.1.le⟩⟩,
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (le_max_left x₀ (y + 1))).mp
      (h _ (le_max_left x₀ (y + 1)))).congr_fun (fun t ht ↦ heq t ht.1) measurableSet_Icc⟩

private lemma bddAbove_range_of_monotone {f : ℝ → ℝ} (hf : Monotone f)
    (hnot : ¬ Tendsto f atTop atTop) : BddAbove (range f) := by
  by_contra h_unbdd; apply hnot; rw [Filter.tendsto_atTop_atTop]; intro b
  rw [not_bddAbove_iff] at h_unbdd; obtain ⟨_, ⟨x, rfl⟩, hbx⟩ := h_unbdd b
  exact ⟨x, fun y hxy ↦ hbx.le.trans (hf hxy)⟩

private lemma intervalIntegrable_two_mul_tail [IsProbabilityMeasure P] (Z : Ω → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ 2 * t * P.real {ω | t < |Z ω|}) volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr <|
    (ContinuousOn.integrableOn_Icc (continuousOn_const.mul continuousOn_id)).mono'
      ((measurable_const.mul measurable_id).mul
        (measurable_measureReal_abs_gt Z P)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by
        have ht0 : 0 ≤ 2 * t := mul_nonneg two_pos.le (ha.trans ht.1)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0 measureReal_nonneg)]
        exact mul_le_of_le_one_right ht0 (probReal_le_one _))

private lemma integral_rpow_min_abs_eq [IsFiniteMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    {x p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) :
    ∫ ω, (min |Z ω| x) ^ p ∂P = ∫ t in (0 : ℝ)..x, p * t ^ (p - 1) * P.real {ω | t < |Z ω|} := by
  let k : ℝ≥0 := ⟨x, hx⟩; let f : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal |Z ω|
  have habs : AEMeasurable (fun ω ↦ |Z ω|) P := continuous_abs.measurable.comp_aemeasurable hZ
  have hmin_nn : ∀ ω, 0 ≤ min |Z ω| x := fun _ ↦ le_min (abs_nonneg _) hx
  have hint_lhs : Integrable (fun ω ↦ (min |Z ω| x) ^ p) P :=
    Integrable.of_bound ((habs.min aemeasurable_const).pow_const p).aestronglyMeasurable (x ^ p)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hmin_nn ω) p)]
        exact Real.rpow_le_rpow (hmin_nn ω) (min_le_right _ _) hp.le)
  have hint_rhs : IntegrableOn (fun t : ℝ ↦ p * t ^ (p - 1) * P.real {ω | t < |Z ω|})
      (Ioc 0 x) volume :=
    (show IntegrableOn (fun t : ℝ ↦ p * (P.real {ω | t < |Z ω|} * t ^ (p - 1))) (Ioc 0 x) volume
      from Integrable.const_mul (TauCeti.integrableOn_weighted_tail_Ioc (μ := P) (b := x)
        (fun ω ↦ |Z ω|) hp) p).congr_fun (fun _ _ ↦ by ring) measurableSet_Ioc
  have hlhs_eq : ∫⁻ ω, ENNReal.ofReal ((min |Z ω| x) ^ p) ∂P = ∫⁻ ω, min (f ω) k ^ p ∂P :=
    lintegral_congr fun ω ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (hmin_nn ω) hp.le]; congr 1; rw [ENNReal.ofReal_min]
      change min (f ω) (ENNReal.ofReal (k : ℝ)) = min (f ω) (k : ℝ≥0∞)
      rw [ENNReal.ofReal_coe_nnreal]
  have hrhs_eq : ENNReal.ofReal p * (∫⁻ t in Ioo 0 (k : ℝ), P {ω | ENNReal.ofReal t < f ω} *
      ENNReal.ofReal (t ^ (p - 1))) =
      ∫⁻ t in Ioc 0 x, ENNReal.ofReal (p * t ^ (p - 1) * P.real {ω | t < |Z ω|}) := by
    rw [show (k : ℝ) = x from rfl, restrict_Ioo_eq_restrict_Ioc,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hset : {ω | ENNReal.ofReal t < f ω} = {ω | t < |Z ω|} := by
      ext ω; exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1.le
    rw [hset, ENNReal.ofReal_mul (mul_nonneg hp.le (Real.rpow_nonneg ht.1.le _)),
      ENNReal.ofReal_mul hp.le, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]; ring
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω ↦
      Real.rpow_nonneg (hmin_nn ω) p) hint_lhs.aestronglyMeasurable,
    intervalIntegral.integral_of_le hx, integral_eq_lintegral_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ mul_nonneg (mul_nonneg hp.le
        (Real.rpow_nonneg ht.1.le _)) measureReal_nonneg) hint_rhs.aestronglyMeasurable]
  exact (ENNReal.toReal_eq_toReal_iff' hint_lhs.lintegral_lt_top.ne
    hint_rhs.lintegral_lt_top.ne).mpr (hlhs_eq.trans
      ((P.lintegral_min_rpow_eq (ENNReal.measurable_ofReal.comp_aemeasurable habs) k hp).trans
        hrhs_eq))

/-- Layer-cake identity for the truncated second moment ($x \ge 0$):
$\int (Z_x^*)^2\,\mathrm{d}P = \int_0^x 2 t P(|Z| > t)\,\mathrm{d}t - x^2 P(|Z| > x)$. -/
theorem integral_sq_truncAbs_eq [IsFiniteMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    {x : ℝ} (hx : 0 ≤ x) :
    ∫ ω, (truncAbs Z x ω) ^ 2 ∂P =
      (∫ t in (0 : ℝ)..x, 2 * t * P.real {ω | t < |Z ω|}) - x ^ 2 * P.real {ω | x < |Z ω|} := by
  have hpt : ∀ ω, (min |Z ω| x) ^ 2 =
      (truncAbs Z x ω) ^ 2 + {ω' | x < |Z ω'|}.indicator (fun _ ↦ x ^ 2) ω := fun ω ↦ by
    rw [truncAbs_apply, Set.indicator_apply, Set.indicator_apply]
    by_cases hle : |Z ω| ≤ x
    · simp [hle, not_lt.mpr hle, sq_abs]
    · have hgt := lt_of_not_ge hle; simp [hle, hgt, min_eq_right hgt.le]
  have hnull : NullMeasurableSet {ω' | x < |Z ω'|} P := hZ.norm.nullMeasurable measurableSet_Ioi
  have hsum : ∫ ω, (min |Z ω| x) ^ 2 ∂P =
      (∫ ω, (truncAbs Z x ω) ^ 2 ∂P) + x ^ 2 * P.real {ω | x < |Z ω|} := by
    rw [funext hpt, integral_add (memLp_truncAbs hZ x 2).integrable_sq
      ((integrable_const (x ^ 2)).indicator₀ hnull), integral_indicator₀ hnull, integral_const,
      smul_eq_mul, measureReal_def, Measure.restrict_apply_univ, ← measureReal_def, mul_comm]
  have hlay := integral_rpow_min_abs_eq (P := P) hZ hx two_pos
  rw [show (fun ω ↦ (min |Z ω| x) ^ (2 : ℝ)) = fun ω ↦ (min |Z ω| x) ^ 2 by
    ext; exact Real.rpow_two _, intervalIntegral.integral_congr fun t _ ↦ by
      rw [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one]] at hlay
  linarith

private lemma integral_abs_truncAbs_le [IsFiniteMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    {x : ℝ} (hx : 0 ≤ x) :
    ∫ ω, |truncAbs Z x ω| ∂P ≤ ∫ t in (0 : ℝ)..x, P.real {ω | t < |Z ω|} := by
  have habs : AEMeasurable (fun ω ↦ |Z ω|) P := continuous_abs.measurable.comp_aemeasurable hZ
  have hint2 : Integrable (fun ω ↦ (min |Z ω| x) ^ (1 : ℝ)) P := by
    simpa only [Real.rpow_one] using Integrable.of_bound
      (habs.min aemeasurable_const).aestronglyMeasurable x (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) hx)]; exact min_le_right _ _)
  refine (integral_mono (((memLp_truncAbs hZ x 1).integrable le_rfl).abs) hint2
    fun ω ↦ ?_).trans_eq
    ((integral_rpow_min_abs_eq hZ hx zero_lt_one).trans <| intervalIntegral.integral_congr
      fun _ _ ↦ by rw [sub_self, Real.rpow_zero, one_mul, one_mul])
  rw [Real.rpow_one]; exact le_min (abs_truncAbs_le_abs Z x ω) (abs_truncAbs_le Z hx ω)

/-- Under `HasDominatedRegularlyVaryingTail Y P h α` with $\alpha > 2$,
$\mathrm{Var}(Y_x^*) \le \int Y^2\,\mathrm{d}P$. -/
theorem HasDominatedRegularlyVaryingTail.variance_truncAbs_le [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {h : ℝ → ℝ} {α : ℝ} (hdom : HasDominatedRegularlyVaryingTail Y P h α)
    (hY : AEMeasurable Y P) (hα : 2 < α) (x : ℝ) :
    variance (truncAbs Y x) P ≤ ∫ ω, (Y ω) ^ 2 ∂P :=
  (variance_le_expectation_sq (aemeasurable_truncAbs hY x).aestronglyMeasurable).trans <|
    integral_mono (memLp_truncAbs hY x 2).integrable_sq (hdom.memLp_two hY hα).integrable_sq
      fun ω ↦ sq_le_sq.mpr (abs_truncAbs_le_abs Y x ω)

/-- **Karamata's truncated variance theorem ($\alpha > 2$)**: under
`HasRegularlyVaryingTail Z P α pPos pNeg` with $\alpha > 2$, $Z \in \mathcal{L}^2(P)$ and
$\mathrm{Var}(Z_x^*) \le \int Z^2\,\mathrm{d}P$ for all $x > 0$. -/
theorem HasRegularlyVaryingTail.variance_truncAbs_le_integral_sq {Z : Ω → ℝ} {P : Measure Ω}
    {α pPos pNeg : ℝ} (h : HasRegularlyVaryingTail Z P α pPos pNeg) (hα : 2 < α) :
    MemLp Z 2 P ∧ ∀ x > 0, variance (truncAbs Z x) P ≤ ∫ ω, (Z ω) ^ 2 ∂P :=
  let _ := h.isProbabilityMeasure
  ⟨h.memLp_two hα, fun x _ ↦
    h.hasDominatedRegularlyVaryingTail.variance_truncAbs_le h.aemeasurable hα x⟩

/-- **Karamata's truncated variance theorem ($\alpha > 2$)**: $Z \in \mathcal{L}^2(P)$ and
$\mathrm{Var}(Z_x^*) \le \int Z^2\,\mathrm{d}P$ for all $x > 0$. -/
theorem IsRegularlyVaryingRV.variance_truncAbs_le_integral_sq [IsProbabilityMeasure P]
    {Z : Ω → ℝ} {α : ℝ} (hrv : IsRegularlyVaryingRV Z P α) (hZ : AEMeasurable Z P)
    (hα : 2 < α) :
    MemLp Z 2 P ∧ ∀ x > 0, variance (truncAbs Z x) P ≤ ∫ ω, (Z ω) ^ 2 ∂P := by
  obtain ⟨_, _, h⟩ := (isRegularlyVaryingRV_iff_exists_hasRegularlyVaryingTail hZ).mp hrv
  exact h.variance_truncAbs_le_integral_sq hα

private lemma tendsto_integral_two_mul_tail_div {f L : ℝ → ℝ} {α x₀ : ℝ}
    (hx₀ : 0 < x₀) (hα : α < 2) (hL : Asymptotics.IsSlowlyVarying L) (hL_meas : Measurable L)
    (hL_eq : ∀ t > 0, L t = t ^ α * f t)
    (hf_int : ∀ b ≥ x₀, IntervalIntegrable (fun t ↦ 2 * t * f t) volume x₀ b) :
    Tendsto (fun x ↦ (∫ t in x₀..x, 2 * t * f t) / (x ^ (2 - α) * L x)) atTop
      (𝓝 (2 / (2 - α))) := by
  have hloc : LocallyIntegrableOn (fun t ↦ t ^ (1 - α) * L t) (Ici x₀) volume :=
    locallyIntegrableOn_Ici_of_eq (fun b hb ↦ (hf_int b hb).const_mul (2⁻¹ : ℝ)) fun t ht ↦ by
      have ht_pos : 0 < t := hx₀.trans_le ht
      rw [hL_eq t ht_pos, show 2⁻¹ * (2 * t * f t) = t * f t by ring,
        show t ^ (1 - α) * (t ^ α * f t) = (t ^ (1 - α) * t ^ α) * f t by ring,
        ← Real.rpow_add ht_pos, sub_add_cancel, Real.rpow_one]
  have h_kar := hL.isEquivalent_integral_rpow_mul hL_meas (by linarith : -1 < 1 - α) hx₀ hloc
  have h_rhs_ne : ∀ᶠ x in atTop, x ^ (1 - α + 1) * L x / (1 - α + 1) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_pos] with x hx hLx
    exact div_ne_zero (mul_pos (Real.rpow_pos_of_pos hx _) hLx).ne' (by linarith)
  have h2 := ((Asymptotics.isEquivalent_iff_tendsto_one h_rhs_ne).mp h_kar).const_mul (2 / (2 - α))
  rw [mul_one] at h2; refine h2.congr' ((eventually_ge_atTop x₀).mono fun x hx ↦ ?_)
  have h_int_eq : ∫ t in x₀..x, 2 * t * f t = 2 * ∫ t in x₀..x, t ^ (1 - α) * L t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hx] at ht; have ht_pos : 0 < t := hx₀.trans_le ht.1
    rw [hL_eq t ht_pos, show 2 * (t ^ (1 - α) * (t ^ α * f t)) = 2 * (t ^ (1 - α) * t ^ α) * f t
      by ring, ← Real.rpow_add ht_pos, sub_add_cancel, Real.rpow_one]
  simp only [Pi.div_apply]; rw [h_int_eq, show 1 - α + 1 = 2 - α by ring]
  have hden_ne : (2 : ℝ) - α ≠ 0 := by linarith
  field_simp [hden_ne]

private lemma isSlowlyVarying_integral_two_mul {f L : ℝ → ℝ} {x₀ : ℝ}
    (hx₀ : 0 < x₀) (hL : Asymptotics.IsSlowlyVarying L) (hL_meas : Measurable L)
    (hL_eq : ∀ t > 0, L t = t ^ (2 : ℝ) * f t)
    (hf_int : ∀ b ≥ x₀, IntervalIntegrable (fun t ↦ 2 * t * f t) volume x₀ b)
    (hI_top : Tendsto (fun x ↦ ∫ t in x₀..x, 2 * t * f t) atTop atTop) :
    Asymptotics.IsSlowlyVarying (fun x ↦ ∫ t in x₀..x, 2 * t * f t) ∧
      Tendsto (fun x ↦ L x / ∫ t in x₀..x, 2 * t * f t) atTop (𝓝 0) := by
  let L₂ : ℝ → ℝ := fun t ↦ 2 * L t
  have hL₂ := hL.const_mul two_pos; have hL₂_meas : Measurable L₂ := measurable_const.mul hL_meas
  have hL₂_eq : ∀ t ≥ x₀, 2 * t * f t = L₂ t / t := fun t ht ↦ by
    have ht_pos : 0 < t := hx₀.trans_le ht
    dsimp only [L₂]; rw [hL_eq t ht_pos, Real.rpow_two]; field_simp [ht_pos.ne']
  have hloc := locallyIntegrableOn_Ici_of_eq hf_int hL₂_eq
  have hI_eq : (fun x ↦ ∫ t in x₀..x, 2 * t * f t) =ᶠ[atTop] fun x ↦ ∫ t in x₀..x, L₂ t / t :=
    (eventually_ge_atTop x₀).mono fun x hx ↦ intervalIntegral.integral_congr fun t ht ↦
      hL₂_eq t ((uIcc_of_le hx ▸ ht).1)
  have hI_sv := (hL₂.isSlowlyVarying_integral_div hL₂_meas hx₀ hloc (hI_top.congr' hI_eq)).congr
    hI_eq.symm
  have hL_div := ((hL₂.tendsto_div_integral_div hL₂_meas hx₀ hloc
    (hI_top.congr' hI_eq)).const_mul (2⁻¹ : ℝ)).congr' ((eventually_ge_atTop x₀).mono fun x hx ↦ by
      have hsub : ∫ t in x₀..x, 2 * t * f t = ∫ t in x₀..x, L₂ t / t :=
        intervalIntegral.integral_congr fun t ht ↦ hL₂_eq t ((uIcc_of_le hx ▸ ht).1)
      change (2 : ℝ)⁻¹ * (L₂ x / ∫ t in x₀..x, L₂ t / t) = L x / ∫ t in x₀..x, 2 * t * f t
      rw [← hsub]; dsimp only [L₂]; ring)
  rw [mul_zero] at hL_div; exact ⟨hI_sv, hL_div⟩

private lemma tendsto_sq_mean_truncAbs_div_zero [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : AEMeasurable Z P) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hrv_tail : Asymptotics.IsRegularlyVarying (fun z ↦ P.real {ω | z < |Z ω|}) (-α)) :
    Tendsto (fun x ↦ (∫ ω, truncAbs Z x ω ∂P) ^ 2 /
      (x ^ (2 - α) * (x ^ α * P.real {ω | x < |Z ω|}))) atTop (𝓝 0) := by
  let T : ℝ → ℝ := fun t ↦ P.real {ω | t < |Z ω|}; let L : ℝ → ℝ := fun t ↦ t ^ α * T t
  have hL : Asymptotics.IsSlowlyVarying L := by
    simpa only [L, neg_neg] using
      Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hrv_tail
  have hL_meas : Measurable L := (measurable_id.pow_const α).mul (measurable_measureReal_abs_gt Z P)
  by_cases hα1 : 1 < α
  · have hintZ : Integrable Z P := HasDominatedRegularlyVaryingTail.integrable
      ⟨hα0, hrv_tail, measurable_measureReal_abs_gt Z P, Eventually.of_forall fun _ ↦ le_rfl⟩ hZ hα1
    refine squeeze_zero' ?_ ?_ ((tendsto_const_nhds (x := (∫ ω, |Z ω| ∂P) ^ 2)).div_atTop
      (hL.tendsto_rpow_mul_atTop hL_meas (by linarith : 0 < 2 - α)))
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_pos] with x hx hLx
      exact div_nonneg (sq_nonneg _) (mul_pos (Real.rpow_pos_of_pos hx _) hLx).le
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_pos] with x hx hLx
      have h1 : |∫ ω, truncAbs Z x ω ∂P| ≤ ∫ ω, |truncAbs Z x ω| ∂P := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (truncAbs Z x)
      have habs := h1.trans (integral_mono (((memLp_truncAbs hZ x 1).integrable le_rfl).abs)
        hintZ.abs (abs_truncAbs_le_abs Z x))
      exact div_le_div_of_nonneg_right (sq_le_sq.mpr
        (by rw [abs_of_nonneg ((abs_nonneg _).trans habs)]; exact habs))
        (mul_pos (Real.rpow_pos_of_pos hx _) hLx).le
  · have hα_le_one : α ≤ 1 := not_lt.mp hα1
    let δ : ℝ := α / 4; have hδ : 0 < δ := by positivity
    obtain ⟨X₀, _, hpos_L, hpot_L⟩ := hL.exists_potter_bound hL_meas one_lt_two hδ
    let T₀ : ℝ := max 1 X₀; have hT₀_pos : 0 < T₀ := zero_lt_one.trans_le (le_max_left _ _)
    let C : ℝ := 1 + 2 * T₀ ^ (-δ) / δ
    have h_grow := hL.tendsto_rpow_mul_atTop hL_meas (by dsimp only [δ]; linarith : 0 < 1 - α + δ)
    refine squeeze_zero' ?_ ?_ (by simpa only [mul_zero] using
      (hL.tendsto_rpow_neg_mul_nhds_zero hL_meas (half_pos hα0)).const_mul (C ^ 2))
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_pos] with x hx hLx
      exact div_nonneg (sq_nonneg _) (mul_pos (Real.rpow_pos_of_pos hx _) hLx).le
    · filter_upwards [eventually_ge_atTop T₀, h_grow.eventually_ge_atTop T₀] with x hx hgrow_x
      have hx_pos : 0 < x := hT₀_pos.trans_le hx
      have hLx_pos : 0 < L x := hpos_L x ((le_max_right _ _).trans hx)
      have hint_T : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable T volume a b := fun a b _ hab ↦
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr <|
          (integrableOn_const (C := 1) (hs := measure_Ioc_lt_top.ne)).mono'
            (measurable_measureReal_abs_gt Z P).aestronglyMeasurable
            ((ae_restrict_mem measurableSet_Ioc).mono fun _ _ ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact probReal_le_one _)
      have hhead : ∫ t in (0 : ℝ)..T₀, T t ≤ T₀ :=
        (intervalIntegral.integral_mono_on hT₀_pos.le (hint_T 0 T₀ le_rfl hT₀_pos.le)
          intervalIntegrable_const fun _ _ ↦ probReal_le_one _).trans_eq (by simp)
      have htail : ∫ t in T₀..x, T t ≤ (2 * T₀ ^ (-δ) / δ) * (x ^ (1 - α + δ) * L x) := by
        have hpt : ∀ t ∈ Icc T₀ x, T t ≤ (2 * x ^ (1 - α + δ) * L x) * t ^ (-1 - δ) :=
          fun t ht ↦ by
            have ht_pos : 0 < t := hT₀_pos.trans_le ht.1
            have ht_X₀ : X₀ ≤ t := (le_max_right _ _).trans ht.1
            have htx_pos : 0 < t / x := div_pos ht_pos hx_pos
            have htx_le : t / x ≤ 1 := (div_le_one hx_pos).mpr ht.2
            have hpot := hpot_L x ((le_max_right _ _).trans hx) t ht_X₀
            rw [Asymptotics.max_rpow_eq_of_le_one htx_pos htx_le hδ] at hpot
            have hLt : L t ≤ 2 * (t / x) ^ (-δ) * L x :=
              ((div_le_iff₀ hLx_pos).mp hpot).trans_eq (by ring)
            have hrpow_div : ∀ a : ℝ, (t / x) ^ (-a) = x ^ a * t ^ (-a) := fun a ↦ by
              rw [Real.rpow_neg htx_pos.le, ← Real.inv_rpow htx_pos.le, inv_div,
                Real.div_rpow hx_pos.le ht_pos.le, div_eq_mul_inv, ← Real.rpow_neg ht_pos.le]
            have hTt_eq : T t = x ^ (-α) * (t / x) ^ (-α) * L t := by
              rw [hrpow_div α]; dsimp only [L]
              have hcan : x ^ (-α) * (x ^ α * t ^ (-α)) * (t ^ α * T t) =
                  (x ^ (-α) * x ^ α) * (t ^ (-α) * t ^ α) * T t := by ring
              rw [hcan, ← Real.rpow_add hx_pos, ← Real.rpow_add ht_pos]
              simp only [neg_add_cancel, Real.rpow_zero, one_mul]
            calc T t = x ^ (-α) * (t / x) ^ (-α) * L t := hTt_eq
              _ ≤ x ^ (-α) * (t / x) ^ (-1 : ℝ) * (2 * (t / x) ^ (-δ) * L x) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge htx_pos
                    htx_le (by linarith)) (Real.rpow_nonneg hx_pos.le _)) hLt (hpos_L t ht_X₀).le
                    (mul_nonneg (Real.rpow_nonneg hx_pos.le _) (Real.rpow_nonneg htx_pos.le _))
              _ = (2 * x ^ (1 - α + δ) * L x) * t ^ (-1 - δ) := by
                  rw [hrpow_div 1, hrpow_div δ, Real.rpow_one]
                  have hx_comb : x ^ (-α) * x * x ^ δ = x ^ (1 - α + δ) := by
                    rw [show x ^ (-α) * x * x ^ δ = x ^ (-α) * x ^ (1 : ℝ) * x ^ δ by
                      rw [Real.rpow_one], ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
                    congr 1; ring
                  calc x ^ (-α) * (x * t ^ (-1 : ℝ)) * (2 * (x ^ δ * t ^ (-δ)) * L x)
                      = 2 * (x ^ (-α) * x * x ^ δ) * L x * (t ^ (-1 : ℝ) * t ^ (-δ)) := by ring
                    _ = _ := by rw [hx_comb, ← Real.rpow_add ht_pos]; rfl
        have hint_pow : IntervalIntegrable (fun t : ℝ ↦ t ^ (-1 - δ)) volume T₀ x :=
          ContinuousOn.intervalIntegrable_of_Icc hx
            (ContinuousOn.rpow_const (fun _ _ ↦ continuousAt_id.continuousWithinAt)
              fun t ht ↦ Or.inl (hT₀_pos.trans_le ht.1).ne')
        have hmono := intervalIntegral.integral_mono_on hx (hint_T T₀ x hT₀_pos.le hx)
          (hint_pow.const_mul _) hpt
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith, fun h0 ↦ by
          rw [uIcc_of_le hx] at h0; exact (hT₀_pos.trans_le h0.1).ne' rfl⟩)] at hmono
        have hrpow_eval : (x ^ (-1 - δ + 1) - T₀ ^ (-1 - δ + 1)) / (-1 - δ + 1) ≤
            T₀ ^ (-δ) / δ := by
          rw [show -1 - δ + 1 = -δ by ring, div_neg, ← neg_div, neg_sub]
          exact div_le_div_of_nonneg_right
            (sub_le_self _ (Real.rpow_pos_of_pos hx_pos _).le) hδ.le
        exact hmono.trans <| (mul_le_mul_of_nonneg_left hrpow_eval (mul_nonneg (mul_nonneg
          two_pos.le (Real.rpow_nonneg hx_pos.le _)) hLx_pos.le)).trans_eq (by ring)
      have h1 : |∫ ω, truncAbs Z x ω ∂P| ≤ ∫ ω, |truncAbs Z x ω| ∂P := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (truncAbs Z x)
      have habs_mean : |∫ ω, truncAbs Z x ω ∂P| ≤ C * (x ^ (1 - α + δ) * L x) := by
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hint_T 0 T₀ le_rfl hT₀_pos.le) (hint_T T₀ x hT₀_pos.le hx)
        have hle := h1.trans (integral_abs_truncAbs_le hZ hx_pos.le)
        dsimp only [C]; linarith [hhead.trans hgrow_x]
      refine (div_le_div_of_nonneg_right
        (sq_le_sq.mpr (by rw [abs_of_nonneg ((abs_nonneg _).trans habs_mean)]; exact habs_mean))
        (mul_pos (Real.rpow_pos_of_pos hx_pos _) hLx_pos).le).trans_eq ?_
      have hpow2 : (x ^ (1 - α + δ)) ^ 2 = x ^ (2 - 2 * α + 2 * δ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx_pos.le]; congr 1; push_cast; ring
      have hdiv_pow : x ^ (2 - 2 * α + 2 * δ) / x ^ (2 - α) = x ^ (-(α / 2)) := by
        rw [← Real.rpow_sub hx_pos]; congr 1; dsimp only [δ]; ring
      calc (C * (x ^ (1 - α + δ) * L x)) ^ 2 / (x ^ (2 - α) * L x)
          = C ^ 2 * ((x ^ (1 - α + δ)) ^ 2 / x ^ (2 - α)) * (L x * (L x / L x)) := by ring
        _ = C ^ 2 * (x ^ (-(α / 2)) * L x) := by
            rw [hpow2, hdiv_pow, div_self hLx_pos.ne', mul_one, mul_assoc]

/-- **Karamata's truncated variance theorem ($0 < \alpha \le 2$)**: under
`HasRegularlyVaryingTail Z P α pPos pNeg` with $0 < \alpha \le 2$,
$x \mapsto \mathrm{Var}(Z_x^*)$ is regularly varying of index $2 - \alpha$ at $+\infty$. -/
theorem HasRegularlyVaryingTail.isRegularlyVarying_variance_truncAbs {Z : Ω → ℝ} {P : Measure Ω}
    {α pPos pNeg : ℝ} (h : HasRegularlyVaryingTail Z P α pPos pNeg) (hα2 : α ≤ 2) :
    Asymptotics.IsRegularlyVarying (fun x ↦ variance (truncAbs Z x) P) (2 - α) := by
  have _hprob := h.isProbabilityMeasure
  have hZ := h.aemeasurable
  have hα0 : 0 < α := h.alpha_pos; let T : ℝ → ℝ := fun t ↦ P.real {ω | t < |Z ω|}
  have hrv_T := h.isRegularlyVarying_abs; let L : ℝ → ℝ := fun t ↦ t ^ α * T t
  have hL : Asymptotics.IsSlowlyVarying L := h.isSlowlyVarying_rpow_mul
  have hL_meas : Measurable L := (measurable_id.pow_const α).mul (measurable_measureReal_abs_gt Z P)
  rcases hα2.lt_or_eq with hα_lt | rfl
  · have h_int_lim := tendsto_integral_two_mul_tail_div zero_lt_one hα_lt hL hL_meas
      (fun _ _ ↦ rfl) (fun b hb ↦ intervalIntegrable_two_mul_tail (P := P) Z zero_le_one hb)
    let C₀ : ℝ := ∫ t in (0 : ℝ)..1, 2 * t * T t
    have h_var_lim : Tendsto (fun x ↦ variance (truncAbs Z x) P / (x ^ (2 - α) * L x))
        atTop (𝓝 (α / (2 - α))) := by
      have hcomb := (((tendsto_const_nhds (x := C₀)).div_atTop
        (hL.tendsto_rpow_mul_atTop hL_meas (by linarith : 0 < 2 - α))).add h_int_lim |>.sub
        (tendsto_const_nhds (x := (1 : ℝ)))).sub
        (tendsto_sq_mean_truncAbs_div_zero hZ hα0 hα_lt hrv_T)
      rw [zero_add, sub_zero, show 2 / (2 - α) - 1 = α / (2 - α) by
        have : (2 : ℝ) - α ≠ 0 := by linarith
        field_simp [this]; ring] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ), hL.eventually_pos] with x hx hLx
      have hx_pos : 0 < x := zero_lt_one.trans_le hx
      have hden_ne : x ^ (2 - α) * L x ≠ 0 := (mul_pos (Real.rpow_pos_of_pos hx_pos _) hLx).ne'
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_two_mul_tail (P := P) Z le_rfl zero_le_one)
        (intervalIntegrable_two_mul_tail (P := P) Z zero_le_one hx)
      have hx2T : x ^ 2 * T x = x ^ (2 - α) * L x := by
        dsimp only [L]; rw [← Real.rpow_two, ← mul_assoc, ← Real.rpow_add hx_pos, sub_add_cancel]
      change C₀ / (x ^ (2 - α) * L x) + (∫ t in (1 : ℝ)..x, 2 * t * T t) / (x ^ (2 - α) * L x) -
          1 - (∫ ω, truncAbs Z x ω ∂P) ^ 2 / (x ^ (2 - α) * L x) =
        variance (truncAbs Z x) P / (x ^ (2 - α) * L x)
      rw [variance_eq_sub (memLp_truncAbs hZ x 2)]; simp only [Pi.pow_apply]
      rw [integral_sq_truncAbs_eq hZ hx_pos.le, ← hadj, hx2T]
      dsimp only [C₀, T]; field_simp [hden_ne]
    have hc_pos : 0 < α / (2 - α) := div_pos hα0 (by linarith)
    have h_base : Asymptotics.IsRegularlyVarying
        (fun x ↦ (α / (2 - α)) * (x ^ (2 - α) * L x)) (2 - α) := by
      simpa only [mul_left_comm (α / (2 - α)), mul_assoc] using (hL.const_mul hc_pos).rpow_mul _
    refine h_base.of_isEquivalent (Asymptotics.isEquivalent_of_tendsto_one ?_)
    have h1 := h_var_lim.div_const (α / (2 - α)); rw [div_self hc_pos.ne'] at h1
    exact h1.congr fun x ↦ by simp only [Pi.div_apply]; rw [div_div, mul_comm (x ^ (2 - α) * L x)]
  · rw [sub_self, Asymptotics.isRegularlyVarying_zero_iff]
    have hintZ : Integrable Z P := h.integrable one_lt_two
    by_cases hL2 : MemLp Z 2 P
    · have hvar_pos : 0 < variance Z P := lt_of_le_of_ne (variance_nonneg Z P) fun hzero ↦ by
        have hconst : ∀ᵐ ω ∂P, Z ω = P[Z] := ae_eq_integral_of_variance_eq_zero hL2 hzero.symm
        have hnull : P {ω | |P[Z]| < |Z ω|} = 0 := by
          rw [measure_eq_zero_iff_ae_notMem]
          filter_upwards [hconst] with _ hω (hlt : |P[Z]| < _)
          rw [hω] at hlt; exact lt_irrefl _ hlt
        have hpos := h.abs_tail_pos |P[Z]|
        rw [measureReal_def, hnull, ENNReal.toReal_zero] at hpos
        exact lt_irrefl 0 hpos
      have h_mean := tendsto_integral_filter_of_dominated_convergence (fun ω ↦ |Z ω|)
        (Eventually.of_forall fun x ↦ (aemeasurable_truncAbs hZ x).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact abs_truncAbs_le_abs Z x ω)
        hintZ.abs (Eventually.of_forall fun ω ↦ tendsto_const_nhds.congr' <|
          (eventually_ge_atTop |Z ω|).mono fun x hx ↦
            (Set.indicator_of_mem (show ω ∈ {ω' | |Z ω'| ≤ x} from hx) Z).symm)
      have h_sq := tendsto_integral_filter_of_dominated_convergence (fun ω ↦ (Z ω) ^ 2)
        (Eventually.of_forall fun x ↦
          ((aemeasurable_truncAbs hZ x).pow_const 2).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact sq_le_sq.mpr (abs_truncAbs_le_abs Z x ω))
        hL2.integrable_sq (Eventually.of_forall fun ω ↦ tendsto_const_nhds.congr' <|
          (eventually_ge_atTop |Z ω|).mono fun x hx ↦ by
            have htr : truncAbs Z x ω = Z ω :=
              Set.indicator_of_mem (show ω ∈ {ω' | |Z ω'| ≤ x} from hx) Z
            dsimp only; rw [htr])
      exact Asymptotics.IsSlowlyVarying.of_tendsto_nhds hvar_pos (by
        rw [variance_eq_sub hL2]
        exact (h_sq.sub (h_mean.pow 2)).congr fun x ↦
          (variance_eq_sub (memLp_truncAbs hZ x 2)).symm)
    · let I : ℝ → ℝ := fun x ↦ ∫ t in (1 : ℝ)..x, 2 * t * T t
      have hI_mono : MonotoneOn I (Ici 1) := fun x hx y _ hxy ↦ by
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_two_mul_tail (P := P) Z zero_le_one hx)
          (intervalIntegrable_two_mul_tail (P := P) Z (zero_le_one.trans hx) hxy)
        have hnn : 0 ≤ ∫ t in x..y, 2 * t * T t := intervalIntegral.integral_nonneg hxy fun t ht ↦
          mul_nonneg (mul_nonneg two_pos.le ((zero_le_one.trans hx).trans ht.1)) measureReal_nonneg
        dsimp only [I]; linarith
      have hI_top : Tendsto I atTop atTop := by
        rw [Filter.tendsto_atTop_atTop]; intro B; by_contra h_bdd; push Not at h_bdd
        have h_le : ∀ x ≥ 1, (∫ t in (1 : ℝ)..x, ‖2 * t * T t‖) ≤ B := fun x hx ↦ by
          obtain ⟨a, hxa, haB⟩ := h_bdd x
          have heq : ∫ t in (1 : ℝ)..x, ‖2 * t * T t‖ = I x :=
            intervalIntegral.integral_congr fun t ht ↦ by
              rw [uIcc_of_le hx] at ht
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg two_pos.le
                (zero_lt_one.trans_le ht.1).le) measureReal_nonneg)]
          exact heq.trans_le ((hI_mono hx (hx.trans hxa) hxa).trans haB.le)
        have hint_Ioi := integrableOn_Ioi_of_intervalIntegral_norm_bounded B 1 (fun x ↦ by
          change IntegrableOn (fun t ↦ 2 * t * T t) (Ioc 1 x) volume
          rcases le_total 1 x with hx | hx
          · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp
              (intervalIntegrable_two_mul_tail (P := P) Z zero_le_one hx)
          · rw [Ioc_eq_empty_of_le hx]; exact integrableOn_empty)
          tendsto_id ((eventually_ge_atTop (1 : ℝ)).mono h_le)
        have hint_wt : IntegrableAtFilter (fun t ↦ T t * t ^ ((2 : ℝ) - 1)) atTop :=
          ⟨Ioi 1, Ioi_mem_atTop 1, (show IntegrableOn (fun t ↦ 2⁻¹ * (2 * t * T t)) (Ioi 1) volume
            from Integrable.const_mul hint_Ioi (2⁻¹ : ℝ)).congr_fun
              (fun t _ ↦ by rw [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one]; ring)
              measurableSet_Ioi⟩
        have habs : AEMeasurable (fun ω ↦ |Z ω|) P := by simpa only [Real.norm_eq_abs] using hZ.norm
        have hint_sq := (TauCeti.integrable_rpow_iff_integrableAtFilter_weighted_tail
          habs (ae_of_all _ fun _ ↦ abs_nonneg _) two_pos).mpr hint_wt
        exact hL2 ((memLp_two_iff_integrable_sq hZ.aestronglyMeasurable).mpr <|
          hint_sq.congr (Eventually.of_forall fun _ ↦ by dsimp only; rw [Real.rpow_two, sq_abs]))
      obtain ⟨hI_sv, hL_div_I⟩ := isSlowlyVarying_integral_two_mul zero_lt_one hL hL_meas
        (fun _ _ ↦ rfl) (fun b hb ↦ intervalIntegrable_two_mul_tail (P := P) Z zero_le_one hb)
        hI_top
      let C₀ : ℝ := ∫ t in (0 : ℝ)..1, 2 * t * T t; let M₁ : ℝ := ∫ ω, |Z ω| ∂P
      have h_mean_div_I : Tendsto (fun x ↦ (∫ ω, truncAbs Z x ω ∂P) ^ 2 / I x) atTop (𝓝 0) := by
        refine squeeze_zero' ?_ ?_ (tendsto_const_nhds (x := M₁ ^ 2) |>.div_atTop hI_top)
        · filter_upwards [hI_top.eventually_gt_atTop 0] with _ hIx
          exact div_nonneg (sq_nonneg _) hIx.le
        · filter_upwards [hI_top.eventually_gt_atTop 0] with x hIx
          have h1 : |∫ ω, truncAbs Z x ω ∂P| ≤ ∫ ω, |truncAbs Z x ω| ∂P := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (truncAbs Z x)
          have habs := h1.trans (integral_mono (((memLp_truncAbs hZ x 1).integrable le_rfl).abs)
            hintZ.abs (abs_truncAbs_le_abs Z x))
          exact div_le_div_of_nonneg_right
            (sq_le_sq.mpr (by rw [abs_of_nonneg ((abs_nonneg _).trans habs)]; exact habs)) hIx.le
      refine hI_sv.of_isEquivalent (Asymptotics.isEquivalent_of_tendsto_one ?_)
      have hcomb := (((tendsto_const_nhds (x := C₀) |>.div_atTop hI_top).add
        (tendsto_const_nhds (x := (1 : ℝ)))).sub hL_div_I).sub h_mean_div_I
      rw [zero_add, sub_zero, sub_zero] at hcomb; refine hcomb.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ), hI_top.eventually_gt_atTop 0] with x hx hIx
      have hx_pos : 0 < x := zero_lt_one.trans_le hx
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_two_mul_tail (P := P) Z le_rfl zero_le_one)
        (intervalIntegrable_two_mul_tail (P := P) Z zero_le_one hx)
      have hC₀_eq : (∫ t in (0 : ℝ)..1, 2 * t * P.real {ω | t < |Z ω|}) = C₀ := rfl
      have hI_eq : (∫ t in (1 : ℝ)..x, 2 * t * P.real {ω | t < |Z ω|}) = I x := rfl
      change C₀ / I x + 1 - L x / I x - (∫ ω, truncAbs Z x ω ∂P) ^ 2 / I x =
        variance (truncAbs Z x) P / I x
      rw [variance_eq_sub (memLp_truncAbs hZ x 2)]; simp only [Pi.pow_apply]
      rw [integral_sq_truncAbs_eq hZ hx_pos.le, ← hadj, hC₀_eq, hI_eq,
        show x ^ 2 * P.real {ω | x < |Z ω|} = L x by dsimp only [L, T]; rw [Real.rpow_two]]
      field_simp [hIx.ne']

/-- **Karamata's truncated variance theorem ($0 < \alpha \le 2$)**: on a probability space, if $Z$
is a.e. measurable and `IsRegularlyVaryingRV Z P α` with $0 < \alpha \le 2$, then
$x \mapsto \mathrm{Var}(Z_x^*)$ is regularly varying of index $2 - \alpha$ at $+\infty$. -/
theorem IsRegularlyVaryingRV.isRegularlyVarying_variance_truncAbs [IsProbabilityMeasure P]
    {Z : Ω → ℝ} {α : ℝ} (hrv : IsRegularlyVaryingRV Z P α) (hZ : AEMeasurable Z P)
    (hα2 : α ≤ 2) :
    Asymptotics.IsRegularlyVarying (fun x ↦ variance (truncAbs Z x) P) (2 - α) := by
  obtain ⟨_, _, h⟩ := (isRegularlyVaryingRV_iff_exists_hasRegularlyVaryingTail hZ).mp hrv
  exact h.isRegularlyVarying_variance_truncAbs hα2

/-- **Upper-dominated truncated variance bound ($0 < \alpha \le 2$)**: under
`HasDominatedRegularlyVaryingTail Y P h α`, there exists Borel measurable $g$ regularly varying of
index $2 - \alpha$ such that $\mathrm{Var}(Y_x^*) \le g(x) / 2$ eventually as $x \to +\infty$. -/
theorem HasDominatedRegularlyVaryingTail.exists_variance_truncAbs_le [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {h : ℝ → ℝ} {α : ℝ} (hdom : HasDominatedRegularlyVaryingTail Y P h α)
    (hY : AEMeasurable Y P) (hα2 : α ≤ 2) :
    ∃ g : ℝ → ℝ, Measurable g ∧ Asymptotics.IsRegularlyVarying g (2 - α) ∧
      ∀ᶠ x in atTop, variance (truncAbs Y x) P ≤ g x / 2 := by
  rcases hdom with ⟨hα0, hrv_h, hmeas_h, hdom_ev⟩; let L_h : ℝ → ℝ := fun t ↦ t ^ α * h t
  have hL_h : Asymptotics.IsSlowlyVarying L_h := by
    simpa only [L_h, neg_neg] using
      Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hrv_h
  have hL_h_meas : Measurable L_h := (measurable_id.pow_const α).mul hmeas_h
  obtain ⟨T_loc, _, hloc_Lh, -⟩ :=
    hL_h.exists_isEquivalent_integral_rpow_mul hL_h_meas neg_one_lt_zero
  obtain ⟨T_pos, hT_pos⟩ := eventually_atTop.mp hrv_h.eventually_pos
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hdom_ev
  let x₀ : ℝ := max 1 (max T_loc (max T_pos X₁))
  have hx₀_pos : 0 < x₀ := zero_lt_one.trans_le (le_max_left _ _)
  have hpos_h : ∀ t ≥ x₀, 0 < h t := fun t ht ↦
    hT_pos t (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right 1 _))).trans ht)
  have hint_2th : ∀ a b, x₀ ≤ a → a ≤ b →
      IntervalIntegrable (fun t ↦ 2 * t * h t) volume a b := fun a b ha hab ↦ by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ?_
    have hint_L : IntegrableOn (fun t ↦ t ^ (0 : ℝ) * L_h t) (Icc a b) volume :=
      hloc_Lh.integrableOn_compact_subset
        (fun t ht ↦ (((le_max_left _ _).trans (le_max_right 1 _)).trans ha).trans ht.1)
        isCompact_Icc
    refine (Integrable.const_mul hint_L (2 * b)).mono'
      ((measurable_const.mul measurable_id).mul hmeas_h).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ht1 : 1 ≤ t := (le_max_left 1 _).trans (ha.trans ht.1)
    have ht_pos : 0 < t := zero_lt_one.trans_le ht1; have hht : 0 < h t := hpos_h t (ha.trans ht.1)
    have heq : 2 * t * h t = 2 * t ^ (1 - α) * L_h t := by
      dsimp only [L_h]
      rw [show 2 * t ^ (1 - α) * (t ^ α * h t) = 2 * (t ^ (1 - α) * t ^ α) * h t by ring,
        ← Real.rpow_add ht_pos, sub_add_cancel, Real.rpow_one]
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (mul_pos two_pos ht_pos) hht), Real.rpow_zero,
      one_mul, heq]
    have hexp : t ^ (1 - α) ≤ b :=
      (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)).trans <|
        (Real.rpow_one t).symm ▸ (ht.2 : t ≤ b)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp two_pos.le)
      (mul_pos (Real.rpow_pos_of_pos ht_pos α) hht).le).trans_eq (by ring)
  let C : ℝ := x₀ ^ 2 + 1; let J : ℝ → ℝ := fun x ↦ ∫ t in x₀..(max x x₀), 2 * t * h t
  have hJ_mono : Monotone J := fun x y hxy ↦ by
    have h1 := le_max_right x x₀; have h2 := max_le_max_right x₀ hxy
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hint_2th x₀ (max x x₀) le_rfl h1) (hint_2th (max x x₀) (max y x₀) h1 h2)
    have hnn : 0 ≤ ∫ t in (max x x₀)..(max y x₀), 2 * t * h t :=
      intervalIntegral.integral_nonneg h2 fun t ht ↦
        mul_nonneg (mul_nonneg two_pos.le (hx₀_pos.trans_le (h1.trans ht.1)).le)
          (hpos_h t (h1.trans ht.1)).le
    dsimp only [J]; linarith
  let g : ℝ → ℝ := fun x ↦ 2 * (J x + C)
  refine ⟨g, (hJ_mono.measurable.add_const C).const_mul 2, ?_, ?_⟩
  · rcases hα2.lt_or_eq with hα_lt | rfl
    · have h_int_lim := tendsto_integral_two_mul_tail_div hx₀_pos hα_lt hL_h hL_h_meas
        (fun _ _ ↦ rfl) (fun b hb ↦ hint_2th x₀ b le_rfl hb)
      have hc_pos : 0 < 4 / (2 - α) := div_pos (by norm_num) (by linarith)
      have h_base : Asymptotics.IsRegularlyVarying
          (fun x ↦ (4 / (2 - α)) * (x ^ (2 - α) * L_h x)) (2 - α) := by
        simpa only [mul_left_comm (4 / (2 - α)), mul_assoc] using (hL_h.const_mul hc_pos).rpow_mul _
      refine h_base.of_isEquivalent (Asymptotics.isEquivalent_of_tendsto_one ?_)
      have h1 := (h_int_lim.add ((tendsto_const_nhds (x := C)).div_atTop
        (hL_h.tendsto_rpow_mul_atTop hL_h_meas (by linarith : 0 < 2 - α)))).div_const (2 / (2 - α))
      rw [add_zero, div_self (div_pos two_pos (by linarith)).ne'] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop x₀, hL_h.eventually_pos] with x hx hLx
      have hx_pos : 0 < x := hx₀_pos.trans_le hx
      have h_int_eq : J x = ∫ t in x₀..x, 2 * t * h t := by dsimp only [J]; rw [max_eq_left hx]
      change (((∫ t in x₀..x, 2 * t * h t) / (x ^ (2 - α) * L_h x)) +
          C / (x ^ (2 - α) * L_h x)) / (2 / (2 - α)) =
        2 * (J x + C) / ((4 / (2 - α)) * (x ^ (2 - α) * L_h x))
      rw [h_int_eq]
      have hden_ne : (2 : ℝ) - α ≠ 0 := by linarith
      have hxL_ne : x ^ (2 - α) * L_h x ≠ 0 := (mul_pos (Real.rpow_pos_of_pos hx_pos _) hLx).ne'
      field_simp [hden_ne, hxL_ne]; ring
    · rw [sub_self, Asymptotics.isRegularlyVarying_zero_iff]
      by_cases hJ_top : Tendsto J atTop atTop
      · have hI_top : Tendsto (fun x ↦ ∫ t in x₀..x, 2 * t * h t) atTop atTop :=
          hJ_top.congr' ((eventually_ge_atTop x₀).mono fun x hx ↦ by
            dsimp only [J]; rw [max_eq_left hx])
        obtain ⟨hI_sv, -⟩ := isSlowlyVarying_integral_two_mul hx₀_pos hL_h hL_h_meas
          (fun _ _ ↦ rfl) (fun b hb ↦ hint_2th x₀ b le_rfl hb) hI_top
        have h2J_sv : Asymptotics.IsSlowlyVarying (fun x ↦ 2 * J x) :=
          (hI_sv.congr ((eventually_ge_atTop x₀).mono fun x hx ↦ by
            dsimp only [J]; rw [max_eq_left hx])).const_mul two_pos
        refine h2J_sv.of_isEquivalent (Asymptotics.isEquivalent_of_tendsto_one ?_)
        have h1 : Tendsto (fun x ↦ 1 + C / J x) atTop (𝓝 (1 + 0)) :=
          (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := C)).div_atTop hJ_top)
        rw [add_zero] at h1
        refine h1.congr' ((hJ_top.eventually_gt_atTop 0).mono fun x hJx ↦ ?_)
        change 1 + C / J x = 2 * (J x + C) / (2 * J x); field_simp [hJx.ne']
      · have hbdd := bddAbove_range_of_monotone hJ_mono hJ_top
        have hsup_nn : 0 ≤ ⨆ x, J x := (show J x₀ = 0 by simp [J]) ▸ le_ciSup hbdd x₀
        exact Asymptotics.IsSlowlyVarying.of_tendsto_nhds (by positivity)
          (((tendsto_atTop_ciSup hJ_mono hbdd).add tendsto_const_nhds).const_mul 2)
  · filter_upwards [eventually_ge_atTop x₀] with x hx
    have hx_pos : 0 < x := hx₀_pos.trans_le hx
    have hhead : ∫ t in (0 : ℝ)..x₀, 2 * t * P.real {ω | t < |Y ω|} ≤ x₀ ^ 2 := by
      have h2t : ∫ t in (0 : ℝ)..x₀, 2 * t = x₀ ^ 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id]; ring
      refine (intervalIntegral.integral_mono_on hx₀_pos.le
        (intervalIntegrable_two_mul_tail (P := P) Y le_rfl hx₀_pos.le)
        ((continuous_const.mul continuous_id).intervalIntegrable 0 x₀) fun t ht ↦
        mul_le_of_le_one_right (mul_nonneg two_pos.le ht.1) (probReal_le_one _)).trans_eq h2t
    have htail : ∫ t in x₀..x, 2 * t * P.real {ω | t < |Y ω|} ≤ ∫ t in x₀..x, 2 * t * h t :=
      intervalIntegral.integral_mono_on hx (intervalIntegrable_two_mul_tail (P := P) Y hx₀_pos.le
        hx) (hint_2th x₀ x le_rfl hx) fun t ht ↦ mul_le_mul_of_nonneg_left
          (hX₁ t (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right 1 _))).trans
            ht.1)) (mul_nonneg two_pos.le (hx₀_pos.trans_le ht.1).le)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_two_mul_tail (P := P) Y le_rfl hx₀_pos.le)
      (intervalIntegrable_two_mul_tail (P := P) Y hx₀_pos.le hx)
    have hg_div : g x / 2 = (∫ t in x₀..x, 2 * t * h t) + C := by
      dsimp only [g, J]; rw [max_eq_left hx]; ring
    have hsq_le : ∫ ω, (truncAbs Y x ω) ^ 2 ∂P ≤
        ∫ t in (0 : ℝ)..x, 2 * t * P.real {ω | t < |Y ω|} := by
      rw [integral_sq_truncAbs_eq hY hx_pos.le]
      exact sub_le_self _ (mul_nonneg (sq_nonneg x) measureReal_nonneg)
    have hvar_le := variance_le_expectation_sq (aemeasurable_truncAbs hY x).aestronglyMeasurable
    simp only [Pi.pow_apply] at hvar_le; rw [hg_div]; dsimp only [C]; linarith

end KaramataTruncatedVariance

end ProbabilityTheory
