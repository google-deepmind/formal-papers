module

public import PaperLib.Analysis.BochnerCompactness.KolmogorovRiesz
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Interval `Lᵖ`-Equicontinuity, Power-Norm Transfer, and Zero Extension

This module develops translation `Lᵖ`-equicontinuity on bounded intervals `(0, T)`
(`MeasureTheory.IsIntervalLpEquicontinuous`), the power-norm map `MeasureTheory.Lp.normRpow`
sending `f ∈ Lᵖ(μ; B)` to `‖f‖ᵖ ∈ L¹(μ; ℝ)` together with its interval equicontinuity transfer,
uniform vanishing of left and right boundary `Lᵖ` tails, the equivalence between interval
`Lᵖ`-equicontinuity and whole-line `Lᵖ`-equicontinuity under `TauCeti.extendByZeroRestrict` for
bounded families, and a sharpness counterexample showing that boundedness cannot be omitted.

## Main declarations

* `MeasureTheory.IsIntervalLpEquicontinuous`, `MeasureTheory.isIntervalLpEquicontinuous_def`,
  `MeasureTheory.isIntervalLpEquicontinuous_iff_integral`,
  `MeasureTheory.isIntervalLpEquicontinuous_top_iff`,
  `MeasureTheory.IsIntervalLpEquicontinuous.subset`,
  `MeasureTheory.isIntervalLpEquicontinuous_empty`,
  `MeasureTheory.isIntervalLpEquicontinuous_singleton`,
  `MeasureTheory.isIntervalLpEquicontinuous_union`,
  `Set.Finite.isIntervalLpEquicontinuous`: uniform right-shift `Lᵖ`-equicontinuity on `(0, T)`
  for `0 ≤ p ≤ ∞`, its integral and essential-supremum characterizations, and closure properties.
* `MeasureTheory.IsIntervalLpEquicontinuous.of_extendByZeroRestrict`,
  `MeasureTheory.isLpEquivanishing_extendByZeroRestrict_Ioo`: automatic `Lᵖ`-equivanishing of
  families extended by zero via `TauCeti.extendByZeroRestrict` from `(0, T)` to `ℝ`, and deduction
  of interval `Lᵖ`-equicontinuity from whole-line `Lᵖ`-equicontinuity.
* `MeasureTheory.Lp.normRpow`, `MeasureTheory.Lp.normRpow_def`,
  `MeasureTheory.Lp.coeFn_normRpow`, `MeasureTheory.Lp.norm_normRpow`,
  `MeasureTheory.Lp.normRpow_zero`, `MeasureTheory.Lp.nonneg_normRpow`,
  `MeasureTheory.IsIntervalLpEquicontinuous.normRpow`: the `Lᵖ → L¹` power-norm map `f ↦ ‖f‖ᵖ`
  and transfer of interval `Lᵖ`-equicontinuity to interval `L¹`-equicontinuity on bounded
  families (`1 ≤ p < ∞`).
* `MeasureTheory.IsIntervalLpEquicontinuous.tendsto_left_tail`,
  `MeasureTheory.IsIntervalLpEquicontinuous.tendsto_left_tail_volume`,
  `MeasureTheory.IsIntervalLpEquicontinuous.tendsto_right_tail`,
  `MeasureTheory.IsIntervalLpEquicontinuous.tendsto_right_tail_volume`,
  `MeasureTheory.IsIntervalLpEquicontinuous.isLpEquicontinuous_extendByZeroRestrict`,
  `MeasureTheory.isLpEquicontinuous_extendByZeroRestrict_iff_of_isBounded`: uniform vanishing of
  endpoint `Lᵖ` integrals as `h → 0⁺` and preservation of `Lᵖ`-equicontinuity under zero
  extension to `ℝ` for bounded families (`1 ≤ p < ∞`).
* `MeasureTheory.unboundedConstIoo`, `MeasureTheory.not_isBounded_unboundedConstIoo`,
  `MeasureTheory.isIntervalLpEquicontinuous_unboundedConstIoo`,
  `MeasureTheory.not_isLpEquicontinuous_extendByZeroRestrict_unboundedConstIoo`: unbounded family
  of constant functions `n • 1_{(0, 1)}` witnessing sharpness of boundedness in zero-extension
  `Lᵖ`-equicontinuity.

## References

* Harald Hanche-Olsen, Helge Holden, *The Aubin-Lions-Dubinskii theorems on compactness in
  Bochner spaces*, arXiv:2402.07308 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Interval `Lᵖ`-Equicontinuity on `(0, T)` -/

section IntervalEquicontinuity

private theorem mapsTo_add_Ioo_sub {T h : ℝ} (hh : 0 < h) :
    MapsTo (· + h) (Set.Ioo 0 (T - h)) (Set.Ioo 0 T) :=
  fun _ ht ↦ ⟨add_pos ht.1 hh, lt_sub_iff_add_lt.mp ht.2⟩

private theorem Ioo_sub_subset_Ioo {T h : ℝ} (hh : 0 < h) :
    Set.Ioo 0 (T - h) ⊆ Set.Ioo 0 T :=
  fun _ ht ↦ ⟨ht.1, ht.2.trans (sub_lt_self T hh)⟩

private theorem ae_eq_comp_add_Ioo_sub {α : Type*} {T h : ℝ} (hh : 0 < h) {u v : ℝ → α}
    (huv : u =ᵐ[volume.restrict (Set.Ioo 0 T)] v) :
    (fun t ↦ u (t + h)) =ᵐ[volume.restrict (Set.Ioo 0 (T - h))] fun t ↦ v (t + h) := by
  have hmp := (measurePreserving_add_right (volume : Measure ℝ) h).restrict_preimage_emb
    (measurableEmbedding_addRight h) (Set.Ioo 0 T)
  exact (hmp.quasiMeasurePreserving.ae_eq_comp huv).filter_mono
    (ae_mono (Measure.restrict_mono (mapsTo_add_Ioo_sub hh).subset_preimage le_rfl))

private theorem memLp_sub_comp_add_Ioo_sub {B : Type*} [NormedAddCommGroup B] {p : ℝ≥0∞}
    {T h : ℝ} (hh : 0 < h) (f : Lp B p (volume.restrict (Set.Ioo 0 T))) :
    MemLp (fun t ↦ f (t + h) - f t) p (volume.restrict (Set.Ioo 0 (T - h))) :=
  ((Lp.memLp f).comp_add_right_restrict_of_mapsTo (mapsTo_add_Ioo_sub hh)).sub
    ((Lp.memLp f).mono_measure (Measure.restrict_mono (Ioo_sub_subset_Ioo hh) le_rfl))

private theorem eLpNorm_comp_add_Ioo_sub_le {B : Type*} [NormedAddCommGroup B] {p : ℝ≥0∞}
    {T h : ℝ} (hh : 0 < h) (f : Lp B p (volume.restrict (Set.Ioo 0 T))) :
    eLpNorm (fun t ↦ f (t + h)) p (volume.restrict (Set.Ioo 0 (T - h))) ≤ ‖f‖ₑ := by
  have hmp := (measurePreserving_add_right (volume : Measure ℝ) h).restrict_preimage_emb
    (measurableEmbedding_addRight h) (Set.Ioo 0 T)
  calc eLpNorm (fun t ↦ f (t + h)) p (volume.restrict (Set.Ioo 0 (T - h)))
      ≤ eLpNorm (fun t ↦ f (t + h)) p (volume.restrict ((· + h) ⁻¹' Set.Ioo 0 T)) :=
        eLpNorm_mono_measure _
          (Measure.restrict_mono (mapsTo_add_Ioo_sub hh).subset_preimage le_rfl)
    _ = eLpNorm f p (volume.restrict (Set.Ioo 0 T)) :=
        eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) hmp
    _ = ‖f‖ₑ := (Lp.eNorm_def f).symm

/-- A family `F ⊆ Lp B p (volume.restrict (Set.Ioo 0 T))` is **interval `Lᵖ`-equicontinuous** if
the right-shift increments `t ↦ f (t + h) - f t` converge to `0` in `Lᵖ(0, T - h; B)` uniformly
over `f ∈ F` as `h → 0⁺`. -/
def IsIntervalLpEquicontinuous {B : Type*} [NormedAddCommGroup B] {p : ℝ≥0∞} {T : ℝ}
    (F : Set (Lp B p (volume.restrict (Set.Ioo 0 T)))) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ → ∀ f ∈ F,
    eLpNorm (fun t ↦ f (t + h) - f t) p (volume.restrict (Set.Ioo 0 (T - h))) <
      ENNReal.ofReal ε

/-- Definitional unfolding of `MeasureTheory.IsIntervalLpEquicontinuous`. -/
theorem isIntervalLpEquicontinuous_def {B : Type*} [NormedAddCommGroup B] {p : ℝ≥0∞} {T : ℝ}
    (F : Set (Lp B p (volume.restrict (Set.Ioo 0 T)))) :
    IsIntervalLpEquicontinuous F ↔
      ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ → ∀ f ∈ F,
        eLpNorm (fun t ↦ f (t + h) - f t) p (volume.restrict (Set.Ioo 0 (T - h))) <
          ENNReal.ofReal ε :=
  Iff.rfl

/-- For `1 ≤ p < ∞`, interval `Lᵖ`-equicontinuity is equivalent to uniform vanishing of the
power-norm shift integrals `∫ t in Set.Ioo 0 (T - h), ‖f (t + h) - f t‖ ^ p.toReal` as
`h → 0⁺`. -/
theorem isIntervalLpEquicontinuous_iff_integral {B : Type*} [NormedAddCommGroup B] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) {T : ℝ}
    (F : Set (Lp B p (volume.restrict (Set.Ioo 0 T)))) :
    IsIntervalLpEquicontinuous F ↔
      ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ → ∀ f ∈ F,
        ∫ t in Set.Ioo 0 (T - h), ‖f (t + h) - f t‖ ^ p.toReal < ε := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  refine ⟨fun hF ε hε ↦ ?_, fun hF ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hδF⟩ := hF (ε ^ p.toReal⁻¹) (by positivity)
    refine ⟨δ, hδ, fun h hh hlt f hf ↦ ?_⟩
    have hmem := memLp_sub_comp_add_Ioo_sub hh f
    have hI_nonneg : 0 ≤ ∫ t in Set.Ioo 0 (T - h), ‖f (t + h) - f t‖ ^ p.toReal :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have heq := hmem.eLpNorm_eq_integral_rpow_norm hp0 hp
    have hlt_ofReal := heq ▸ hδF h hh hlt f hf
    have hlt_rpow : (∫ t in Set.Ioo 0 (T - h), ‖f (t + h) - f t‖ ^ p.toReal) ^ p.toReal⁻¹ <
        ε ^ p.toReal⁻¹ :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt_ofReal
    exact (Real.rpow_lt_rpow_iff hI_nonneg hε.le (inv_pos.mpr hr0)).mp hlt_rpow
  · obtain ⟨δ, hδ, hδF⟩ := hF (ε ^ p.toReal) (by positivity)
    refine ⟨δ, hδ, fun h hh hlt f hf ↦ ?_⟩
    have hmem := memLp_sub_comp_add_Ioo_sub hh f
    have hI_nonneg : 0 ≤ ∫ t in Set.Ioo 0 (T - h), ‖f (t + h) - f t‖ ^ p.toReal :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    rw [hmem.eLpNorm_eq_integral_rpow_norm hp0 hp]
    refine (ENNReal.ofReal_lt_ofReal_iff hε).mpr ?_
    calc (∫ t in Set.Ioo 0 (T - h), ‖f (t + h) - f t‖ ^ p.toReal) ^ p.toReal⁻¹
        < (ε ^ p.toReal) ^ p.toReal⁻¹ :=
          Real.rpow_lt_rpow hI_nonneg (hδF h hh hlt f hf) (inv_pos.mpr hr0)
      _ = ε := Real.rpow_rpow_inv hε.le hr0.ne'

/-- At `p = ∞`, interval `L∞`-equicontinuity is equivalent to uniform vanishing of the essential
supremum `eLpNormEssSup (fun t ↦ f (t + h) - f t) (volume.restrict (Set.Ioo 0 (T - h)))` as
`h → 0⁺`. -/
theorem isIntervalLpEquicontinuous_top_iff {B : Type*} [NormedAddCommGroup B] {T : ℝ}
    (F : Set (Lp B ∞ (volume.restrict (Set.Ioo 0 T)))) :
    IsIntervalLpEquicontinuous F ↔
      ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ → ∀ f ∈ F,
        eLpNormEssSup (fun t ↦ f (t + h) - f t) (volume.restrict (Set.Ioo 0 (T - h))) <
          ENNReal.ofReal ε := by
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
    forall_congr' fun h ↦ imp_congr_right fun hh ↦ imp_congr_right fun _ ↦
    forall₂_congr fun f _ ↦ ?_
  rw [eLpNorm_exponent_top (memLp_sub_comp_add_Ioo_sub hh f).aestronglyMeasurable]

/-- Subsets of interval `Lᵖ`-equicontinuous families are interval `Lᵖ`-equicontinuous. -/
theorem IsIntervalLpEquicontinuous.subset {B : Type*} [NormedAddCommGroup B] {p : ℝ≥0∞} {T : ℝ}
    {F G : Set (Lp B p (volume.restrict (Set.Ioo 0 T)))} (hG : IsIntervalLpEquicontinuous G)
    (hFG : F ⊆ G) : IsIntervalLpEquicontinuous F :=
  fun ε hε ↦ let ⟨δ, hδ, hδG⟩ := hG ε hε; ⟨δ, hδ, fun h hh hlt f hf ↦ hδG h hh hlt f (hFG hf)⟩

/-- The empty family is interval `Lᵖ`-equicontinuous. -/
@[simp]
theorem isIntervalLpEquicontinuous_empty {B : Type*} [NormedAddCommGroup B] {p : ℝ≥0∞} {T : ℝ} :
    IsIntervalLpEquicontinuous (∅ : Set (Lp B p (volume.restrict (Set.Ioo 0 T)))) :=
  fun _ _ ↦ ⟨1, one_pos, fun _ _ _ _ hf ↦ hf.elim⟩

/-- The union of two interval `Lᵖ`-equicontinuous families is interval `Lᵖ`-equicontinuous. -/
theorem isIntervalLpEquicontinuous_union {B : Type*} [NormedAddCommGroup B] {p : ℝ≥0∞} {T : ℝ}
    {F G : Set (Lp B p (volume.restrict (Set.Ioo 0 T)))}
    (hF : IsIntervalLpEquicontinuous F) (hG : IsIntervalLpEquicontinuous G) :
    IsIntervalLpEquicontinuous (F ∪ G) := fun ε hε ↦ by
  obtain ⟨δF, hδF, hF'⟩ := hF ε hε
  obtain ⟨δG, hδG, hG'⟩ := hG ε hε
  exact ⟨min δF δG, lt_min hδF hδG, fun h hh hlt f hf ↦ hf.elim
    (fun h' ↦ hF' h hh (hlt.trans_le (min_le_left _ _)) f h')
    (fun h' ↦ hG' h hh (hlt.trans_le (min_le_right _ _)) f h')⟩

/-- Every singleton in `Lp B p (volume.restrict (Set.Ioo 0 T))` (`1 ≤ p < ∞`) is interval
`Lᵖ`-equicontinuous. -/
theorem isIntervalLpEquicontinuous_singleton {B : Type*} [NormedAddCommGroup B] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) {T : ℝ} (f : Lp B p (volume.restrict (Set.Ioo 0 T))) :
    IsIntervalLpEquicontinuous ({f} : Set (Lp B p (volume.restrict (Set.Ioo 0 T)))) := by
  intro ε hε
  set u : ℝ → B := (Set.Ioo 0 T).indicator f
  have hu : MemLp u p (volume : Measure ℝ) :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr (Lp.memLp f)
  have htend := hu.tendsto_eLpNorm_comp_add_sub hp
  have hev := htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))
  obtain ⟨δ, hδ, hδu⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, fun h hh hlt g hg ↦ ?_⟩
  rw [mem_singleton_iff.mp hg]
  have heq : (fun t ↦ f (t + h) - f t) =ᵐ[volume.restrict (Set.Ioo 0 (T - h))]
      fun t ↦ u (t + h) - u t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    dsimp only [u]
    rw [Set.indicator_of_mem (mapsTo_add_Ioo_sub hh ht),
      Set.indicator_of_mem (Ioo_sub_subset_Ioo hh ht)]
  calc eLpNorm (fun t ↦ f (t + h) - f t) p (volume.restrict (Set.Ioo 0 (T - h)))
      = eLpNorm (fun t ↦ u (t + h) - u t) p (volume.restrict (Set.Ioo 0 (T - h))) :=
        eLpNorm_congr_ae heq
    _ ≤ eLpNorm (fun t ↦ u (t + h) - u t) p (volume : Measure ℝ) :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
    _ < ENNReal.ofReal ε :=
        hδu (by rwa [dist_zero_right, Real.norm_eq_abs, abs_of_pos hh])

/-- Every finite subset of `Lp B p (volume.restrict (Set.Ioo 0 T))` (`1 ≤ p < ∞`) is interval
`Lᵖ`-equicontinuous. -/
theorem _root_.Set.Finite.isIntervalLpEquicontinuous {B : Type*} [NormedAddCommGroup B]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {T : ℝ}
    {F : Set (Lp B p (volume.restrict (Set.Ioo 0 T)))} (hF : F.Finite) :
    IsIntervalLpEquicontinuous F :=
  Set.Finite.induction_on (motive := fun s _ ↦ IsIntervalLpEquicontinuous s) F hF
    isIntervalLpEquicontinuous_empty fun {a s} _ _ hs ↦ by
      rw [insert_eq]
      exact isIntervalLpEquicontinuous_union (isIntervalLpEquicontinuous_singleton hp a) hs

end IntervalEquicontinuity

/-! ### 2. Zero Extension from `(0, T)` to `ℝ` -/

section ExtendByZeroRestrict

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Whole-line `Lᵖ`-equicontinuity of the zero-extended family
`TauCeti.extendByZeroRestrict ℝ volume measurableSet_Ioo.nullMeasurableSet '' F` implies interval
`Lᵖ`-equicontinuity of `F` (`1 ≤ p ≤ ∞`). -/
theorem IsIntervalLpEquicontinuous.of_extendByZeroRestrict {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {F : Set (Lp B p (volume.restrict (Set.Ioo 0 T)))}
    (hec : IsLpEquicontinuous
      (TauCeti.extendByZeroRestrict ℝ (volume : Measure ℝ)
        measurableSet_Ioo.nullMeasurableSet '' F)) :
    IsIntervalLpEquicontinuous F := by
  intro ε hε
  obtain ⟨δ, hδ, hδF⟩ := (isLpEquicontinuous_def _).mp hec ε hε
  refine ⟨δ, hδ, fun h hh hlt f hf ↦ ?_⟩
  set hs : NullMeasurableSet (Set.Ioo 0 T) (volume : Measure ℝ) :=
    measurableSet_Ioo.nullMeasurableSet
  set g := TauCeti.extendByZeroRestrict ℝ (volume : Measure ℝ) hs f
  have hg_Ioo : (g : ℝ → B) =ᵐ[volume.restrict (Set.Ioo 0 T)] f :=
    Filter.EventuallyEq.trans
      (ae_restrict_of_ae (TauCeti.coeFn_extendByZeroRestrict ℝ hs f))
      (indicator_ae_eq_restrict hs)
  have hg_res : (g : ℝ → B) =ᵐ[volume.restrict (Set.Ioo 0 (T - h))] f :=
    hg_Ioo.filter_mono (ae_mono (Measure.restrict_mono (Ioo_sub_subset_Ioo hh) le_rfl))
  have hg_shift : (fun t ↦ g (t + h)) =ᵐ[volume.restrict (Set.Ioo 0 (T - h))]
      fun t ↦ f (t + h) :=
    ae_eq_comp_add_Ioo_sub hh hg_Ioo
  have hnorm_lt : ‖(volume : Measure ℝ).translateLp p h g - g‖ < ε :=
    hδF h (by rwa [Real.norm_eq_abs, abs_of_pos hh]) g ⟨f, hf, rfl⟩
  have henorm_lt : ‖(volume : Measure ℝ).translateLp p h g - g‖ₑ < ENNReal.ofReal ε := by
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr hnorm_lt
  calc eLpNorm (fun t ↦ f (t + h) - f t) p (volume.restrict (Set.Ioo 0 (T - h)))
      = eLpNorm (fun t ↦ g (t + h) - g t) p (volume.restrict (Set.Ioo 0 (T - h))) :=
        eLpNorm_congr_ae (hg_shift.symm.sub hg_res.symm)
    _ ≤ eLpNorm (fun t ↦ g (t + h) - g t) p (volume : Measure ℝ) :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = ‖(volume : Measure ℝ).translateLp p h g - g‖ₑ :=
        (Measure.enorm_translateLp_sub h g).symm
    _ < ENNReal.ofReal ε := henorm_lt

/-- Every zero-extended family
`TauCeti.extendByZeroRestrict ℝ volume measurableSet_Ioo.nullMeasurableSet '' F` is automatically
`Lᵖ`-equivanishing in `Lᵖ(ℝ; B)` (`1 ≤ p < ∞`), since all its members vanish outside `(0, T)`. -/
theorem isLpEquivanishing_extendByZeroRestrict_Ioo {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (F : Set (Lp B p (volume.restrict (Set.Ioo 0 T)))) :
    IsLpEquivanishing
      (TauCeti.extendByZeroRestrict ℝ (volume : Measure ℝ)
        measurableSet_Ioo.nullMeasurableSet '' F) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  set hs : NullMeasurableSet (Set.Ioo 0 T) (volume : Measure ℝ) :=
    measurableSet_Ioo.nullMeasurableSet
  rw [isLpEquivanishing_def]
  intro ε hε
  refine ⟨max T 0, ?_⟩
  rintro r hr _ ⟨f, -, rfl⟩
  have hzero : ∫ x in {x : ℝ | r < ‖x‖},
      ‖TauCeti.extendByZeroRestrict ℝ (volume : Measure ℝ) hs f x‖ ^ p.toReal = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae
        (TauCeti.coeFn_extendByZeroRestrict ℝ hs f),
      ae_restrict_mem (isOpen_lt continuous_const continuous_norm).measurableSet] with x hx hxr
    dsimp only [Pi.zero_apply]
    have hxr' : r < |x| := by simpa only [mem_ofPred_eq, Real.norm_eq_abs] using hxr
    have hnot : x ∉ Set.Ioo 0 T := fun hxI ↦ by
      have habs : |x| < max T 0 := abs_lt.mpr ⟨by linarith [hxI.1, le_max_right T 0],
        lt_of_lt_of_le hxI.2 (le_max_left T 0)⟩
      linarith
    rw [hx, Set.indicator_of_notMem hnot, norm_zero, Real.zero_rpow hr0.ne']
  rwa [hzero]

end ExtendByZeroRestrict

/-! ### 3. Power-Norm Transfer `Lᵖ → L¹` -/

namespace Lp

variable {α B : Type*} [MeasurableSpace α] [NormedAddCommGroup B] {μ : Measure α} {p : ℝ≥0∞}

/-- The nonlinear power-norm map sending `f ∈ Lp B p μ` (`0 < p < ∞`) to the nonnegative `L¹`
class represented by `x ↦ ‖f x‖ ^ p.toReal`. -/
def normRpow (hp0 : p ≠ 0) (hp : p ≠ ∞) (f : Lp B p μ) : Lp ℝ 1 μ :=
  ((Lp.memLp f).integrable_norm_rpow hp0 hp).toL1 fun x ↦ ‖f x‖ ^ p.toReal

/-- Definitional unfolding of `MeasureTheory.Lp.normRpow`. -/
theorem normRpow_def (hp0 : p ≠ 0) (hp : p ≠ ∞) (f : Lp B p μ) :
    Lp.normRpow hp0 hp f =
      ((Lp.memLp f).integrable_norm_rpow hp0 hp).toL1 (fun x ↦ ‖f x‖ ^ p.toReal) := by
  rfl

/-- Almost everywhere, `Lp.normRpow hp0 hp f` evaluates to `x ↦ ‖f x‖ ^ p.toReal`. -/
theorem coeFn_normRpow (hp0 : p ≠ 0) (hp : p ≠ ∞) (f : Lp B p μ) :
    (Lp.normRpow hp0 hp f : α → ℝ) =ᵐ[μ] fun x ↦ ‖f x‖ ^ p.toReal :=
  ((Lp.memLp f).integrable_norm_rpow hp0 hp).coeFn_toL1

/-- The `L¹` norm of `Lp.normRpow hp0 hp f` equals `‖f‖ ^ p.toReal`. -/
@[simp, grind =]
theorem norm_normRpow (hp0 : p ≠ 0) (hp : p ≠ ∞) (f : Lp B p μ) :
    ‖Lp.normRpow hp0 hp f‖ = ‖f‖ ^ p.toReal := by
  rw [L1.norm_eq_integral_norm, ← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp f]
  refine integral_congr_ae ((coeFn_normRpow hp0 hp f).mono fun x hx ↦ ?_)
  dsimp only
  rw [hx, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

/-- Power-norm of the zero `Lᵖ` class is zero. -/
@[simp, grind =]
theorem normRpow_zero (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    Lp.normRpow hp0 hp (0 : Lp B p μ) = 0 := by
  have hr0 : p.toReal ≠ 0 := (ENNReal.toReal_pos hp0 hp).ne'
  rw [← norm_eq_zero, norm_normRpow, norm_zero, Real.zero_rpow hr0]

/-- For every `f ∈ Lp B p μ` (`0 < p < ∞`), `Lp.normRpow hp0 hp f` is nonnegative in the `L¹`
order. -/
theorem nonneg_normRpow (hp0 : p ≠ 0) (hp : p ≠ ∞) (f : Lp B p μ) :
    0 ≤ Lp.normRpow hp0 hp f :=
  (Lp.coeFn_nonneg _).mp <| (coeFn_normRpow hp0 hp f).mono fun x hx ↦ by
    rw [Pi.zero_apply, hx]
    exact Real.rpow_nonneg (norm_nonneg _) _

end Lp

section NormRpowTransfer

private theorem abs_rpow_sub_rpow_le_mul_add_rpow {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 1 ≤ r) : |a ^ r - b ^ r| ≤ r * (a + b) ^ (r - 1) * |a - b| := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, add_comm a b, abs_sub_comm a b]
    exact this hb ha (le_of_not_ge hab)
  have htan := Real.rpow_add_mul_rpow_sub_one_mul_sub_le_rpow hr hb ha
  have hdiff : a ^ r - b ^ r ≤ r * a ^ (r - 1) * (a - b) := by linarith
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hab (zero_le_one.trans hr))),
    abs_of_nonneg (sub_nonneg.mpr hab)]
  exact hdiff.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha (by linarith) (sub_nonneg.mpr hr))
      (zero_le_one.trans hr))
    (sub_nonneg.mpr hab))

/-- **Power-norm transfer on `(0, T)`.** If `F ⊆ Lp B p (volume.restrict (Set.Ioo 0 T))`
(`1 ≤ p < ∞`) is bounded and interval `Lᵖ`-equicontinuous, then the scalar power-norm image
`Lp.normRpow _ hp '' F` is interval `L¹`-equicontinuous on `(0, T)`. -/
theorem IsIntervalLpEquicontinuous.normRpow {B : Type*} [NormedAddCommGroup B] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) {T : ℝ}
    {F : Set (Lp B p (volume.restrict (Set.Ioo 0 T)))}
    (hbdd : Bornology.IsBounded F) (hec : IsIntervalLpEquicontinuous F) :
    IsIntervalLpEquicontinuous (Lp.normRpow (zero_lt_one.trans_le Fact.out).ne' hp '' F) := by
  set hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  set r : ℝ := p.toReal
  have hr1 : 1 ≤ r := by
    dsimp only [r]
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hbdd
  set M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  set C : ℝ := r * (2 * M + 1) ^ (r - 1)
  have hC_pos : 0 < C := mul_pos (zero_lt_one.trans_le hr1)
    (Real.rpow_pos_of_pos (by positivity) _)
  obtain ⟨δ, hδ, hδF⟩ := hec (ε / C) (div_pos hε hC_pos)
  refine ⟨δ, hδ, ?_⟩
  rintro h hh hlt _ ⟨f, hf, rfl⟩
  set ν : Measure ℝ := volume.restrict (Set.Ioo 0 (T - h))
  set g : Lp ℝ 1 (volume.restrict (Set.Ioo 0 T)) := Lp.normRpow hp0 hp f
  have hg_sub_ae : (fun t ↦ g (t + h) - g t) =ᵐ[ν]
      fun t ↦ ‖f (t + h)‖ ^ r - ‖f t‖ ^ r :=
    (ae_eq_comp_add_Ioo_sub hh (Lp.coeFn_normRpow hp0 hp f)).sub
      ((Lp.coeFn_normRpow hp0 hp f).filter_mono
        (ae_mono (Measure.restrict_mono (Ioo_sub_subset_Ioo hh) le_rfl)))
  have he1 : eLpNorm (fun t ↦ g (t + h) - g t) 1 ν =
      ∫⁻ t, ‖‖f (t + h)‖ ^ r - ‖f t‖ ^ r‖ₑ ∂ν := by
    rw [eLpNorm_congr_ae hg_sub_ae,
      eLpNorm_one_eq_lintegral_eNorm
        ((memLp_sub_comp_add_Ioo_sub hh g).aestronglyMeasurable.congr hg_sub_ae)]
  have hf_norm_le : ‖f‖ₑ ≤ ENNReal.ofReal M := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((mem_closedBall_zero_iff.mp (hM₀ hf)).trans (le_max_left _ _))
  rcases hr1.eq_or_lt with hr_eq | hr_gt
  · have hr_one : p.toReal = 1 := hr_eq.symm
    have hle : ∫⁻ t, ‖‖f (t + h)‖ ^ r - ‖f t‖ ^ r‖ₑ ∂ν ≤
        eLpNorm (fun t ↦ f (t + h) - f t) p ν := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
        (memLp_sub_comp_add_Ioo_sub hh f).aestronglyMeasurable, hr_one, div_self one_ne_zero,
        ENNReal.rpow_one]
      refine lintegral_mono fun t ↦ ?_
      rw [ENNReal.rpow_one, ← hr_eq, Real.rpow_one, Real.rpow_one, ← ofReal_norm,
        ← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (abs_norm_sub_norm_le _ _)
    have hC1 : C = 1 := by dsimp only [C]; rw [← hr_eq, sub_self, Real.rpow_zero, one_mul]
    exact (he1.trans_le hle).trans_lt (by simpa only [hC1, div_one] using hδF h hh hlt f hf)
  · set q : ℝ := r.conjExponent
    have hpq : r.HolderConjugate q := Real.HolderConjugate.conjExponent hr_gt
    set u : ℝ → ℝ≥0∞ := fun t ↦ ‖f (t + h) - f t‖ₑ
    set v : ℝ → ℝ≥0∞ := fun t ↦ ‖f (t + h)‖ₑ + ‖f t‖ₑ
    have hf_tr : MemLp (fun t ↦ f (t + h)) p ν :=
      (Lp.memLp f).comp_add_right_restrict_of_mapsTo (mapsTo_add_Ioo_sub hh)
    have hf_mo : MemLp f p ν :=
      (Lp.memLp f).mono_measure (Measure.restrict_mono (Ioo_sub_subset_Ioo hh) le_rfl)
    have hu_meas : AEMeasurable u ν :=
      (memLp_sub_comp_add_Ioo_sub hh f).aestronglyMeasurable.eNorm
    have hv_meas : AEMeasurable v ν :=
      hf_tr.aestronglyMeasurable.eNorm.add hf_mo.aestronglyMeasurable.eNorm
    have hpt : ∀ t, ‖‖f (t + h)‖ ^ r - ‖f t‖ ^ r‖ₑ ≤
        ENNReal.ofReal r * (u t * v t ^ (r - 1)) := fun t ↦ by
      have h1 := (abs_rpow_sub_rpow_le_mul_add_rpow (norm_nonneg (f (t + h))) (norm_nonneg (f t))
        hr1).trans (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by positivity))
      have hcomm : r * (‖f (t + h)‖ + ‖f t‖) ^ (r - 1) * ‖f (t + h) - f t‖ =
          r * (‖f (t + h) - f t‖ * (‖f (t + h)‖ + ‖f t‖) ^ (r - 1)) := by ring
      rw [← ofReal_norm, Real.norm_eq_abs]
      refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
      rw [hcomm, ENNReal.ofReal_mul (zero_le_one.trans hr1),
        ENNReal.ofReal_mul (norm_nonneg _),
        ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (sub_nonneg.mpr hr1),
        ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
        ofReal_norm, ofReal_norm, ofReal_norm]
    have hhold : ∫⁻ t, u t * v t ^ (r - 1) ∂ν ≤
        eLpNorm (fun t ↦ f (t + h) - f t) p ν * ENNReal.ofReal ((2 * M + 1) ^ (r - 1)) := by
      have hh1 := ENNReal.lintegral_mul_rpow_le_lintegral_rpow_mul_lintegral_rpow (μ := ν) hpq
        hu_meas hv_meas
      have hu_eq : (∫⁻ t, u t ^ r ∂ν) ^ (1 / r) = eLpNorm (fun t ↦ f (t + h) - f t) p ν :=
        (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
          (memLp_sub_comp_add_Ioo_sub hh f).aestronglyMeasurable).symm
      have hv_mink : (∫⁻ t, v t ^ r ∂ν) ^ (1 / r) ≤ ENNReal.ofReal (2 * M + 1) := by
        have hmink := ENNReal.lintegral_Lp_add_le (μ := ν)
          hf_tr.aestronglyMeasurable.eNorm hf_mo.aestronglyMeasurable.eNorm hr1
        have htr_eq : (∫⁻ t, ‖f (t + h)‖ₑ ^ r ∂ν) ^ (1 / r) = eLpNorm (fun t ↦ f (t + h)) p ν :=
          (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf_tr.aestronglyMeasurable).symm
        have hf_eq : (∫⁻ t, ‖f t‖ₑ ^ r ∂ν) ^ (1 / r) = eLpNorm f p ν :=
          (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf_mo.aestronglyMeasurable).symm
        calc (∫⁻ t, v t ^ r ∂ν) ^ (1 / r)
            ≤ eLpNorm (fun t ↦ f (t + h)) p ν + eLpNorm f p ν := by
              simpa only [v, Pi.add_apply, htr_eq, hf_eq] using hmink
          _ ≤ ‖f‖ₑ + ‖f‖ₑ := add_le_add (eLpNorm_comp_add_Ioo_sub_le hh f)
              ((eLpNorm_mono_measure _
                (Measure.restrict_mono (Ioo_sub_subset_Ioo hh) le_rfl)).trans_eq
                (Lp.eNorm_def f).symm)
          _ ≤ ENNReal.ofReal M + ENNReal.ofReal M := add_le_add hf_norm_le hf_norm_le
          _ ≤ ENNReal.ofReal (2 * M + 1) := by
              rw [← ENNReal.ofReal_add hM_nonneg hM_nonneg]
              exact ENNReal.ofReal_le_ofReal (by linarith)
      have hv_q : (∫⁻ t, v t ^ r ∂ν) ^ (1 / q) ≤ ENNReal.ofReal ((2 * M + 1) ^ (r - 1)) := by
        have hexp : 1 / r * (r - 1) = 1 / q := by
          have := hpq.inv_add_inv_eq_one
          field_simp at this ⊢
          linarith
        calc (∫⁻ t, v t ^ r ∂ν) ^ (1 / q)
            = ((∫⁻ t, v t ^ r ∂ν) ^ (1 / r)) ^ (r - 1) := by
              rw [← ENNReal.rpow_mul, hexp]
          _ ≤ ENNReal.ofReal (2 * M + 1) ^ (r - 1) :=
              ENNReal.rpow_le_rpow hv_mink (sub_nonneg.mpr hr1)
          _ = ENNReal.ofReal ((2 * M + 1) ^ (r - 1)) :=
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (sub_nonneg.mpr hr1)
      exact hh1.trans (by rw [hu_eq]; exact mul_le_mul_right hv_q _)
    calc eLpNorm (fun t ↦ g (t + h) - g t) 1 ν
        ≤ ∫⁻ t, ENNReal.ofReal r * (u t * v t ^ (r - 1)) ∂ν := by
          rw [he1]; exact lintegral_mono hpt
      _ = ENNReal.ofReal r * ∫⁻ t, u t * v t ^ (r - 1) ∂ν :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal r *
            (eLpNorm (fun t ↦ f (t + h) - f t) p ν *
              ENNReal.ofReal ((2 * M + 1) ^ (r - 1))) :=
          mul_le_mul_right hhold _
      _ = eLpNorm (fun t ↦ f (t + h) - f t) p ν * ENNReal.ofReal C := by
          dsimp only [C]
          rw [ENNReal.ofReal_mul (zero_le_one.trans hr1)]
          ring
      _ < ENNReal.ofReal (ε / C) * ENNReal.ofReal C :=
          ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr hC_pos).ne' ENNReal.ofReal_ne_top
            (hδF h hh hlt f hf)
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_mul (div_nonneg hε.le hC_pos.le), div_mul_cancel₀ ε hC_pos.ne']

end NormRpowTransfer

/-! ### 4. Boundary Tail Vanishing and Zero-Extension Equicontinuity -/

section ZeroExtensionEquicontinuity

private theorem setIntegral_Ioo_le_div_add_translate_diff
    {T a h : ℝ} (ha : 0 ≤ a) (hh : 0 < h) (n : ℕ) (haT : a + ((n : ℝ) + 1) * h ≤ T)
    {u : ℝ → ℝ} (hu_nonneg : ∀ t, 0 ≤ u t) (hu_int : IntegrableOn u (Set.Ioo 0 T) volume) :
    ∫ t in Set.Ioo a (a + h), u t ≤
      (∫ t in Set.Ioo 0 T, u t) / ((n : ℝ) + 1) +
        ∫ t in Set.Ioo 0 (T - h), |u (t + h) - u t| ∧
    ∫ t in Set.Ioo (a + (n : ℝ) * h) (a + ((n : ℝ) + 1) * h), u t ≤
      (∫ t in Set.Ioo 0 T, u t) / ((n : ℝ) + 1) +
        ∫ t in Set.Ioo 0 (T - h), |u (t + h) - u t| := by
  let K : ℕ → Set ℝ := fun k ↦ Set.Ioo (a + (k : ℝ) * h) (a + ((k : ℝ) + 1) * h)
  let I : ℕ → ℝ := fun k ↦ ∫ t in K k, u t
  have hK_meas : ∀ k, MeasurableSet (K k) := fun _ ↦ measurableSet_Ioo
  have hK_disj : Pairwise (Function.onFun Disjoint K) := by
    have hlt : ∀ {i j : ℕ}, i < j → Disjoint (K i) (K j) := fun {i j} hij ↦
      Set.disjoint_left.mpr fun t hti htj ↦ by
        have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
        have hle : a + ((i : ℝ) + 1) * h ≤ a + (j : ℝ) * h := by nlinarith
        linarith [hti.2, htj.1]
    exact fun i j hij ↦ (lt_or_gt_of_ne hij).elim hlt fun hji ↦ (hlt hji).symm
  have hK_sub_T : ∀ k ≤ n, K k ⊆ Set.Ioo 0 T := fun k hk t ht ↦ by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh.le
    have hk1 : ((k : ℝ) + 1) * h ≤ ((n : ℝ) + 1) * h := by gcongr
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hK_sub_Th : ∀ j < n, K j ⊆ Set.Ioo 0 (T - h) := fun j hj t ht ↦ by
    have hj0 : (0 : ℝ) ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg j) hh.le
    have hj1 : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hj
    have hj2 : ((j : ℝ) + 1) * h ≤ (n : ℝ) * h := mul_le_mul_of_nonneg_right hj1 hh.le
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsum_I_le : ∑ k ∈ Finset.range (n + 1), I k ≤ ∫ t in Set.Ioo 0 T, u t := by
    have hu_union : ⋃ k ∈ Finset.range (n + 1), K k ⊆ Set.Ioo 0 T :=
      iUnion₂_subset fun k hk ↦ hK_sub_T k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [← integral_biUnion_finset (Finset.range (n + 1)) (fun k _ ↦ hK_meas k)
      (hK_disj.set_pairwise _)
      (fun k hk ↦ hu_int.mono_set (hK_sub_T k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))]
    exact setIntegral_mono_set hu_int (ae_of_all _ hu_nonneg)
      (ae_of_all _ fun _ hx ↦ hu_union hx)
  have hu_shift_int : IntegrableOn (fun t ↦ u (t + h)) (Set.Ioo 0 (T - h)) volume :=
    memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr hu_int).comp_add_right_restrict_of_mapsTo
        (mapsTo_add_Ioo_sub hh))
  have hdiff_int : IntegrableOn (fun t ↦ |u (t + h) - u t|) (Set.Ioo 0 (T - h)) volume :=
    (hu_shift_int.sub (hu_int.mono_set (Ioo_sub_subset_Ioo hh))).norm
  have hI_shift : ∀ j, I (j + 1) = ∫ t in K j, u (t + h) := fun j ↦ by
    dsimp only [I]
    rw [← integral_indicator (hK_meas (j + 1)), ← integral_add_right_eq_self _ h,
      ← integral_indicator (hK_meas j)]
    congr 1; ext t
    have hmem : t + h ∈ K (j + 1) ↔ t ∈ K j := by
      simp only [K, mem_Ioo, Nat.cast_add, Nat.cast_one]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    by_cases ht : t ∈ K j
    · rw [Set.indicator_of_mem (hmem.mpr ht), Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem (mt hmem.mp ht), Set.indicator_of_notMem ht]
  have hsum_diff_le : ∑ j ∈ Finset.range n, |I (j + 1) - I j| ≤
      ∫ t in Set.Ioo 0 (T - h), |u (t + h) - u t| := by
    have hterm : ∀ j ∈ Finset.range n, |I (j + 1) - I j| ≤
        ∫ t in K j, |u (t + h) - u t| := fun j hj ↦ by
      have hsub := hK_sub_Th j (Finset.mem_range.mp hj)
      rw [hI_shift j, ← integral_sub (hu_shift_int.mono_set hsub)
        (hu_int.mono_set (hsub.trans (Ioo_sub_subset_Ioo hh))), ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      simp only [Real.norm_eq_abs]
    have hunion : ⋃ j ∈ Finset.range n, K j ⊆ Set.Ioo 0 (T - h) :=
      iUnion₂_subset fun j hj ↦ hK_sub_Th j (Finset.mem_range.mp hj)
    calc ∑ j ∈ Finset.range n, |I (j + 1) - I j|
        ≤ ∑ j ∈ Finset.range n, ∫ t in K j, |u (t + h) - u t| := Finset.sum_le_sum hterm
      _ = ∫ t in ⋃ j ∈ Finset.range n, K j, |u (t + h) - u t| :=
          (integral_biUnion_finset (Finset.range n) (fun j _ ↦ hK_meas j)
            (hK_disj.set_pairwise _)
            (fun j hj ↦ hdiff_int.mono_set (hK_sub_Th j (Finset.mem_range.mp hj)))).symm
      _ ≤ ∫ t in Set.Ioo 0 (T - h), |u (t + h) - u t| :=
          setIntegral_mono_set hdiff_int (ae_of_all _ fun _ ↦ abs_nonneg _)
            (ae_of_all _ fun _ hx ↦ hunion hx)
  set S : ℝ := ∑ j ∈ Finset.range n, |I (j + 1) - I j|
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h_avg : ∀ c : ℝ, (∀ k ∈ Finset.range (n + 1), c - S ≤ I k) →
      c ≤ (∫ t in Set.Ioo 0 T, u t) / ((n : ℝ) + 1) +
        ∫ t in Set.Ioo 0 (T - h), |u (t + h) - u t| := fun c hc ↦ by
    have hsumc : ((n : ℝ) + 1) * (c - S) ≤ ∑ k ∈ Finset.range (n + 1), I k := by
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one] using Finset.sum_le_sum hc
    have hdiv : c - S ≤ (∫ t in Set.Ioo 0 T, u t) / ((n : ℝ) + 1) :=
      (le_div_iff₀ hn1_pos).mpr (by linarith [hsumc, hsum_I_le])
    linarith [hsum_diff_le]
  have hbound_0 := h_avg (I 0) fun k hk ↦ by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have htel : I 0 - I k = -(∑ j ∈ Finset.range k, (I (j + 1) - I j)) := by
      rw [Finset.sum_range_sub]; ring
    have hle1 : -(∑ j ∈ Finset.range k, (I (j + 1) - I j)) ≤
        ∑ j ∈ Finset.range k, |I (j + 1) - I j| := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun _ _ ↦ neg_le_abs _
    have hle2 : ∑ j ∈ Finset.range k, |I (j + 1) - I j| ≤ S :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkn) fun _ _ _ ↦ abs_nonneg _
    linarith
  have hbound_n := h_avg (I n) fun k hk ↦ by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have htel : I n - I k = ∑ j ∈ Finset.Ico k n, (I (j + 1) - I j) := by
      rw [Finset.sum_Ico_eq_sub _ hkn, Finset.sum_range_sub, Finset.sum_range_sub]; ring
    have hle1 : ∑ j ∈ Finset.Ico k n, (I (j + 1) - I j) ≤
        ∑ j ∈ Finset.Ico k n, |I (j + 1) - I j| :=
      Finset.sum_le_sum fun _ _ ↦ le_abs_self _
    have hle2 : ∑ j ∈ Finset.Ico k n, |I (j + 1) - I j| ≤ S :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) fun _ _ _ ↦ abs_nonneg _
    linarith
  have hK0 : K 0 = Set.Ioo a (a + h) := by
    simp only [K, Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul]
  exact ⟨hK0 ▸ hbound_0, hbound_n⟩

private theorem tendstoUniformlyOn_tail_aux {B : Type*} [NormedAddCommGroup B]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {T : ℝ}
    {F : Set (Lp B p (volume.restrict (Set.Ioo 0 T)))}
    (hbdd : Bornology.IsBounded F) (hec : IsIntervalLpEquicontinuous F)
    (J : ℝ → Set ℝ) (hJ_sub : ∀ {h : ℝ}, 0 < h → h ≤ T → J h ⊆ Set.Ioo 0 T)
    (hJ_est : ∀ {h : ℝ}, 0 < h → ∀ n : ℕ, ((n : ℝ) + 1) * h ≤ T →
      ∀ {u : ℝ → ℝ}, (∀ t, 0 ≤ u t) → IntegrableOn u (Set.Ioo 0 T) volume →
        ∫ t in J h, u t ≤
          (∫ t in Set.Ioo 0 T, u t) / ((n : ℝ) + 1) +
            ∫ t in Set.Ioo 0 (T - h), |u (t + h) - u t|) :
    TendstoUniformlyOn
      (fun (h : ℝ) (f : Lp B p (volume.restrict (Set.Ioo 0 T))) ↦
        ∫ t in J h, ‖f t‖ ^ p.toReal ∂volume.restrict (Set.Ioo 0 T))
      0 (𝓝[>] 0) F := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases le_or_gt T 0 with hT | hT
  · refine Filter.Eventually.of_forall fun h f _ ↦ ?_
    have hempty : Set.Ioo 0 T = ∅ := Set.Ioo_eq_empty_iff.mpr (not_lt.mpr hT)
    have h0 : (volume.restrict (Set.Ioo 0 T)).restrict (J h) = 0 := by
      rw [hempty, Measure.restrict_empty, Measure.restrict_zero]
    rw [Pi.zero_apply, h0, integral_zero_measure, dist_self]
    exact hε
  set hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hec1 := (isIntervalLpEquicontinuous_iff_integral ENNReal.one_ne_top _).mp
    (hec.normRpow hp hbdd)
  obtain ⟨ρ, hρ, hρF⟩ := hec1 (ε / 2) (half_pos hε)
  obtain ⟨M₀, hM₀⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hbdd
  set M : ℝ := (max M₀ 0) ^ p.toReal
  set n : ℕ := Nat.ceil (2 * M / ε) + 1
  have hn_bound : M / ((n : ℝ) + 1) < ε / 2 := by
    have hn_gt : 2 * M / ε < (n : ℝ) + 1 := by
      dsimp only [n]; push_cast; linarith [Nat.le_ceil (2 * M / ε)]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have := (div_lt_iff₀ hε).mp hn_gt
    linarith
  set δ : ℝ := min ρ (T / ((n : ℝ) + 1))
  have hδ : 0 < δ := lt_min hρ (div_pos hT (by positivity))
  refine eventually_nhdsWithin_iff.mpr
    (Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun h hh_lt hh_pos f hf ↦ ?_⟩)
  rw [mem_Ioi] at hh_pos
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hh_pos] at hh_lt
  have hh_ρ : h < ρ := hh_lt.trans_le (min_le_left _ _)
  have hh_nT : ((n : ℝ) + 1) * h ≤ T := by
    have := hh_lt.le.trans (min_le_right ρ (T / ((n : ℝ) + 1)))
    rwa [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1), mul_comm] at this
  have hh_T : h ≤ T := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hres_eq : ∫ t in J h, ‖f t‖ ^ p.toReal ∂volume.restrict (Set.Ioo 0 T) =
      ∫ t in J h, ‖f t‖ ^ p.toReal := by
    rw [Measure.restrict_restrict_of_subset (hJ_sub hh_pos hh_T)]
  have hI_nonneg : 0 ≤ ∫ t in J h, ‖f t‖ ^ p.toReal :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs, hres_eq, abs_of_nonneg hI_nonneg]
  have hf_int : IntegrableOn (fun t ↦ ‖f t‖ ^ p.toReal) (Set.Ioo 0 T) volume :=
    (Lp.memLp f).integrable_norm_rpow hp0 hp
  have hf_tot : ∫ t in Set.Ioo 0 T, ‖f t‖ ^ p.toReal ≤ M := by
    rw [Lp.integral_norm_rpow_eq_norm_rpow hp0 hp f]
    exact Real.rpow_le_rpow (norm_nonneg _)
      ((mem_closedBall_zero_iff.mp (hM₀ hf)).trans (le_max_left _ _))
      (ENNReal.toReal_pos hp0 hp).le
  set g := Lp.normRpow hp0 hp f
  have hg_diff_eq : ∫ t in Set.Ioo 0 (T - h), |‖f (t + h)‖ ^ p.toReal - ‖f t‖ ^ p.toReal| =
      ∫ t in Set.Ioo 0 (T - h), ‖g (t + h) - g t‖ ^ (1 : ℝ≥0∞).toReal := by
    refine integral_congr_ae ?_
    filter_upwards [ae_eq_comp_add_Ioo_sub hh_pos (Lp.coeFn_normRpow hp0 hp f),
      (Lp.coeFn_normRpow hp0 hp f).filter_mono
        (ae_mono (Measure.restrict_mono (Ioo_sub_subset_Ioo hh_pos) le_rfl))] with t ht1 ht2
    rw [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, ht1, ht2]
  calc ∫ t in J h, ‖f t‖ ^ p.toReal
      ≤ (∫ t in Set.Ioo 0 T, ‖f t‖ ^ p.toReal) / ((n : ℝ) + 1) +
          ∫ t in Set.Ioo 0 (T - h), |‖f (t + h)‖ ^ p.toReal - ‖f t‖ ^ p.toReal| :=
        hJ_est hh_pos n hh_nT (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hf_int
    _ ≤ M / ((n : ℝ) + 1) +
          ∫ t in Set.Ioo 0 (T - h), ‖g (t + h) - g t‖ ^ (1 : ℝ≥0∞).toReal := by
        rw [hg_diff_eq]
        gcongr
    _ < ε / 2 + ε / 2 := add_lt_add hn_bound (hρF h hh_pos hh_ρ g ⟨f, hf, rfl⟩)
    _ = ε := add_halves ε

/-- **Uniform left-tail vanishing on `(0, T)`.** For a bounded and interval `Lᵖ`-equicontinuous
family `F ⊆ Lp B p (volume.restrict (Set.Ioo 0 T))` (`1 ≤ p < ∞`), the left-endpoint `Lᵖ`
integrals `∫ t in Set.Ioo 0 h, ‖f t‖ ^ p.toReal ∂volume.restrict (Set.Ioo 0 T)` tend to `0`
uniformly on `F` as `h → 0⁺`. -/
theorem IsIntervalLpEquicontinuous.tendsto_left_tail {B : Type*} [NormedAddCommGroup B]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {T : ℝ}
    {F : Set (Lp B p (volume.restrict (Set.Ioo 0 T)))}
    (hbdd : Bornology.IsBounded F) (hec : IsIntervalLpEquicontinuous F) :
    TendstoUniformlyOn
      (fun (h : ℝ) (f : Lp B p (volume.restrict (Set.Ioo 0 T))) ↦
        ∫ t in Set.Ioo 0 h, ‖f t‖ ^ p.toReal ∂volume.restrict (Set.Ioo 0 T))
      0 (𝓝[>] 0) F :=
  tendstoUniformlyOn_tail_aux hp hbdd hec (fun h ↦ Set.Ioo 0 h)
    (fun _ hh_T ↦ Set.Ioo_subset_Ioo_right hh_T) fun hh_pos n hh_nT _ hu_nonneg hu_int ↦ by
      simpa only [zero_add] using (setIntegral_Ioo_le_div_add_translate_diff le_rfl hh_pos n
        (by simpa only [zero_add] using hh_nT) hu_nonneg hu_int).1

/-- Volume-measure specialization of `IsIntervalLpEquicontinuous.tendsto_left_tail` when `0 < T`:
`∫ t in Set.Ioo 0 h, ‖f t‖ ^ p.toReal` tends to `0` uniformly on `F` as `h → 0⁺`. -/
theorem IsIntervalLpEquicontinuous.tendsto_left_tail_volume {B : Type*} [NormedAddCommGroup B]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {T : ℝ} (hT : 0 < T)
    {F : Set (Lp B p (volume.restrict (Set.Ioo 0 T)))}
    (hbdd : Bornology.IsBounded F) (hec : IsIntervalLpEquicontinuous F) :
    TendstoUniformlyOn
      (fun (h : ℝ) (f : Lp B p (volume.restrict (Set.Ioo 0 T))) ↦
        ∫ t in Set.Ioo 0 h, ‖f t‖ ^ p.toReal)
      0 (𝓝[>] 0) F := by
  refine (hec.tendsto_left_tail hp hbdd).congr ?_
  filter_upwards [Ioo_mem_nhdsGT hT] with h hh f _
  rw [Measure.restrict_restrict_of_subset (Set.Ioo_subset_Ioo_right hh.2.le)]

/-- **Uniform right-tail vanishing on `(0, T)`.** For a bounded and interval `Lᵖ`-equicontinuous
family `F ⊆ Lp B p (volume.restrict (Set.Ioo 0 T))` (`1 ≤ p < ∞`), the right-endpoint `Lᵖ`
integrals `∫ t in Set.Ioo (T - h) T, ‖f t‖ ^ p.toReal ∂volume.restrict (Set.Ioo 0 T)` tend to
`0` uniformly on `F` as `h → 0⁺`. -/
theorem IsIntervalLpEquicontinuous.tendsto_right_tail {B : Type*} [NormedAddCommGroup B]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {T : ℝ}
    {F : Set (Lp B p (volume.restrict (Set.Ioo 0 T)))}
    (hbdd : Bornology.IsBounded F) (hec : IsIntervalLpEquicontinuous F) :
    TendstoUniformlyOn
      (fun (h : ℝ) (f : Lp B p (volume.restrict (Set.Ioo 0 T))) ↦
        ∫ t in Set.Ioo (T - h) T, ‖f t‖ ^ p.toReal ∂volume.restrict (Set.Ioo 0 T))
      0 (𝓝[>] 0) F :=
  tendstoUniformlyOn_tail_aux hp hbdd hec (fun h ↦ Set.Ioo (T - h) T)
    (fun _ hh_T ↦ Set.Ioo_subset_Ioo_left (sub_nonneg.mpr hh_T))
    fun {h} hh_pos n hh_nT _ hu_nonneg hu_int ↦ by
      set a : ℝ := T - ((n : ℝ) + 1) * h
      have hq := (setIntegral_Ioo_le_div_add_translate_diff (a := a) (sub_nonneg.mpr hh_nT) hh_pos
        n (by linarith) hu_nonneg hu_int).2
      have ha1 : a + (n : ℝ) * h = T - h := by dsimp only [a]; ring
      have ha2 : a + ((n : ℝ) + 1) * h = T := by dsimp only [a]; ring
      rwa [ha1, ha2] at hq

/-- Volume-measure specialization of `IsIntervalLpEquicontinuous.tendsto_right_tail` when
`0 < T`: `∫ t in Set.Ioo (T - h) T, ‖f t‖ ^ p.toReal` tends to `0` uniformly on `F` as
`h → 0⁺`. -/
theorem IsIntervalLpEquicontinuous.tendsto_right_tail_volume {B : Type*} [NormedAddCommGroup B]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {T : ℝ} (hT : 0 < T)
    {F : Set (Lp B p (volume.restrict (Set.Ioo 0 T)))}
    (hbdd : Bornology.IsBounded F) (hec : IsIntervalLpEquicontinuous F) :
    TendstoUniformlyOn
      (fun (h : ℝ) (f : Lp B p (volume.restrict (Set.Ioo 0 T))) ↦
        ∫ t in Set.Ioo (T - h) T, ‖f t‖ ^ p.toReal)
      0 (𝓝[>] 0) F := by
  refine (hec.tendsto_right_tail hp hbdd).congr ?_
  filter_upwards [Ioo_mem_nhdsGT hT] with h hh f _
  rw [Measure.restrict_restrict_of_subset
    (Set.Ioo_subset_Ioo_left (sub_nonneg.mpr hh.2.le))]

private theorem norm_translateLp_extendByZeroRestrict_sub_rpow
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {T h : ℝ} (hh : 0 < h) (hhT : h < T)
    (f : Lp B p (volume.restrict (Set.Ioo 0 T))) :
    ‖(volume : Measure ℝ).translateLp p h
          (TauCeti.extendByZeroRestrict ℝ (volume : Measure ℝ)
            measurableSet_Ioo.nullMeasurableSet f) -
        TauCeti.extendByZeroRestrict ℝ (volume : Measure ℝ)
          measurableSet_Ioo.nullMeasurableSet f‖ ^ p.toReal =
      (∫ s in Set.Ioo 0 h, ‖f s‖ ^ p.toReal) +
        (∫ t in Set.Ioo 0 (T - h), ‖f (t + h) - f t‖ ^ p.toReal) +
        (∫ t in Set.Ioo (T - h) T, ‖f t‖ ^ p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  set hs : NullMeasurableSet (Set.Ioo 0 T) (volume : Measure ℝ) :=
    measurableSet_Ioo.nullMeasurableSet
  set g := TauCeti.extendByZeroRestrict ℝ (volume : Measure ℝ) hs f
  set fbar : ℝ → B := (Set.Ioo 0 T).indicator f
  have hnorm_pow : ‖(volume : Measure ℝ).translateLp p h g - g‖ ^ p.toReal =
      ∫ t : ℝ, ‖fbar (t + h) - fbar t‖ ^ p.toReal := by
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp]
    refine integral_congr_ae ?_
    have hmp := (measurePreserving_add_right (volume : Measure ℝ) h).quasiMeasurePreserving
    filter_upwards [Lp.coeFn_sub ((volume : Measure ℝ).translateLp p h g) g,
      Measure.coeFn_translateLp h g,
      TauCeti.coeFn_extendByZeroRestrict ℝ hs f,
      hmp.ae_eq_comp (TauCeti.coeFn_extendByZeroRestrict ℝ hs f)]
      with t hsub htr hg0 hg1
    simp only [Function.comp_apply, Pi.sub_apply] at hsub htr hg1 ⊢
    rw [hsub, htr, hg0, hg1]
  have hbad_ae : ∀ᵐ t : ℝ, t ∉ ({-h, 0, T - h, T} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp
      ((((finite_singleton T).insert (T - h)).insert 0).insert (-h) |>.measure_zero volume)
  set φ₁ : ℝ → ℝ := (Set.Ioo (-h) 0).indicator fun t ↦ ‖f (t + h)‖ ^ p.toReal
  set φ₂ : ℝ → ℝ := (Set.Ioo 0 (T - h)).indicator fun t ↦ ‖f (t + h) - f t‖ ^ p.toReal
  set φ₃ : ℝ → ℝ := (Set.Ioo (T - h) T).indicator fun t ↦ ‖f t‖ ^ p.toReal
  have hsplit_ae : (fun t ↦ ‖fbar (t + h) - fbar t‖ ^ p.toReal) =ᵐ[volume]
      fun t ↦ φ₁ t + φ₂ t + φ₃ t := by
    filter_upwards [hbad_ae] with t ht
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at ht
    rcases ht with ⟨hne1, hne2, hne3, hne4⟩
    by_cases hm1 : t ∈ Set.Ioo (-h) 0
    · have hmI1 : t + h ∈ Set.Ioo 0 T := ⟨by linarith [hm1.1], by linarith [hm1.2]⟩
      have hnI2 : t ∉ Set.Ioo 0 T := fun hx ↦ by linarith [hx.1, hm1.2]
      have hn2 : t ∉ Set.Ioo 0 (T - h) := fun hx ↦ by linarith [hx.1, hm1.2]
      have hn3 : t ∉ Set.Ioo (T - h) T := fun hx ↦ by linarith [hx.1, hm1.2]
      simp only [fbar, φ₁, φ₂, φ₃, indicator_of_mem hm1, indicator_of_mem hmI1,
        indicator_of_notMem hnI2, indicator_of_notMem hn2, indicator_of_notMem hn3, sub_zero,
        add_zero]
    · by_cases hm2 : t ∈ Set.Ioo 0 (T - h)
      · have hmI1 : t + h ∈ Set.Ioo 0 T := ⟨by linarith [hm2.1], by linarith [hm2.2]⟩
        have hmI2 : t ∈ Set.Ioo 0 T := ⟨hm2.1, by linarith [hm2.2]⟩
        have hn3 : t ∉ Set.Ioo (T - h) T := fun hx ↦ by linarith [hx.1, hm2.2]
        simp only [fbar, φ₁, φ₂, φ₃, indicator_of_notMem hm1, indicator_of_mem hm2,
          indicator_of_mem hmI1, indicator_of_mem hmI2, indicator_of_notMem hn3, zero_add,
          add_zero]
      · by_cases hm3 : t ∈ Set.Ioo (T - h) T
        · have hnI1 : t + h ∉ Set.Ioo 0 T := fun hx ↦ by linarith [hx.2, hm3.1]
          have hmI2 : t ∈ Set.Ioo 0 T := ⟨by linarith [hm3.1], hm3.2⟩
          simp only [fbar, φ₁, φ₂, φ₃, indicator_of_notMem hm1, indicator_of_notMem hm2,
            indicator_of_mem hm3, indicator_of_notMem hnI1, indicator_of_mem hmI2, zero_sub,
            norm_neg, zero_add]
        · have hout : t < -h ∨ T < t := by
            rcases lt_or_gt_of_ne hne1 with h1 | h1
            · exact Or.inl h1
            · rcases lt_or_gt_of_ne hne2 with h2 | h2
              · exact False.elim (hm1 ⟨h1, h2⟩)
              · rcases lt_or_gt_of_ne hne3 with h3 | h3
                · exact False.elim (hm2 ⟨h2, h3⟩)
                · rcases lt_or_gt_of_ne hne4 with h4 | h4
                  · exact False.elim (hm3 ⟨h3, h4⟩)
                  · exact Or.inr h4
          have hnI1 : t + h ∉ Set.Ioo 0 T := fun hx ↦
            hout.elim (fun hl ↦ by linarith [hx.1]) (fun hr ↦ by linarith [hx.2])
          have hnI2 : t ∉ Set.Ioo 0 T := fun hx ↦
            hout.elim (fun hl ↦ by linarith [hx.1]) (fun hr ↦ by linarith [hx.2])
          simp only [fbar, φ₁, φ₂, φ₃, indicator_of_notMem hm1, indicator_of_notMem hm2,
            indicator_of_notMem hm3, indicator_of_notMem hnI1, indicator_of_notMem hnI2, sub_self,
            norm_zero, Real.zero_rpow hr0.ne', add_zero]
  have hφ₁_eq : φ₁ = fun t ↦ ((Set.Ioo 0 h).indicator fun s ↦ ‖f s‖ ^ p.toReal) (t + h) := by
    ext t
    have hmem : t ∈ Set.Ioo (-h) 0 ↔ t + h ∈ Set.Ioo 0 h :=
      ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    by_cases ht : t ∈ Set.Ioo (-h) 0
    · simp only [φ₁, Set.indicator_of_mem ht, Set.indicator_of_mem (hmem.mp ht)]
    · simp only [φ₁, Set.indicator_of_notMem ht, Set.indicator_of_notMem (mt hmem.mpr ht)]
  have hf_int_T : IntegrableOn (fun s ↦ ‖f s‖ ^ p.toReal) (Set.Ioo 0 T) volume :=
    (Lp.memLp f).integrable_norm_rpow hp0 hp
  have hφ₁_int : Integrable φ₁ volume := by
    rw [hφ₁_eq]
    exact ((hf_int_T.mono_set (Set.Ioo_subset_Ioo_right hhT.le)).integrable_indicator
      measurableSet_Ioo).comp_add_right h
  have hφ₂_int : Integrable φ₂ volume :=
    IntegrableOn.integrable_indicator
      ((memLp_sub_comp_add_Ioo_sub hh f).integrable_norm_rpow hp0 hp) measurableSet_Ioo
  have hφ₃_int : Integrable φ₃ volume :=
    (hf_int_T.mono_set (Set.Ioo_subset_Ioo_left (sub_nonneg.mpr hhT.le))).integrable_indicator
      measurableSet_Ioo
  have h12 : Integrable (fun t ↦ φ₁ t + φ₂ t) volume := hφ₁_int.add hφ₂_int
  rw [hnorm_pow, integral_congr_ae hsplit_ae, integral_add h12 hφ₃_int,
    integral_add hφ₁_int hφ₂_int, hφ₁_eq, integral_add_right_eq_self _ h,
    integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo,
    integral_indicator measurableSet_Ioo]

/-- **Zero-extension `Lᵖ`-equicontinuity theorem.** If `F ⊆ Lp B p (volume.restrict (Set.Ioo 0 T))`
(`1 ≤ p < ∞`) is bounded and interval `Lᵖ`-equicontinuous, then its zero extension
`TauCeti.extendByZeroRestrict ℝ volume measurableSet_Ioo.nullMeasurableSet '' F` is
`Lᵖ`-equicontinuous in `Lp B p (volume : Measure ℝ)`. -/
theorem IsIntervalLpEquicontinuous.isLpEquicontinuous_extendByZeroRestrict
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {T : ℝ} {F : Set (Lp B p (volume.restrict (Set.Ioo 0 T)))}
    (hbdd : Bornology.IsBounded F) (hec : IsIntervalLpEquicontinuous F) :
    IsLpEquicontinuous
      (TauCeti.extendByZeroRestrict ℝ (volume : Measure ℝ)
        measurableSet_Ioo.nullMeasurableSet '' F) := by
  set hs : NullMeasurableSet (Set.Ioo 0 T) (volume : Measure ℝ) :=
    measurableSet_Ioo.nullMeasurableSet
  rcases le_or_gt T 0 with hT | hT
  · refine (isLpEquicontinuous_singleton hp (0 : Lp B p (volume : Measure ℝ))).subset ?_
    rintro _ ⟨f, -, rfl⟩
    rw [mem_singleton_iff]
    have hempty : Set.Ioo 0 T = ∅ := Set.Ioo_eq_empty_iff.mpr (not_lt.mpr hT)
    refine Lp.ext ?_
    filter_upwards [TauCeti.coeFn_extendByZeroRestrict ℝ hs f,
      Lp.coeFn_zero B p (volume : Measure ℝ)] with t ht h0
    simp only [ht, hempty, indicator_empty, h0, Pi.zero_apply]
  have hr0 : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  rw [isLpEquicontinuous_def]
  intro ε hε
  set η : ℝ := ε ^ p.toReal / 3
  have hη : 0 < η := by positivity
  obtain ⟨δL, hδL, hL⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((Metric.tendstoUniformlyOn_iff.mp (hec.tendsto_left_tail_volume hp hT hbdd)) η hη))
  obtain ⟨δR, hδR, hR⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((Metric.tendstoUniformlyOn_iff.mp (hec.tendsto_right_tail_volume hp hT hbdd)) η hη))
  obtain ⟨δM, hδM, hM⟩ := (isIntervalLpEquicontinuous_iff_integral hp F).mp hec η hη
  set δ : ℝ := min (min δL δR) (min δM T)
  have hδ : 0 < δ := lt_min (lt_min hδL hδR) (lt_min hδM hT)
  have hpos_bound : ∀ h : ℝ, 0 < h → h < δ → ∀ f ∈ F,
      ‖(volume : Measure ℝ).translateLp p h
            (TauCeti.extendByZeroRestrict ℝ (volume : Measure ℝ) hs f) -
          TauCeti.extendByZeroRestrict ℝ (volume : Measure ℝ) hs f‖ < ε := fun h hh hlt f hf ↦ by
    have hhL : dist h 0 < δL := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hh]
      exact hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hhR : dist h 0 < δR := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hh]
      exact hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hhM : h < δM := hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hhT : h < T := hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hL_lt : ∫ s in Set.Ioo 0 h, ‖f s‖ ^ p.toReal < η := by
      have hd := hL hhL hh f hf
      rwa [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs,
        abs_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at hd
    have hR_lt : ∫ t in Set.Ioo (T - h) T, ‖f t‖ ^ p.toReal < η := by
      have hd := hR hhR hh f hf
      rwa [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs,
        abs_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at hd
    refine (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le hr0).mp ?_
    rw [norm_translateLp_extendByZeroRestrict_sub_rpow hp hh hhT f]
    have hM_lt := hM h hh hhM f hf
    dsimp only [η] at hL_lt hM_lt hR_lt
    linarith
  refine ⟨δ, hδ, ?_⟩
  rintro h hh _ ⟨f, hf, rfl⟩
  rcases lt_trichotomy h 0 with hneg | rfl | hpos
  · have hpos' : 0 < -h := neg_pos.mpr hneg
    have hlt' : -h < δ := by rwa [Real.norm_eq_abs, abs_of_neg hneg] at hh
    set g := TauCeti.extendByZeroRestrict ℝ (volume : Measure ℝ) hs f
    have hiso : ‖(volume : Measure ℝ).translateLp p h g - g‖ =
        ‖(volume : Measure ℝ).translateLp p (-h) g - g‖ := by
      calc ‖(volume : Measure ℝ).translateLp p h g - g‖
          = ‖(volume : Measure ℝ).translateLp p (-h)
              ((volume : Measure ℝ).translateLp p h g - g)‖ :=
            (LinearIsometryEquiv.norm_map _ _).symm
        _ = ‖g - (volume : Measure ℝ).translateLp p (-h) g‖ := by
            rw [map_sub, ← LinearIsometryEquiv.trans_apply, ← Measure.translateLp_add,
              neg_add_cancel, Measure.translateLp_zero]
        _ = ‖(volume : Measure ℝ).translateLp p (-h) g - g‖ := norm_sub_rev _ _
    rw [hiso]
    exact hpos_bound (-h) hpos' hlt' f hf
  · simpa only [Measure.translateLp_zero, sub_self, norm_zero] using hε
  · exact hpos_bound h hpos (by rwa [Real.norm_eq_abs, abs_of_pos hpos] at hh) f hf

/-- For any bounded family `F ⊆ Lp B p (volume.restrict (Set.Ioo 0 T))` (`1 ≤ p < ∞`), whole-line
`Lᵖ`-equicontinuity of
`TauCeti.extendByZeroRestrict ℝ volume measurableSet_Ioo.nullMeasurableSet '' F` is equivalent to
interval `Lᵖ`-equicontinuity of `F`. -/
theorem isLpEquicontinuous_extendByZeroRestrict_iff_of_isBounded
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {T : ℝ} {F : Set (Lp B p (volume.restrict (Set.Ioo 0 T)))}
    (hbdd : Bornology.IsBounded F) :
    IsLpEquicontinuous
        (TauCeti.extendByZeroRestrict ℝ (volume : Measure ℝ)
          measurableSet_Ioo.nullMeasurableSet '' F) ↔
      IsIntervalLpEquicontinuous F :=
  ⟨IsIntervalLpEquicontinuous.of_extendByZeroRestrict,
    fun hec ↦ hec.isLpEquicontinuous_extendByZeroRestrict hp hbdd⟩

end ZeroExtensionEquicontinuity

/-! ### 5. Sharpness Counterexample: Unbounded Constant Family on `(0, 1)` -/

section SharpnessCounterexample

/-- The unbounded family of constant functions `n • 1_{(0, 1)}` (`n : ℕ`) in
`Lp ℝ 1 (volume.restrict (Set.Ioo 0 1))`. -/
def unboundedConstIoo : Set (Lp ℝ 1 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
  Set.range fun n : ℕ ↦
    (n : ℝ) • indicatorConstLp 1 (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
      MeasurableSet.univ (measure_ne_top _ _) (1 : ℝ)

/-- Definitional unfolding of `MeasureTheory.unboundedConstIoo`. -/
theorem unboundedConstIoo_def :
    unboundedConstIoo =
      Set.range fun n : ℕ ↦
        (n : ℝ) • indicatorConstLp 1 (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
          MeasurableSet.univ (measure_ne_top _ _) (1 : ℝ) := by
  rfl

/-- Membership characterization for `MeasureTheory.unboundedConstIoo`. -/
@[simp, grind =]
theorem mem_unboundedConstIoo_iff {f : Lp ℝ 1 (volume.restrict (Set.Ioo (0 : ℝ) 1))} :
    f ∈ unboundedConstIoo ↔
      ∃ n : ℕ, (n : ℝ) • indicatorConstLp 1 (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
        MeasurableSet.univ (measure_ne_top _ _) (1 : ℝ) = f := by
  rfl

private def constIooElem (n : ℕ) : Lp ℝ 1 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  (n : ℝ) • indicatorConstLp 1 (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
    MeasurableSet.univ (measure_ne_top _ _) (1 : ℝ)

private theorem coeFn_constIooElem (n : ℕ) :
    (constIooElem n : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun _ ↦ (n : ℝ) := by
  set χ := indicatorConstLp 1 (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
    MeasurableSet.univ (measure_ne_top _ _) (1 : ℝ)
  filter_upwards [Lp.coeFn_smul (n : ℝ) χ,
    indicatorConstLp_coeFn (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (p := 1)
      (hs := MeasurableSet.univ) (hμs := measure_ne_top _ _) (c := (1 : ℝ))]
    with t hsmul hχ
  dsimp only [constIooElem]
  rw [hsmul, Pi.smul_apply, hχ, Set.indicator_of_mem (mem_univ t), smul_eq_mul, mul_one]

/-- The family `unboundedConstIoo` is unbounded in `L¹(0, 1; ℝ)`. -/
theorem not_isBounded_unboundedConstIoo : ¬ Bornology.IsBounded unboundedConstIoo := by
  intro hbdd
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hbdd
  set n : ℕ := Nat.ceil (max M 0) + 1
  have hle : ‖constIooElem n‖ ≤ M := mem_closedBall_zero_iff.mp (hM ⟨n, rfl⟩)
  have hnorm : ‖constIooElem n‖ = (n : ℝ) := by
    dsimp only [constIooElem]
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n),
      norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top,
      measureReal_restrict_apply_univ, measureReal_def, Real.volume_Ioo]
    simp only [sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, div_one, Real.one_rpow,
      norm_one, mul_one]
  have hgt : M < (n : ℝ) := by
    dsimp only [n]; push_cast; linarith [Nat.le_ceil (max M 0), le_max_left M 0]
  linarith

/-- Every constant function on `(0, 1)` has zero interior shift increments, so
`unboundedConstIoo` is interval `L¹`-equicontinuous despite being unbounded. -/
theorem isIntervalLpEquicontinuous_unboundedConstIoo :
    IsIntervalLpEquicontinuous unboundedConstIoo := by
  intro ε hε
  refine ⟨1, one_pos, ?_⟩
  rintro h hh - _ ⟨n, rfl⟩
  have hzero : (fun t ↦ constIooElem n (t + h) - constIooElem n t) =ᵐ[
      volume.restrict (Set.Ioo 0 (1 - h))] 0 := by
    filter_upwards [ae_eq_comp_add_Ioo_sub hh (coeFn_constIooElem n),
      (coeFn_constIooElem n).filter_mono
        (ae_mono (Measure.restrict_mono (Ioo_sub_subset_Ioo hh) le_rfl))] with t ht1 ht2
    rw [ht1, ht2, sub_self, Pi.zero_apply]
  change eLpNorm (fun t ↦ constIooElem n (t + h) - constIooElem n t) 1
      (volume.restrict (Set.Ioo 0 (1 - h))) < ENNReal.ofReal ε
  rw [eLpNorm_congr_ae hzero, eLpNorm_zero]
  exact ENNReal.ofReal_pos.mpr hε

/-- Extending `unboundedConstIoo` by zero to `ℝ` destroys `L¹`-equicontinuity, showing that
`Bornology.IsBounded F` is essential in
`IsIntervalLpEquicontinuous.isLpEquicontinuous_extendByZeroRestrict`. -/
theorem not_isLpEquicontinuous_extendByZeroRestrict_unboundedConstIoo :
    ¬ IsLpEquicontinuous
      (TauCeti.extendByZeroRestrict ℝ (volume : Measure ℝ)
        measurableSet_Ioo.nullMeasurableSet '' unboundedConstIoo) := by
  intro hec
  set hs : NullMeasurableSet (Set.Ioo (0 : ℝ) 1) (volume : Measure ℝ) :=
    measurableSet_Ioo.nullMeasurableSet
  obtain ⟨δ, hδ, hδF⟩ := (isLpEquicontinuous_def _).mp hec 1 one_pos
  set h : ℝ := min (δ / 2) (1 / 2)
  have hh_pos : 0 < h := lt_min (half_pos hδ) (by positivity)
  have hh_δ : ‖h‖ < δ := by
    rw [Real.norm_eq_abs, abs_of_pos hh_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hh_lt1 : h < 1 := (min_le_right _ _).trans_lt (by norm_num)
  set n : ℕ := Nat.ceil (1 / h) + 1
  have hn_gt : 1 < (n : ℝ) * h := by
    have h1 : 1 / h < (n : ℝ) := by dsimp only [n]; push_cast; linarith [Nat.le_ceil (1 / h)]
    rwa [div_lt_iff₀ hh_pos] at h1
  set g := TauCeti.extendByZeroRestrict ℝ (volume : Measure ℝ) hs (constIooElem n)
  have hlt := hδF h hh_δ g ⟨constIooElem n, ⟨n, rfl⟩, rfl⟩
  have hdecomp := norm_translateLp_extendByZeroRestrict_sub_rpow ENNReal.one_ne_top hh_pos hh_lt1
    (constIooElem n)
  have hleft_eq : ∫ s in Set.Ioo 0 h, ‖constIooElem n s‖ ^ (1 : ℝ≥0∞).toReal = (n : ℝ) * h := by
    have hcongr : ∫ s in Set.Ioo 0 h, ‖constIooElem n s‖ ^ (1 : ℝ≥0∞).toReal =
        ∫ _ in Set.Ioo 0 h, (n : ℝ) :=
      integral_congr_ae (((coeFn_constIooElem n).filter_mono
        (ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hh_lt1.le) le_rfl))).mono
        fun _ hs ↦ by
          dsimp only
          rw [hs, ENNReal.toReal_one, Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg n)])
    rw [hcongr, setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hh_pos.le, mul_comm]
  have hmid_nn : 0 ≤ ∫ t in Set.Ioo 0 (1 - h),
      ‖constIooElem n (t + h) - constIooElem n t‖ ^ (1 : ℝ≥0∞).toReal :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hright_nn : 0 ≤ ∫ t in Set.Ioo (1 - h) 1, ‖constIooElem n t‖ ^ (1 : ℝ≥0∞).toReal :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hpow1 : ‖(volume : Measure ℝ).translateLp 1 h g - g‖ ^ (1 : ℝ≥0∞).toReal =
      ‖(volume : Measure ℝ).translateLp 1 h g - g‖ := by
    rw [ENNReal.toReal_one, Real.rpow_one]
  linarith

end SharpnessCounterexample

end MeasureTheory
