module

public import PaperLib.Probability.BrownianExcursion.Defs
public import PaperLib.Probability.BrownianMotion.ExcursionPath
public import PaperLib.Probability.Permuton.BrownianSeparable

import PaperLib.Probability.BrownianMotion.BrownianExcursion.PathRegularity
import PaperLib.Probability.Combinatorics.Permuton.LawDeterminacy
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Almost-Sure Graph-Bijection Representation of Biased Brownian Separable Permutons

This module proves Maazoun's almost-sure graph-bijection theorem for the biased Brownian separable
permuton laws `ProbabilityTheory.biasedBrownianSeparablePermutonLaw p` (`p : unitInterval`)
under standard Lean axioms:

1. **Agreement of leftmost minimizers**: `excursionLeftArgmin_coe_eq_intervalArgmin` identifies
   the clamped real leftmost minimizer `excursionLeftArgmin` with `intervalArgmin` on subintervals
   of `unitInterval`.
2. **Almost-sure bijection property of the excursion order-level map**:
   `ae_isAEMeasurePreservingBijection_orderLevelFun_excursionSignedRel` proves that for every
   `p : unitInterval` and `(stdBrownianExcursionMeasure ⊗ bernoulliSeqMeasure p)`-almost every
   `(e, ω)`, the level function `orderLevelFun (excursionSignedRel e ω)` is an almost-everywhere
   measure-preserving bijection on `[0, 1]`.
3. **Almost-sure graph-bijection representation**: `ae_graphBijection_biasedBrownianSeparable`
   pushes this result forward along `biasedBrownianSeparableSample` using Borel measurability of
   the graph-bijection locus (`measurableSet_exists_isAEMeasurePreservingBijection`) to show that
   almost every sample from `biasedBrownianSeparablePermutonLaw p` is of the form
   `Permuton.ofMeasurePreserving f hf.measurePreserving` for some
   `IsAEMeasurePreservingBijection f`.

## Main declarations

* `ProbabilityTheory.excursionLeftArgmin_coe_eq_intervalArgmin`
* `ProbabilityTheory.ae_isAEMeasurePreservingBijection_orderLevelFun_excursionSignedRel`
* `ProbabilityTheory.ae_graphBijection_biasedBrownianSeparable`
-/

public section

noncomputable section

open Filter Function MeasureTheory PaperLib ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Minimizer Agreement and Deterministic Order Helpers -/

/-- On any `a ≤ b` in `unitInterval`, `excursionLeftArgmin e (a : ℝ) (b : ℝ)` coincides with
`(intervalArgmin e a b : ℝ)`. -/
theorem excursionLeftArgmin_coe_eq_intervalArgmin (e : C(unitInterval, ℝ))
    {a b : unitInterval} (hab : a ≤ b) :
    excursionLeftArgmin e (a : ℝ) (b : ℝ) = (intervalArgmin e a b : ℝ) := by
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := a.property.1
  have hb1 : (b : ℝ) ≤ 1 := b.property.2
  have hab' : (a : ℝ) ≤ (b : ℝ) := hab
  have hm1 : excursionLeftArgmin e (a : ℝ) (b : ℝ) ∈ Set.Icc (a : ℝ) (b : ℝ) :=
    excursionLeftArgmin_mem_Icc e ha0 hab' hb1
  have hm2 : intervalArgmin e a b ∈ Set.Icc a b := intervalArgmin_mem_Icc e hab
  let m1u : unitInterval :=
    ⟨excursionLeftArgmin e (a : ℝ) (b : ℝ), excursionLeftArgmin_mem_unitInterval e (a : ℝ) (b : ℝ)⟩
  have hm1u : m1u ∈ Set.Icc a b := hm1
  have h1 : e m1u ≤ e (intervalArgmin e a b) :=
    excursionLeftArgmin_le_on_Icc e ha0 hab' hb1 ⟨hm2.1, hm2.2⟩
  have h2 : e (intervalArgmin e a b) ≤ e m1u := apply_intervalArgmin_le e hab hm1u
  have heq : e m1u = sInf (e '' Set.Icc a b) :=
    (le_antisymm h1 h2).trans (apply_intervalArgmin_eq_sInf e hab)
  have hle1 : (intervalArgmin e a b : ℝ) ≤ excursionLeftArgmin e (a : ℝ) (b : ℝ) :=
    intervalArgmin_le_of_eq_sInf e hab hm1u heq
  have hle2 : excursionLeftArgmin e (a : ℝ) (b : ℝ) ≤ (intervalArgmin e a b : ℝ) := by
    refine excursionLeftArgmin_le_of_isMin_on_Icc e ha0 hab' hb1 ⟨hm2.1, hm2.2⟩ fun w hw ↦ ?_
    have hw01 : w ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.trans hw.1, hw.2.trans hb1⟩
    rw [Set.projIcc_of_mem zero_le_one (intervalArgmin e a b).property,
      Set.projIcc_of_mem zero_le_one hw01]
    exact apply_intervalArgmin_le e hab ⟨hw.1, hw.2⟩
  exact le_antisymm hle2 hle1

private lemma excursionSignedRel_irrefl (e : C(unitInterval, ℝ)) (ω : ℕ → Bool) (x : ℝ) :
    ¬ excursionSignedRel e ω x x := by
  simp [excursionSignedRel_def]

private lemma excursionSignedRel_total_asym_on_Icc (e : C(unitInterval, ℝ)) (ω : ℕ → Bool)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hxy : x ≠ y) :
    (excursionSignedRel e ω x y ∧ ¬ excursionSignedRel e ω y x) ∨
      (excursionSignedRel e ω y x ∧ ¬ excursionSignedRel e ω x y) := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt <;> rw [excursionSignedRel_def, excursionSignedRel_def]
  · simp only [hx, hy, and_self, ↓reduceIte, hlt, hlt.not_gt]
    cases excursionSign e ω (excursionLeftArgmin e x y) <;> simp
  · simp only [hx, hy, and_self, ↓reduceIte, hgt, hgt.not_gt]
    cases excursionSign e ω (excursionLeftArgmin e y x) <;> simp

private lemma excursionSignedRel_asym_on_Icc (e : C(unitInterval, ℝ)) (ω : ℕ → Bool)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hxy : excursionSignedRel e ω x y) : ¬ excursionSignedRel e ω y x := by
  by_cases hne : x = y
  · subst hne; exact excursionSignedRel_irrefl e ω x
  · exact (excursionSignedRel_total_asym_on_Icc e ω hx hy hne).elim And.right
      fun ⟨_, h⟩ ↦ absurd hxy h

private lemma not_three_cycle_ordered (e : C(unitInterval, ℝ)) (ω : ℕ → Bool)
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hc : c ≤ 1) :
    ¬ (excursionSignedRel e ω a b ∧ excursionSignedRel e ω b c ∧ excursionSignedRel e ω c a) ∧
      ¬ (excursionSignedRel e ω c b ∧ excursionSignedRel e ω b a ∧ excursionSignedRel e ω a c) := by
  have hac := hab.trans hbc
  have ha_m : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, hac.le.trans hc⟩
  have hb_m : b ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.trans hab.le, hbc.le.trans hc⟩
  have hc_m : c ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.trans hac.le, hc⟩
  have htri := excursionLeftArgmin_trichotomy e ha hab.le hbc.le hc
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ ?_⟩ <;> rw [excursionSignedRel_def] at h1 h2 h3
  · simp only [ha_m, hb_m, hc_m, and_self, ↓reduceIte, hab, hbc, hac, hac.not_gt] at h1 h2 h3
    rcases htri with heq | heq <;> rw [heq] at h3 <;> simp [h1, h2] at h3
  · simp only [ha_m, hb_m, hc_m, and_self, ↓reduceIte, hab, hbc, hac, hab.not_gt, hbc.not_gt]
      at h1 h2 h3
    rcases htri with heq | heq <;> rw [heq] at h3 <;> simp [h1, h2] at h3

private lemma excursionSignedRel_trans_on_Icc (e : C(unitInterval, ℝ)) (ω : ℕ → Bool)
    {x y z : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hxy : excursionSignedRel e ω x y) (hyz : excursionSignedRel e ω y z) :
    excursionSignedRel e ω x z := by
  have hne_xy : x ≠ y := fun h ↦ excursionSignedRel_irrefl e ω x (h ▸ hxy)
  have hne_yz : y ≠ z := fun h ↦ excursionSignedRel_irrefl e ω y (h ▸ hyz)
  have hne_xz : x ≠ z := fun h ↦ by subst h; exact excursionSignedRel_asym_on_Icc e ω hx hy hxy hyz
  by_contra hnot_xz
  have hzx := (excursionSignedRel_total_asym_on_Icc e ω hx hz hne_xz).elim
    (fun ⟨h, _⟩ ↦ absurd h hnot_xz) And.left
  rcases lt_or_gt_of_ne hne_xy with h1 | h1 <;> rcases lt_or_gt_of_ne hne_yz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hne_xz with h3 | h3
  · exact (not_three_cycle_ordered e ω hx.1 h1 h2 hz.2).1 ⟨hxy, hyz, hzx⟩
  · linarith
  · exact (not_three_cycle_ordered e ω hx.1 h3 h2 hy.2).2 ⟨hyz, hzx, hxy⟩
  · exact (not_three_cycle_ordered e ω hz.1 h3 h1 hy.2).1 ⟨hzx, hxy, hyz⟩
  · exact (not_three_cycle_ordered e ω hy.1 h1 h3 hz.2).2 ⟨hzx, hxy, hyz⟩
  · exact (not_three_cycle_ordered e ω hy.1 h2 h3 hx.2).1 ⟨hyz, hzx, hxy⟩
  · linarith
  · exact (not_three_cycle_ordered e ω hz.1 h2 h1 hx.2).2 ⟨hxy, hyz, hzx⟩

private lemma excursionLeftArgmin_eq_of_le_left {e : C(unitInterval, ℝ)} {x z y : ℝ}
    (hx : 0 ≤ x) (hxz : x ≤ z) (hzm : z ≤ excursionLeftArgmin e x y) (hxy : x ≤ y) (hy : y ≤ 1) :
    excursionLeftArgmin e z y = excursionLeftArgmin e x y := by
  have hm_mem := excursionLeftArgmin_mem_Icc e hx hxy hy
  have hzy : z ≤ y := hzm.trans hm_mem.2
  have hz0 : 0 ≤ z := hx.trans hxz
  have hm'_mem := excursionLeftArgmin_mem_Icc e hz0 hzy hy
  have hle1 : excursionLeftArgmin e z y ≤ excursionLeftArgmin e x y := by
    refine excursionLeftArgmin_le_of_isMin_on_Icc e hz0 hzy hy ⟨hzm, hm_mem.2⟩ fun w hw ↦ ?_
    rw [Set.projIcc_of_mem zero_le_one (excursionLeftArgmin_mem_unitInterval e x y),
      Set.projIcc_of_mem zero_le_one ⟨hz0.trans hw.1, hw.2.trans hy⟩]
    exact excursionLeftArgmin_le_on_Icc e hx hxy hy ⟨hxz.trans hw.1, hw.2⟩
  have hle2 : excursionLeftArgmin e x y ≤ excursionLeftArgmin e z y := by
    refine excursionLeftArgmin_le_of_isMin_on_Icc e hx hxy hy
      ⟨hxz.trans hm'_mem.1, hm'_mem.2⟩ fun w hw ↦ ?_
    rw [Set.projIcc_of_mem zero_le_one (excursionLeftArgmin_mem_unitInterval e z y),
      Set.projIcc_of_mem zero_le_one ⟨hx.trans hw.1, hw.2.trans hy⟩]
    exact (excursionLeftArgmin_le_on_Icc e hz0 hzy hy ⟨hzm, hm_mem.2⟩).trans
      (excursionLeftArgmin_le_on_Icc e hx hxy hy hw)
  exact le_antisymm hle1 hle2

private lemma excursionLeftArgmin_eq_of_unique_min {e : C(unitInterval, ℝ)} {a b : unitInterval}
    (hab : a ≤ b)
    (huniq : ∀ t ∈ Set.Icc a b, e t = sInf (e '' Set.Icc a b) → t = intervalArgmin e a b)
    {c d : ℝ} (hac : (a : ℝ) ≤ c) (hcu : c ≤ (intervalArgmin e a b : ℝ))
    (hud : (intervalArgmin e a b : ℝ) ≤ d) (hdb : d ≤ (b : ℝ)) :
    excursionLeftArgmin e c d = (intervalArgmin e a b : ℝ) := by
  have hc0 : 0 ≤ c := a.property.1.trans hac
  have hcd : c ≤ d := hcu.trans hud
  have hd1 : d ≤ 1 := hdb.trans b.property.2
  have hm := excursionLeftArgmin_mem_Icc e hc0 hcd hd1
  let mu : unitInterval := ⟨excursionLeftArgmin e c d, excursionLeftArgmin_mem_unitInterval e c d⟩
  have hmu : mu ∈ Set.Icc a b := ⟨hac.trans hm.1, hm.2.trans hdb⟩
  have h1 : e mu ≤ e (intervalArgmin e a b) :=
    excursionLeftArgmin_le_on_Icc e hc0 hcd hd1 ⟨hcu, hud⟩
  have h2 : e (intervalArgmin e a b) ≤ e mu := apply_intervalArgmin_le e hab hmu
  have heq : e mu = sInf (e '' Set.Icc a b) :=
    (le_antisymm h1 h2).trans (apply_intervalArgmin_eq_sInf e hab)
  exact congrArg Subtype.val (huniq mu hmu heq)

/-! ### 2. Extremal Cases `p = 0` and `p = 1` -/

private lemma isAEMeasurePreservingBijection_orderLevelFun_const_false (e : C(unitInterval, ℝ)) :
    IsAEMeasurePreservingBijection (orderLevelFun (excursionSignedRel e (fun _ ↦ false))) := by
  have hrel : excursionSignedRel e (fun _ ↦ false) = ((· < ·) : ℝ → ℝ → Prop) := by
    ext x y; rw [excursionSignedRel_def]; simp only [excursionSign_const]
    by_cases hmem : x ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ Set.Icc (0 : ℝ) 1
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hmem hn]
      rcases lt_trichotomy x y with h | rfl | h
      · simp [h]
      · simp
      · simp [h, h.not_gt]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]
  have hord := isAEContinuumTotalOrder_excursionSignedRel e (fun _ ↦ false)
  have hmeas : Measurable (orderLevelFun (excursionSignedRel e (fun _ ↦ false))) :=
    measurable_orderLevelFun hord.measurableSet
  refine (isAEMeasurePreservingBijection_def _).mpr
    ⟨hmeas, ⟨hmeas, map_orderLevelFun_eq_unitUniformMeasure hord⟩,
      ⟨∅, MeasurableSet.empty, measure_empty, fun x hx y hy hxy ↦ ?_⟩⟩
  rw [hrel, orderLevelFun_lt_eq_on_Icc hx.1, orderLevelFun_lt_eq_on_Icc hy.1] at hxy
  exact hxy

private lemma orderLevelFun_const_true_on_Icc (e : C(unitInterval, ℝ)) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    orderLevelFun (excursionSignedRel e (fun _ ↦ true)) t = 1 - t := by
  have hset : {z : ℝ | excursionSignedRel e (fun _ ↦ true) z t} ∩ Set.Icc (0 : ℝ) 1 =
      Set.Ioc t 1 := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, excursionSignedRel_def,
      excursionSign_const]
    refine ⟨fun ⟨hrel, hz⟩ ↦ ?_, fun hz ↦ ?_⟩
    · simp only [hz, ht, and_self, ↓reduceIte] at hrel
      rcases lt_trichotomy z t with hzt | rfl | htz
      · simp [hzt] at hrel
      · simp at hrel
      · exact ⟨htz, hz.2⟩
    · have hz01 : z ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.trans hz.1.le, hz.2⟩
      exact ⟨by simp [hz01, ht, hz.1, hz.1.not_gt], hz01⟩
  rw [orderLevelFun_def, measureReal_def, unitUniformMeasure_def,
    Measure.restrict_apply' measurableSet_Icc, hset, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]

private lemma isAEMeasurePreservingBijection_orderLevelFun_const_true (e : C(unitInterval, ℝ)) :
    IsAEMeasurePreservingBijection (orderLevelFun (excursionSignedRel e (fun _ ↦ true))) := by
  have hord := isAEContinuumTotalOrder_excursionSignedRel e (fun _ ↦ true)
  have hmeas : Measurable (orderLevelFun (excursionSignedRel e (fun _ ↦ true))) :=
    measurable_orderLevelFun hord.measurableSet
  refine (isAEMeasurePreservingBijection_def _).mpr
    ⟨hmeas, ⟨hmeas, map_orderLevelFun_eq_unitUniformMeasure hord⟩,
      ⟨∅, MeasurableSet.empty, measure_empty, fun x hx y hy hxy ↦ ?_⟩⟩
  rw [orderLevelFun_const_true_on_Icc e hx.1, orderLevelFun_const_true_on_Icc e hy.1] at hxy
  linarith

/-! ### 3. Explicit Borel Bad Set, Joint Measurability, and Deterministic Injectivity -/

private abbrev RatOpenUnit : Type := {q : ℚ // (0 : ℚ) < q ∧ q < 1}

private def badLeftMin (e : C(unitInterval, ℝ)) (q : ℝ) : Set ℝ :=
  {x ∈ Set.Ioo (0 : ℝ) q | excursionLeftArgmin e x q = x}

private def badZeroFalse (e : C(unitInterval, ℝ)) (ω : ℕ → Bool) (q : ℝ) : Set ℝ :=
  {x ∈ Set.Ioo (0 : ℝ) q |
    unitUniformMeasure {z : ℝ | x < z ∧ z < excursionLeftArgmin e x q ∧
      excursionSignedRel e ω x z} = 0}

private def badZeroTrue (e : C(unitInterval, ℝ)) (ω : ℕ → Bool) (q : ℝ) : Set ℝ :=
  {x ∈ Set.Ioo (0 : ℝ) q |
    unitUniformMeasure {z : ℝ | x < z ∧ z < excursionLeftArgmin e x q ∧
      excursionSignedRel e ω z x} = 0}

private def excursionBadSet (e : C(unitInterval, ℝ)) (ω : ℕ → Bool) : Set ℝ :=
  ({0, 1} : Set ℝ) ∪ ⋃ q : RatOpenUnit,
    (badLeftMin e (q.val : ℝ) ∪ badZeroFalse e ω (q.val : ℝ) ∪ badZeroTrue e ω (q.val : ℝ))

private lemma measurableSet_badLeftMin_uncurry (q : ℝ) :
    MeasurableSet {p : (C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ | p.2 ∈ badLeftMin p.1.1 q} := by
  have h1 : MeasurableSet {p : (C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ | p.2 ∈ Set.Ioo (0 : ℝ) q} :=
    measurableSet_Ioo.preimage measurable_snd
  have harg : Measurable (fun p : (C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ ↦
      excursionLeftArgmin p.1.1 p.2 q) :=
    measurable_excursionLeftArgmin.comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.prodMk measurable_const))
  have h2 : MeasurableSet {p : (C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ |
      excursionLeftArgmin p.1.1 p.2 q = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet.preimage (harg.prodMk measurable_snd)
  exact h1.inter h2

private lemma measurableSet_badZeroFalse_uncurry (q : ℝ) :
    MeasurableSet {p : (C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ |
      p.2 ∈ badZeroFalse p.1.1 p.1.2 q} := by
  let S : Set (((C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ) × ℝ) :=
    {r | r.1.2 < r.2 ∧ r.2 < excursionLeftArgmin r.1.1.1 r.1.2 q ∧
      excursionSignedRel r.1.1.1 r.1.1.2 r.1.2 r.2}
  have harg : Measurable (fun r : ((C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ) × ℝ ↦
      excursionLeftArgmin r.1.1.1 r.1.2 q) :=
    measurable_excursionLeftArgmin.comp
      (((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_const))
  have hS : MeasurableSet S := by
    have hlt1 : MeasurableSet {r : ((C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ) × ℝ | r.1.2 < r.2} :=
      (isOpen_lt continuous_fst continuous_snd).measurableSet.preimage
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hlt2 : MeasurableSet {r : ((C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ) × ℝ |
        r.2 < excursionLeftArgmin r.1.1.1 r.1.2 q} :=
      (isOpen_lt continuous_fst continuous_snd).measurableSet.preimage (measurable_snd.prodMk harg)
    have hrel : MeasurableSet {r : ((C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ) × ℝ |
        excursionSignedRel r.1.1.1 r.1.1.2 r.1.2 r.2} :=
      measurableSet_excursionSignedRel_uncurry.preimage
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact hlt1.inter (hlt2.inter hrel)
  have h1 : MeasurableSet {p : (C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ | p.2 ∈ Set.Ioo (0 : ℝ) q} :=
    measurableSet_Ioo.preimage measurable_snd
  have h2 : MeasurableSet {p : (C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ |
      unitUniformMeasure (Prod.mk p ⁻¹' S) = 0} :=
    (measurableSet_singleton (0 : ℝ≥0∞)).preimage (measurable_measure_prodMk_left hS)
  exact h1.inter h2

private lemma measurableSet_badZeroTrue_uncurry (q : ℝ) :
    MeasurableSet {p : (C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ |
      p.2 ∈ badZeroTrue p.1.1 p.1.2 q} := by
  let S : Set (((C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ) × ℝ) :=
    {r | r.1.2 < r.2 ∧ r.2 < excursionLeftArgmin r.1.1.1 r.1.2 q ∧
      excursionSignedRel r.1.1.1 r.1.1.2 r.2 r.1.2}
  have harg : Measurable (fun r : ((C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ) × ℝ ↦
      excursionLeftArgmin r.1.1.1 r.1.2 q) :=
    measurable_excursionLeftArgmin.comp
      (((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_const))
  have hS : MeasurableSet S := by
    have hlt1 : MeasurableSet {r : ((C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ) × ℝ | r.1.2 < r.2} :=
      (isOpen_lt continuous_fst continuous_snd).measurableSet.preimage
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hlt2 : MeasurableSet {r : ((C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ) × ℝ |
        r.2 < excursionLeftArgmin r.1.1.1 r.1.2 q} :=
      (isOpen_lt continuous_fst continuous_snd).measurableSet.preimage (measurable_snd.prodMk harg)
    have hrel : MeasurableSet {r : ((C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ) × ℝ |
        excursionSignedRel r.1.1.1 r.1.1.2 r.2 r.1.2} :=
      measurableSet_excursionSignedRel_uncurry.preimage
        ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    exact hlt1.inter (hlt2.inter hrel)
  have h1 : MeasurableSet {p : (C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ | p.2 ∈ Set.Ioo (0 : ℝ) q} :=
    measurableSet_Ioo.preimage measurable_snd
  have h2 : MeasurableSet {p : (C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ |
      unitUniformMeasure (Prod.mk p ⁻¹' S) = 0} :=
    (measurableSet_singleton (0 : ℝ≥0∞)).preimage (measurable_measure_prodMk_left hS)
  exact h1.inter h2

private lemma measurableSet_excursionBadSet_uncurry :
    MeasurableSet {p : (C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ |
      p.2 ∈ excursionBadSet p.1.1 p.1.2} := by
  have heq : {p : (C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ | p.2 ∈ excursionBadSet p.1.1 p.1.2} =
      {p | p.2 ∈ ({0, 1} : Set ℝ)} ∪ ⋃ q : RatOpenUnit,
        ({p | p.2 ∈ badLeftMin p.1.1 (q.val : ℝ)} ∪
          {p | p.2 ∈ badZeroFalse p.1.1 p.1.2 (q.val : ℝ)} ∪
          {p | p.2 ∈ badZeroTrue p.1.1 p.1.2 (q.val : ℝ)}) := by
    ext p; simp [excursionBadSet]
  rw [heq]
  exact (((measurableSet_singleton (0 : ℝ)).union (measurableSet_singleton (1 : ℝ))).preimage
      measurable_snd).union
    (MeasurableSet.iUnion fun q ↦
      ((measurableSet_badLeftMin_uncurry (q.val : ℝ)).union
        (measurableSet_badZeroFalse_uncurry (q.val : ℝ))).union
        (measurableSet_badZeroTrue_uncurry (q.val : ℝ)))

private lemma measurableSet_excursionBadSet (e : C(unitInterval, ℝ)) (ω : ℕ → Bool) :
    MeasurableSet (excursionBadSet e ω) :=
  measurableSet_excursionBadSet_uncurry.preimage
    (show Measurable fun x : ℝ ↦ ((e, ω), x) from measurable_const.prodMk measurable_id)

private lemma unitUniformMeasure_eq_inter_Icc (s : Set ℝ) :
    unitUniformMeasure s = unitUniformMeasure (s ∩ Set.Icc (0 : ℝ) 1) := by
  rw [unitUniformMeasure_def, Measure.restrict_apply' measurableSet_Icc,
    Measure.restrict_apply' measurableSet_Icc, Set.inter_assoc, Set.inter_self]

private lemma orderLevelFun_eq_measureReal_inter_Icc (R : ℝ → ℝ → Prop) (t : ℝ) :
    orderLevelFun R t = unitUniformMeasure.real ({w : ℝ | R w t} ∩ Set.Icc (0 : ℝ) 1) := by
  rw [orderLevelFun_def, measureReal_def, measureReal_def, unitUniformMeasure_eq_inter_Icc]

private lemma injOn_orderLevelFun_excursionSignedRel (e : C(unitInterval, ℝ)) (ω : ℕ → Bool) :
    Set.InjOn (orderLevelFun (excursionSignedRel e ω))
      (Set.Icc (0 : ℝ) 1 \ excursionBadSet e ω) := by
  intro x hx y hy hxy
  by_contra hne
  wlog hlt : x < y generalizing x y
  · exact this hy hx hxy.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hx0 : 0 < x := lt_of_le_of_ne hx.1.1 fun h ↦ hx.2 (Or.inl (Or.inl h.symm))
  have hy1 : y < 1 := lt_of_le_of_ne hy.1.2 fun h ↦ hy.2 (Or.inl (Or.inr h))
  obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn hlt
  have hq0 : (0 : ℚ) < q := by exact_mod_cast hx0.trans hxq
  have hq1 : q < 1 := by exact_mod_cast hqy.trans hy1
  let q' : RatOpenUnit := ⟨q, hq0, hq1⟩
  have hnot_q : x ∉ badLeftMin e (q : ℝ) ∪ badZeroFalse e ω (q : ℝ) ∪
      badZeroTrue e ω (q : ℝ) := fun hmem ↦ hx.2 (Or.inr (Set.mem_iUnion.mpr ⟨q', hmem⟩))
  have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) (q : ℝ) := ⟨hx0, hxq⟩
  have hmq_mem := excursionLeftArgmin_mem_Icc e hx0.le hxq.le (hqy.le.trans hy1.le)
  have hmq_ne : excursionLeftArgmin e x (q : ℝ) ≠ x :=
    fun heq ↦ hnot_q (Or.inl (Or.inl ⟨hx_Ioo, heq⟩))
  have hxm_q : x < excursionLeftArgmin e x (q : ℝ) := lt_of_le_of_ne hmq_mem.1 hmq_ne.symm
  have hmq_le_m : excursionLeftArgmin e x (q : ℝ) ≤ excursionLeftArgmin e x y := by
    rcases excursionLeftArgmin_trichotomy e hx0.le hxq.le hqy.le hy1.le with h | h
    · exact h.ge
    · rw [h]; exact hmq_mem.2.trans (excursionLeftArgmin_mem_Icc e (hx0.le.trans hxq.le)
        hqy.le hy1.le).1
  have harg_zy : ∀ z, x < z → z < excursionLeftArgmin e x (q : ℝ) →
      excursionLeftArgmin e z y = excursionLeftArgmin e x y := fun z hxz hzm ↦
    excursionLeftArgmin_eq_of_le_left hx0.le hxz.le (hzm.le.trans hmq_le_m) hlt.le hy1.le
  let R := excursionSignedRel e ω
  have heq_meas : unitUniformMeasure ({w : ℝ | R w x} ∩ Set.Icc (0 : ℝ) 1) =
      unitUniformMeasure ({w : ℝ | R w y} ∩ Set.Icc (0 : ℝ) 1) := by
    have hreal : unitUniformMeasure.real ({w : ℝ | R w x} ∩ Set.Icc (0 : ℝ) 1) =
        unitUniformMeasure.real ({w : ℝ | R w y} ∩ Set.Icc (0 : ℝ) 1) := by
      simpa only [orderLevelFun_eq_measureReal_inter_Icc] using hxy
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
  cases hsign : excursionSign e ω (excursionLeftArgmin e x y) with
  | false =>
    have hRxy : R x y := by
      change excursionSignedRel e ω x y
      rw [excursionSignedRel_def]; simp [hx.1, hy.1, hlt, hsign]
    let S : Set ℝ := {z : ℝ | x < z ∧ z < excursionLeftArgmin e x (q : ℝ) ∧ R x z}
    have hS_meas : MeasurableSet S := by
      have hS_eq : S = Set.Ioo x (excursionLeftArgmin e x (q : ℝ)) ∩
          (fun z : ℝ ↦ (x, z)) ⁻¹' {p : ℝ × ℝ | excursionSignedRel e ω p.1 p.2} := by
        ext z; simp [S, R, and_assoc]
      rw [hS_eq]
      exact measurableSet_Ioo.inter ((measurableSet_excursionSignedRel e ω).preimage
        (measurable_const.prodMk measurable_id))
    have hA_sub : {w : ℝ | R w x} ∩ Set.Icc (0 : ℝ) 1 ⊆ {w : ℝ | R w y} ∩ Set.Icc (0 : ℝ) 1 :=
      fun w ⟨hwx, hw01⟩ ↦ ⟨excursionSignedRel_trans_on_Icc e ω hw01 hx.1 hy.1 hwx hRxy, hw01⟩
    have hS_sub : S ⊆ {w : ℝ | R w y} ∩ Set.Icc (0 : ℝ) 1 := fun z ⟨hxz, hzm, _⟩ ↦ by
      have hz01 : z ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨hx0.le.trans hxz.le, hzm.le.trans (hmq_mem.2.trans (hqy.le.trans hy1.le))⟩
      have hzy : z < y := hzm.trans_le (hmq_mem.2.trans hqy.le)
      refine ⟨?_, hz01⟩
      change excursionSignedRel e ω z y
      rw [excursionSignedRel_def]; simp [hz01, hy.1, hzy, harg_zy z hxz hzm, hsign]
    have hdisj : Disjoint ({w : ℝ | R w x} ∩ Set.Icc (0 : ℝ) 1) S :=
      Set.disjoint_left.mpr fun z ⟨hzx, hz01⟩ ⟨_, _, hxz⟩ ↦
        excursionSignedRel_asym_on_Icc e ω hz01 hx.1 hzx hxz
    have hle := (measure_union (μ := unitUniformMeasure) hdisj hS_meas).symm.trans_le
      (measure_mono (Set.union_subset hA_sub hS_sub))
    rw [heq_meas] at hle
    have hS0 : unitUniformMeasure S = 0 := by
      have hfin := measure_ne_top unitUniformMeasure ({w : ℝ | R w y} ∩ Set.Icc (0 : ℝ) 1)
      exact le_antisymm ((ENNReal.add_le_add_iff_left hfin).mp (by simpa using hle)) bot_le
    exact hnot_q (Or.inl (Or.inr ⟨hx_Ioo, hS0⟩))
  | true =>
    have hRyx : R y x := by
      change excursionSignedRel e ω y x
      rw [excursionSignedRel_def]; simp [hx.1, hy.1, hlt, hlt.not_gt, hsign]
    let T : Set ℝ := {z : ℝ | x < z ∧ z < excursionLeftArgmin e x (q : ℝ) ∧ R z x}
    have hT_meas : MeasurableSet T := by
      have hT_eq : T = Set.Ioo x (excursionLeftArgmin e x (q : ℝ)) ∩
          (fun z : ℝ ↦ (z, x)) ⁻¹' {p : ℝ × ℝ | excursionSignedRel e ω p.1 p.2} := by
        ext z; simp [T, R, and_assoc]
      rw [hT_eq]
      exact measurableSet_Ioo.inter ((measurableSet_excursionSignedRel e ω).preimage
        (measurable_id.prodMk measurable_const))
    have hA_sub : {w : ℝ | R w y} ∩ Set.Icc (0 : ℝ) 1 ⊆ {w : ℝ | R w x} ∩ Set.Icc (0 : ℝ) 1 :=
      fun w ⟨hwy, hw01⟩ ↦ ⟨excursionSignedRel_trans_on_Icc e ω hw01 hy.1 hx.1 hwy hRyx, hw01⟩
    have hT_sub : T ⊆ {w : ℝ | R w x} ∩ Set.Icc (0 : ℝ) 1 := fun z ⟨hxz, hzm, hzx⟩ ↦
      ⟨hzx, hx0.le.trans hxz.le, hzm.le.trans (hmq_mem.2.trans (hqy.le.trans hy1.le))⟩
    have hdisj : Disjoint ({w : ℝ | R w y} ∩ Set.Icc (0 : ℝ) 1) T :=
      Set.disjoint_left.mpr fun z ⟨hzy_rel, hz01⟩ ⟨hxz, hzm, _⟩ ↦ by
        have hzy : z < y := hzm.trans_le (hmq_mem.2.trans hqy.le)
        have hRyz : R y z := by
          change excursionSignedRel e ω y z
          rw [excursionSignedRel_def]; simp [hy.1, hz01, hzy, hzy.not_gt, harg_zy z hxz hzm, hsign]
        exact excursionSignedRel_asym_on_Icc e ω hz01 hy.1 hzy_rel hRyz
    have hle := (measure_union (μ := unitUniformMeasure) hdisj hT_meas).symm.trans_le
      (measure_mono (Set.union_subset hA_sub hT_sub))
    rw [← heq_meas] at hle
    have hT0 : unitUniformMeasure T = 0 := by
      have hfin := measure_ne_top unitUniformMeasure ({w : ℝ | R w x} ∩ Set.Icc (0 : ℝ) 1)
      exact le_antisymm ((ENNReal.add_le_add_iff_left hfin).mp (by simpa using hle)) bot_le
    exact hnot_q (Or.inr ⟨hx_Ioo, hT0⟩)

/-! ### 4. Bernoulli Tail Vanishing and Pointwise Almost-Sure Exclusion -/

private lemma bernoulliSignMeasure_singleton_true (p : unitInterval) :
    bernoulliSignMeasure p {true} = ENNReal.ofReal (p : ℝ) := by
  rw [bernoulliSignMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  simp

private lemma bernoulliSignMeasure_singleton_false (p : unitInterval) :
    bernoulliSignMeasure p {false} = ENNReal.ofReal (1 - (p : ℝ)) := by
  rw [bernoulliSignMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  simp

private lemma bernoulliSeqMeasure_forall_eq_zero {p : unitInterval} {c : ℕ → ℕ}
    (hc : Function.Injective c) {b : Bool} (hb : bernoulliSignMeasure p {b} < 1) :
    bernoulliSeqMeasure p {ω : ℕ → Bool | ∀ n : ℕ, ω (c n) = b} = 0 := by
  have hle : ∀ N : ℕ, bernoulliSeqMeasure p {ω : ℕ → Bool | ∀ n : ℕ, ω (c n) = b} ≤
      (bernoulliSignMeasure p {b}) ^ N := fun N ↦ by
    let s : Finset ℕ := (Finset.range N).image c
    have hsub : {ω : ℕ → Bool | ∀ n : ℕ, ω (c n) = b} ⊆ (s : Set ℕ).pi (fun _ ↦ {b}) := by
      intro ω hω i hi
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range, s] at hi
      obtain ⟨n, _, rfl⟩ := hi
      exact hω n
    calc bernoulliSeqMeasure p {ω : ℕ → Bool | ∀ n : ℕ, ω (c n) = b}
        ≤ bernoulliSeqMeasure p ((s : Set ℕ).pi (fun _ ↦ {b})) := measure_mono hsub
      _ = ∏ _i ∈ s, bernoulliSignMeasure p {b} := by
          rw [bernoulliSeqMeasure_def, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _]
      _ = (bernoulliSignMeasure p {b}) ^ s.card := Finset.prod_const _
      _ = (bernoulliSignMeasure p {b}) ^ N := by
          rw [Finset.card_image_of_injective _ hc, Finset.card_range]
  exact le_antisymm
    (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hb) hle) bot_le

private lemma measure_excursionBadSet_slice_eq_zero {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {q : ℚ} (hq0 : (0 : ℚ) < q) (hq1 : q < 1)
    {x : ℝ} (hx0 : 0 < x) (hxq : x < (q : ℝ)) :
    (stdBrownianExcursionMeasure.toMeasure.prod (bernoulliSeqMeasure p))
      {ew : C(unitInterval, ℝ) × (ℕ → Bool) |
        x ∈ badLeftMin ew.1 (q : ℝ) ∪ badZeroFalse ew.1 ew.2 (q : ℝ) ∪
          badZeroTrue ew.1 ew.2 (q : ℝ)} = 0 := by
  have hq0' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  have hq1' : (q : ℝ) < 1 := by exact_mod_cast hq1
  have hmeas : MeasurableSet {ew : C(unitInterval, ℝ) × (ℕ → Bool) |
      x ∈ badLeftMin ew.1 (q : ℝ) ∪ badZeroFalse ew.1 ew.2 (q : ℝ) ∪
        badZeroTrue ew.1 ew.2 (q : ℝ)} :=
    (((measurableSet_badLeftMin_uncurry (q : ℝ)).union
      (measurableSet_badZeroFalse_uncurry (q : ℝ))).union
      (measurableSet_badZeroTrue_uncurry (q : ℝ))).preimage (measurable_id.prodMk measurable_const)
  rw [Measure.prod_apply hmeas]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hmeas)).mpr ?_
  let d : ℕ → ℝ := fun k ↦ x + ((q : ℝ) - x) / (2 : ℝ) ^ k
  have hd_gt : ∀ k : ℕ, x < d k := fun k ↦ by
    have : 0 < ((q : ℝ) - x) / (2 : ℝ) ^ k := div_pos (sub_pos.mpr hxq) (by positivity)
    linarith
  have hd_le : ∀ k : ℕ, d k ≤ (q : ℝ) := fun k ↦ by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hdiv : ((q : ℝ) - x) / (2 : ℝ) ^ k ≤ (q : ℝ) - x :=
      div_le_self (sub_nonneg.mpr hxq.le) h1
    linarith
  have hd_tend : Tendsto d atTop (𝓝 x) := by
    have h0 : Tendsto (fun k : ℕ ↦ ((q : ℝ) - x) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, inv_pow, mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
          (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul ((q : ℝ) - x)
    simpa only [d, add_zero] using h0.const_add x
  let xu : unitInterval := ⟨x, hx0.le, hxq.le.trans hq1'.le⟩
  let du : ℕ → unitInterval := fun k ↦ ⟨d k, hx0.le.trans (hd_gt k).le, (hd_le k).trans hq1'.le⟩
  have hae : ∀ᵐ e ∂(stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ)),
      ∀ k : ℕ, intervalArgmin e xu (du k) ∈ Set.Ioo xu (du k) ∧
        ∀ t ∈ Set.Icc xu (du k),
          e t = sInf (e '' Set.Icc xu (du k)) → t = intervalArgmin e xu (du k) :=
    ae_all_iff.mpr fun k ↦ ae_unique_interior_min_stdBrownianExcursionMeasure
      (a := xu) (b := du k) hx0 (hd_gt k) ((hd_le k).trans_lt hq1')
  filter_upwards [hae] with e he
  let u : ℕ → ℝ := fun k ↦ (intervalArgmin e xu (du k) : ℝ)
  have hu_eq : ∀ k : ℕ, excursionLeftArgmin e x (d k) = u k := fun k ↦
    excursionLeftArgmin_coe_eq_intervalArgmin e (a := xu) (b := du k) (hd_gt k).le
  have hu_gt : ∀ k : ℕ, x < u k := fun k ↦ (he k).1.1
  have hu_lt : ∀ k : ℕ, u k < d k := fun k ↦ (he k).1.2
  have hd0 : d 0 = (q : ℝ) := by simp [d]
  have hmq_eq : excursionLeftArgmin e x (q : ℝ) = u 0 := by rw [← hd0, hu_eq 0]
  have hex_lt : ∀ y : ℝ, x < y → ∃ k : ℕ, d k < y := fun y hxy ↦
    (hd_tend.eventually (gt_mem_nhds hxy)).exists
  have hK0_ex : ∃ k : ℕ, d k < u 0 := hex_lt (u 0) (hu_gt 0)
  let seq : ℕ → ℕ := Nat.rec (Classical.choose hK0_ex) fun _ k ↦
    Classical.choose (hex_lt (u k) (hu_gt k))
  have hseq_zero : d (seq 0) < u 0 := Classical.choose_spec hK0_ex
  have hseq_succ : ∀ n : ℕ, d (seq (n + 1)) < u (seq n) := fun n ↦
    Classical.choose_spec (hex_lt (u (seq n)) (hu_gt (seq n)))
  let t : ℕ → ℝ := fun n ↦ u (seq n)
  have ht_anti : StrictAnti t := strictAnti_nat_of_succ_lt fun n ↦
    (hu_lt (seq (n + 1))).trans (hseq_succ n)
  have hd_lt_mq : ∀ n : ℕ, d (seq n) < u 0 := fun n ↦ by
    induction n with
    | zero => exact hseq_zero
    | succ n ih => exact (hseq_succ n).trans ((hu_lt (seq n)).trans ih)
  have ht_rat : ∀ n : ℕ, ∃ pq : RatUnitSubinterval,
      excursionLeftArgmin e (pq.val.1 : ℝ) (pq.val.2 : ℝ) = t n := fun n ↦ by
    obtain ⟨r, hxr, hrt⟩ := exists_rat_btwn (hu_gt (seq n))
    obtain ⟨s, hts, hsd⟩ := exists_rat_btwn (hu_lt (seq n))
    have hr0 : (0 : ℚ) ≤ r := by exact_mod_cast (hx0.trans hxr).le
    have hrs : r < s := by exact_mod_cast hrt.trans hts
    have hs1 : s ≤ 1 := by exact_mod_cast ((hsd.trans_le (hd_le (seq n))).trans hq1').le
    refine ⟨⟨(r, s), hr0, hrs, hs1⟩, ?_⟩
    exact excursionLeftArgmin_eq_of_unique_min (hd_gt (seq n)).le (he (seq n)).2
      hxr.le hrt.le hts.le hsd.le
  obtain ⟨c, hc_inj, hc_eq⟩ := exists_injective_excursionSign_eq e t ht_anti.injective ht_rat
  have harg_xz : ∀ (n : ℕ) {z : ℝ}, t n < z → z < d (seq n) →
      excursionLeftArgmin e x z = t n := fun n {z} htz hzd ↦
    excursionLeftArgmin_eq_of_unique_min (hd_gt (seq n)).le (he (seq n)).2
      le_rfl (hu_gt (seq n)).le htz.le hzd.le
  have hIoo_pos : ∀ n : ℕ, 0 < unitUniformMeasure (Set.Ioo (t n) (d (seq n))) := fun n ↦ by
    have hsub : Set.Ioo (t n) (d (seq n)) ⊆ Set.Icc (0 : ℝ) 1 := fun z hz ↦
      ⟨(hx0.trans (hu_gt (seq n))).le.trans hz.1.le,
        hz.2.le.trans ((hd_le (seq n)).trans hq1'.le)⟩
    rw [unitUniformMeasure_def, Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.mpr hsub, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (hu_lt (seq n)))
  have hslice_sub : Prod.mk e ⁻¹' {ew : C(unitInterval, ℝ) × (ℕ → Bool) |
      x ∈ badLeftMin ew.1 (q : ℝ) ∪ badZeroFalse ew.1 ew.2 (q : ℝ) ∪
        badZeroTrue ew.1 ew.2 (q : ℝ)} ⊆
      {ω : ℕ → Bool | ∀ n : ℕ, ω (c n) = true} ∪
        {ω : ℕ → Bool | ∀ n : ℕ, ω (c n) = false} := by
    intro ω hω
    rcases hω with (hleft | hfalse) | htrue
    · exact absurd hleft.2 (hmq_eq ▸ (hu_gt 0).ne')
    · left; intro n
      by_contra hne
      have hcf : ω (c n) = false := by cases h : ω (c n) <;> simp_all
      have hsub : Set.Ioo (t n) (d (seq n)) ⊆
          {z : ℝ | x < z ∧ z < excursionLeftArgmin e x (q : ℝ) ∧
            excursionSignedRel e ω x z} := fun z ⟨htz, hzd⟩ ↦ by
        have hxz : x < z := (hu_gt (seq n)).trans htz
        have hz_mq : z < excursionLeftArgmin e x (q : ℝ) := hmq_eq ▸ hzd.trans (hd_lt_mq n)
        have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0.le, hxq.le.trans hq1'.le⟩
        have hz01 : z ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨hx0.le.trans hxz.le, hzd.le.trans ((hd_le (seq n)).trans hq1'.le)⟩
        refine ⟨hxz, hz_mq, ?_⟩
        rw [excursionSignedRel_def]
        simp [hx01, hz01, hxz, harg_xz n htz hzd, hc_eq ω n, hcf]
      have hpos := (hIoo_pos n).trans_le (measure_mono hsub)
      exact hpos.ne' hfalse.2
    · right; intro n
      by_contra hne
      have hct : ω (c n) = true := by cases h : ω (c n) <;> simp_all
      have hsub : Set.Ioo (t n) (d (seq n)) ⊆
          {z : ℝ | x < z ∧ z < excursionLeftArgmin e x (q : ℝ) ∧
            excursionSignedRel e ω z x} := fun z ⟨htz, hzd⟩ ↦ by
        have hxz : x < z := (hu_gt (seq n)).trans htz
        have hz_mq : z < excursionLeftArgmin e x (q : ℝ) := hmq_eq ▸ hzd.trans (hd_lt_mq n)
        have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0.le, hxq.le.trans hq1'.le⟩
        have hz01 : z ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨hx0.le.trans hxz.le, hzd.le.trans ((hd_le (seq n)).trans hq1'.le)⟩
        refine ⟨hxz, hz_mq, ?_⟩
        rw [excursionSignedRel_def]
        simp [hx01, hz01, hxz, hxz.not_gt, harg_xz n htz hzd, hc_eq ω n, hct]
      have hpos := (hIoo_pos n).trans_le (measure_mono hsub)
      exact hpos.ne' htrue.2
  have ht_lt1 : bernoulliSignMeasure p {true} < 1 := by
    rw [bernoulliSignMeasure_singleton_true]; exact ENNReal.ofReal_lt_one.mpr hp1
  have hf_lt1 : bernoulliSignMeasure p {false} < 1 := by
    rw [bernoulliSignMeasure_singleton_false]
    exact ENNReal.ofReal_lt_one.mpr (by linarith)
  exact measure_mono_null hslice_sub
    (measure_union_null (bernoulliSeqMeasure_forall_eq_zero hc_inj ht_lt1)
      (bernoulliSeqMeasure_forall_eq_zero hc_inj hf_lt1))

private lemma ae_unitUniformMeasure_excursionBadSet_eq_zero {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∀ᵐ ew ∂(stdBrownianExcursionMeasure.toMeasure.prod (bernoulliSeqMeasure p)),
      unitUniformMeasure (excursionBadSet ew.1 ew.2) = 0 := by
  let B : Set ((C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ) :=
    {r | r.2 ∈ excursionBadSet r.1.1 r.1.2}
  have hB : MeasurableSet B := measurableSet_excursionBadSet_uncurry
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hB)).mp ?_
  rw [← Measure.prod_apply hB, Measure.prod_apply_symm hB]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hB)).mpr ?_
  filter_upwards [ae_mem_Ioo_unitUniformMeasure] with x hx
  have hsub : (fun ew ↦ (ew, x)) ⁻¹' B ⊆ ⋃ q : RatOpenUnit,
      {ew : C(unitInterval, ℝ) × (ℕ → Bool) |
        x ∈ badLeftMin ew.1 (q.val : ℝ) ∪ badZeroFalse ew.1 ew.2 (q.val : ℝ) ∪
          badZeroTrue ew.1 ew.2 (q.val : ℝ)} := by
    intro ew hew
    rcases hew with h01 | hq
    · rcases h01 with rfl | rfl <;> linarith [hx.1, hx.2]
    · obtain ⟨q, hq'⟩ := Set.mem_iUnion.mp hq
      exact Set.mem_iUnion.mpr ⟨q, hq'⟩
  refine measure_mono_null hsub (measure_iUnion_null fun q ↦ ?_)
  by_cases hxq : x < (q.val : ℝ)
  · exact measure_excursionBadSet_slice_eq_zero hp0 hp1 q.property.1 q.property.2 hx.1 hxq
  · have hemp : {ew : C(unitInterval, ℝ) × (ℕ → Bool) |
        x ∈ badLeftMin ew.1 (q.val : ℝ) ∪ badZeroFalse ew.1 ew.2 (q.val : ℝ) ∪
          badZeroTrue ew.1 ew.2 (q.val : ℝ)} = ∅ := by
      ext ew
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_empty_iff_false, iff_false]
      rintro ((h | h) | h) <;> exact hxq h.1.2
    rw [hemp, measure_empty]

private lemma ae_dirac_seq_eq (ω₀ : ℕ → Bool) :
    ∀ᵐ ω ∂(Measure.dirac ω₀), ω = ω₀ := by
  have hsing : MeasurableSet ({ω : ℕ → Bool | ω = ω₀}) := by
    have heq : {ω : ℕ → Bool | ω = ω₀} = ⋂ k : ℕ, (fun ω : ℕ → Bool ↦ ω k) ⁻¹' {ω₀ k} := by
      ext ω; simp [funext_iff]
    rw [heq]
    exact MeasurableSet.iInter fun k ↦ (measurableSet_singleton _).preimage (measurable_pi_apply k)
  rw [ae_iff, show {a : ℕ → Bool | ¬ a = ω₀} = ({ω : ℕ → Bool | ω = ω₀})ᶜ from rfl,
    Measure.dirac_apply' _ hsing.compl]
  simp

/-! ### 5. Maazoun's Almost-Sure Graph-Bijection Theorem -/

/-- **Maazoun's almost-sure bijection theorem for the excursion order-level map**: for every
`p : unitInterval` and `(stdBrownianExcursionMeasure ⊗ bernoulliSeqMeasure p)`-almost every
`(e, ω)`, the continuum-order level function `orderLevelFun (excursionSignedRel e ω)` is an
almost-everywhere measure-preserving bijection on `[0, 1]`. -/
theorem ae_isAEMeasurePreservingBijection_orderLevelFun_excursionSignedRel (p : unitInterval) :
    ∀ᵐ ew ∂(stdBrownianExcursionMeasure.toMeasure.prod (bernoulliSeqMeasure p)),
      IsAEMeasurePreservingBijection (orderLevelFun (excursionSignedRel ew.1 ew.2)) := by
  by_cases hp0 : (p : ℝ) = 0
  · have hp : p = 0 := Subtype.ext hp0
    subst hp
    rw [bernoulliSeqMeasure_zero]
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_dirac_seq_eq (fun _ ↦ false))]
      with ew hew
    rw [hew]
    exact isAEMeasurePreservingBijection_orderLevelFun_const_false ew.1
  · by_cases hp1 : (p : ℝ) = 1
    · have hp : p = 1 := Subtype.ext hp1
      subst hp
      rw [bernoulliSeqMeasure_one]
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_dirac_seq_eq (fun _ ↦ true))]
        with ew hew
      rw [hew]
      exact isAEMeasurePreservingBijection_orderLevelFun_const_true ew.1
    · have hlt0 : 0 < (p : ℝ) := lt_of_le_of_ne p.property.1 (Ne.symm hp0)
      have hlt1 : (p : ℝ) < 1 := lt_of_le_of_ne p.property.2 hp1
      filter_upwards [ae_unitUniformMeasure_excursionBadSet_eq_zero hlt0 hlt1] with ew hnull
      have hord := isAEContinuumTotalOrder_excursionSignedRel ew.1 ew.2
      have hmeas : Measurable (orderLevelFun (excursionSignedRel ew.1 ew.2)) :=
        measurable_orderLevelFun hord.measurableSet
      exact (isAEMeasurePreservingBijection_def _).mpr
        ⟨hmeas, ⟨hmeas, map_orderLevelFun_eq_unitUniformMeasure hord⟩,
          ⟨excursionBadSet ew.1 ew.2, measurableSet_excursionBadSet ew.1 ew.2, hnull,
            injOn_orderLevelFun_excursionSignedRel ew.1 ew.2⟩⟩

/-- **Maazoun's almost-sure graph-bijection theorem**: for every `p : unitInterval`, almost every
sample `μ` from `biasedBrownianSeparablePermutonLaw p` is the graph measure of an
almost-everywhere measure-preserving bijection on `[0, 1]`. -/
theorem ae_graphBijection_biasedBrownianSeparable (p : unitInterval) :
    ∀ᵐ μ ∂(biasedBrownianSeparablePermutonLaw p),
      ∃ (f : ℝ → ℝ) (hf : IsAEMeasurePreservingBijection f),
        μ = Permuton.ofMeasurePreserving f hf.measurePreserving := by
  rw [biasedBrownianSeparablePermutonLaw_def,
    ae_map_iff measurable_biasedBrownianSeparableSample.aemeasurable
      measurableSet_exists_isAEMeasurePreservingBijection]
  filter_upwards [ae_isAEMeasurePreservingBijection_orderLevelFun_excursionSignedRel p]
    with ew hf
  refine ⟨orderLevelFun (excursionSignedRel ew.1 ew.2), hf, Permuton.ext ?_⟩
  rw [toMeasure_biasedBrownianSeparableSample, Permuton.toMeasure_ofMeasurePreserving]

end PaperLib.ProbabilityTheory
