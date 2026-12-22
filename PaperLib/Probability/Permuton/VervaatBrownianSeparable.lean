module

public import PaperLib.Probability.BrownianMotion.Excursion
public import PaperLib.Probability.Permuton.Empirical
public import PaperLib.Probability.Permuton.OrderFunction
public import PaperLib.Probability.Permuton.Wasserstein
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Combinatorics.DenseGraphLimits.GraphonSpace.Basic

import TauCeti.Combinatorics.DenseGraphLimits.GraphonSpace.Measurable
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# The Biased Brownian Separable Permuton and Cographon

This module constructs the one-parameter family of **biased Brownian separable permutons** and
**biased Brownian cographons** indexed by `p : unitInterval` on the product probability space
`C(unitInterval, ℝ) × (ℕ → Bool)` equipped with `brownianSeparableProductMeasure p`
(`vervaatExcursionMeasure ⊗ Bernoulli(p)^ℕ`), and establishes their order-theoretic
well-posedness and Borel measurability:

1. **Product space, excursion-indexed continuum order, permuton, and cographon**:
   `brownianSeparableProductMeasure`, `brownianSeparableRel`, `brownianSeparablePermuton`
   (built via `Permuton.ofOrderRel` on the continuum total-order locus and `Permuton.id`
   outside), `brownianSeparableGraphon` on `(I, volume)`, and its cut-metric quotient class
   `brownianSeparableGraphonClass` in `GraphonSpaceI`.
2. **Strict-order laws and almost-sure continuum total order**:
   `brownianSeparableRel e S` is irreflexive and asymmetric for all `(e, S)`, transitive on `ℝ`
   whenever `IsGoodExcursionPath e`, and satisfies `IsAEContinuumTotalOrder` for
   `vervaatExcursionMeasure`-almost every `e` and all `S : ℕ → Bool`.
3. **Borel measurability**:
   the `{0, 1}`-valued indicator of `brownianSeparableRel`, `orderLevelFun`, the random permuton
   `brownianSeparablePermuton`, its finite-sample permutation laws `sampledPermLaw`, and the
   random cographon class `brownianSeparableGraphonClass` are all Borel measurable.

Finite-sample separability, the `Binomial(n - 1, 1 - p)` descent law, almost-sure descent
concentration, and corner-corridor positivity are established in follow-up modules.

## Main declarations

* `ProbabilityTheory.brownianSeparableProductMeasure`,
  `ProbabilityTheory.brownianSeparableRel`,
  `ProbabilityTheory.brownianSeparablePermuton`,
  `ProbabilityTheory.brownianSeparableGraphon`,
  `ProbabilityTheory.brownianSeparableGraphonClass`:
  product measure, excursion-indexed continuum order, biased Brownian separable permuton, and
  biased Brownian cographon.
* `ProbabilityTheory.irrefl_brownianSeparableRel`,
  `ProbabilityTheory.asymm_brownianSeparableRel`,
  `ProbabilityTheory.trans_brownianSeparableRel_of_isGoodExcursionPath`,
  `ProbabilityTheory.ae_isAEContinuumTotalOrder_brownianSeparableRel`:
  irreflexivity, asymmetry, transitivity on good excursion paths, and almost-sure continuum total
  order.
* `ProbabilityTheory.measurableSet_brownianSeparableRel`,
  `ProbabilityTheory.measurable_indicator_brownianSeparableRel`,
  `ProbabilityTheory.measurable_orderLevelFun_brownianSeparableRel_joint`,
  `ProbabilityTheory.measurable_orderLevelFun_brownianSeparableRel`,
  `ProbabilityTheory.measurable_brownianSeparablePermuton`,
  `ProbabilityTheory.measurable_sampledPermLaw_brownianSeparablePermuton`,
  `ProbabilityTheory.measurable_brownianSeparableGraphonClass`:
  joint and slice Borel measurability of the continuum order, level function, random permuton,
  sampled permutation kernel, and random cographon class.

## References

* Valentin Féray, Kelvin Rivera-Lopez, *The permuton limit of random recursive separable
  permutations*, arXiv:2306.04278 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal unitInterval

namespace ProbabilityTheory

/-! ### 1. Excursion-Indexed Continuum Order, Permuton, and Cographon -/

/-- The **biased Brownian product measure** `ℙ_ex ⊗ Bernoulli(p)^ℕ` on
`C(unitInterval, ℝ) × (ℕ → Bool)` for `p : unitInterval`. -/
def brownianSeparableProductMeasure (p : unitInterval) :
    Measure (C(unitInterval, ℝ) × (ℕ → Bool)) :=
  (vervaatExcursionMeasure : Measure C(unitInterval, ℝ)).prod
    (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p)

/-- Definitional unfolding of `brownianSeparableProductMeasure`. -/
theorem brownianSeparableProductMeasure_def (p : unitInterval) :
    brownianSeparableProductMeasure p =
      (vervaatExcursionMeasure : Measure C(unitInterval, ℝ)).prod
        (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p) := by
  rfl

/-- `brownianSeparableProductMeasure p` is a probability measure for every `p : unitInterval`. -/
instance instIsProbabilityMeasureBrownianSeparableProductMeasure (p : unitInterval) :
    IsProbabilityMeasure (brownianSeparableProductMeasure p) := by
  rw [brownianSeparableProductMeasure_def]
  infer_instance

/-- The **biased Brownian continuum order relation** `x ≺_{e, S} y` on `ℝ` associated with a path
`e : C(unitInterval, ℝ)` and a sign sequence `S : ℕ → Bool`. -/
def brownianSeparableRel (e : C(unitInterval, ℝ)) (S : ℕ → Bool) (x y : ℝ) : Prop :=
  x ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ Set.Icc (0 : ℝ) 1 ∧ x ≠ y ∧
    let x' := Set.projIcc 0 1 zero_le_one (min x y)
    let y' := Set.projIcc 0 1 zero_le_one (max x y)
    let m := intervalArgmin e x' y'
    m ∈ Set.Ioo x' y' ∧ (∀ t ∈ Set.Icc x' y', e t = sInf (e '' Set.Icc x' y') → t = m) ∧
      ((x < y ∧ S (excursionMinIdx e x' y') = true) ∨
        (y < x ∧ S (excursionMinIdx e x' y') = false))

/-- Definitional unfolding of `brownianSeparableRel`. -/
theorem brownianSeparableRel_def (e : C(unitInterval, ℝ)) (S : ℕ → Bool) (x y : ℝ) :
    brownianSeparableRel e S x y ↔
      x ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ Set.Icc (0 : ℝ) 1 ∧ x ≠ y ∧
        let x' := Set.projIcc 0 1 zero_le_one (min x y)
        let y' := Set.projIcc 0 1 zero_le_one (max x y)
        let m := intervalArgmin e x' y'
        m ∈ Set.Ioo x' y' ∧ (∀ t ∈ Set.Icc x' y', e t = sInf (e '' Set.Icc x' y') → t = m) ∧
          ((x < y ∧ S (excursionMinIdx e x' y') = true) ∨
            (y < x ∧ S (excursionMinIdx e x' y') = false)) :=
  Iff.rfl

/-- Noncomputable decidability of `brownianSeparableRel e S x y`. -/
instance instDecidableBrownianSeparableRel (e : C(unitInterval, ℝ)) (S : ℕ → Bool) (x y : ℝ) :
    Decidable (brownianSeparableRel e S x y) :=
  Classical.propDecidable _

/-- The **biased Brownian separable permuton** `μ^Br(e, S) : Permuton`, realized as
`Permuton.ofOrderRel (brownianSeparableRel e S) h` whenever `brownianSeparableRel e S` is an
almost-everywhere continuum total order and defaulting to `Permuton.id` otherwise. -/
def brownianSeparablePermuton (e : C(unitInterval, ℝ)) (S : ℕ → Bool) : Permuton := by
  classical
  exact if h : IsAEContinuumTotalOrder (brownianSeparableRel e S) then
    Permuton.ofOrderRel (brownianSeparableRel e S) h
  else
    Permuton.id

/-- Definitional unfolding of `brownianSeparablePermuton`. -/
theorem brownianSeparablePermuton_def (e : C(unitInterval, ℝ)) (S : ℕ → Bool) :
    brownianSeparablePermuton e S =
      by classical exact
        if h : IsAEContinuumTotalOrder (brownianSeparableRel e S) then
          Permuton.ofOrderRel (brownianSeparableRel e S) h
        else
          Permuton.id := by
  rfl

/-- Evaluation of `brownianSeparablePermuton e S` when `brownianSeparableRel e S` is an
almost-everywhere continuum total order. -/
theorem brownianSeparablePermuton_of_isAEContinuumTotalOrder
    {e : C(unitInterval, ℝ)} {S : ℕ → Bool}
    (h : IsAEContinuumTotalOrder (brownianSeparableRel e S)) :
    brownianSeparablePermuton e S = Permuton.ofOrderRel (brownianSeparableRel e S) h := by
  classical
  unfold brownianSeparablePermuton
  exact dite_eq_left h

/-- Underlying measure of `brownianSeparablePermuton e S` when `brownianSeparableRel e S` is an
almost-everywhere continuum total order. -/
theorem toMeasure_brownianSeparablePermuton_of_isAEContinuumTotalOrder
    {e : C(unitInterval, ℝ)} {S : ℕ → Bool}
    (h : IsAEContinuumTotalOrder (brownianSeparableRel e S)) :
    (brownianSeparablePermuton e S).toMeasure =
      graphMeasure (orderLevelFun (brownianSeparableRel e S)) := by
  rw [brownianSeparablePermuton_of_isAEContinuumTotalOrder h, Permuton.toMeasure_ofOrderRel]

/-- Fallback evaluation of `brownianSeparablePermuton e S` outside the continuum total-order
locus. -/
theorem brownianSeparablePermuton_of_not_isAEContinuumTotalOrder
    {e : C(unitInterval, ℝ)} {S : ℕ → Bool}
    (h : ¬ IsAEContinuumTotalOrder (brownianSeparableRel e S)) :
    brownianSeparablePermuton e S = Permuton.id := by
  classical
  unfold brownianSeparablePermuton
  exact dite_eq_right_iff.mpr fun hp ↦ absurd hp h

/-! ### 2. Borel Measurability and Cographon Construction -/

private lemma isCompact_image_Icc (e : C(unitInterval, ℝ)) (a b : unitInterval) :
    IsCompact (e '' Set.Icc a b) :=
  isCompact_Icc.image e.continuous

private lemma sInf_image_Icc_mem (e : C(unitInterval, ℝ)) {a b : unitInterval} (hab : a ≤ b) :
    sInf (e '' Set.Icc a b) ∈ e '' Set.Icc a b :=
  (isCompact_image_Icc e a b).sInf_mem ((nonempty_Icc.mpr hab).image e)

private lemma measurable_sInf_Icc_of_measurable {α : Type*} [MeasurableSpace α]
    {f : α → C(unitInterval, ℝ)} {a b : α → unitInterval}
    (hf : Measurable f) (ha : Measurable a) (hb : Measurable b) (hab : ∀ x, a x ≤ b x) :
    Measurable (fun x ↦ sInf (f x '' Set.Icc (a x) (b x))) := by
  let D := {p : C(unitInterval, ℝ) × unitInterval × unitInterval // p.2.1 ≤ p.2.2}
  have hc : Continuous (fun d : D ↦ sInf (d.val.1 '' Set.Icc d.val.2.1 d.val.2.2)) :=
    continuousOn_iff_continuous_domRestrict.mp sInf_Icc_continuousOn
  have hg : Measurable (fun x : α ↦ (⟨(f x, a x, b x), hab x⟩ : D)) :=
    Measurable.subtype_mk (hf.prodMk (ha.prodMk hb))
  exact hc.measurable.comp hg

private lemma unique_min_iff_forall_nat (e : C(unitInterval, ℝ)) {a b : unitInterval}
    (hab : a ≤ b) :
    (∀ t ∈ Set.Icc a b, e t = sInf (e '' Set.Icc a b) → t = intervalArgmin e a b) ↔
      ∀ n : ℕ, (intervalArgmin e a b : ℝ) + 1 / ((n : ℝ) + 1) ≤ (b : ℝ) →
        sInf (e '' Set.Icc a b) <
          sInf (e '' Set.Icc (min (Set.projIcc 0 1 zero_le_one
            ((intervalArgmin e a b : ℝ) + 1 / ((n : ℝ) + 1))) b) b) := by
  let m := intervalArgmin e a b
  constructor
  · intro huniq n hn
    let u := Set.projIcc (0 : ℝ) 1 zero_le_one ((m : ℝ) + 1 / ((n : ℝ) + 1))
    have hu_coe : (u : ℝ) = (m : ℝ) + 1 / ((n : ℝ) + 1) := by
      rw [Set.coe_projIcc, min_eq_right (hn.trans b.property.2), max_eq_right
          (by positivity [m.property.1])]
    have hub : u ≤ b := Subtype.coe_le_coe.mp (hu_coe ▸ hn)
    rw [min_eq_left hub]
    obtain ⟨t, ht, hmin⟩ := sInf_image_Icc_mem e hub
    have hmt : m < t := Subtype.coe_lt_coe.mp (by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith [Subtype.coe_le_coe.mpr ht.1, hu_coe])
    have ht_ab : t ∈ Set.Icc a b := ⟨(intervalArgmin_mem_Icc e hab).1.trans hmt.le, ht.2⟩
    have hle : sInf (e '' Set.Icc a b) ≤ e t :=
      csInf_le (isCompact_image_Icc e a b).bddBelow ⟨t, ht_ab, rfl⟩
    exact lt_of_le_of_ne (hmin ▸ hle) fun heq ↦ hmt.ne' (huniq t ht_ab (hmin.trans heq.symm))
  · intro hall t ht hmin
    have hm_le : m ≤ t := intervalArgmin_le_of_eq_sInf e hab ht hmin
    by_contra hne
    have hmt : (m : ℝ) < (t : ℝ) := Subtype.coe_lt_coe.mpr (lt_of_le_of_ne hm_le (Ne.symm hne))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hmt)
    have hle_t : (m : ℝ) + 1 / ((n : ℝ) + 1) ≤ (t : ℝ) := by linarith
    have hlt := hall n (hle_t.trans ht.2)
    let u := Set.projIcc (0 : ℝ) 1 zero_le_one ((m : ℝ) + 1 / ((n : ℝ) + 1))
    have hu_coe : (u : ℝ) = (m : ℝ) + 1 / ((n : ℝ) + 1) := by
      rw [Set.coe_projIcc, min_eq_right ((hle_t.trans ht.2).trans b.property.2),
        max_eq_right (by positivity [m.property.1])]
    have hut : u ≤ t := Subtype.coe_le_coe.mp (hu_coe ▸ hle_t)
    have hge : sInf (e '' Set.Icc (min u b) b) ≤ e t :=
      csInf_le (isCompact_image_Icc e (min u b) b).bddBelow
        ⟨t, ⟨(min_le_left u b).trans hut, ht.2⟩, rfl⟩
    exact hlt.not_ge (hmin ▸ hge)

/-- The locus of triples `(e, a, b)` with `a ≤ b` on which `e` attains a unique minimum on
`Set.Icc a b` strictly inside `Set.Ioo a b` is Borel measurable. -/
theorem measurableSet_unique_interior_min :
    MeasurableSet {q : C(unitInterval, ℝ) × unitInterval × unitInterval |
      q.2.1 ≤ q.2.2 ∧
      intervalArgmin q.1 q.2.1 q.2.2 ∈ Set.Ioo q.2.1 q.2.2 ∧
      ∀ t ∈ Set.Icc q.2.1 q.2.2,
        q.1 t = sInf (q.1 '' Set.Icc q.2.1 q.2.2) → t = intervalArgmin q.1 q.2.1 q.2.2} := by
  let E := C(unitInterval, ℝ) × unitInterval × unitInterval
  have ha : Measurable (fun q : E ↦ q.2.1) := measurable_fst.comp measurable_snd
  have hb : Measurable (fun q : E ↦ q.2.2) := measurable_snd.comp measurable_snd
  have hab_set : MeasurableSet {q : E | q.2.1 ≤ q.2.2} := measurableSet_le ha hb
  let a' : E → unitInterval := fun q ↦ min q.2.1 q.2.2
  have ha' : Measurable a' := ha.min hb
  have hm : Measurable (fun q : E ↦ intervalArgmin q.1 (a' q) q.2.2) :=
    measurable_intervalArgmin.comp (measurable_fst.prodMk (ha'.prodMk hb))
  have hm_coe : Measurable (fun q : E ↦ (intervalArgmin q.1 (a' q) q.2.2 : ℝ)) :=
    continuous_subtypeVal.measurable.comp hm
  have hb_coe : Measurable (fun q : E ↦ (q.2.2 : ℝ)) := continuous_subtypeVal.measurable.comp hb
  have hsInf_ab := measurable_sInf_Icc_of_measurable measurable_fst ha' hb fun _ ↦ min_le_right _ _
  have hu : MeasurableSet {q : E |
      ∀ n : ℕ, (intervalArgmin q.1 (a' q) q.2.2 : ℝ) + 1 / ((n : ℝ) + 1) ≤ (q.2.2 : ℝ) →
        sInf (q.1 '' Set.Icc (a' q) q.2.2) <
          sInf (q.1 '' Set.Icc (min (Set.projIcc 0 1 zero_le_one
            ((intervalArgmin q.1 (a' q) q.2.2 : ℝ) + 1 / ((n : ℝ) + 1))) q.2.2) q.2.2)} := by
    have heq : {q : E | ∀ n : ℕ,
        (intervalArgmin q.1 (a' q) q.2.2 : ℝ) + 1 / ((n : ℝ) + 1) ≤ (q.2.2 : ℝ) →
          sInf (q.1 '' Set.Icc (a' q) q.2.2) <
            sInf (q.1 '' Set.Icc (min (Set.projIcc 0 1 zero_le_one
              ((intervalArgmin q.1 (a' q) q.2.2 : ℝ) + 1 / ((n : ℝ) + 1))) q.2.2) q.2.2)} =
        ⋂ n : ℕ, {q : E |
          (intervalArgmin q.1 (a' q) q.2.2 : ℝ) + 1 / ((n : ℝ) + 1) ≤ (q.2.2 : ℝ)}ᶜ ∪
          {q : E | sInf (q.1 '' Set.Icc (a' q) q.2.2) <
            sInf (q.1 '' Set.Icc (min (Set.projIcc 0 1 zero_le_one
              ((intervalArgmin q.1 (a' q) q.2.2 : ℝ) + 1 / ((n : ℝ) + 1))) q.2.2) q.2.2)} := by
      ext q; simp [imp_iff_not_or]
    rw [heq]
    refine MeasurableSet.iInter fun n ↦ ?_
    have hu_n : Measurable (fun q : E ↦
        min (Set.projIcc 0 1 zero_le_one
          ((intervalArgmin q.1 (a' q) q.2.2 : ℝ) + 1 / ((n : ℝ) + 1))) q.2.2) :=
      (continuous_projIcc.measurable.comp (hm_coe.add measurable_const)).min hb
    have hsInf_n := measurable_sInf_Icc_of_measurable measurable_fst hu_n hb
      fun _ ↦ min_le_right _ _
    exact (measurableSet_le (hm_coe.add measurable_const) hb_coe).compl.union
      (measurableSet_lt hsInf_ab hsInf_n)
  have htot : {q : E | q.2.1 ≤ q.2.2 ∧ intervalArgmin q.1 q.2.1 q.2.2 ∈ Set.Ioo q.2.1 q.2.2 ∧
      ∀ t ∈ Set.Icc q.2.1 q.2.2,
        q.1 t = sInf (q.1 '' Set.Icc q.2.1 q.2.2) → t = intervalArgmin q.1 q.2.1 q.2.2} =
      {q : E | q.2.1 ≤ q.2.2} ∩
        (({q : E | a' q < intervalArgmin q.1 (a' q) q.2.2} ∩
          {q : E | intervalArgmin q.1 (a' q) q.2.2 < q.2.2}) ∩
          {q : E | ∀ n : ℕ,
            (intervalArgmin q.1 (a' q) q.2.2 : ℝ) + 1 / ((n : ℝ) + 1) ≤ (q.2.2 : ℝ) →
              sInf (q.1 '' Set.Icc (a' q) q.2.2) <
                sInf (q.1 '' Set.Icc (min (Set.projIcc 0 1 zero_le_one
                  ((intervalArgmin q.1 (a' q) q.2.2 : ℝ) + 1 / ((n : ℝ) + 1))) q.2.2) q.2.2)}) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    by_cases hle : q.2.1 ≤ q.2.2
    · have ha_eq : a' q = q.2.1 := min_eq_left hle
      simp only [hle, true_and, ha_eq, mem_Ioo, unique_min_iff_forall_nat q.1 hle]
    · simp [hle]
  rw [htot]
  exact hab_set.inter (((measurableSet_lt ha' hm).inter (measurableSet_lt hm hb)).inter hu)

/-- The subset `{((e, S), x, y) | brownianSeparableRel e S x y}` is Borel measurable in
`(C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ × ℝ`. -/
theorem measurableSet_brownianSeparableRel :
    MeasurableSet
      {q : (C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ × ℝ |
        brownianSeparableRel q.1.1 q.1.2 q.2.1 q.2.2} := by
  let Ω := (C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ × ℝ
  let eFn : Ω → C(unitInterval, ℝ) := fun q ↦ q.1.1
  let sFn : Ω → ℕ → Bool := fun q ↦ q.1.2
  let xFn : Ω → unitInterval := fun q ↦ Set.projIcc 0 1 zero_le_one (min q.2.1 q.2.2)
  let yFn : Ω → unitInterval := fun q ↦ Set.projIcc 0 1 zero_le_one (max q.2.1 q.2.2)
  have he_m : Measurable eFn := measurable_fst.comp measurable_fst
  have hs_m : Measurable sFn := measurable_snd.comp measurable_fst
  have hx_m : Measurable xFn := continuous_projIcc.measurable.comp
    ((measurable_fst.comp measurable_snd).min (measurable_snd.comp measurable_snd))
  have hy_m : Measurable yFn := continuous_projIcc.measurable.comp
    ((measurable_fst.comp measurable_snd).max (measurable_snd.comp measurable_snd))
  let kFn : Ω → ℕ := fun q ↦ excursionMinIdx (eFn q) (xFn q) (yFn q)
  have hk_m : Measurable kFn := measurable_excursionMinIdx.comp (he_m.prodMk (hx_m.prodMk hy_m))
  have hsign (b : Bool) : MeasurableSet {q : Ω | sFn q (kFn q) = b} := by
    have heq : {q : Ω | sFn q (kFn q) = b} =
        ⋃ k : ℕ, {q : Ω | kFn q = k} ∩ {q : Ω | sFn q k = b} := by ext q; simp
    rw [heq]
    exact MeasurableSet.iUnion fun k ↦ (hk_m (measurableSet_singleton k)).inter
      (((measurable_pi_apply k).comp hs_m) (measurableSet_singleton b))
  have h1 : MeasurableSet {q : Ω | q.2.1 ∈ Set.Icc (0 : ℝ) 1} :=
    measurableSet_Icc.preimage (measurable_fst.comp measurable_snd)
  have h2 : MeasurableSet {q : Ω | q.2.2 ∈ Set.Icc (0 : ℝ) 1} :=
    measurableSet_Icc.preimage (measurable_snd.comp measurable_snd)
  have h3 : MeasurableSet {q : Ω | q.2.1 ≠ q.2.2} :=
    (measurableSet_eq_fun (measurable_fst.comp measurable_snd)
      (measurable_snd.comp measurable_snd)).compl
  have h45 := measurableSet_unique_interior_min.preimage (he_m.prodMk (hx_m.prodMk hy_m))
  have h6 : MeasurableSet {q : Ω |
      (q.2.1 < q.2.2 ∧ sFn q (kFn q) = true) ∨ (q.2.2 < q.2.1 ∧ sFn q (kFn q) = false)} :=
    ((measurableSet_lt (measurable_fst.comp measurable_snd)
        (measurable_snd.comp measurable_snd)).inter (hsign true)).union
      ((measurableSet_lt (measurable_snd.comp measurable_snd)
        (measurable_fst.comp measurable_snd)).inter (hsign false))
  have htot : {q : Ω | brownianSeparableRel q.1.1 q.1.2 q.2.1 q.2.2} =
      {q | q.2.1 ∈ Set.Icc (0 : ℝ) 1} ∩ ({q | q.2.2 ∈ Set.Icc (0 : ℝ) 1} ∩
        ({q | q.2.1 ≠ q.2.2} ∩ (((fun q : Ω ↦ (eFn q, xFn q, yFn q)) ⁻¹'
          {p | p.2.1 ≤ p.2.2 ∧ intervalArgmin p.1 p.2.1 p.2.2 ∈ Set.Ioo p.2.1 p.2.2 ∧
            ∀ t ∈ Set.Icc p.2.1 p.2.2,
              p.1 t = sInf (p.1 '' Set.Icc p.2.1 p.2.2) → t = intervalArgmin p.1 p.2.1 p.2.2}) ∩
          {q : Ω | (q.2.1 < q.2.2 ∧ sFn q (kFn q) = true) ∨
            (q.2.2 < q.2.1 ∧ sFn q (kFn q) = false)}))) := by
    ext q
    have hle : xFn q ≤ yFn q := Set.monotone_projIcc zero_le_one min_le_max
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, hle, true_and]
    rw [brownianSeparableRel_def]
    exact ⟨fun ⟨a, b, c, d, e, f⟩ ↦ ⟨a, b, c, ⟨d, e⟩, f⟩,
      fun ⟨a, b, c, ⟨d, e⟩, f⟩ ↦ ⟨a, b, c, d, e, f⟩⟩
  rw [htot]
  exact h1.inter (h2.inter (h3.inter (h45.inter h6)))

/-- For fixed `(e, S)`, `{p : ℝ × ℝ | brownianSeparableRel e S p.1 p.2}` is Borel measurable. -/
theorem measurableSet_brownianSeparableRel_slice (e : C(unitInterval, ℝ)) (S : ℕ → Bool) :
    MeasurableSet {p : ℝ × ℝ | brownianSeparableRel e S p.1 p.2} :=
  measurableSet_brownianSeparableRel.preimage
    ((measurable_const (a := (e, S))).prodMk measurable_id)

/-- Joint Borel measurability of the `{0, 1}`-valued indicator of `brownianSeparableRel`. -/
theorem measurable_indicator_brownianSeparableRel :
    Measurable (fun q : (C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ × ℝ ↦
      if brownianSeparableRel q.1.1 q.1.2 q.2.1 q.2.2 then (1 : ℝ) else 0) :=
  Measurable.ite measurableSet_brownianSeparableRel measurable_const measurable_const

private lemma measurable_brownianSeparableGraphon_uncurry :
    Measurable (fun q : (C(unitInterval, ℝ) × (ℕ → Bool)) × I × I ↦
      if (q.2.1 < q.2.2 ∧ brownianSeparableRel q.1.1 q.1.2 (q.2.2 : ℝ) (q.2.1 : ℝ)) ∨
          (q.2.2 < q.2.1 ∧ brownianSeparableRel q.1.1 q.1.2 (q.2.1 : ℝ) (q.2.2 : ℝ)) then
        (1 : ℝ)
      else 0) := by
  let Ω := (C(unitInterval, ℝ) × (ℕ → Bool)) × I × I
  have hx : Measurable (fun q : Ω ↦ q.2.1) := measurable_fst.comp measurable_snd
  have hy : Measurable (fun q : Ω ↦ q.2.2) := measurable_snd.comp measurable_snd
  have hxR : Measurable (fun q : Ω ↦ (q.2.1 : ℝ)) := continuous_subtypeVal.measurable.comp hx
  have hyR : Measurable (fun q : Ω ↦ (q.2.2 : ℝ)) := continuous_subtypeVal.measurable.comp hy
  have hrel_yx : MeasurableSet {q : Ω | brownianSeparableRel q.1.1 q.1.2 (q.2.2 : ℝ) (q.2.1 : ℝ)} :=
    measurableSet_brownianSeparableRel.preimage (measurable_fst.prodMk (hyR.prodMk hxR))
  have hrel_xy : MeasurableSet {q : Ω | brownianSeparableRel q.1.1 q.1.2 (q.2.1 : ℝ) (q.2.2 : ℝ)} :=
    measurableSet_brownianSeparableRel.preimage (measurable_fst.prodMk (hxR.prodMk hyR))
  exact Measurable.ite
    (((measurableSet_lt hx hy).inter hrel_yx).union ((measurableSet_lt hy hx).inter hrel_xy))
    measurable_const measurable_const

/-- The **biased Brownian cographon** `W^Br(e, S)` as a symmetric `{0, 1}`-valued graphon on
`(I, volume)`, indicating inversion pairs under `brownianSeparableRel e S`. -/
def brownianSeparableGraphon (e : C(unitInterval, ℝ)) (S : ℕ → Bool) :
    TauCeti.DenseGraphLimits.Graphon I (volume : Measure I) where
  toFun x y :=
    if (x < y ∧ brownianSeparableRel e S (y : ℝ) (x : ℝ)) ∨
        (y < x ∧ brownianSeparableRel e S (x : ℝ) (y : ℝ)) then 1 else 0
  symm' _ _ := by simp only [or_comm]
  meas' := measurable_brownianSeparableGraphon_uncurry.comp
    ((measurable_const (a := (e, S))).prodMk measurable_id)
  bdd' := ⟨1, fun _ _ ↦ by split_ifs <;> norm_num⟩
  mem01' _ _ := by split_ifs <;> [exact ⟨zero_le_one, le_rfl⟩; exact ⟨le_rfl, zero_le_one⟩]

/-- Pointwise evaluation of `brownianSeparableGraphon`. -/
@[simp, grind =]
theorem brownianSeparableGraphon_apply (e : C(unitInterval, ℝ)) (S : ℕ → Bool) (x y : I) :
    brownianSeparableGraphon e S x y =
      if (x < y ∧ brownianSeparableRel e S (y : ℝ) (x : ℝ)) ∨
          (y < x ∧ brownianSeparableRel e S (x : ℝ) (y : ℝ)) then 1 else 0 := by
  rfl

/-- The **biased Brownian cographon equivalence class** in the unit-interval graphon space
`TauCeti.DenseGraphLimits.GraphonSpaceI`. -/
def brownianSeparableGraphonClass (e : C(unitInterval, ℝ)) (S : ℕ → Bool) :
    TauCeti.DenseGraphLimits.GraphonSpaceI :=
  SeparationQuotient.mk (brownianSeparableGraphon e S)

/-- Definitional unfolding of `brownianSeparableGraphonClass`. -/
theorem brownianSeparableGraphonClass_def (e : C(unitInterval, ℝ)) (S : ℕ → Bool) :
    brownianSeparableGraphonClass e S = SeparationQuotient.mk (brownianSeparableGraphon e S) := by
  rfl

/-- Joint Borel measurability of `((e, S), x) ↦ orderLevelFun (brownianSeparableRel e S) x`. -/
theorem measurable_orderLevelFun_brownianSeparableRel_joint :
    Measurable (fun q : (C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ ↦
      orderLevelFun (brownianSeparableRel q.1.1 q.1.2) q.2) := by
  have hset : MeasurableSet
      {p : ((C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ) × ℝ |
        brownianSeparableRel p.1.1.1 p.1.1.2 p.2 p.1.2} :=
    measurableSet_brownianSeparableRel.preimage
      ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have hfun : (fun q : (C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ ↦
      orderLevelFun (brownianSeparableRel q.1.1 q.1.2) q.2) =
      fun q ↦ (unitUniformMeasure (Prod.mk q ⁻¹'
        {p : ((C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ) × ℝ |
          brownianSeparableRel p.1.1.1 p.1.1.2 p.2 p.1.2})).toReal := by
    ext q; rw [orderLevelFun_def, measureReal_def]; rfl
  rw [hfun]
  exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hset)

/-- For every `x : ℝ`, `(e, S) ↦ orderLevelFun (brownianSeparableRel e S) x` is Borel
measurable. -/
theorem measurable_orderLevelFun_brownianSeparableRel (x : ℝ) :
    Measurable (fun ω : C(unitInterval, ℝ) × (ℕ → Bool) ↦
      orderLevelFun (brownianSeparableRel ω.1 ω.2) x) :=
  measurable_orderLevelFun_brownianSeparableRel_joint.comp (measurable_id.prodMk measurable_const)

private lemma measurableSet_isAEContinuumTotalOrder_brownianSeparableRel :
    MeasurableSet
      {ω : C(unitInterval, ℝ) × (ℕ → Bool) |
        IsAEContinuumTotalOrder (brownianSeparableRel ω.1 ω.2)} := by
  let Ω := C(unitInterval, ℝ) × (ℕ → Bool)
  let R (ω : Ω) := brownianSeparableRel ω.1 ω.2
  have hR_xy : MeasurableSet {q : Ω × (ℝ × ℝ) | R q.1 q.2.1 q.2.2} :=
    measurableSet_brownianSeparableRel
  have hR_yx : MeasurableSet {q : Ω × (ℝ × ℝ) | R q.1 q.2.2 q.2.1} :=
    measurableSet_brownianSeparableRel.preimage
      (measurable_fst.prodMk ((measurable_snd.comp measurable_snd).prodMk
        (measurable_fst.comp measurable_snd)))
  let B₂ : Set (Ω × (ℝ × ℝ)) :=
    {q | ¬ ((R q.1 q.2.1 q.2.2 ∧ ¬ R q.1 q.2.2 q.2.1) ∨
      (R q.1 q.2.2 q.2.1 ∧ ¬ R q.1 q.2.1 q.2.2))}
  have hB₂ : MeasurableSet B₂ :=
    ((hR_xy.inter hR_yx.compl).union (hR_yx.inter hR_xy.compl)).compl
  have hR_12 : MeasurableSet {q : Ω × ((ℝ × ℝ) × ℝ) | R q.1 q.2.1.1 q.2.1.2} :=
    measurableSet_brownianSeparableRel.preimage
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hR_23 : MeasurableSet {q : Ω × ((ℝ × ℝ) × ℝ) | R q.1 q.2.1.2 q.2.2} :=
    measurableSet_brownianSeparableRel.preimage
      (measurable_fst.prodMk
        (((measurable_snd.comp (measurable_fst.comp measurable_snd))).prodMk
          (measurable_snd.comp measurable_snd)))
  have hR_13 : MeasurableSet {q : Ω × ((ℝ × ℝ) × ℝ) | R q.1 q.2.1.1 q.2.2} :=
    measurableSet_brownianSeparableRel.preimage
      (measurable_fst.prodMk
        (((measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk
          (measurable_snd.comp measurable_snd)))
  let B₃ : Set (Ω × ((ℝ × ℝ) × ℝ)) :=
    {q | ¬ (R q.1 q.2.1.1 q.2.1.2 → R q.1 q.2.1.2 q.2.2 → R q.1 q.2.1.1 q.2.2)}
  have hB₃ : MeasurableSet B₃ := by
    have heq : B₃ = {q | R q.1 q.2.1.1 q.2.1.2} ∩
        ({q | R q.1 q.2.1.2 q.2.2} ∩ {q | R q.1 q.2.1.1 q.2.2}ᶜ) := by
      ext q; simp only [B₃, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
    rw [heq]; exact hR_12.inter (hR_23.inter hR_13.compl)
  have htot : {ω : Ω | IsAEContinuumTotalOrder (R ω)} =
      {ω : Ω | (unitUniformMeasure.prod unitUniformMeasure) (Prod.mk ω ⁻¹' B₂) = 0} ∩
        {ω : Ω | ((unitUniformMeasure.prod unitUniformMeasure).prod unitUniformMeasure)
          (Prod.mk ω ⁻¹' B₃) = 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    rw [isAEContinuumTotalOrder_def, ae_iff, ae_iff]
    exact ⟨fun ⟨_, h2, h3⟩ ↦ ⟨h2, h3⟩,
      fun ⟨h2, h3⟩ ↦ ⟨measurableSet_brownianSeparableRel_slice ω.1 ω.2, h2, h3⟩⟩
  rw [htot]
  exact ((measurable_measure_prodMk_left hB₂) (measurableSet_singleton 0)).inter
    ((measurable_measure_prodMk_left hB₃) (measurableSet_singleton 0))

private lemma exists_joint_levelFun_brownianSeparablePermuton :
    ∃ ψ : (C(unitInterval, ℝ) × (ℕ → Bool)) → ℝ → ℝ,
      Measurable (fun q : (C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ ↦ ψ q.1 q.2) ∧
      ∀ ω : C(unitInterval, ℝ) × (ℕ → Bool),
        (brownianSeparablePermuton ω.1 ω.2).toMeasure = graphMeasure (ψ ω) := by
  classical
  let Ω := C(unitInterval, ℝ) × (ℕ → Bool)
  let G : Set Ω := {ω | IsAEContinuumTotalOrder (brownianSeparableRel ω.1 ω.2)}
  have hG : MeasurableSet G := measurableSet_isAEContinuumTotalOrder_brownianSeparableRel
  refine ⟨fun ω x ↦ if ω ∈ G then orderLevelFun (brownianSeparableRel ω.1 ω.2) x else x,
    Measurable.ite (hG.preimage measurable_fst)
      measurable_orderLevelFun_brownianSeparableRel_joint measurable_snd, fun ω ↦ ?_⟩
  dsimp only
  by_cases h : ω ∈ G
  · have hψ_eq : (fun x ↦ if ω ∈ G then orderLevelFun (brownianSeparableRel ω.1 ω.2) x else x) =
        orderLevelFun (brownianSeparableRel ω.1 ω.2) := by ext x; simp [h]
    rw [hψ_eq, toMeasure_brownianSeparablePermuton_of_isAEContinuumTotalOrder h]
  · have hψ_eq : (fun x ↦ if ω ∈ G then orderLevelFun (brownianSeparableRel ω.1 ω.2) x else x) =
        _root_.id := by ext x; simp [h]
    rw [hψ_eq, brownianSeparablePermuton_of_not_isAEContinuumTotalOrder h,
      graphMeasure_def, Permuton.id_def]
    rfl

/-- `(e, S) ↦ brownianSeparablePermuton e S` is Borel measurable from
`C(unitInterval, ℝ) × (ℕ → Bool)` into `Permuton`. -/
theorem measurable_brownianSeparablePermuton :
    Measurable (fun ω : C(unitInterval, ℝ) × (ℕ → Bool) ↦
      brownianSeparablePermuton ω.1 ω.2) := by
  obtain ⟨ψ, hψ_joint, htoMeas⟩ := exists_joint_levelFun_brownianSeparablePermuton
  have hψ_slice : ∀ ω, Measurable (ψ ω) := fun ω ↦
    hψ_joint.comp ((measurable_const (a := ω)).prodMk measurable_id)
  rw [← Permuton.isClosedEmbedding_toProbMeasure.isInducing.measurable_comp_iff]
  have hcomp_eq : (Permuton.toProbMeasure ∘ fun ω : C(unitInterval, ℝ) × (ℕ → Bool) ↦
      brownianSeparablePermuton ω.1 ω.2) =
      fun ω ↦ ⟨(brownianSeparablePermuton ω.1 ω.2).toMeasure, inferInstance⟩ :=
    funext fun _ ↦ ProbabilityMeasure.toMeasure_injective (by simp)
  rw [hcomp_eq]
  refine (Measure.measurable_of_measurable_coe
    (fun ω : C(unitInterval, ℝ) × (ℕ → Bool) ↦ (brownianSeparablePermuton ω.1 ω.2).toMeasure)
    fun A hA ↦ ?_).subtype_mk
  have heq : (fun ω : C(unitInterval, ℝ) × (ℕ → Bool) ↦
      (brownianSeparablePermuton ω.1 ω.2).toMeasure A) =
      fun ω ↦ unitUniformMeasure (Prod.mk ω ⁻¹' {q | (q.2, ψ q.1 q.2) ∈ A}) := by
    ext ω
    rw [htoMeas ω, graphMeasure_def,
      Measure.map_apply (f := fun x ↦ (x, ψ ω x)) (measurable_id.prodMk (hψ_slice ω)) hA]
    rfl
  rw [heq]
  exact measurable_measure_prodMk_left (hA.preimage (measurable_snd.prodMk hψ_joint))

/-- For every `n ≥ 1`, `(e, S) ↦ (brownianSeparablePermuton e S).sampledPermLaw n hn` is Borel
measurable from `C(unitInterval, ℝ) × (ℕ → Bool)` into `Measure PatternPerm`. -/
theorem measurable_sampledPermLaw_brownianSeparablePermuton {n : ℕ} (hn : 0 < n) :
    Measurable (fun ω : C(unitInterval, ℝ) × (ℕ → Bool) ↦
      (brownianSeparablePermuton ω.1 ω.2).sampledPermLaw n hn) := by
  obtain ⟨ψ, hψ_joint, htoMeas⟩ := exists_joint_levelFun_brownianSeparablePermuton
  have hψ_slice : ∀ ω, Measurable (ψ ω) := fun ω ↦
    hψ_joint.comp ((measurable_const (a := ω)).prodMk measurable_id)
  let μU := Measure.pi (fun _ : Fin n ↦ unitUniformMeasure)
  let F : (C(unitInterval, ℝ) × (ℕ → Bool)) × (Fin n → ℝ) → PatternPerm :=
    fun q ↦ inducedPatternPerm hn (fun i ↦ (q.2 i, ψ q.1 (q.2 i)))
  have hF_meas : Measurable F :=
    (measurable_inducedPatternPerm hn).comp <| measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_snd).prodMk
        (hψ_joint.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have heq : (fun ω : C(unitInterval, ℝ) × (ℕ → Bool) ↦
      ((brownianSeparablePermuton ω.1 ω.2).sampledPermLaw n hn) A) =
      fun ω ↦ μU (Prod.mk ω ⁻¹' (F ⁻¹' A)) := by
    ext ω
    have hgr : Measurable (fun u : ℝ ↦ (u, ψ ω u)) := measurable_id.prodMk (hψ_slice ω)
    have htu : Measurable (fun u : Fin n → ℝ ↦ fun i : Fin n ↦ (u i, ψ ω (u i))) :=
      measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).prodMk
        ((hψ_slice ω).comp (measurable_pi_apply i))
    rw [Permuton.sampledPermLaw_def, htoMeas ω]
    simp_rw [graphMeasure_def]
    rw [← Measure.pi_map_pi (fun _ ↦ hgr.aemeasurable),
      Measure.map_map (measurable_inducedPatternPerm hn) htu,
      Measure.map_apply ((measurable_inducedPatternPerm hn).comp htu) hA]
    rfl
  rw [heq]
  exact measurable_measure_prodMk_left (hA.preimage hF_meas)

/-- `(e, S) ↦ brownianSeparableGraphonClass e S` is Borel measurable from
`C(unitInterval, ℝ) × (ℕ → Bool)` into `TauCeti.DenseGraphLimits.GraphonSpaceI`. -/
theorem measurable_brownianSeparableGraphonClass :
    Measurable (fun ω : C(unitInterval, ℝ) × (ℕ → Bool) ↦
      brownianSeparableGraphonClass ω.1 ω.2) := by
  have hm := TauCeti.DenseGraphLimits.measurable_graphonSpace_mk
    (W := fun ω : C(unitInterval, ℝ) × (ℕ → Bool) ↦ brownianSeparableGraphon ω.1 ω.2)
    (by
      have heq : (fun p : (C(unitInterval, ℝ) × (ℕ → Bool)) × I × I ↦
          brownianSeparableGraphon p.1.1 p.1.2 p.2.1 p.2.2) =
          fun q ↦ if (q.2.1 < q.2.2 ∧ brownianSeparableRel q.1.1 q.1.2 (q.2.2 : ℝ) (q.2.1 : ℝ)) ∨
            (q.2.2 < q.2.1 ∧ brownianSeparableRel q.1.1 q.1.2 (q.2.1 : ℝ) (q.2.2 : ℝ)) then
            (1 : ℝ) else 0 := by ext p; simp
      rw [heq]
      exact measurable_brownianSeparableGraphon_uncurry)
  simpa only [brownianSeparableGraphonClass_def] using hm

/-! ### 3. Strict-Order Properties and Almost-Sure Continuum Total Order -/

/-- `brownianSeparableRel e S` is irreflexive on `ℝ` for every `e` and `S`. -/
theorem irrefl_brownianSeparableRel (e : C(unitInterval, ℝ)) (S : ℕ → Bool) (x : ℝ) :
    ¬ brownianSeparableRel e S x x :=
  fun h ↦ h.2.2.1 rfl

/-- `brownianSeparableRel e S` is asymmetric on `ℝ` for every `e` and `S`. -/
theorem asymm_brownianSeparableRel {e : C(unitInterval, ℝ)} {S : ℕ → Bool} {x y : ℝ}
    (hxy : brownianSeparableRel e S x y) : ¬ brownianSeparableRel e S y x := by
  intro hyx
  have hmin : Set.projIcc 0 1 zero_le_one (min y x) = Set.projIcc 0 1 zero_le_one (min x y) := by
    rw [min_comm]
  have hmax : Set.projIcc 0 1 zero_le_one (max y x) = Set.projIcc 0 1 zero_le_one (max x y) := by
    rw [max_comm]
  rcases hxy.2.2.2.2.2 with ⟨hlt, hs1⟩ | ⟨hgt, hs1⟩ <;>
    rcases hyx.2.2.2.2.2 with ⟨hlt', hs2⟩ | ⟨hgt', hs2⟩
  · exact (lt_asymm hlt hlt').elim
  · rw [hmin, hmax, hs1] at hs2; exact Bool.noConfusion hs2
  · rw [hmin, hmax, hs1] at hs2; exact Bool.noConfusion hs2
  · exact (lt_asymm hgt hgt').elim

private lemma projIcc_coe_unitInterval (u : unitInterval) :
    Set.projIcc (0 : ℝ) 1 zero_le_one (u : ℝ) = u := by
  ext; rw [Set.coe_projIcc, min_eq_right u.property.2, max_eq_right u.property.1]

/-- Characterization of `brownianSeparableRel e S (u : ℝ) (v : ℝ)` for `u, v : unitInterval`. -/
theorem brownianSeparableRel_coe_iff (e : C(unitInterval, ℝ)) (S : ℕ → Bool)
    (u v : unitInterval) :
    brownianSeparableRel e S (u : ℝ) (v : ℝ) ↔
      u ≠ v ∧
        intervalArgmin e (min u v) (max u v) ∈ Set.Ioo (min u v) (max u v) ∧
        (∀ t ∈ Set.Icc (min u v) (max u v),
          e t = sInf (e '' Set.Icc (min u v) (max u v)) →
            t = intervalArgmin e (min u v) (max u v)) ∧
        ((u < v ∧ S (excursionMinIdx e u v) = true) ∨
          (v < u ∧ S (excursionMinIdx e u v) = false)) := by
  have hm_min : Set.projIcc (0 : ℝ) 1 zero_le_one (min (u : ℝ) (v : ℝ)) = min u v := by
    rcases le_total u v with h | h
    · have hc : (u : ℝ) ≤ (v : ℝ) := h
      rw [min_eq_left hc, min_eq_left h, projIcc_coe_unitInterval]
    · have hc : (v : ℝ) ≤ (u : ℝ) := h
      rw [min_eq_right hc, min_eq_right h, projIcc_coe_unitInterval]
  have hm_max : Set.projIcc (0 : ℝ) 1 zero_le_one (max (u : ℝ) (v : ℝ)) = max u v := by
    rcases le_total u v with h | h
    · have hc : (u : ℝ) ≤ (v : ℝ) := h
      rw [max_eq_right hc, max_eq_right h, projIcc_coe_unitInterval]
    · have hc : (v : ℝ) ≤ (u : ℝ) := h
      rw [max_eq_left hc, max_eq_left h, projIcc_coe_unitInterval]
  have hidx : excursionMinIdx e (min u v) (max u v) = excursionMinIdx e u v := by
    simp only [excursionMinIdx_def, min_eq_left min_le_max, max_eq_right min_le_max]
  rw [brownianSeparableRel_def]
  simp only [u.property, v.property, true_and, ne_eq, Subtype.ext_iff, hm_min, hm_max, hidx,
      Subtype.coe_lt_coe]

private lemma excursionMinIdx_eq_of_intervalArgmin_eq (e : C(unitInterval, ℝ))
    {a₁ b₁ a₂ b₂ : unitInterval}
    (h : intervalArgmin e (min a₁ b₁) (max a₁ b₁) = intervalArgmin e (min a₂ b₂) (max a₂ b₂)) :
    excursionMinIdx e a₁ b₁ = excursionMinIdx e a₂ b₂ := by
  simp only [excursionMinIdx_def, h]

private lemma excursionMinIdx_comm (e : C(unitInterval, ℝ)) (a b : unitInterval) :
    excursionMinIdx e a b = excursionMinIdx e b a := by
  apply excursionMinIdx_eq_of_intervalArgmin_eq; rw [min_comm, max_comm]

private lemma sInf_Icc_eq_of_subset_mem {e : C(unitInterval, ℝ)} {a b u v z : unitInterval}
    (huv : u ≤ v) (hau : a ≤ u) (hvb : v ≤ b) (hzu : u ≤ z) (hzv : z ≤ v)
    (hz_min : e z = sInf (e '' Set.Icc a b)) :
    sInf (e '' Set.Icc u v) = sInf (e '' Set.Icc a b) := by
  refine le_antisymm (hz_min ▸ csInf_le (isCompact_image_Icc e u v).bddBelow ⟨z, ⟨hzu, hzv⟩, rfl⟩)
    (csInf_le_csInf (isCompact_image_Icc e a b).bddBelow
      ((nonempty_Icc.mpr huv).image e) (Set.image_mono (Set.Icc_subset_Icc hau hvb)))

private lemma apply_ne_of_disjoint_Ioo_of_isGoodExcursionPath {e : C(unitInterval, ℝ)}
    (he : IsGoodExcursionPath e) {a₁ b₁ a₂ b₂ m₁ m₂ : unitInterval} (hb₁a₂ : b₁ ≤ a₂)
    (hm₁ : m₁ ∈ Set.Ioo a₁ b₁) (hmin₁ : e m₁ = sInf (e '' Set.Icc a₁ b₁))
    (hm₂ : m₂ ∈ Set.Ioo a₂ b₂) (hmin₂ : e m₂ = sInf (e '' Set.Icc a₂ b₂)) :
    e m₁ ≠ e m₂ := by
  obtain ⟨r₁, hr₁a, hr₁m⟩ := exists_rat_btwn (Subtype.coe_lt_coe.mpr hm₁.1)
  obtain ⟨s₁, hs₁m, hs₁b⟩ := exists_rat_btwn (Subtype.coe_lt_coe.mpr hm₁.2)
  obtain ⟨r₂, hr₂a, hr₂m⟩ := exists_rat_btwn (Subtype.coe_lt_coe.mpr hm₂.1)
  obtain ⟨s₂, hs₂m, hs₂b⟩ := exists_rat_btwn (Subtype.coe_lt_coe.mpr hm₂.2)
  have hr₁0 : 0 < r₁ := (Rat.cast_pos (K := ℝ)).mp (a₁.property.1.trans_lt hr₁a)
  have hr₁s₁ : r₁ ≤ s₁ := (Rat.cast_le (K := ℝ)).mp (hr₁m.le.trans hs₁m.le)
  have hs₁r₂ : s₁ < r₂ := (Rat.cast_lt (K := ℝ)).mp
    (hs₁b.trans (lt_of_le_of_lt (Subtype.coe_le_coe.mpr hb₁a₂) hr₂a))
  have hr₂s₂ : r₂ ≤ s₂ := (Rat.cast_le (K := ℝ)).mp (hr₂m.le.trans hs₂m.le)
  have hs₂1 : s₂ < 1 :=
    (Rat.cast_lt (K := ℝ)).mp ((hs₂b.trans_le b₂.property.2).trans_eq Rat.cast_one.symm)
  let pR (q : ℚ) := Set.projIcc (0 : ℝ) 1 zero_le_one (q : ℝ)
  have hcoe (q : ℚ) (h0 : 0 ≤ q) (h1 : q ≤ 1) : (pR q : ℝ) = (q : ℝ) := by
    dsimp [pR]
    rw [Set.coe_projIcc, min_eq_right (by exact_mod_cast h1), max_eq_right (by exact_mod_cast h0)]
  have hc_r₁ := hcoe r₁ hr₁0.le (hr₁s₁.trans (hs₁r₂.le.trans (hr₂s₂.trans hs₂1.le)))
  have hc_s₁ := hcoe s₁ (hr₁0.le.trans hr₁s₁) (hs₁r₂.le.trans (hr₂s₂.trans hs₂1.le))
  have hc_r₂ := hcoe r₂ (hr₁0.le.trans (hr₁s₁.trans hs₁r₂.le)) (hr₂s₂.trans hs₂1.le)
  have hc_s₂ := hcoe s₂ (hr₁0.le.trans (hr₁s₁.trans (hs₁r₂.le.trans hr₂s₂))) hs₂1.le
  have h1 := sInf_Icc_eq_of_subset_mem (u := pR r₁) (v := pR s₁)
    (Set.monotone_projIcc zero_le_one (by exact_mod_cast hr₁s₁))
    (Subtype.coe_le_coe.mp (hc_r₁ ▸ hr₁a.le)) (Subtype.coe_le_coe.mp (hc_s₁ ▸ hs₁b.le))
    (Subtype.coe_le_coe.mp (hc_r₁ ▸ hr₁m.le)) (Subtype.coe_le_coe.mp (hc_s₁ ▸ hs₁m.le)) hmin₁
  have h2 := sInf_Icc_eq_of_subset_mem (u := pR r₂) (v := pR s₂)
    (Set.monotone_projIcc zero_le_one (by exact_mod_cast hr₂s₂))
    (Subtype.coe_le_coe.mp (hc_r₂ ▸ hr₂a.le)) (Subtype.coe_le_coe.mp (hc_s₂ ▸ hs₂b.le))
    (Subtype.coe_le_coe.mp (hc_r₂ ▸ hr₂m.le)) (Subtype.coe_le_coe.mp (hc_s₂ ▸ hs₂m.le)) hmin₂
  intro heq
  exact ((isGoodExcursionPath_iff e).mp he).2.2.2.2 r₁ s₁ r₂ s₂ hr₁0 hr₁s₁ hs₁r₂ hr₂s₂ hs₂1
    (h1.trans ((hmin₁.symm.trans (heq.trans hmin₂)).trans h2.symm))

private lemma unique_min_of_mem_subinterval {e : C(unitInterval, ℝ)} {a b u v : unitInterval}
    (hau : a ≤ u) (hvb : v ≤ b)
    (huniq : ∀ t ∈ Set.Icc a b, e t = sInf (e '' Set.Icc a b) → t = intervalArgmin e a b)
    (hm_uv : intervalArgmin e a b ∈ Set.Ioo u v) :
    intervalArgmin e u v = intervalArgmin e a b ∧
      intervalArgmin e u v ∈ Set.Ioo u v ∧
      ∀ t ∈ Set.Icc u v, e t = sInf (e '' Set.Icc u v) → t = intervalArgmin e u v := by
  have huv : u ≤ v := (hm_uv.1.trans hm_uv.2).le
  have hab : a ≤ b := hau.trans (huv.trans hvb)
  have hsInf := sInf_Icc_eq_of_subset_mem huv hau hvb hm_uv.1.le hm_uv.2.le
    (apply_intervalArgmin_eq_sInf e hab)
  have hu_sub : ∀ t ∈ Set.Icc u v, e t = sInf (e '' Set.Icc u v) → t = intervalArgmin e a b :=
    fun t ht hmin ↦ huniq t ⟨hau.trans ht.1, ht.2.trans hvb⟩ (hmin.trans hsInf)
  have heq : intervalArgmin e u v = intervalArgmin e a b :=
    hu_sub _ (intervalArgmin_mem_Icc e huv) (apply_intervalArgmin_eq_sInf e huv)
  exact ⟨heq, heq ▸ hm_uv, fun t ht hmin ↦ (hu_sub t ht hmin).trans heq.symm⟩

private lemma trans_mid_of_isGoodExcursionPath {e : C(unitInterval, ℝ)}
    (he : IsGoodExcursionPath e) {a b c : unitInterval} (hab : a < b) (hbc : b < c)
    (hm₁ : intervalArgmin e a b ∈ Set.Ioo a b)
    (hu₁ : ∀ t ∈ Set.Icc a b, e t = sInf (e '' Set.Icc a b) → t = intervalArgmin e a b)
    (hm₂ : intervalArgmin e b c ∈ Set.Ioo b c)
    (hu₂ : ∀ t ∈ Set.Icc b c, e t = sInf (e '' Set.Icc b c) → t = intervalArgmin e b c) :
    intervalArgmin e a c ∈ Set.Ioo a c ∧
      (∀ t ∈ Set.Icc a c, e t = sInf (e '' Set.Icc a c) → t = intervalArgmin e a c) ∧
      (excursionMinIdx e a c = excursionMinIdx e a b ∨
        excursionMinIdx e a c = excursionMinIdx e b c) := by
  let m₁ := intervalArgmin e a b
  let m₂ := intervalArgmin e b c
  have hac : a < c := hab.trans hbc
  have hne_val : e m₁ ≠ e m₂ := apply_ne_of_disjoint_Ioo_of_isGoodExcursionPath he le_rfl hm₁
    (apply_intervalArgmin_eq_sInf e hab.le) hm₂ (apply_intervalArgmin_eq_sInf e hbc.le)
  have hunion : ∀ t ∈ Set.Icc a c, t ∈ Set.Icc a b ∨ t ∈ Set.Icc b c := fun t ht ↦
    (le_total t b).imp (fun h ↦ ⟨ht.1, h⟩) (fun h ↦ ⟨h, ht.2⟩)
  rcases lt_or_gt_of_ne hne_val with hlt | hgt
  · have hm₁_ac : m₁ ∈ Set.Ioo a c := ⟨hm₁.1, hm₁.2.trans hbc⟩
    have hsInf_ac : sInf (e '' Set.Icc a c) = e m₁ := by
      refine le_antisymm
        (csInf_le (isCompact_image_Icc e a c).bddBelow ⟨m₁, ⟨hm₁_ac.1.le, hm₁_ac.2.le⟩, rfl⟩)
        (le_csInf ((nonempty_Icc.mpr hac.le).image e) ?_)
      rintro _ ⟨t, ht, rfl⟩
      exact (hunion t ht).elim (apply_intervalArgmin_le e hab.le)
        fun h ↦ hlt.le.trans (apply_intervalArgmin_le e hbc.le h)
    have huniq_ac : ∀ t ∈ Set.Icc a c, e t = sInf (e '' Set.Icc a c) → t = m₁ := fun t ht hmin ↦
      (hunion t ht).elim
        (fun h ↦ hu₁ t h (hmin.trans (hsInf_ac.trans (apply_intervalArgmin_eq_sInf e hab.le))))
        (fun h ↦ absurd (hmin.trans hsInf_ac)
          (hlt.trans_le (apply_intervalArgmin_le e hbc.le h)).ne')
    have harg :=
      huniq_ac _ (intervalArgmin_mem_Icc e hac.le) (apply_intervalArgmin_eq_sInf e hac.le)
    refine ⟨harg ▸ hm₁_ac, fun t ht hmin ↦ (huniq_ac t ht hmin).trans harg.symm, Or.inl ?_⟩
    apply excursionMinIdx_eq_of_intervalArgmin_eq
    simpa only [min_eq_left hac.le, max_eq_right hac.le, min_eq_left hab.le, max_eq_right hab.le]
  · have hm₂_ac : m₂ ∈ Set.Ioo a c := ⟨hab.trans hm₂.1, hm₂.2⟩
    have hsInf_ac : sInf (e '' Set.Icc a c) = e m₂ := by
      refine le_antisymm
        (csInf_le (isCompact_image_Icc e a c).bddBelow ⟨m₂, ⟨hm₂_ac.1.le, hm₂_ac.2.le⟩, rfl⟩)
        (le_csInf ((nonempty_Icc.mpr hac.le).image e) ?_)
      rintro _ ⟨t, ht, rfl⟩
      exact (hunion t ht).elim (fun h ↦ hgt.le.trans (apply_intervalArgmin_le e hab.le h))
        (apply_intervalArgmin_le e hbc.le)
    have huniq_ac : ∀ t ∈ Set.Icc a c, e t = sInf (e '' Set.Icc a c) → t = m₂ := fun t ht hmin ↦
      (hunion t ht).elim
        (fun h ↦ absurd (hmin.trans hsInf_ac)
          (hgt.trans_le (apply_intervalArgmin_le e hab.le h)).ne')
        (fun h ↦ hu₂ t h (hmin.trans (hsInf_ac.trans (apply_intervalArgmin_eq_sInf e hbc.le))))
    have harg :=
      huniq_ac _ (intervalArgmin_mem_Icc e hac.le) (apply_intervalArgmin_eq_sInf e hac.le)
    refine ⟨harg ▸ hm₂_ac, fun t ht hmin ↦ (huniq_ac t ht hmin).trans harg.symm, Or.inr ?_⟩
    apply excursionMinIdx_eq_of_intervalArgmin_eq
    simpa only [min_eq_left hac.le, max_eq_right hac.le, min_eq_left hbc.le, max_eq_right hbc.le]

private lemma unique_min_exclude_right {e : C(unitInterval, ℝ)} {a b c : unitInterval}
    (hab : a < b) (hbc : b < c) (hm_ac : intervalArgmin e a c ∈ Set.Ioo a c)
    (hu_ac : ∀ t ∈ Set.Icc a c, e t = sInf (e '' Set.Icc a c) → t = intervalArgmin e a c)
    (hne : intervalArgmin e a c ≠ intervalArgmin e b c) :
    intervalArgmin e a b = intervalArgmin e a c ∧
      intervalArgmin e a b ∈ Set.Ioo a b ∧
      ∀ t ∈ Set.Icc a b, e t = sInf (e '' Set.Icc a b) → t = intervalArgmin e a b := by
  have hm_lt : intervalArgmin e a c < b := by
    by_contra hge
    have hsInf := sInf_Icc_eq_of_subset_mem hbc.le hab.le le_rfl (not_lt.mp hge) hm_ac.2.le
      (apply_intervalArgmin_eq_sInf e (hab.trans hbc).le)
    exact hne (hu_ac (intervalArgmin e b c)
      ⟨hab.le.trans (intervalArgmin_mem_Icc e hbc.le).1, (intervalArgmin_mem_Icc e hbc.le).2⟩
      ((apply_intervalArgmin_eq_sInf e hbc.le).trans hsInf)).symm
  exact unique_min_of_mem_subinterval le_rfl hbc.le hu_ac ⟨hm_ac.1, hm_lt⟩

private lemma unique_min_exclude_left {e : C(unitInterval, ℝ)} {a b c : unitInterval}
    (hab : a < b) (hbc : b < c) (hm_ac : intervalArgmin e a c ∈ Set.Ioo a c)
    (hu_ac : ∀ t ∈ Set.Icc a c, e t = sInf (e '' Set.Icc a c) → t = intervalArgmin e a c)
    (hne : intervalArgmin e a c ≠ intervalArgmin e a b) :
    intervalArgmin e b c = intervalArgmin e a c ∧
      intervalArgmin e b c ∈ Set.Ioo b c ∧
      ∀ t ∈ Set.Icc b c, e t = sInf (e '' Set.Icc b c) → t = intervalArgmin e b c := by
  have hm_gt : b < intervalArgmin e a c := by
    by_contra hle
    have hsInf := sInf_Icc_eq_of_subset_mem hab.le le_rfl hbc.le hm_ac.1.le (not_lt.mp hle)
      (apply_intervalArgmin_eq_sInf e (hab.trans hbc).le)
    exact hne (hu_ac (intervalArgmin e a b)
      ⟨(intervalArgmin_mem_Icc e hab.le).1, (intervalArgmin_mem_Icc e hab.le).2.trans hbc.le⟩
      ((apply_intervalArgmin_eq_sInf e hab.le).trans hsInf)).symm
  exact unique_min_of_mem_subinterval hab.le le_rfl hu_ac ⟨hm_gt, hm_ac.2⟩

/-- For every good excursion path `e` and every sign sequence `S : ℕ → Bool`,
`brownianSeparableRel e S` is transitive on `ℝ`. -/
theorem trans_brownianSeparableRel_of_isGoodExcursionPath {e : C(unitInterval, ℝ)}
    (he : IsGoodExcursionPath e) {S : ℕ → Bool} {x y z : ℝ}
    (hxy : brownianSeparableRel e S x y) (hyz : brownianSeparableRel e S y z) :
    brownianSeparableRel e S x z := by
  have hxz_ne : x ≠ z := fun heq ↦ asymm_brownianSeparableRel hxy (heq ▸ hyz)
  let u : unitInterval := ⟨x, hxy.1⟩
  let v : unitInterval := ⟨y, hxy.2.1⟩
  let w : unitInterval := ⟨z, hyz.2.1⟩
  have huv_rel := (brownianSeparableRel_coe_iff e S u v).mp hxy
  have hvw_rel := (brownianSeparableRel_coe_iff e S v w).mp hyz
  rw [show x = (u : ℝ) from rfl, show z = (w : ℝ) from rfl, brownianSeparableRel_coe_iff]
  have huw_ne : u ≠ w := fun h ↦ hxz_ne (congrArg Subtype.val h)
  refine ⟨huw_ne, ?_⟩
  rcases lt_or_gt_of_ne huv_rel.1 with huv | hvu <;>
    rcases lt_or_gt_of_ne hvw_rel.1 with hvw | hwv
  · have huw : u < w := huv.trans hvw
    simp only [min_eq_left huv.le, max_eq_right huv.le, huv, true_and, huv.not_gt, false_and,
      or_false] at huv_rel
    simp only [min_eq_left hvw.le, max_eq_right hvw.le, hvw, true_and, hvw.not_gt, false_and,
      or_false] at hvw_rel
    simp only [min_eq_left huw.le, max_eq_right huw.le, huw, true_and, huw.not_gt, false_and,
      or_false]
    obtain ⟨hm_uw, hu_uw, hidx⟩ := trans_mid_of_isGoodExcursionPath he huv hvw
      huv_rel.2.1 huv_rel.2.2.1 hvw_rel.2.1 hvw_rel.2.2.1
    refine ⟨hm_uw, hu_uw, ?_⟩
    rcases hidx with h1 | h2 <;> [rw [h1, huv_rel.2.2.2]; rw [h2, hvw_rel.2.2.2]]
  · simp only [min_eq_left huv.le, max_eq_right huv.le, huv, true_and, huv.not_gt, false_and,
      or_false] at huv_rel
    simp only [min_eq_right hwv.le, max_eq_left hwv.le, hwv.not_gt, false_and, hwv, true_and,
      false_or] at hvw_rel
    have hm_ne : intervalArgmin e u v ≠ intervalArgmin e w v := fun hm_eq ↦ by
      have hidx : excursionMinIdx e u v = excursionMinIdx e v w := by
        rw [excursionMinIdx_comm e v w]; apply excursionMinIdx_eq_of_intervalArgmin_eq
        rwa [min_eq_left huv.le, max_eq_right huv.le, min_eq_left hwv.le, max_eq_right hwv.le]
      have h2 := hvw_rel.2.2.2; rw [← hidx, huv_rel.2.2.2] at h2; exact Bool.noConfusion h2
    rcases lt_or_gt_of_ne huw_ne with huw | hwu
    · obtain ⟨harg, hm_uw, hu_uw⟩ :=
        unique_min_exclude_right huw hwv huv_rel.2.1 huv_rel.2.2.1 hm_ne
      simp only [min_eq_left huw.le, max_eq_right huw.le, huw, true_and, huw.not_gt, false_and,
        or_false]
      refine ⟨hm_uw, hu_uw, ?_⟩
      have hidx : excursionMinIdx e u w = excursionMinIdx e u v := by
        apply excursionMinIdx_eq_of_intervalArgmin_eq
        rwa [min_eq_left huw.le, max_eq_right huw.le, min_eq_left huv.le, max_eq_right huv.le]
      rw [hidx, huv_rel.2.2.2]
    · obtain ⟨harg, hm_wu, hu_wu⟩ :=
        unique_min_exclude_right hwu huv hvw_rel.2.1 hvw_rel.2.2.1 hm_ne.symm
      simp only [min_eq_right hwu.le, max_eq_left hwu.le, hwu.not_gt, false_and, hwu, true_and,
        false_or]
      refine ⟨hm_wu, hu_wu, ?_⟩
      have hidx : excursionMinIdx e u w = excursionMinIdx e v w := by
        rw [excursionMinIdx_comm e u w, excursionMinIdx_comm e v w]
        apply excursionMinIdx_eq_of_intervalArgmin_eq
        rwa [min_eq_left hwu.le, max_eq_right hwu.le, min_eq_left hwv.le, max_eq_right hwv.le]
      rw [hidx, hvw_rel.2.2.2]
  · simp only [min_eq_right hvu.le, max_eq_left hvu.le, hvu.not_gt, false_and, hvu, true_and,
      false_or] at huv_rel
    simp only [min_eq_left hvw.le, max_eq_right hvw.le, hvw, true_and, hvw.not_gt, false_and,
      or_false] at hvw_rel
    have hm_ne : intervalArgmin e v u ≠ intervalArgmin e v w := fun hm_eq ↦ by
      have hidx : excursionMinIdx e u v = excursionMinIdx e v w := by
        rw [excursionMinIdx_comm e u v]; apply excursionMinIdx_eq_of_intervalArgmin_eq
        rwa [min_eq_left hvu.le, max_eq_right hvu.le, min_eq_left hvw.le, max_eq_right hvw.le]
      have h1 := huv_rel.2.2.2; rw [hidx, hvw_rel.2.2.2] at h1; exact Bool.noConfusion h1
    rcases lt_or_gt_of_ne huw_ne with huw | hwu
    · obtain ⟨harg, hm_uw, hu_uw⟩ :=
        unique_min_exclude_left hvu huw hvw_rel.2.1 hvw_rel.2.2.1 hm_ne.symm
      simp only [min_eq_left huw.le, max_eq_right huw.le, huw, true_and, huw.not_gt, false_and,
        or_false]
      refine ⟨hm_uw, hu_uw, ?_⟩
      have hidx : excursionMinIdx e u w = excursionMinIdx e v w := by
        apply excursionMinIdx_eq_of_intervalArgmin_eq
        rwa [min_eq_left huw.le, max_eq_right huw.le, min_eq_left hvw.le, max_eq_right hvw.le]
      rw [hidx, hvw_rel.2.2.2]
    · obtain ⟨harg, hm_wu, hu_wu⟩ := unique_min_exclude_left hvw hwu huv_rel.2.1 huv_rel.2.2.1 hm_ne
      simp only [min_eq_right hwu.le, max_eq_left hwu.le, hwu.not_gt, false_and, hwu, true_and,
        false_or]
      refine ⟨hm_wu, hu_wu, ?_⟩
      have hidx : excursionMinIdx e u w = excursionMinIdx e u v := by
        rw [excursionMinIdx_comm e u w, excursionMinIdx_comm e u v]
        apply excursionMinIdx_eq_of_intervalArgmin_eq
        rwa [min_eq_left hwu.le, max_eq_right hwu.le, min_eq_left hvu.le, max_eq_right hvu.le]
      rw [hidx, huv_rel.2.2.2]
  · have hwu : w < u := hwv.trans hvu
    simp only [min_eq_right hvu.le, max_eq_left hvu.le, hvu.not_gt, false_and, hvu, true_and,
      false_or] at huv_rel
    simp only [min_eq_right hwv.le, max_eq_left hwv.le, hwv.not_gt, false_and, hwv, true_and,
      false_or] at hvw_rel
    simp only [min_eq_right hwu.le, max_eq_left hwu.le, hwu.not_gt, false_and, hwu, true_and,
      false_or]
    obtain ⟨hm_wu, hu_wu, hidx⟩ := trans_mid_of_isGoodExcursionPath he hwv hvu
      hvw_rel.2.1 hvw_rel.2.2.1 huv_rel.2.1 huv_rel.2.2.1
    refine ⟨hm_wu, hu_wu, ?_⟩
    rw [excursionMinIdx_comm e u w]
    rcases hidx with h1 | h2
    · rw [h1, excursionMinIdx_comm e w v, hvw_rel.2.2.2]
    · rw [h2, excursionMinIdx_comm e v u, huv_rel.2.2.2]

/-- **Almost-sure continuum total order**: for `vervaatExcursionMeasure`-almost every excursion
`e` and every sign sequence `S : ℕ → Bool`, `brownianSeparableRel e S` is an almost-everywhere
continuum total order on `ℝ`. -/
theorem ae_isAEContinuumTotalOrder_brownianSeparableRel :
    ∀ᵐ (e : C(unitInterval, ℝ)) ∂(vervaatExcursionMeasure : Measure C(unitInterval, ℝ)),
      ∀ S : ℕ → Bool, IsAEContinuumTotalOrder (brownianSeparableRel e S) := by
  have hae_Icc : ∀ᵐ p : ℝ × ℝ ∂(unitUniformMeasure.prod unitUniformMeasure),
      p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 :=
    ((Measure.quasiMeasurePreserving_fst (μ := unitUniformMeasure)
      (ν := unitUniformMeasure)).ae ae_mem_Icc_unitUniformMeasure).and
      ((Measure.quasiMeasurePreserving_snd (μ := unitUniformMeasure)
        (ν := unitUniformMeasure)).ae ae_mem_Icc_unitUniformMeasure)
  filter_upwards [ae_isGoodExcursionPath_stdBrownianExcursion,
    ae_interior_min_stdBrownianExcursion] with e he hint S
  rw [isAEContinuumTotalOrder_def]
  refine ⟨measurableSet_brownianSeparableRel_slice e S, ?_,
    Eventually.of_forall fun _ h1 h2 ↦ trans_brownianSeparableRel_of_isGoodExcursionPath he h1 h2⟩
  filter_upwards [hae_Icc, hint] with p ⟨hp1, hp2⟩ ⟨hxy_lt, hm_Ioo, huniq⟩
  have hne : p.1 ≠ p.2 := fun heq ↦ hxy_lt.ne (by rw [heq, min_self, max_self])
  let x' := Set.projIcc (0 : ℝ) 1 zero_le_one (min p.1 p.2)
  let y' := Set.projIcc (0 : ℝ) 1 zero_le_one (max p.1 p.2)
  have hmin_sym : Set.projIcc (0 : ℝ) 1 zero_le_one (min p.2 p.1) = x' := by
    dsimp [x']; rw [min_comm]
  have hmax_sym : Set.projIcc (0 : ℝ) 1 zero_le_one (max p.2 p.1) = y' := by
    dsimp [y']; rw [max_comm]
  rcases lt_or_gt_of_ne hne with hlt | hgt <;>
    cases hs : S (excursionMinIdx e x' y')
  · have hr : brownianSeparableRel e S p.2 p.1 :=
      ⟨hp2, hp1, hne.symm, by rw [hmin_sym, hmax_sym]; exact hm_Ioo,
        by rw [hmin_sym, hmax_sym]; exact huniq,
        Or.inr ⟨hlt, by rw [hmin_sym, hmax_sym]; exact hs⟩⟩
    exact Or.inr ⟨hr, asymm_brownianSeparableRel hr⟩
  · have hr : brownianSeparableRel e S p.1 p.2 := ⟨hp1, hp2, hne, hm_Ioo, huniq, Or.inl ⟨hlt, hs⟩⟩
    exact Or.inl ⟨hr, asymm_brownianSeparableRel hr⟩
  · have hr : brownianSeparableRel e S p.1 p.2 := ⟨hp1, hp2, hne, hm_Ioo, huniq, Or.inr ⟨hgt, hs⟩⟩
    exact Or.inl ⟨hr, asymm_brownianSeparableRel hr⟩
  · have hr : brownianSeparableRel e S p.2 p.1 :=
      ⟨hp2, hp1, hne.symm, by rw [hmin_sym, hmax_sym]; exact hm_Ioo,
        by rw [hmin_sym, hmax_sym]; exact huniq,
        Or.inl ⟨hgt, by rw [hmin_sym, hmax_sym]; exact hs⟩⟩
    exact Or.inr ⟨hr, asymm_brownianSeparableRel hr⟩

end ProbabilityTheory
