module

public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Operations and Witness Decoding on Binary-Encoded Integer Lists

This module develops deterministic polynomial-time structural list operations, bounded list
builders, summation combinators, and a total left-inverse witness decoder over the prefix-free
pair-delimited binary encoding `Computability.encodeBinaryNatList` of `List ℕ` in Mathlib's
multi-stack Turing machine model (`Turing.FinTM2`), proved under standard Lean axioms.

## Main declarations

- **Delimiter counting & segment bit extraction**: `Computability.rawDelimCount`,
  `Computability.rawDelimCount_def`, `Computability.rawExtractBits`,
  `Computability.rawExtractBits_def`, `Computability.rawDelimCount_encodeBinaryNatList_length`,
  `Computability.rawExtractBits_encodeBinaryNatList`,
  `Computability.computableInPolyTime_rawDelimCount`,
  `Computability.computableInPolyTime_rawExtractBits`.
- **Polynomial-time `List ℕ` operations & builders**:
  `Computability.computableInPolyTime_length_binNatList`,
  `Computability.computableInPolyTime_getD_binNatList`,
  `Computability.computableInPolyTime_headD_binNatList`,
  `Computability.computableInPolyTime_singleton_binNatList`,
  `Computability.computableInPolyTime_append_binNatList`,
  `Computability.computableInPolyTime_cons_binNatList`,
  `Computability.computableInPolyTime_build_flatMap_binNatList`,
  `Computability.computableInPolyTime_build_binNatList`,
  `Computability.computableInPolyTime_tail_binNatList`,
  `Computability.sum_lt_two_pow_length_encodeBinaryNatList`,
  `Computability.computableInPolyTime_sum_binNatList`,
  `Computability.computableInPolyTime_sum_range_binNat`.
- **Total witness decoding & encoding-length bounds**: `Computability.decodeBinaryNatList`,
  `Computability.decodeBinaryNatList_def`,
  `Computability.decodeBinaryNatList_encodeBinaryNatList`,
  `Computability.computableInPolyTime_decodeBinaryNatList`,
  `Computability.length_encodeBinaryNatList_le_of_forall_le`,
  `Computability.forall_mem_one_le_iff_all_range`.

## Source correspondence

- Standard complexity theory background: S. Arora and B. Barak, *Computational Complexity: A
  Modern Approach* (Cambridge University Press, 2009), Chapter 1 & Chapter 2; M. Sipser,
  *Introduction to the Theory of Computation* (3rd ed., Cengage Learning, 2012), Chapter 7.

## References

* Prakash Gawas, Antoine Legrain, Louis-Martin Rousseau, *Notification Timing for On-Demand
  Personnel Scheduling*, arXiv:2312.06139 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Computability

section PolyTimeShort
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

end PolyTimeShort

/-! ### 1. Delimiter Counting and Segment Extraction on Pair-Encoded Bit Strings -/

private lemma enc_list_pair_props (d : ℕ) (ds : List ℕ) :
    (encodeBinaryNatList ds).length % 2 = 0 ∧
    (encodeBinaryNatList (d :: ds)).length / 2 =
      (encodeBinaryNat d).length + 1 + (encodeBinaryNatList ds).length / 2 ∧
    (∀ p < (encodeBinaryNat d).length,
      (encodeBinaryNatList (d :: ds)).getD (2 * p) false = true ∧
      (encodeBinaryNatList (d :: ds)).getD (2 * p + 1) false =
        (encodeBinaryNat d).getD p false) ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * (encodeBinaryNat d).length) false = false ∧
    (∀ q,
      (encodeBinaryNatList (d :: ds)).getD (2 * ((encodeBinaryNat d).length + 1 + q)) false =
        (encodeBinaryNatList ds).getD (2 * q) false ∧
      (encodeBinaryNatList (d :: ds)).getD (2 * ((encodeBinaryNat d).length + 1 + q) + 1) false =
        (encodeBinaryNatList ds).getD (2 * q + 1) false) := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length :=
    fun bs ↦ by
      induction bs with
      | nil => rfl
      | cons _ _ ih => simp; omega
  have hev : ∀ l, (encodeBinaryNatList l).length % 2 = 0 := fun l ↦ by
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]; simp; omega
  have haux : ∀ (bs r : List Bool) (q : ℕ),
      (q < bs.length → (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true ∧
        (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q + 1) false = bs.getD q false) ∧
      (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * bs.length + q) false = r.getD q false := by
    intro bs r
    induction bs with
    | nil => intro q; exact ⟨fun h ↦ by simp at h, by simp⟩
    | cons b bs ih =>
      intro q
      refine ⟨fun hq ↦ ?_, ?_⟩
      · cases q with
        | zero => simp
        | succ q' =>
          simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
            show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega] using (ih q').1 (by simpa using hq)
      · simpa [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega] using (ih q).2
  refine ⟨hev ds, ?_, ?_, ?_, fun q ↦ ?_⟩
  · have := hev ds
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]; simp; omega
  · intro p hp
    rw [encodeBinaryNatList_cons, List.append_assoc]
    exact (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) p).1 hp
  · rw [encodeBinaryNatList_cons, List.append_assoc]
    simpa using (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) 0).2
  · rw [encodeBinaryNatList_cons, List.append_assoc]
    have hr1 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds)
      (2 * q + 2)).2
    have hr2 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds)
      (2 * q + 3)).2
    exact ⟨by simpa [show 2 * ((encodeBinaryNat d).length + 1 + q) =
        2 * (encodeBinaryNat d).length + (2 * q + 2) by omega] using hr1,
      by simpa [show 2 * ((encodeBinaryNat d).length + 1 + q) + 1 =
        2 * (encodeBinaryNat d).length + (2 * q + 3) by omega] using hr2⟩

private lemma list_range_add_eq (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

/-- Number of delimiter pair slots (`false` at even index `2 * q`) strictly before pair `p`. -/
def rawDelimCount (L : List Bool) (p : ℕ) : ℕ :=
  ((List.range p).filter fun q ↦ !(L.getD (2 * q) false)).length

/-- Definitional expansion of `rawDelimCount`. -/
theorem rawDelimCount_def (L : List Bool) (p : ℕ) :
    rawDelimCount L p = ((List.range p).filter fun q ↦ !(L.getD (2 * q) false)).length := rfl

/-- Raw LSB-first bit-list extracted from the `k`-th pair-delimited segment of `L`. -/
def rawExtractBits (L : List Bool) (k : ℕ) : List Bool :=
  (List.range (L.length / 2)).flatMap fun p ↦
    if L.getD (2 * p) false && decide (rawDelimCount L p = k) then
      [L.getD (2 * p + 1) false]
    else []

/-- Definitional expansion of `rawExtractBits`. -/
theorem rawExtractBits_def (L : List Bool) (k : ℕ) :
    rawExtractBits L k =
      (List.range (L.length / 2)).flatMap fun p ↦
        if L.getD (2 * p) false && decide (rawDelimCount L p = k) then
          [L.getD (2 * p + 1) false]
        else [] := rfl

/-- On any `encodeBinaryNatList ds`, the total number of delimiter pairs across all
`(encodeBinaryNatList ds).length / 2` pair slots equals `ds.length`. -/
theorem rawDelimCount_encodeBinaryNatList_length (ds : List ℕ) :
    rawDelimCount (encodeBinaryNatList ds) ((encodeBinaryNatList ds).length / 2) = ds.length := by
  induction ds with
  | nil => simp [rawDelimCount]
  | cons d ds ih =>
    obtain ⟨_, hdiv, hbit, hdel, hrest⟩ := enc_list_pair_props d ds
    let m := (encodeBinaryNat d).length
    let L := encodeBinaryNatList (d :: ds)
    have hpre : ((List.range m).filter fun q ↦ !(L.getD (2 * q) false)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro q hq; rw [(hbit q (List.mem_range.mp hq)).1]; decide
    have hmid : ([m].filter fun q ↦ !(L.getD (2 * q) false)).length = 1 := by
      rw [List.filter_cons, List.filter_nil, hdel]; rfl
    have hpost : (((List.range ((encodeBinaryNatList ds).length / 2)).map (m + 1 + ·)).filter
        fun q ↦ !(L.getD (2 * q) false)).length = ds.length := by
      rw [List.filter_map, List.length_map, ← ih]; congr 1
      exact List.filter_congr fun q _ ↦ by rw [Function.comp_apply, (hrest q).1]
    simp only [rawDelimCount]
    rw [hdiv, list_range_add_eq (m + 1), List.range_succ, List.filter_append, List.filter_append,
      List.length_append, List.length_append, hpre, hmid, hpost, List.length_cons]
    omega

/-- Extracting the `k`-th segment of `encodeBinaryNatList ds` recovers
`encodeBinaryNat (ds.getD k 0)`. -/
@[simp, grind =]
theorem rawExtractBits_encodeBinaryNatList (ds : List ℕ) (k : ℕ) :
    rawExtractBits (encodeBinaryNatList ds) k = encodeBinaryNat (ds.getD k 0) := by
  induction ds generalizing k with
  | nil => simp [rawExtractBits]
  | cons d ds ih =>
    obtain ⟨_, hdiv, hbit, hdel, hrest⟩ := enc_list_pair_props d ds
    let m := (encodeBinaryNat d).length
    let L := encodeBinaryNatList (d :: ds)
    have hdc_pre : ∀ p ≤ m, rawDelimCount L p = 0 := fun p hp ↦ by
      rw [rawDelimCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro q hq
      have hqm : q < m := lt_of_lt_of_le (List.mem_range.mp hq) hp
      rw [(hbit q hqm).1]; decide
    have hdc_post : ∀ q, rawDelimCount L (m + 1 + q) =
        1 + rawDelimCount (encodeBinaryNatList ds) q := fun q ↦ by
      simp only [rawDelimCount]
      rw [list_range_add_eq (m + 1), List.range_succ, List.filter_append, List.filter_append,
        List.length_append, List.length_append]
      have h1 : ((List.range m).filter fun r ↦ !(L.getD (2 * r) false)).length = 0 :=
        hdc_pre m le_rfl
      have h2 : ([m].filter fun r ↦ !(L.getD (2 * r) false)).length = 1 := by
        rw [List.filter_cons, List.filter_nil, hdel]; rfl
      have h3 : (((List.range q).map (m + 1 + ·)).filter fun r ↦ !(L.getD (2 * r) false)).length =
          ((List.range q).filter
            fun r ↦ !((encodeBinaryNatList ds).getD (2 * r) false)).length := by
        rw [List.filter_map, List.length_map]
        exact congrArg List.length
          (List.filter_congr fun r _ ↦ by rw [Function.comp_apply, (hrest r).1])
      rw [h1, h2, h3]
    simp only [rawExtractBits]
    rw [hdiv, list_range_add_eq (m + 1), List.range_succ, List.flatMap_append,
      List.flatMap_append]
    have hmid : ([m].flatMap fun p ↦
        if L.getD (2 * p) false && decide (rawDelimCount L p = k) then [L.getD (2 * p + 1) false]
        else []) = [] := by
      rw [List.flatMap_cons, List.flatMap_nil, hdel]; rfl
    rw [hmid, List.append_nil]
    cases k with
    | zero =>
      have hpost0 : (((List.range ((encodeBinaryNatList ds).length / 2)).map (m + 1 + ·)).flatMap
          fun p ↦ if L.getD (2 * p) false && decide (rawDelimCount L p = 0) then
            [L.getD (2 * p + 1) false] else []) = [] := by
        rw [List.flatMap_map, List.flatMap_eq_nil_iff]
        intro q _; simp [hdc_post q]
      rw [hpost0, List.append_nil, List.getD_cons_zero]
      have hpre0 : ((List.range m).flatMap fun p ↦
          if L.getD (2 * p) false && decide (rawDelimCount L p = 0) then
            [L.getD (2 * p + 1) false] else []) =
          (List.range m).map fun p ↦ (encodeBinaryNat d).getD p false := by
        rw [List.map_eq_flatMap]
        refine List.flatMap_congr fun p hp ↦ ?_
        have hpm : p < m := List.mem_range.mp hp
        rw [(hbit p hpm).1, hdc_pre p (le_of_lt hpm), (hbit p hpm).2]; rfl
      rw [hpre0]
      exact List.ext_getElem (by simp [m]) fun p hp _ ↦ by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [m] using hp)]
    | succ k' =>
      have hpreS : ((List.range m).flatMap fun p ↦
          if L.getD (2 * p) false && decide (rawDelimCount L p = k' + 1) then
            [L.getD (2 * p + 1) false] else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro p hp; simp [hdc_pre p (le_of_lt (List.mem_range.mp hp))]
      rw [hpreS, List.nil_append, List.getD_cons_succ, ← ih k', List.flatMap_map]
      refine List.flatMap_congr fun q _ ↦ ?_
      change (if L.getD (2 * (m + 1 + q)) false && decide (rawDelimCount L (m + 1 + q) = k' + 1)
          then [L.getD (2 * (m + 1 + q) + 1) false] else []) =
        (if (encodeBinaryNatList ds).getD (2 * q) false &&
            decide (rawDelimCount (encodeBinaryNatList ds) q = k')
          then [(encodeBinaryNatList ds).getD (2 * q + 1) false] else [])
      have hdec : decide (rawDelimCount L (m + 1 + q) = k' + 1) =
          decide (rawDelimCount (encodeBinaryNatList ds) q = k') := by
        rw [hdc_post q]
        by_cases h : rawDelimCount (encodeBinaryNatList ds) q = k'
        · rw [h, decide_eq_true (by omega), decide_eq_true rfl]
        · rw [decide_eq_false (by omega), decide_eq_false h]
      rw [(hrest q).1, (hrest q).2, hdec]

/-- Delimiter counting `(L, p) ↦ rawDelimCount L p` is computable in polynomial time. -/
theorem computableInPolyTime_rawDelimCount :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun q : List Bool × ℕ ↦ rawDelimCount q.1 q.2) := by
  let enc := encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
  have h2r : ComputableInPolyTime enc unaryUnit (fun r : (List Bool × ℕ) × ℕ ↦ 2 * r.2) :=
    ((pconst 2).prodMk psnd).comp computableInPolyTime_mul_unary
  have hchk : ComputableInPolyTime enc encodeBool
      (fun r : (List Bool × ℕ) × ℕ ↦ !(r.1.1.getD (2 * r.2) false)) :=
    (((pfst.comp pfst).prodMk h2r).comp computableInPolyTime_list_getD).not
  exact psnd.count_lt hchk

/-- Segment bit extraction `(L, k) ↦ rawExtractBits L k` is computable in polynomial time. -/
theorem computableInPolyTime_rawExtractBits :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool)
      (fun q : List Bool × ℕ ↦ rawExtractBits q.1 q.2) := by
  let enc0 := encodeProdList (id : List Bool → List Bool) unaryUnit
  have hB : ComputableInPolyTime enc0 unaryUnit (fun q : List Bool × ℕ ↦ q.1.length / 2) :=
    ((pfst.comp (computableInPolyTime_length _)).prodMk (pconst 2)).comp
      computableInPolyTime_div_unary
  let enc := encodeProdList enc0 unaryUnit
  have hL : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun r : (List Bool × ℕ) × ℕ ↦ r.1.1) := pfst.comp pfst
  have hk : ComputableInPolyTime enc unaryUnit (fun r : (List Bool × ℕ) × ℕ ↦ r.1.2) :=
    pfst.comp psnd
  have h2p : ComputableInPolyTime enc unaryUnit (fun r : (List Bool × ℕ) × ℕ ↦ 2 * r.2) :=
    ((pconst 2).prodMk psnd).comp computableInPolyTime_mul_unary
  have h2p1 : ComputableInPolyTime enc unaryUnit (fun r : (List Bool × ℕ) × ℕ ↦ 2 * r.2 + 1) :=
    h2p.comp computableInPolyTime_succ_unary
  have hdc : ComputableInPolyTime enc unaryUnit
      (fun r : (List Bool × ℕ) × ℕ ↦ rawDelimCount r.1.1 r.2) :=
    (hL.prodMk psnd).comp computableInPolyTime_rawDelimCount
  have hcond : ComputableInPolyTime enc encodeBool
      (fun r : (List Bool × ℕ) × ℕ ↦
        r.1.1.getD (2 * r.2) false && decide (rawDelimCount r.1.1 r.2 = r.1.2)) :=
    ((hL.prodMk h2p).comp computableInPolyTime_list_getD).and
      ((hdc.prodMk hk).comp computableInPolyTime_eq_unary)
  have hsing : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun r : (List Bool × ℕ) × ℕ ↦ [r.1.1.getD (2 * r.2 + 1) false]) :=
    ((hL.prodMk h2p1).comp computableInPolyTime_list_getD).comp
      computableInPolyTime_list_encodeBool_to_list
  exact hB.build_flatMap_bool (ComputableInPolyTime.ite hcond hsing (pconst []))

/-! ### 2. Polynomial-Time Structural Primitives, List Builders, and Bounded Summation -/

/-- List length `ds ↦ ds.length` is computable in polynomial time from `encodeBinaryNatList` to
`unaryUnit`. -/
theorem computableInPolyTime_length_binNatList :
    ComputableInPolyTime encodeBinaryNatList unaryUnit List.length := by
  have hhalf : ComputableInPolyTime encodeBinaryNatList unaryUnit
      (fun ds ↦ (encodeBinaryNatList ds).length / 2) :=
    ((computableInPolyTime_encodeBinaryNatList_raw.comp (computableInPolyTime_length _)).prodMk
      (pconst 2)).comp computableInPolyTime_div_unary
  exact ((computableInPolyTime_encodeBinaryNatList_raw.prodMk hhalf).comp
    computableInPolyTime_rawDelimCount).of_eq fun ds ↦
    rawDelimCount_encodeBinaryNatList_length ds

/-- Indexed element lookup `(ds, k) ↦ ds.getD k 0` is computable in polynomial time. -/
theorem computableInPolyTime_getD_binNatList :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit) encodeBinaryNat
      (fun p ↦ p.1.getD p.2 0) := by
  have hraw : ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit)
      (id : List Bool → List Bool)
      (fun p : List ℕ × ℕ ↦ rawExtractBits (encodeBinaryNatList p.1) p.2) :=
    ((pfst.comp computableInPolyTime_encodeBinaryNatList_raw).prodMk psnd).comp
      computableInPolyTime_rawExtractBits
  exact computableInPolyTime_of_raw hraw fun ⟨ds, k⟩ ↦ rawExtractBits_encodeBinaryNatList ds k

/-- Head-with-default `ds ↦ ds.headD 0` is computable in polynomial time. -/
theorem computableInPolyTime_headD_binNatList :
    ComputableInPolyTime encodeBinaryNatList encodeBinaryNat (fun ds ↦ ds.headD 0) :=
  (((computableInPolyTime_id encodeBinaryNatList).prodMk (pconst 0)).comp
    computableInPolyTime_getD_binNatList).of_eq fun ds ↦ by cases ds <;> rfl

/-- Singleton list `n ↦ [n]` is computable in polynomial time from `encodeBinaryNat` to
`encodeBinaryNatList`. -/
theorem computableInPolyTime_singleton_binNatList :
    ComputableInPolyTime encodeBinaryNat encodeBinaryNatList (fun n ↦ [n]) := by
  have hlen : ComputableInPolyTime encodeBinaryNat unaryUnit
      (fun n ↦ (encodeBinaryNat n).length) :=
    computableInPolyTime_encodeBinaryNat_raw.comp (computableInPolyTime_length _)
  let enc := encodeProdList encodeBinaryNat unaryUnit
  have hbit : ComputableInPolyTime enc encodeBool
      (fun q : ℕ × ℕ ↦ (encodeBinaryNat q.1).getD q.2 false) :=
    ((pfst.comp computableInPolyTime_encodeBinaryNat_raw).prodMk psnd).comp
      computableInPolyTime_list_getD
  have hpair : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q : ℕ × ℕ ↦ [true, (encodeBinaryNat q.1).getD q.2 false]) :=
    ((pconst true).prodMk (hbit.comp computableInPolyTime_list_encodeBool_to_list)).comp
      computableInPolyTime_list_cons
  have hraw := ((hlen.build_flatMap_bool hpair).prodMk (pconst [false, false])).comp
    computableInPolyTime_list_append
  refine computableInPolyTime_of_raw hraw fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [encodeBinaryNatList_cons, encodeBinaryNatList_nil, List.append_nil]
  congr 1
  have hmap : encodeBinaryNat n =
      (List.range (encodeBinaryNat n).length).map fun i ↦ (encodeBinaryNat n).getD i false :=
    List.ext_getElem (by simp) fun i hi _ ↦ by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)]
  conv_rhs => rw [hmap, List.flatMap_map]

/-- List append `(ds₁, ds₂) ↦ ds₁ ++ ds₂` is computable in polynomial time on
`encodeBinaryNatList`. -/
theorem computableInPolyTime_append_binNatList :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList encodeBinaryNatList)
      encodeBinaryNatList (fun p ↦ p.1 ++ p.2) :=
  computableInPolyTime_of_raw
    (((pfst.comp computableInPolyTime_encodeBinaryNatList_raw).prodMk
      (psnd.comp computableInPolyTime_encodeBinaryNatList_raw)).comp
      computableInPolyTime_list_append)
    fun ⟨ds₁, ds₂⟩ ↦ by
      change encodeBinaryNatList ds₁ ++ encodeBinaryNatList ds₂ =
        encodeBinaryNatList (ds₁ ++ ds₂)
      rw [encodeBinaryNatList_def, encodeBinaryNatList_def, encodeBinaryNatList_def,
        List.flatMap_append]

/-- List cons `(d, ds) ↦ d :: ds` is computable in polynomial time. -/
theorem computableInPolyTime_cons_binNatList :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNatList) encodeBinaryNatList
      (fun p ↦ p.1 :: p.2) :=
  (((pfst.comp computableInPolyTime_singleton_binNatList).prodMk psnd).comp
    computableInPolyTime_append_binNatList).of_eq fun _ ↦ rfl

/-- Building `(List.range (bound x)).flatMap (fun i ↦ f (x, i))` in polynomial time into
`encodeBinaryNatList`. -/
theorem computableInPolyTime_build_flatMap_binNatList {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {f : α × ℕ → List ℕ}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryNatList f) :
    ComputableInPolyTime ea encodeBinaryNatList
      (fun x ↦ (List.range (bound x)).flatMap (fun i ↦ f (x, i))) := by
  refine computableInPolyTime_of_raw
    (hbound.build_flatMap_bool (hf.comp computableInPolyTime_encodeBinaryNatList_raw)) fun x ↦ ?_
  change (List.range (bound x)).flatMap (fun i ↦ encodeBinaryNatList (f (x, i))) =
    encodeBinaryNatList ((List.range (bound x)).flatMap (fun i ↦ f (x, i)))
  rw [encodeBinaryNatList_def, List.flatMap_assoc]
  exact List.flatMap_congr fun i _ ↦ by rw [encodeBinaryNatList_def]

/-- Building `(List.range (bound x)).map (fun i ↦ f (x, i))` in polynomial time into
`encodeBinaryNatList`. -/
theorem computableInPolyTime_build_binNatList {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {f : α × ℕ → ℕ}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryNat f) :
    ComputableInPolyTime ea encodeBinaryNatList
      (fun x ↦ (List.range (bound x)).map (fun i ↦ f (x, i))) :=
  (computableInPolyTime_build_flatMap_binNatList hbound
    (hf.comp computableInPolyTime_singleton_binNatList)).of_eq fun x ↦ by
    change List.flatMap (fun i ↦ [f (x, i)]) (List.range (bound x)) =
      List.map (fun i ↦ f (x, i)) (List.range (bound x))
    rw [List.map_eq_flatMap]

/-- List tail `ds ↦ ds.tail` is computable in polynomial time on `encodeBinaryNatList`. -/
theorem computableInPolyTime_tail_binNatList :
    ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList List.tail := by
  have hbound : ComputableInPolyTime encodeBinaryNatList unaryUnit (fun ds ↦ ds.length - 1) :=
    (computableInPolyTime_length_binNatList.prodMk (pconst 1)).comp computableInPolyTime_sub_unary
  have hf : ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit) encodeBinaryNat
      (fun q : List ℕ × ℕ ↦ q.1.getD (q.2 + 1) 0) :=
    (pfst.prodMk (psnd.comp computableInPolyTime_succ_unary)).comp
      computableInPolyTime_getD_binNatList
  refine (computableInPolyTime_build_binNatList hbound hf).of_eq fun ds ↦ ?_
  cases ds with
  | nil => simp
  | cons d ds =>
    simp only [List.length_cons, Nat.add_sub_cancel, List.getD_cons_succ, List.tail_cons]
    exact List.ext_getElem (by simp) fun i hi _ ↦ by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)]

/-- The sum `ds.sum` of any natural-number list `ds` is strictly bounded by
`2 ^ (encodeBinaryNatList ds).length`. -/
theorem sum_lt_two_pow_length_encodeBinaryNatList (ds : List ℕ) :
    ds.sum < 2 ^ (encodeBinaryNatList ds).length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
      intro bs; induction bs with | nil => rfl | cons _ _ ihb => simp; omega
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm, List.sum_cons]
    simp only [List.length_cons, List.length_nil]
    let m := (encodeBinaryNat d).length
    let R := (encodeBinaryNatList ds).length
    have hd : d < 2 ^ m := lt_two_pow_length_encodeBinaryNat d
    have hm1 : 2 ^ m ≤ 2 ^ (2 * m + 1 + R) := Nat.pow_le_pow_right (by decide) (by omega)
    have hm2 : 2 ^ R ≤ 2 ^ (2 * m + 1 + R) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow : 2 ^ (2 * m + 2 + R) = 2 ^ (2 * m + 1 + R) + 2 ^ (2 * m + 1 + R) := by
      rw [show 2 * m + 2 + R = (2 * m + 1 + R) + 1 by omega, pow_succ']; omega
    change d + ds.sum < 2 ^ (2 * m + 2 + R)
    calc d + ds.sum < 2 ^ m + 2 ^ R := Nat.add_lt_add hd ih
      _ ≤ 2 ^ (2 * m + 1 + R) + 2 ^ (2 * m + 1 + R) := Nat.add_le_add hm1 hm2
      _ = 2 ^ (2 * m + 2 + R) := hpow.symm

/-- List sum `ds ↦ ds.sum` is computable in polynomial time from `encodeBinaryNatList` to
`encodeBinaryNat`. -/
theorem computableInPolyTime_sum_binNatList :
    ComputableInPolyTime encodeBinaryNatList encodeBinaryNat List.sum := by
  let encS := encodeProdList (encodeProdList encodeBinaryNatList unaryUnit)
    (id : List Bool → List Bool)
  have hacc : ComputableInPolyTime encS encodeBinaryNat
      (fun q : (List ℕ × ℕ) × List Bool ↦ evalBits q.2) :=
    computableInPolyTime_of_raw (psnd.comp computableInPolyTime_normBits)
      fun q ↦ normBits_eq_encodeBinaryNat q.2
  have helem : ComputableInPolyTime encS encodeBinaryNat
      (fun q : (List ℕ × ℕ) × List Bool ↦ q.1.1.getD q.1.2 0) :=
    pfst.comp computableInPolyTime_getD_binNatList
  let step : (List ℕ × ℕ) × List Bool → List Bool := fun q ↦
    encodeBinaryNat (evalBits q.2 + q.1.1.getD q.1.2 0)
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) step :=
    ((hacc.prodMk helem).comp computableInPolyTime_add_binNat).comp
      computableInPolyTime_encodeBinaryNat_raw
  have hinv : ∀ (ds : List ℕ) (j : ℕ), j ≤ ds.length →
      iterUnary step (fun _ ↦ []) ds j = encodeBinaryNat (ds.take j).sum := fun ds j ↦ by
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [iterUnary_succ, ih (by omega)]
      dsimp only [step]
      rw [evalBits_encodeBinaryNat, List.take_succ_eq_append_getElem (by omega),
        List.sum_append, List.sum_singleton, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
  have htake_le : ∀ (ds : List ℕ) (j : ℕ), (ds.take j).sum ≤ ds.sum := fun ds ↦ by
    induction ds with
    | nil => intro _; simp
    | cons d ds ih =>
      intro j; cases j with
      | zero => simp
      | succ j =>
        simp only [List.take_succ_cons, List.sum_cons]
        exact Nat.add_le_add_left (ih j) d
  have hiter := computableInPolyTime_length_binNatList.iterate_unary (pconst []) hstep
    Polynomial.X fun ds j hj ↦ by
      rw [hinv ds j hj]
      simpa only [Polynomial.eval_X] using length_encodeBinaryNat_le_of_lt_two_pow _ _
        (lt_of_le_of_lt (htake_le ds j) (sum_lt_two_pow_length_encodeBinaryNatList ds))
  refine computableInPolyTime_of_raw hiter fun ds ↦ ?_
  rw [hinv ds ds.length le_rfl, List.take_length]

/-- Bounded summation `x ↦ ∑ i ∈ Finset.range (bound x), f (x, i)` is computable in polynomial
time into `encodeBinaryNat`. -/
theorem computableInPolyTime_sum_range_binNat {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {f : α × ℕ → ℕ}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryNat f) :
    ComputableInPolyTime ea encodeBinaryNat
      (fun x ↦ ∑ i ∈ Finset.range (bound x), f (x, i)) := by
  refine ((computableInPolyTime_build_binNatList hbound hf).comp
    computableInPolyTime_sum_binNatList).of_eq fun x ↦ ?_
  dsimp only [Function.comp_apply]
  have hsum : ∀ n : ℕ, ((List.range n).map (fun i ↦ f (x, i))).sum =
      ∑ i ∈ Finset.range n, f (x, i) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
  exact hsum (bound x)

/-! ### 3. Total Witness Decoding and Encoding-Length Bounds -/

/-- Total polynomial-time decoder mapping any raw Boolean witness `w : List Bool` to a list of
natural numbers, left-inverse to `encodeBinaryNatList`. -/
def decodeBinaryNatList (w : List Bool) : List ℕ :=
  (List.range (rawDelimCount w (w.length / 2))).map fun k ↦ evalBits (rawExtractBits w k)

/-- Definitional expansion of `decodeBinaryNatList`. -/
theorem decodeBinaryNatList_def (w : List Bool) :
    decodeBinaryNatList w =
      (List.range (rawDelimCount w (w.length / 2))).map fun k ↦ evalBits (rawExtractBits w k) :=
  rfl

/-- `decodeBinaryNatList` is a left inverse of `encodeBinaryNatList`. -/
@[simp, grind =]
theorem decodeBinaryNatList_encodeBinaryNatList (ds : List ℕ) :
    decodeBinaryNatList (encodeBinaryNatList ds) = ds := by
  rw [decodeBinaryNatList_def, rawDelimCount_encodeBinaryNatList_length]
  refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
  simp only [List.length_map, List.length_range] at hk
  simp only [List.getElem_map, List.getElem_range, rawExtractBits_encodeBinaryNatList,
    evalBits_encodeBinaryNat]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

/-- `decodeBinaryNatList` is computable in polynomial time from raw `List Bool` to
`encodeBinaryNatList`. -/
theorem computableInPolyTime_decodeBinaryNatList :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNatList
      decodeBinaryNatList := by
  have hhalf : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun w ↦ w.length / 2) :=
    ((computableInPolyTime_length (id : List Bool → List Bool)).prodMk (pconst 2)).comp
      computableInPolyTime_div_unary
  have hbound : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun w ↦ rawDelimCount w (w.length / 2)) :=
    ((computableInPolyTime_id (id : List Bool → List Bool)).prodMk hhalf).comp
      computableInPolyTime_rawDelimCount
  have helem : ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) unaryUnit) encodeBinaryNat
      (fun q : List Bool × ℕ ↦ evalBits (rawExtractBits q.1 q.2)) :=
    computableInPolyTime_of_raw
      (computableInPolyTime_rawExtractBits.comp computableInPolyTime_normBits)
      fun q ↦ normBits_eq_encodeBinaryNat (rawExtractBits q.1 q.2)
  exact computableInPolyTime_build_binNatList hbound helem

/-- Upper bound on the `encodeBinaryNatList` bit-length of a list of numbers each bounded by
`H`. -/
theorem length_encodeBinaryNatList_le_of_forall_le (ss : List ℕ) (H : ℕ)
    (hH : ∀ x ∈ ss, x ≤ H) :
    (encodeBinaryNatList ss).length ≤ ss.length * (2 * (encodeBinaryNat H).length + 2) := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
    intro bs; induction bs with | nil => rfl | cons _ _ ih => simp; omega
  induction ss with
  | nil => simp
  | cons x xs ih =>
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm, List.length_cons,
      Nat.add_one_mul]
    have hx := length_encodeBinaryNat_mono (hH x (List.mem_cons_self ..))
    have hxs := ih fun y hy ↦ hH y (List.mem_cons_of_mem x hy)
    simp only [List.length_cons, List.length_nil]
    nlinarith

/-- Equivalence between strict positivity `∀ a ∈ as, 1 ≤ a` of all entries of `as : List ℕ` and an
indexed Boolean check over `List.range as.length`. -/
theorem forall_mem_one_le_iff_all_range (as : List ℕ) :
    (∀ a ∈ as, 1 ≤ a) ↔ ((List.range as.length).all fun j ↦ decide (1 ≤ as.getD j 0)) = true := by
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine ⟨fun h j hj ↦ ?_, fun h a ha ↦ ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    exact h as[j] (List.getElem_mem hj)
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using h j hj

end Computability
