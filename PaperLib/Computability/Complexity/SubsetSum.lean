module

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# The Binary Subset-Sum Problem and Unconditional $\mathrm{NP}$-Completeness

This module defines both the positive binary Subset-Sum decision language
(`Computability.posSubsetSumLanguage`, requiring `1 ≤ as.length`, `∀ a ∈ as, 1 ≤ a`, and
`1 ≤ W ≤ as.sum`) and the general nonnegative binary Subset-Sum decision language
(`Computability.subsetSumLanguage`) over `Computability.encodeBinaryNatList`, proves their
unconditional membership in `Computability.InNP`, constructs polynomial-time Karp reductions from
`Computability.posPartitionLanguage` to `posSubsetSumLanguage` and from `posSubsetSumLanguage` to
`subsetSumLanguage`, establishes unconditional $\mathrm{NP}$-hardness,
$\mathrm{NP}$-completeness, and $\mathrm{P} = \mathrm{NP}$ collapse criteria for both languages,
and provides concrete non-degenerate positive and negative witnesses, proved under standard Lean
axioms.

## Main declarations

- **Positive & nonnegative Subset-Sum languages**: `Computability.posSubsetSumLanguage`,
  `Computability.posSubsetSumLanguage_def`, `Computability.mem_posSubsetSumLanguage_iff`,
  `Computability.cons_mem_posSubsetSumLanguage_iff`, `Computability.subsetSumLanguage`,
  `Computability.subsetSumLanguage_def`, `Computability.mem_subsetSumLanguage_iff`,
  `Computability.cons_mem_subsetSumLanguage_iff`,
  `Computability.posSubsetSumLanguage_subset_subsetSumLanguage`.
- **Unconditional $\mathrm{NP}$ membership**: `Computability.posSubsetSumLanguage_inNP`,
  `Computability.subsetSumLanguage_inNP`.
- **Polynomial-time Karp reductions**: `Computability.posPartitionToSubsetSum`,
  `Computability.posPartitionToSubsetSum_def`,
  `Computability.computableInPolyTime_posPartitionToSubsetSum`,
  `Computability.polyTimeManyOneReducible_posPartition_posSubsetSum`,
  `Computability.posSubsetSumToSubsetSum`, `Computability.posSubsetSumToSubsetSum_def`,
  `Computability.computableInPolyTime_posSubsetSumToSubsetSum`,
  `Computability.polyTimeManyOneReducible_posSubsetSum_subsetSum`.
- **Unconditional $\mathrm{NP}$-completeness & collapse criteria**:
  `Computability.posSubsetSumLanguage_isNPHard`,
  `Computability.posSubsetSumLanguage_isNPComplete`,
  `Computability.subsetSumLanguage_isNPHard`,
  `Computability.subsetSumLanguage_isNPComplete`,
  `Computability.posSubsetSumLanguage_inP_iff_eq`,
  `Computability.subsetSumLanguage_inP_iff_eq`.
- **Concrete witnesses**: `Computability.posSubsetSumLanguage_witness_mem`,
  `Computability.subsetSumLanguage_witness_mem`,
  `Computability.subsetSumLanguage_witness_not_mem`,
  `Computability.posSubsetSumLanguage_witness_not_mem`,
  `Computability.subsetSum_witness_separation`.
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

/-! ### 1. Positive and Nonnegative Binary Subset-Sum Languages and $\mathrm{NP}$ Membership -/

/-- The positive binary Subset-Sum decision language, encoded as `W :: as` with `1 ≤ as.length`,
`∀ a ∈ as, 1 ≤ a`, `1 ≤ W ≤ as.sum`, and `∃ A' : Finset (Fin as.length), ∑ j ∈ A', as[j] = W`. -/
def posSubsetSumLanguage : Set (List ℕ) :=
  {xs : List ℕ | ∃ W as, xs = W :: as ∧ 1 ≤ as.length ∧ (∀ a ∈ as, 1 ≤ a) ∧
    1 ≤ W ∧ W ≤ as.sum ∧ ∃ A' : Finset (Fin as.length), ∑ j ∈ A', as[j] = W}

/-- Definitional expansion of `posSubsetSumLanguage`. -/
theorem posSubsetSumLanguage_def :
    posSubsetSumLanguage =
      {xs : List ℕ | ∃ W as, xs = W :: as ∧ 1 ≤ as.length ∧ (∀ a ∈ as, 1 ≤ a) ∧
        1 ≤ W ∧ W ≤ as.sum ∧ ∃ A' : Finset (Fin as.length), ∑ j ∈ A', as[j] = W} := rfl

/-- Membership characterization for `posSubsetSumLanguage`. -/
@[simp, grind =]
theorem mem_posSubsetSumLanguage_iff (xs : List ℕ) :
    xs ∈ posSubsetSumLanguage ↔
      ∃ W as, xs = W :: as ∧ 1 ≤ as.length ∧ (∀ a ∈ as, 1 ≤ a) ∧
        1 ≤ W ∧ W ≤ as.sum ∧ ∃ A' : Finset (Fin as.length), ∑ j ∈ A', as[j] = W := Iff.rfl

/-- Cons-form membership characterization for `posSubsetSumLanguage`. -/
theorem cons_mem_posSubsetSumLanguage_iff (W : ℕ) (as : List ℕ) :
    (W :: as) ∈ posSubsetSumLanguage ↔
      1 ≤ as.length ∧ (∀ a ∈ as, 1 ≤ a) ∧ 1 ≤ W ∧ W ≤ as.sum ∧
        ∃ A' : Finset (Fin as.length), ∑ j ∈ A', as[j] = W := by
  rw [mem_posSubsetSumLanguage_iff]
  refine ⟨?_, fun ⟨h1, h2, h3, h4, A', hA'⟩ ↦ ⟨W, as, rfl, h1, h2, h3, h4, A', hA'⟩⟩
  rintro ⟨W', as', hcons, h1, h2, h3, h4, A', hA'⟩
  obtain ⟨rfl, rfl⟩ := List.cons.inj hcons
  exact ⟨h1, h2, h3, h4, A', hA'⟩

/-- The general nonnegative binary Subset-Sum decision language, encoded as `W :: as` with
`∃ A' : Finset (Fin as.length), ∑ j ∈ A', as[j] = W`. -/
def subsetSumLanguage : Set (List ℕ) :=
  {xs : List ℕ | ∃ W as, xs = W :: as ∧ ∃ A' : Finset (Fin as.length), ∑ j ∈ A', as[j] = W}

/-- Definitional expansion of `subsetSumLanguage`. -/
theorem subsetSumLanguage_def :
    subsetSumLanguage =
      {xs : List ℕ | ∃ W as, xs = W :: as ∧
        ∃ A' : Finset (Fin as.length), ∑ j ∈ A', as[j] = W} := rfl

/-- Membership characterization for `subsetSumLanguage`. -/
@[simp, grind =]
theorem mem_subsetSumLanguage_iff (xs : List ℕ) :
    xs ∈ subsetSumLanguage ↔
      ∃ W as, xs = W :: as ∧ ∃ A' : Finset (Fin as.length), ∑ j ∈ A', as[j] = W := Iff.rfl

/-- Cons-form membership characterization for `subsetSumLanguage`. -/
theorem cons_mem_subsetSumLanguage_iff (W : ℕ) (as : List ℕ) :
    (W :: as) ∈ subsetSumLanguage ↔
      ∃ A' : Finset (Fin as.length), ∑ j ∈ A', as[j] = W := by
  rw [mem_subsetSumLanguage_iff]
  refine ⟨?_, fun ⟨A', hA'⟩ ↦ ⟨W, as, rfl, A', hA'⟩⟩
  rintro ⟨W', as', hcons, A', hA'⟩
  obtain ⟨rfl, rfl⟩ := List.cons.inj hcons
  exact ⟨A', hA'⟩

/-- Every yes-instance of `posSubsetSumLanguage` is also a yes-instance of `subsetSumLanguage`. -/
theorem posSubsetSumLanguage_subset_subsetSumLanguage :
    posSubsetSumLanguage ⊆ subsetSumLanguage := by
  rintro _ ⟨W, as, rfl, _, _, _, _, A', hA'⟩
  exact ⟨W, as, rfl, A', hA'⟩

private lemma computableInPolyTime_posHeader :
    ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun xs : List ℕ ↦
        decide (2 ≤ xs.length) &&
          ((List.range xs.tail.length).all fun j ↦ decide (1 ≤ xs.tail.getD j 0)) &&
          decide (1 ≤ xs.headD 0) &&
          decide (xs.headD 0 ≤ xs.tail.sum)) := by
  have hW : ComputableInPolyTime encodeBinaryNatList encodeBinaryNat (fun xs ↦ xs.headD 0) :=
    computableInPolyTime_headD_binNatList
  have has : ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList List.tail :=
    computableInPolyTime_tail_binNatList
  have hN : ComputableInPolyTime encodeBinaryNatList unaryUnit (fun xs ↦ xs.tail.length) :=
    has.comp computableInPolyTime_length_binNatList
  have hlen2 : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun xs ↦ decide (2 ≤ xs.length)) :=
    ((pconst 2).prodMk computableInPolyTime_length_binNatList).comp computableInPolyTime_le_unary
  have hallPos : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun xs ↦ (List.range xs.tail.length).all fun j ↦ decide (1 ≤ xs.tail.getD j 0)) :=
    hN.forall_lt (((pconst 1).prodMk
      (((pfst.comp has).prodMk psnd).comp computableInPolyTime_getD_binNatList)).comp
      computableInPolyTime_le_binNat)
  have hW1 : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun xs ↦ decide (1 ≤ xs.headD 0)) :=
    ((pconst 1).prodMk hW).comp computableInPolyTime_le_binNat
  have hWle : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun xs ↦ decide (xs.headD 0 ≤ xs.tail.sum)) :=
    (hW.prodMk (has.comp computableInPolyTime_sum_binNatList)).comp computableInPolyTime_le_binNat
  exact (((hlen2.and hallPos).and hW1).and hWle)

private lemma computableInPolyTime_witnessSumEq :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList (id : List Bool → List Bool))
      encodeBool
      (fun p : List ℕ × List Bool ↦
        decide ((∑ j ∈ Finset.range p.1.tail.length,
          if p.2.getD j false then p.1.tail.getD j 0 else 0) = p.1.headD 0)) := by
  let enc := encodeProdList encodeBinaryNatList (id : List Bool → List Bool)
  have hxs : ComputableInPolyTime enc encodeBinaryNatList Prod.fst := pfst
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd := psnd
  have hW : ComputableInPolyTime enc encodeBinaryNat (fun p ↦ p.1.headD 0) :=
    hxs.comp computableInPolyTime_headD_binNatList
  have has : ComputableInPolyTime enc encodeBinaryNatList (fun p ↦ p.1.tail) :=
    hxs.comp computableInPolyTime_tail_binNatList
  have hN : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.tail.length) :=
    has.comp computableInPolyTime_length_binNatList
  let enc1 := encodeProdList enc unaryUnit
  have hterm : ComputableInPolyTime enc1 encodeBinaryNat
      (fun q : (List ℕ × List Bool) × ℕ ↦
        if q.1.2.getD q.2 false then q.1.1.tail.getD q.2 0 else 0) :=
    ComputableInPolyTime.ite
      (((pfst.comp hw).prodMk psnd).comp computableInPolyTime_list_getD)
      (((pfst.comp has).prodMk psnd).comp computableInPolyTime_getD_binNatList)
      (pconst 0)
  have hsubSum : ComputableInPolyTime enc encodeBinaryNat
      (fun p : List ℕ × List Bool ↦
        ∑ j ∈ Finset.range p.1.tail.length,
          if p.2.getD j false then p.1.tail.getD j 0 else 0) :=
    computableInPolyTime_sum_range_binNat hN hterm
  exact (hsubSum.prodMk hW).comp computableInPolyTime_eq_binNat

/-- `posSubsetSumLanguage` belongs unconditionally to `InNP encodeBinaryNatList`. -/
theorem posSubsetSumLanguage_inNP : InNP encodeBinaryNatList posSubsetSumLanguage := by
  refine inNP_iff.mpr ⟨Polynomial.X, _,
    (pfst.comp computableInPolyTime_posHeader).and computableInPolyTime_witnessSumEq, fun xs ↦ ?_⟩
  refine ⟨fun hmem ↦ ?_, fun ⟨w, _, hV⟩ ↦ ?_⟩
  · rcases hmem with ⟨W, as, rfl, hlen, hpos, hWpos, hWsum, A', hA'⟩
    let w : List Bool := (List.finRange as.length).map fun j ↦ decide (j ∈ A')
    have hw_len : w.length ≤ Polynomial.X.eval (encodeBinaryNatList (W :: as)).length := by
      have := length_le_length_encodeBinaryNatList (W :: as)
      simp only [w, List.length_map, List.length_finRange, Polynomial.eval_X, List.length_cons]
        at this ⊢
      omega
    have hw_sum : (∑ j ∈ Finset.range as.length,
        if w.getD j false then as.getD j 0 else 0) = W := by
      rw [← hA', ← Fin.sum_univ_eq_sum_range
        (fun j ↦ if w.getD j false then as.getD j 0 else 0) as.length, ← Finset.sum_filter]
      have hflt : (Finset.univ.filter fun j : Fin as.length ↦ w.getD j.val false = true) = A' := by
        ext j; simp [w, List.getD_eq_getElem?_getD]
      rw [hflt]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [List.getD_eq_getElem?_getD]
    refine ⟨w, hw_len, ?_⟩
    simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq, List.length_cons,
      List.headD_cons, List.tail_cons]
    exact ⟨⟨⟨⟨by omega, (forall_mem_one_le_iff_all_range as).mp hpos⟩,
      decide_eq_true hWpos⟩, decide_eq_true hWsum⟩, decide_eq_true hw_sum⟩
  · simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq] at hV
    obtain ⟨⟨⟨⟨hlen2', hallPos'⟩, hW1'⟩, hWle'⟩, hsum'⟩ := hV
    cases xs with
    | nil => simp at hlen2'
    | cons W as =>
      simp only [List.length_cons, List.headD_cons, List.tail_cons]
        at hlen2' hallPos' hW1' hWle' hsum'
      let A' : Finset (Fin as.length) := Finset.univ.filter fun j ↦ w.getD j.val false = true
      refine ⟨W, as, rfl, by omega, (forall_mem_one_le_iff_all_range as).mpr hallPos',
        hW1', hWle', A', ?_⟩
      rw [← hsum', ← Fin.sum_univ_eq_sum_range
        (fun j ↦ if w.getD j false then as.getD j 0 else 0) as.length, ← Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [List.getD_eq_getElem?_getD]

/-- `subsetSumLanguage` belongs unconditionally to `InNP encodeBinaryNatList`. -/
theorem subsetSumLanguage_inNP : InNP encodeBinaryNatList subsetSumLanguage := by
  let enc := encodeProdList encodeBinaryNatList (id : List Bool → List Bool)
  have hlen1 : ComputableInPolyTime enc encodeBool (fun p ↦ decide (1 ≤ p.1.length)) :=
    ((pconst 1).prodMk (pfst.comp computableInPolyTime_length_binNatList)).comp
      computableInPolyTime_le_unary
  refine inNP_iff.mpr ⟨Polynomial.X, _, hlen1.and computableInPolyTime_witnessSumEq, fun xs ↦ ?_⟩
  refine ⟨fun hmem ↦ ?_, fun ⟨w, _, hV⟩ ↦ ?_⟩
  · rcases hmem with ⟨W, as, rfl, A', hA'⟩
    let w : List Bool := (List.finRange as.length).map fun j ↦ decide (j ∈ A')
    have hw_len : w.length ≤ Polynomial.X.eval (encodeBinaryNatList (W :: as)).length := by
      have := length_le_length_encodeBinaryNatList (W :: as)
      simp only [w, List.length_map, List.length_finRange, Polynomial.eval_X, List.length_cons]
        at this ⊢
      omega
    have hw_sum : (∑ j ∈ Finset.range as.length,
        if w.getD j false then as.getD j 0 else 0) = W := by
      rw [← hA', ← Fin.sum_univ_eq_sum_range
        (fun j ↦ if w.getD j false then as.getD j 0 else 0) as.length, ← Finset.sum_filter]
      have hflt : (Finset.univ.filter fun j : Fin as.length ↦ w.getD j.val false = true) = A' := by
        ext j; simp [w, List.getD_eq_getElem?_getD]
      rw [hflt]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [List.getD_eq_getElem?_getD]
    refine ⟨w, hw_len, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_cons, List.headD_cons,
      List.tail_cons]
    exact ⟨by omega, decide_eq_true hw_sum⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hV
    obtain ⟨hlen1', hsum'⟩ := hV
    cases xs with
    | nil => simp at hlen1'
    | cons W as =>
      simp only [List.headD_cons, List.tail_cons] at hsum'
      let A' : Finset (Fin as.length) := Finset.univ.filter fun j ↦ w.getD j.val false = true
      refine ⟨W, as, rfl, A', ?_⟩
      rw [← hsum', ← Fin.sum_univ_eq_sum_range
        (fun j ↦ if w.getD j false then as.getD j 0 else 0) as.length, ← Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [List.getD_eq_getElem?_getD]

/-! ### 2. Karp Reductions and Unconditional $\mathrm{NP}$-Completeness -/

private lemma maskedSum_true_eq_sum_fin (ds : List ℕ) (mask : List Bool)
    (hlen : mask.length = ds.length) :
    maskedSum ds mask true =
      ∑ j : Fin ds.length, if mask.getD j.val false then ds[j] else 0 := by
  induction ds generalizing mask with
  | nil => simp
  | cons d ds ih =>
    cases mask with
    | nil => simp at hlen
    | cons b bs =>
      have hsucc := Fin.sum_univ_succ (fun j : Fin (ds.length + 1) ↦
        if (b :: bs).getD j.val false then (d :: ds)[j] else 0)
      change maskedSum (d :: ds) (b :: bs) true =
        ∑ j : Fin (ds.length + 1), if (b :: bs).getD j.val false then (d :: ds)[j] else 0
      rw [maskedSum_cons, ih bs (by simpa using hlen), hsucc]
      cases b <;> simp

private lemma one_two_not_mem_subsetSumLanguage : ([1, 2] : List ℕ) ∉ subsetSumLanguage := by
  rw [cons_mem_subsetSumLanguage_iff]
  rintro ⟨A', hA'⟩
  by_cases h0 : (0 : Fin 1) ∈ A'
  · have hEq : A' = {0} := by ext i; rw [Fin.eq_zero i]; simp [h0]
    rw [hEq] at hA'; simp at hA'
  · have hEq : A' = ∅ := by ext i; rw [Fin.eq_zero i]; simp [h0]
    rw [hEq] at hA'; simp at hA'

/-- Polynomial-time Karp reduction from `Computability.posPartitionLanguage` to
`posSubsetSumLanguage`. -/
def posPartitionToSubsetSum (ds : List ℕ) : List ℕ :=
  if decide (2 ≤ ds.length) &&
      ((List.range ds.length).all fun j ↦ decide (1 ≤ ds.getD j 0)) &&
      decide (ds.sum % 2 = 0) then
    (ds.sum / 2) :: ds
  else [1, 2]

/-- Definitional expansion of `posPartitionToSubsetSum`. -/
theorem posPartitionToSubsetSum_def (ds : List ℕ) :
    posPartitionToSubsetSum ds =
      if decide (2 ≤ ds.length) &&
          ((List.range ds.length).all fun j ↦ decide (1 ≤ ds.getD j 0)) &&
          decide (ds.sum % 2 = 0) then
        (ds.sum / 2) :: ds
      else [1, 2] := rfl

/-- `posPartitionToSubsetSum` is computable in polynomial time under `encodeBinaryNatList`. -/
theorem computableInPolyTime_posPartitionToSubsetSum :
    ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList posPartitionToSubsetSum := by
  have hlen2 : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun ds ↦ decide (2 ≤ ds.length)) :=
    ((pconst 2).prodMk computableInPolyTime_length_binNatList).comp computableInPolyTime_le_unary
  have hallPos : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun ds ↦ (List.range ds.length).all fun j ↦ decide (1 ≤ ds.getD j 0)) :=
    computableInPolyTime_length_binNatList.forall_lt
      (((pconst 1).prodMk computableInPolyTime_getD_binNatList).comp
        computableInPolyTime_le_binNat)
  have heven : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun ds ↦ decide (ds.sum % 2 = 0)) :=
    computableInPolyTime_sum_binNatList.comp computableInPolyTime_mod2_eq_zero_binNat
  have hhalfCons : ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList
      (fun ds ↦ (ds.sum / 2) :: ds) :=
    (((computableInPolyTime_sum_binNatList.comp computableInPolyTime_div2_binNat).prodMk
      (computableInPolyTime_id encodeBinaryNatList)).comp computableInPolyTime_cons_binNatList)
  exact ComputableInPolyTime.ite ((hlen2.and hallPos).and heven) hhalfCons (pconst [1, 2])

/-- Polynomial-time many-one reduction from `posPartitionLanguage` to `posSubsetSumLanguage`. -/
theorem polyTimeManyOneReducible_posPartition_posSubsetSum :
    PolyTimeManyOneReducible encodeBinaryNatList encodeBinaryNatList
      posPartitionLanguage posSubsetSumLanguage := by
  refine polyTimeManyOneReducible_iff.mpr
    ⟨posPartitionToSubsetSum, computableInPolyTime_posPartitionToSubsetSum, fun ds ↦ ?_⟩
  rw [posPartitionToSubsetSum_def]
  by_cases hcond : (2 ≤ ds.length ∧ ∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0
  · obtain ⟨⟨hlen, hpos⟩, heven⟩ := hcond
    have hall : ((List.range ds.length).all fun j ↦ decide (1 ≤ ds.getD j 0)) = true :=
      (forall_mem_one_le_iff_all_range ds).mp hpos
    have htrue : (decide (2 ≤ ds.length) &&
        ((List.range ds.length).all fun j ↦ decide (1 ≤ ds.getD j 0)) &&
        decide (ds.sum % 2 = 0)) = true := by
      rw [decide_eq_true hlen, hall, decide_eq_true heven]; rfl
    rw [ite_eq_left htrue, cons_mem_posSubsetSumLanguage_iff, mem_posPartitionLanguage_iff,
      mem_partitionLanguage_iff]
    have hsum_ge2 : 2 ≤ ds.sum := by
      rcases ds with _ | ⟨d₀, _ | ⟨d₁, rest⟩⟩
      · simp at hlen
      · simp at hlen
      · have h0 := hpos d₀ (List.mem_cons_self ..)
        have h1 := hpos d₁ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        simp only [List.sum_cons]; omega
    refine ⟨fun ⟨_, _, mask, hml, hmeq⟩ ↦ ?_, fun ⟨_, _, _, _, A', hA'⟩ ↦ ⟨hlen, hpos, ?_⟩⟩
    · have htot := maskedSum_true_add_false ds mask hml
      have hT : maskedSum ds mask true = ds.sum / 2 := by omega
      let A' : Finset (Fin ds.length) := Finset.univ.filter fun j ↦ mask.getD j.val false = true
      refine ⟨by omega, hpos, by omega, Nat.div_le_self _ 2, A', ?_⟩
      rw [← hT, maskedSum_true_eq_sum_fin ds mask hml, Finset.sum_filter]
    · let mask : List Bool := (List.finRange ds.length).map fun j ↦ decide (j ∈ A')
      have hml : mask.length = ds.length := by simp [mask]
      have hT : maskedSum ds mask true = ds.sum / 2 := by
        rw [maskedSum_true_eq_sum_fin ds mask hml, ← hA', ← Finset.sum_filter]
        congr 1; ext j
        simp [mask, List.getD_eq_getElem?_getD]
      have htot := maskedSum_true_add_false ds mask hml
      exact ⟨mask, hml, by omega⟩
  · have hfalse : (decide (2 ≤ ds.length) &&
        ((List.range ds.length).all fun j ↦ decide (1 ≤ ds.getD j 0)) &&
        decide (ds.sum % 2 = 0)) = false := by
      rw [Bool.eq_false_iff]
      intro ht
      simp only [Bool.and_eq_true, decide_eq_true_eq, ← forall_mem_one_le_iff_all_range] at ht
      exact hcond ht
    rw [ite_eq_right (by rw [hfalse]; decide), mem_posPartitionLanguage_iff,
      mem_partitionLanguage_iff]
    refine ⟨fun ⟨hlen, hpos, mask, hml, hmeq⟩ ↦ ?_, fun hmem ↦ ?_⟩
    · have htot := maskedSum_true_add_false ds mask hml
      exact (hcond ⟨⟨hlen, hpos⟩, by omega⟩).elim
    · exact (one_two_not_mem_subsetSumLanguage
        (posSubsetSumLanguage_subset_subsetSumLanguage hmem)).elim

/-- Polynomial-time Karp reduction from `posSubsetSumLanguage` to `subsetSumLanguage`, acting as
the identity on well-formed positive instances `W :: as` (`1 ≤ as.length`, `∀ a ∈ as, 1 ≤ a`,
`1 ≤ W ≤ as.sum`) and mapping all other inputs to `[1, 2]`. -/
def posSubsetSumToSubsetSum (xs : List ℕ) : List ℕ :=
  if decide (2 ≤ xs.length) &&
      ((List.range xs.tail.length).all fun j ↦ decide (1 ≤ xs.tail.getD j 0)) &&
      decide (1 ≤ xs.headD 0) &&
      decide (xs.headD 0 ≤ xs.tail.sum) then
    xs
  else [1, 2]

/-- Definitional expansion of `posSubsetSumToSubsetSum`. -/
theorem posSubsetSumToSubsetSum_def (xs : List ℕ) :
    posSubsetSumToSubsetSum xs =
      if decide (2 ≤ xs.length) &&
          ((List.range xs.tail.length).all fun j ↦ decide (1 ≤ xs.tail.getD j 0)) &&
          decide (1 ≤ xs.headD 0) &&
          decide (xs.headD 0 ≤ xs.tail.sum) then
        xs
      else [1, 2] := rfl

/-- `posSubsetSumToSubsetSum` is computable in polynomial time under `encodeBinaryNatList`. -/
theorem computableInPolyTime_posSubsetSumToSubsetSum :
    ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList posSubsetSumToSubsetSum :=
  ComputableInPolyTime.ite computableInPolyTime_posHeader
    (computableInPolyTime_id encodeBinaryNatList) (pconst [1, 2])

/-- Polynomial-time many-one reduction from `posSubsetSumLanguage` to `subsetSumLanguage`. -/
theorem polyTimeManyOneReducible_posSubsetSum_subsetSum :
    PolyTimeManyOneReducible encodeBinaryNatList encodeBinaryNatList
      posSubsetSumLanguage subsetSumLanguage := by
  refine polyTimeManyOneReducible_iff.mpr
    ⟨posSubsetSumToSubsetSum, computableInPolyTime_posSubsetSumToSubsetSum, fun xs ↦ ?_⟩
  rw [posSubsetSumToSubsetSum_def]
  cases xs with
  | nil =>
    change [] ∈ posSubsetSumLanguage ↔ [1, 2] ∈ subsetSumLanguage
    exact ⟨fun ⟨_, _, h, _⟩ ↦ by simp at h,
      fun h ↦ (one_two_not_mem_subsetSumLanguage h).elim⟩
  | cons W as =>
    by_cases hhdr : 1 ≤ as.length ∧ (∀ a ∈ as, 1 ≤ a) ∧ 1 ≤ W ∧ W ≤ as.sum
    · obtain ⟨h1, h2, h3, h4⟩ := hhdr
      have htrue : (decide (2 ≤ (W :: as).length) &&
          ((List.range (W :: as).tail.length).all fun j ↦ decide (1 ≤ (W :: as).tail.getD j 0)) &&
          decide (1 ≤ (W :: as).headD 0) &&
          decide ((W :: as).headD 0 ≤ (W :: as).tail.sum)) = true := by
        simp only [List.length_cons, List.tail_cons, List.headD_cons, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨⟨⟨by omega, (forall_mem_one_le_iff_all_range as).mp h2⟩,
          decide_eq_true h3⟩, decide_eq_true h4⟩
      rw [ite_eq_left htrue, cons_mem_posSubsetSumLanguage_iff, cons_mem_subsetSumLanguage_iff]
      exact ⟨fun h ↦ h.2.2.2.2, fun h ↦ ⟨h1, h2, h3, h4, h⟩⟩
    · have hfalse : (decide (2 ≤ (W :: as).length) &&
          ((List.range (W :: as).tail.length).all fun j ↦ decide (1 ≤ (W :: as).tail.getD j 0)) &&
          decide (1 ≤ (W :: as).headD 0) &&
          decide ((W :: as).headD 0 ≤ (W :: as).tail.sum)) = false := by
        rw [Bool.eq_false_iff]
        intro ht
        simp only [List.length_cons, List.tail_cons, List.headD_cons, Bool.and_eq_true] at ht
        have hlen := of_decide_eq_true ht.1.1.1
        exact hhdr ⟨by omega, (forall_mem_one_le_iff_all_range as).mpr ht.1.1.2,
          of_decide_eq_true ht.1.2, of_decide_eq_true ht.2⟩
      rw [ite_eq_right (by rw [hfalse]; decide), cons_mem_posSubsetSumLanguage_iff]
      exact ⟨fun ⟨h1, h2, h3, h4, _⟩ ↦ (hhdr ⟨h1, h2, h3, h4⟩).elim,
        fun h ↦ (one_two_not_mem_subsetSumLanguage h).elim⟩

/-- `posSubsetSumLanguage` is unconditionally $\mathrm{NP}$-hard under `encodeBinaryNatList`. -/
theorem posSubsetSumLanguage_isNPHard : IsNPHard encodeBinaryNatList posSubsetSumLanguage :=
  posPartitionLanguage_isNPHard.of_manyOneReducible
    polyTimeManyOneReducible_posPartition_posSubsetSum

/-- `posSubsetSumLanguage` is unconditionally $\mathrm{NP}$-complete under
`encodeBinaryNatList`. -/
theorem posSubsetSumLanguage_isNPComplete :
    IsNPComplete encodeBinaryNatList posSubsetSumLanguage :=
  posPartitionLanguage_isNPComplete.of_manyOneReducible posSubsetSumLanguage_inNP
    polyTimeManyOneReducible_posPartition_posSubsetSum

/-- `subsetSumLanguage` is unconditionally $\mathrm{NP}$-hard under `encodeBinaryNatList`. -/
theorem subsetSumLanguage_isNPHard : IsNPHard encodeBinaryNatList subsetSumLanguage :=
  posSubsetSumLanguage_isNPHard.of_manyOneReducible
    polyTimeManyOneReducible_posSubsetSum_subsetSum

/-- `subsetSumLanguage` is unconditionally $\mathrm{NP}$-complete under `encodeBinaryNatList`. -/
theorem subsetSumLanguage_isNPComplete : IsNPComplete encodeBinaryNatList subsetSumLanguage :=
  posSubsetSumLanguage_isNPComplete.of_manyOneReducible subsetSumLanguage_inNP
    polyTimeManyOneReducible_posSubsetSum_subsetSum

/-- Cook–Karp $\mathrm{P} = \mathrm{NP}$ collapse criterion for `posSubsetSumLanguage`. -/
theorem posSubsetSumLanguage_inP_iff_eq :
    InP encodeBinaryNatList posSubsetSumLanguage ↔
      {S : Set (List ℕ) | InP encodeBinaryNatList S} =
        {S : Set (List ℕ) | InNP encodeBinaryNatList S} :=
  posSubsetSumLanguage_isNPComplete.inP_iff_eq

/-- Cook–Karp $\mathrm{P} = \mathrm{NP}$ collapse criterion for `subsetSumLanguage`. -/
theorem subsetSumLanguage_inP_iff_eq :
    InP encodeBinaryNatList subsetSumLanguage ↔
      {S : Set (List ℕ) | InP encodeBinaryNatList S} =
        {S : Set (List ℕ) | InNP encodeBinaryNatList S} :=
  subsetSumLanguage_isNPComplete.inP_iff_eq

/-! ### 3. Concrete Non-Degenerate Positive and Negative Witnesses -/

/-- Concrete positive witness: `[5, 1, 4, 7]` (`W = 5`, `as = [1, 4, 7]`) belongs to
`posSubsetSumLanguage` via `1 + 4 = 5`. -/
theorem posSubsetSumLanguage_witness_mem : ([5, 1, 4, 7] : List ℕ) ∈ posSubsetSumLanguage := by
  rw [cons_mem_posSubsetSumLanguage_iff]
  exact ⟨by decide, by decide, by decide, by decide, ({0, 1} : Finset (Fin 3)), by decide⟩

/-- Concrete positive witness: `[5, 1, 4, 7]` belongs to `subsetSumLanguage`. -/
theorem subsetSumLanguage_witness_mem : ([5, 1, 4, 7] : List ℕ) ∈ subsetSumLanguage :=
  posSubsetSumLanguage_subset_subsetSumLanguage posSubsetSumLanguage_witness_mem

/-- Concrete negative witness: `[3, 1, 4, 7]` (`W = 3`, `as = [1, 4, 7]`) does not belong to
`subsetSumLanguage`, as no subset of `{1, 4, 7}` sums to `3`. -/
theorem subsetSumLanguage_witness_not_mem : ([3, 1, 4, 7] : List ℕ) ∉ subsetSumLanguage := by
  rw [cons_mem_subsetSumLanguage_iff]
  decide

/-- Concrete negative witness: `[3, 1, 4, 7]` does not belong to `posSubsetSumLanguage`. -/
theorem posSubsetSumLanguage_witness_not_mem : ([3, 1, 4, 7] : List ℕ) ∉ posSubsetSumLanguage :=
  fun h ↦ subsetSumLanguage_witness_not_mem (posSubsetSumLanguage_subset_subsetSumLanguage h)

/-- Combined non-vacuity separation witness for `posSubsetSumLanguage` and `subsetSumLanguage`,
exhibiting multi-item positive instances both inside and outside each language. -/
theorem subsetSum_witness_separation :
    (([5, 1, 4, 7] : List ℕ) ∈ posSubsetSumLanguage ∧
      ([3, 1, 4, 7] : List ℕ) ∉ posSubsetSumLanguage) ∧
    (([5, 1, 4, 7] : List ℕ) ∈ subsetSumLanguage ∧
      ([3, 1, 4, 7] : List ℕ) ∉ subsetSumLanguage) :=
  ⟨⟨posSubsetSumLanguage_witness_mem, posSubsetSumLanguage_witness_not_mem⟩,
   ⟨subsetSumLanguage_witness_mem, subsetSumLanguage_witness_not_mem⟩⟩

end Computability
