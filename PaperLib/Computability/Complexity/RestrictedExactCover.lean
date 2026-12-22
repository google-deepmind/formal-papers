/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.Computability.Complexity.CoAM
public import PaperLib.Computability.Complexity.RestrictedExactCover.Defs

import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.BinaryArith.Basic
import PaperLib.Computability.Complexity.BinaryArith.PolyTime
import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.ExactThreeCover.CubicReduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# NP-Completeness of Restricted Exact Cover by 3-Sets (RXC3)

This module proves that `PaperLib.Complexity.RXC3` and its scaled restriction
`PaperLib.Complexity.RXC3Scaled k N₀` (`1 ≤ k`) are `NP`-complete (Gonzalez 1985, Theorem A.1)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on the
definitions and choice-gadget lemmas in
`PaperLib.Computability.Complexity.RestrictedExactCover.Defs`
and the unconditional `NP`-hardness of non-empty Cubic X3C in
`PaperLib.Computability.Complexity.ExactThreeCover.CubicReduction`.

## Main definitions

* `PaperLib.Complexity.RXC3.shiftClauses`: shifts every element in every clause by an offset.
* `PaperLib.Complexity.RXC3.duplicate`: duplicates a well-formed `RXC3Instance` into `k` disjoint
  copies.

## Main results

* `PaperLib.Complexity.RXC3_mem_NP`: `RXC3 ∈ NP encRXC3`.
* `PaperLib.Complexity.RXC3_npHard`: `NPHard encRXC3 RXC3`.
* `PaperLib.Complexity.RXC3_npComplete`: `NPComplete encRXC3 RXC3` (Gonzalez 1985, Theorem A.1).
* `PaperLib.Complexity.RXC3Scaled_npComplete`: `NPComplete encRXC3 (RXC3Scaled k N₀)` (`1 ≤ k`).

## References

* T. F. Gonzalez, *Clustering to minimize the maximum intercluster distance*,
  Theoret. Comput. Sci. **38** (1985), 293–306, Theorem A.1.
  doi:10.1016/0304-3975(85)90224-5
-/

public section

namespace PaperLib.Complexity

open _root_.Computability PaperLib.Computability PaperLib.Computability.Complexity
open PaperLib.Computability.PolyCombinators

namespace RXC3

/-! ### Encoding Bridges and List Helpers -/

private lemma length_le_encList {α : Type} (enc : α ↪ List Bool) (xs : List α) :
    xs.length ≤ (encList enc xs).length := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    rw [encList_cons, List.length_cons, List.length_append]
    have hpos : 1 ≤ (frameBits (enc a)).length := by cases enc a <;> simp [frameBits]
    omega

private lemma natList_br : HasCslibEncoding encodeBinaryNatList (encList rxcEncNat) :=
  HasCslibEncoding.of_framedList fun xs ↦ by simp only [encodeBinaryNatList_def, rxcEncNat_apply]

private lemma clauseList_br :
    HasCslibEncoding (fun cs : List (List ℕ) ↦ encodeFramedBoolLists (cs.map (encList rxcEncNat)))
      encClauseList :=
  HasCslibEncoding.of_framedList fun cs ↦ by
    rw [encodeFramedBoolLists_def, List.flatMap_map]

private def encBinClauseList (cs : List (List ℕ)) : List Bool :=
  encodeFramedBoolLists (cs.map encodeBinaryNatList)

private lemma binClauseList_to_cslib :
    ComputableInPolyTime encBinClauseList encClauseList id := by
  have hlen : ComputableInPolyTime encBinClauseList unaryUnit List.length :=
    computableInPolyTime_reencode_along computableInPolyTime_framedBoolLists_length
      (List.map encodeBinaryNatList) (fun _ ↦ rfl) (fun cs ↦ by simp)
  have hget : ComputableInPolyTime (encodeProdList encBinClauseList unaryUnit) encodeBinaryNatList
      (fun p : List (List ℕ) × ℕ ↦ p.fst.getD p.snd []) := by
    have h1 : ComputableInPolyTime (encodeProdList encBinClauseList unaryUnit)
        (encodeProdList encodeFramedBoolLists unaryUnit)
        (fun p : List (List ℕ) × ℕ ↦ (p.fst.map encodeBinaryNatList, p.snd)) :=
      (pfst.comp (computableInPolyTime_reencode_along
        (computableInPolyTime_id encodeFramedBoolLists) (List.map encodeBinaryNatList)
        (fun _ ↦ rfl) (fun _ ↦ rfl))).prodMk psnd
    have hite := ComputableInPolyTime.ite (plt psnd (pfst.comp hlen))
      (h1.comp computableInPolyTime_framedBoolLists_getD) (pconst (encodeBinaryNatList []))
    refine computableInPolyTime_of_encode_eq hite fun p ↦ ?_
    dsimp only [Function.comp_apply, id_eq]
    by_cases h : p.snd < p.fst.length
    · simp only [h, decide_true, ↓reduceIte, List.getD_eq_getElem _ _ h]
      rw [List.getD_eq_getElem _ _ (by simp [h]), List.getElem_map]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
  have hstep : ComputableInPolyTime (encodeProdList encBinClauseList unaryUnit)
      (id : List Bool → List Bool)
      (fun p : List (List ℕ) × ℕ ↦ encList rxcEncNat (p.fst.getD p.snd [])) :=
    computableInPolyTime_of_encode_eq (hget.comp natList_br.to_cslib) fun _ ↦ rfl
  have hbuilt : ComputableInPolyTime encBinClauseList
      (fun cs : List (List ℕ) ↦ encodeFramedBoolLists (cs.map (encList rxcEncNat))) id :=
    computableInPolyTime_of_encode_eq (computableInPolyTime_framedBoolLists_build hlen hstep)
      fun cs ↦ by
        dsimp only [Function.comp_apply, id_eq]; congr 1
        refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
        simp only [List.length_map] at hi₁
        simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi₁]
  exact hbuilt.comp clauseList_br.to_cslib

private lemma rxc3_fields_pt :
    ComputableInPolyTime encRXC3 (encodeProdList rxcEncNat encClauseList)
      (fun x : RXC3Instance ↦ (x.n, x.clauses)) :=
  computableInPolyTime_reencode_along
    (instHasCslibEncodingProd (ea := fun a ↦ rxcEncNat a) (eb := fun b ↦ encClauseList b)).of_cslib
    (fun x : RXC3Instance ↦ (x.n, x.clauses)) (fun x ↦ encRXC3_apply x) (fun _ ↦ rfl)

private lemma rxc3_n_pt : ComputableInPolyTime encRXC3 encodeBinaryNat RXC3Instance.n :=
  computableInPolyTime_of_encode_eq (rxc3_fields_pt.comp pfst) fun x ↦ (rxcEncNat_apply x.n).symm

private lemma rxc3_clauses_pt :
    ComputableInPolyTime encRXC3 encClauseList RXC3Instance.clauses :=
  rxc3_fields_pt.comp psnd

private lemma rxc3_clausesLen_pt :
    ComputableInPolyTime encRXC3 unaryUnit (fun x : RXC3Instance ↦ x.clauses.length) :=
  rxc3_clauses_pt.comp (clauseList_br.of_cslib.comp
    (computableInPolyTime_reencode_along computableInPolyTime_framedBoolLists_length
      (List.map (encList rxcEncNat)) (fun _ ↦ rfl) (fun cs ↦ by simp)))

private lemma rxc3_getClause_pt :
    ComputableInPolyTime (encodeProdList encRXC3 unaryUnit) encodeBinaryNatList
      (fun p : RXC3Instance × ℕ ↦ p.fst.clauses.getD p.snd []) := by
  have h1 : ComputableInPolyTime (encodeProdList encRXC3 unaryUnit)
      (encodeProdList encodeFramedBoolLists unaryUnit)
      (fun p : RXC3Instance × ℕ ↦ (p.fst.clauses.map (encList rxcEncNat), p.snd)) :=
    (pfst.comp (rxc3_clauses_pt.comp (computableInPolyTime_reencode_along
      clauseList_br.of_cslib id (fun _ ↦ rfl) (fun _ ↦ rfl)))).prodMk psnd
  have hcond := plt psnd (pfst.comp rxc3_clausesLen_pt)
  have hite := ComputableInPolyTime.ite hcond
    (h1.comp computableInPolyTime_framedBoolLists_getD) (pconst (encList rxcEncNat []))
  have hcs : ComputableInPolyTime (encodeProdList encRXC3 unaryUnit) (encList rxcEncNat)
      (fun p : RXC3Instance × ℕ ↦ p.fst.clauses.getD p.snd []) :=
    computableInPolyTime_of_encode_eq hite fun p ↦ by
      dsimp only [Function.comp_apply, id_eq]
      by_cases h : p.snd < p.fst.clauses.length
      · simp only [h, decide_true, ↓reduceIte, List.getD_eq_getElem _ _ h]
        rw [List.getD_eq_getElem _ _ (by simp [h]), List.getElem_map]
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
  exact hcs.comp natList_br.of_cslib

private lemma mem_binNatList_pt :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList encodeBinaryNat) encodeBool
      (fun p : List ℕ × ℕ ↦ decide (p.snd ∈ p.fst)) := by
  have hlen : ComputableInPolyTime (encodeProdList encodeBinaryNatList encodeBinaryNat) unaryUnit
      (fun p : List ℕ × ℕ ↦ p.fst.length) := pfst.comp computableInPolyTime_binaryNatList_length
  have hhit : ComputableInPolyTime
      (encodeProdList (encodeProdList encodeBinaryNatList encodeBinaryNat) unaryUnit) encodeBool
      (fun q : (List ℕ × ℕ) × ℕ ↦ decide (q.fst.fst.getD q.snd 0 = q.fst.snd)) :=
    ((((pfst.comp pfst).prodMk psnd).comp computableInPolyTime_binaryNatList_getD).prodMk
      (pfst.comp psnd)).comp computableInPolyTime_binaryNat_eq
  refine (hlen.exists_lt hhit).of_eq fun p ↦ Bool.eq_iff_iff.mpr ?_
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
  exact ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ getD_mem_of_lt hi,
    fun hm ↦ let ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hm
      ⟨i, hi, by rwa [List.getD_eq_getElem _ _ hi]⟩⟩

private lemma frameClause_pt {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f : α → List ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNatList f) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encBinClauseList [f x]) := by
  have hf' : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeBinaryNatList (f x)) :=
    computableInPolyTime_of_encode_eq hf fun _ ↦ rfl
  have h1 := (hf'.prodMk (pconst (eb := encodeFramedBoolLists) ([] : List (List Bool)))).comp
    computableInPolyTime_framedBoolLists_cons
  exact computableInPolyTime_of_encode_eq h1 fun x ↦ by
    simp [encBinClauseList, encodeFramedBoolLists_cons, encodeFramedBoolLists_nil]

private lemma rxc3_mk_pt {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fn : α → ℕ} {fc : α → List (List ℕ)}
    (hn : ComputableInPolyTime ea encodeBinaryNat fn)
    (hc : ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ encBinClauseList (fc x))) :
    ComputableInPolyTime ea encRXC3 (fun x ↦ ⟨fn x, fc x⟩) := by
  have hn' : ComputableInPolyTime ea rxcEncNat fn :=
    computableInPolyTime_of_encode_eq hn fun x ↦ rxcEncNat_apply (fn x)
  have hc' : ComputableInPolyTime ea encClauseList fc :=
    (computableInPolyTime_of_encode_eq (ec := encBinClauseList) hc fun _ ↦ rfl).comp
      binClauseList_to_cslib
  exact computableInPolyTime_of_encode_eq
    ((hn'.prodMk hc').comp
      (instHasCslibEncodingProd (ea := fun a ↦ rxcEncNat a)
        (eb := fun b ↦ encClauseList b)).to_cslib) fun x ↦ encRXC3_apply ⟨fn x, fc x⟩

private lemma filter_mem_length_eq_sum (L : List (List ℕ)) (u : ℕ) :
    (L.filter (fun c ↦ decide (u ∈ c))).length =
      (L.map fun c ↦ if u ∈ c then 1 else 0).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases h : u ∈ a <;> simp [h, ih, Nat.add_comm]

private lemma sum_range_single {n k₀ : ℕ} (f : ℕ → ℕ) (hk0 : k₀ < n)
    (hz : ∀ k < n, k ≠ k₀ → f k = 0) : ((List.range n).map f).sum = f k₀ := by
  induction n with
  | zero => omega
  | succ n' ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    by_cases heq : k₀ = n'
    · subst heq
      have h0 : ((List.range k₀).map f).sum = 0 := List.sum_eq_zero fun y hy ↦ by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
        rw [List.mem_range] at hj; exact hz j (by omega) (by omega)
      omega
    · rw [hz n' (Nat.lt_succ_self _) (Ne.symm heq), ih (by omega) (fun k hk ↦ hz k (by omega))]
      omega

private lemma filter_flatMap_length {α : Type*} (L : List α) (f : α → List (List ℕ)) (u : ℕ) :
    ((L.flatMap f).filter (fun c ↦ decide (u ∈ c))).length =
      (L.map fun a ↦ ((f a).filter (fun c ↦ decide (u ∈ c))).length).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [List.filter_append, ih]

private lemma toFinset_ne_of_mem_notMem {c₁ c₂ : List ℕ} {u : ℕ} (h1 : u ∈ c₁) (h2 : u ∉ c₂) :
    c₁.toFinset ≠ c₂.toFinset := fun h ↦
  h2 (List.mem_toFinset.mp (h ▸ List.mem_toFinset.mpr h1))

/-! ### Direct Reduction from Non-Empty Cubic X3C to RXC3 -/

private def cubicToRXC3 (I : ExactThreeCoverInstance) : RXC3Instance :=
  if decide I.IsCubic && decide (1 ≤ I.triples.length) then
    ⟨7 * I.numElts,
      (List.range I.triples.length).flatMap fun j ↦
        varClauses I.numElts (3 * I.numElts + 18 * j)
          [tripleA1 I j, tripleA2 I j, tripleA3 I j]⟩
  else noInstance

private lemma choiceGadget_isTriple_local (b : ℕ) {c : List ℕ} (hc : c ∈ choiceGadget b) :
    c.length = 3 ∧ c.Nodup := by
  rw [choiceGadget_eq] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil]; grind⟩

private lemma choiceGadget_toFinset_nodup_local (b : ℕ) :
    ((choiceGadget b).map List.toFinset).Nodup := by
  rw [choiceGadget_eq]
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · exact toFinset_ne_of_mem_notMem (u := b) (by simp)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  · exact toFinset_ne_of_mem_notMem (u := b + 1) (by simp)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  · exact toFinset_ne_of_mem_notMem (u := b) (by simp)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  · exact toFinset_ne_of_mem_notMem (u := b) (by simp)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  · exact toFinset_ne_of_mem_notMem (u := b + 5) (by simp)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  · exact toFinset_ne_of_mem_notMem (u := b + 3) (by simp)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  · exact toFinset_ne_of_mem_notMem (u := b + 4) (by simp)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  · exact toFinset_ne_of_mem_notMem (u := b) (by simp)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  · exact toFinset_ne_of_mem_notMem (u := b) (by simp)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  · exact toFinset_ne_of_mem_notMem (u := b + 1) (by simp)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)

private lemma varClauses3_eq (m base a₁ a₂ a₃ : ℕ) :
    varClauses m base [a₁, a₂, a₃] =
      [[3 * a₁, 3 * a₂, base], [3 * a₃, base + 1, base + 2],
       [3 * a₁ + 1, 3 * a₂ + 1, base + 6], [3 * a₃ + 1, base + 7, base + 8],
       [3 * a₁ + 2, 3 * a₂ + 2, base + 12], [3 * a₃ + 2, base + 13, base + 14]] ++
      choiceGadget base ++ choiceGadget (base + 6) ++ choiceGadget (base + 12) := by
  rw [varClauses_eq]; rfl

private lemma varClauses3_length (m base a₁ a₂ a₃ : ℕ) :
    (varClauses m base [a₁, a₂, a₃]).length = 21 := by
  rw [varClauses3_eq, choiceGadget_eq, choiceGadget_eq, choiceGadget_eq]; rfl

private lemma varClauses3_isTriple {m base a₁ a₂ a₃ : ℕ} (hbase : 3 * m ≤ base)
    (h12 : a₁ < a₂) (h23 : a₂ < a₃) (h3m : a₃ < m) {c : List ℕ}
    (hc : c ∈ varClauses m base [a₁, a₂, a₃]) : c.length = 3 ∧ c.Nodup := by
  rw [varClauses3_eq] at hc
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with (((rfl | rfl | rfl | rfl | rfl | rfl) | hcg) | hcg) | hcg
  · exact ⟨rfl, by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil]; grind⟩
  · exact ⟨rfl, by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil]; grind⟩
  · exact ⟨rfl, by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil]; grind⟩
  · exact ⟨rfl, by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil]; grind⟩
  · exact ⟨rfl, by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil]; grind⟩
  · exact ⟨rfl, by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil]; grind⟩
  · exact choiceGadget_isTriple_local _ hcg
  · exact choiceGadget_isTriple_local _ hcg
  · exact choiceGadget_isTriple_local _ hcg

private lemma list_toFinset_disj_of_lt {L₁ L₂ : List (List ℕ)} {k : ℕ}
    (h1 : ∀ c ∈ L₁, ∃ u ∈ c, u < k) (h2 : ∀ c ∈ L₂, ∀ u ∈ c, k ≤ u) :
    ∀ s ∈ L₁.map List.toFinset, ∀ s' ∈ L₂.map List.toFinset, s ≠ s' := by
  intro s hs s' hs' heq
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs; obtain ⟨c', hc', hce⟩ := List.mem_map.mp hs'
  obtain ⟨u, hu, hlt⟩ := h1 c hc
  exact absurd hlt (not_lt.mpr (h2 c' hc' u (List.mem_toFinset.mp
    ((heq.trans hce.symm) ▸ List.mem_toFinset.mpr hu))))

private lemma varClauses3_toFinset_nodup {m base a₁ a₂ a₃ : ℕ} (hbase : 3 * m ≤ base)
    (h1 : a₁ < m) (h2 : a₂ < m) (h3 : a₃ < m) :
    ((varClauses m base [a₁, a₂, a₃]).map List.toFinset).Nodup := by
  have hCG (a b : ℕ) (hab : a + 6 ≤ b) :=
    list_toFinset_disj_of_lt (L₁ := choiceGadget a) (L₂ := choiceGadget b) (k := b)
      (fun c hc ↦ by rw [choiceGadget_eq] at hc; simp only [List.mem_cons, List.not_mem_nil,
          or_false] at hc; rcases hc with rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨_, List.mem_cons_self, by omega⟩)
      (fun _ hc _ hu ↦ (choiceGadget_elem_range hc hu).1)
  have hV : ∀ c ∈ [[3 * a₁, 3 * a₂, base], [3 * a₃, base + 1, base + 2],
      [3 * a₁ + 1, 3 * a₂ + 1, base + 6], [3 * a₃ + 1, base + 7, base + 8],
      [3 * a₁ + 2, 3 * a₂ + 2, base + 12], [3 * a₃ + 2, base + 13, base + 14]],
      ∃ u ∈ c, u < 3 * m := fun c hc ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, List.mem_cons_self, by omega⟩
  have hV_CG (b : ℕ) (hb : 3 * m ≤ b) :=
    list_toFinset_disj_of_lt (L₂ := choiceGadget b) (k := 3 * m) hV
      (fun _ hc _ hu ↦ le_trans hb (choiceGadget_elem_range hc hu).1)
  rw [varClauses3_eq]; simp only [List.map_append]
  rw [List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨?_, choiceGadget_toFinset_nodup_local _, hV_CG base hbase⟩,
    choiceGadget_toFinset_nodup_local _, fun s hs s' hs' ↦ (List.mem_append.mp hs).elim
      (fun hv ↦ hV_CG _ (by omega) s hv s' hs') (fun hcg ↦ hCG _ _ (by omega) s hcg s' hs')⟩,
    choiceGadget_toFinset_nodup_local _, fun s hs s' hs' ↦ (List.mem_append.mp hs).elim
      (fun h12 ↦ (List.mem_append.mp h12).elim (fun hv ↦ hV_CG _ (by omega) s hv s' hs')
        (fun hcg1 ↦ hCG _ _ (by omega) s hcg1 s' hs'))
      (fun hcg2 ↦ hCG _ _ (by omega) s hcg2 s' hs')⟩
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    · refine toFinset_ne_of_mem_notMem
        (by simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inl rfl))) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma cubicToRXC3_isWellFormed {I : ExactThreeCoverInstance}
    (hC : I.IsCubic) (hpos : 1 ≤ I.triples.length) : (cubicToRXC3 I).IsWellFormed := by
  have hM : I.numElts = I.triples.length := hC.numElts_eq_triples_length
  obtain ⟨hCwf, hCdeg⟩ := ExactThreeCoverInstance.isCubic_iff.mp hC
  have hred : cubicToRXC3 I = ⟨7 * I.numElts, (List.range I.triples.length).flatMap fun j ↦
      varClauses I.numElts (3 * I.numElts + 18 * j)
        [tripleA1 I j, tripleA2 I j, tripleA3 I j]⟩ := by
    simp only [cubicToRXC3, decide_eq_true hC, decide_eq_true hpos, Bool.and_self, ↓reduceIte]
  have htri : ∀ j < I.triples.length,
      tripleA1 I j < tripleA2 I j ∧ tripleA2 I j < tripleA3 I j ∧ tripleA3 I j < I.numElts := by
    intro j hj
    have hwf := hCwf (I.triples[j]'hj) (List.getElem_mem hj)
    simpa [tripleA1_of_lt hj, tripleA2_of_lt hj, tripleA3_of_lt hj] using hwf
  rw [hred]; dsimp only [RXC3Instance.IsWellFormed]; refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · rw [List.length_flatMap]
    have hmap : ((List.range I.triples.length).map fun j ↦
        (varClauses I.numElts (3 * I.numElts + 18 * j)
          [tripleA1 I j, tripleA2 I j, tripleA3 I j]).length) =
        (List.range I.triples.length).map fun _ ↦ 21 :=
      List.map_congr_left fun _ _ ↦ varClauses3_length ..
    rw [hmap, List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]; omega
  · rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · have hj' := List.mem_range.mp hj; have ht := htri j hj'
      exact varClauses3_toFinset_nodup (by omega) (by omega) (by omega) ht.2.2
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij; simp only [List.getElem_range]
      intro s hs1 hs2
      obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.mp hs1
      obtain ⟨c₂, hc₂, heq⟩ := List.mem_map.mp hs2
      have hi' : i < I.triples.length := by simpa using hi
      have hj' : j < I.triples.length := by simpa using hj
      have hhas_dummy : ∃ u ∈ c₁, 3 * I.numElts + 18 * i ≤ u ∧
          u < 3 * I.numElts + 18 * (i + 1) := by
        set b := 3 * I.numElts + 18 * i
        rw [varClauses3_eq] at hc₁
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc₁
        rcases hc₁ with (((rfl | rfl | rfl | rfl | rfl | rfl) | hcg) | hcg) | hcg
        · exact ⟨b, by simp, by omega, by omega⟩
        · exact ⟨b + 1, by simp, by omega, by omega⟩
        · exact ⟨b + 6, by simp, by omega, by omega⟩
        · exact ⟨b + 7, by simp, by omega, by omega⟩
        · exact ⟨b + 12, by simp, by omega, by omega⟩
        · exact ⟨b + 13, by simp, by omega, by omega⟩
        · rw [choiceGadget_eq] at hcg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcg
          rcases hcg with rfl | rfl | rfl | rfl | rfl <;>
            exact ⟨_, List.mem_cons_self, by omega, by omega⟩
        · rw [choiceGadget_eq] at hcg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcg
          rcases hcg with rfl | rfl | rfl | rfl | rfl <;>
            exact ⟨_, List.mem_cons_self, by omega, by omega⟩
        · rw [choiceGadget_eq] at hcg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcg
          rcases hcg with rfl | rfl | rfl | rfl | rfl <;>
            exact ⟨_, List.mem_cons_self, by omega, by omega⟩
      obtain ⟨u, huc₁, hlo, hhi⟩ := hhas_dummy
      have huc₂ : u ∈ c₂ := List.mem_toFinset.mp (heq ▸ List.mem_toFinset.mpr huc₁)
      have htj := htri j hj'
      have hlt_j : ∀ x ∈ [tripleA1 I j, tripleA2 I j, tripleA3 I j], x < I.numElts := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl | rfl) <;> omega
      rcases varClauses_elem_lt hlt_j hc₂ huc₂ with hlt | ⟨hlo2, _⟩ <;> omega
  · intro c hc; obtain ⟨j, hj, hcj⟩ := List.mem_flatMap.mp hc; rw [List.mem_range] at hj
    have ht := htri j hj
    have hlt_j : ∀ x ∈ [tripleA1 I j, tripleA2 I j, tripleA3 I j], x < I.numElts := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl | rfl) <;> omega
    refine ⟨(varClauses3_isTriple (by omega) ht.1 ht.2.1 ht.2.2 hcj).1,
      (varClauses3_isTriple (by omega) ht.1 ht.2.1 ht.2.2 hcj).2, fun u hu ↦ ?_⟩
    rcases varClauses_elem_lt hlt_j hcj hu with hlt | ⟨_, hhi⟩
    · omega
    · rw [show [tripleA1 I j, tripleA2 I j, tripleA3 I j].length = 3 from rfl,
        gadgetCount_three] at hhi; omega
  · intro u hu; rw [filter_flatMap_length]
    by_cases hum : u < 3 * I.numElts
    · set i := u / 3; set r := u % 3
      have hi : i < I.numElts := by omega
      have hr : r < 3 := by omega
      rw [show u = 3 * i + r by omega]
      have hmap : ((List.range I.triples.length).map fun j ↦
          ((varClauses I.numElts (3 * I.numElts + 18 * j)
            [tripleA1 I j, tripleA2 I j, tripleA3 I j]).filter
              (fun c ↦ decide (3 * i + r ∈ c))).length) =
          (List.range I.triples.length).map fun j ↦
            if i ∈ [tripleA1 I j, tripleA2 I j, tripleA3 I j] then 1 else 0 :=
        List.map_congr_left fun j hj ↦ by
          rw [List.mem_range] at hj; have ht := htri j hj
          have hnd : [tripleA1 I j, tripleA2 I j, tripleA3 I j].Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
              List.nodup_nil]; grind
          have hlt_j : ∀ x ∈ [tripleA1 I j, tripleA2 I j, tripleA3 I j], x < I.numElts := by
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro x (rfl | rfl | rfl) <;> omega
          exact varClauses_clause_count (by omega) hnd hlt_j (by simp) (by simp) hi hr
      rw [hmap]
      have hsum : ((List.range I.triples.length).map fun j ↦
          if i ∈ [tripleA1 I j, tripleA2 I j, tripleA3 I j] then 1 else 0).sum = I.eltDeg i := by
        rw [ExactThreeCoverInstance.eltDeg_def]
        have hlen : ∀ (L : List ExactThreeCoverTriple),
            ((List.range L.length).map fun j ↦
              if i ∈ [(L[j]?.map fun t ↦ t.a₁).getD 0, (L[j]?.map fun t ↦ t.a₂).getD 0,
                (L[j]?.map fun t ↦ t.a₃).getD 0] then 1 else 0).sum =
            (L.filter fun t ↦ decide (i = t.a₁ ∨ i = t.a₂ ∨ i = t.a₃)).length := by
          intro L; induction L with
          | nil => simp
          | cons t ts ih =>
            rw [List.length_cons,
              show List.range (ts.length + 1) = 0 :: (List.range ts.length).map (· + 1) from
                List.ext_getElem (by simp) fun k _ _ ↦ by cases k <;> simp,
              List.map_cons, List.sum_cons, List.map_map, List.filter_cons]
            have heq : (fun x ↦ if i ∈ [((t :: ts)[x + 1]?.map fun u ↦ u.a₁).getD 0,
                ((t :: ts)[x + 1]?.map fun u ↦ u.a₂).getD 0,
                ((t :: ts)[x + 1]?.map fun u ↦ u.a₃).getD 0] then 1 else 0) =
              fun x ↦ if i ∈ [(ts[x]?.map fun u ↦ u.a₁).getD 0,
                (ts[x]?.map fun u ↦ u.a₂).getD 0, (ts[x]?.map fun u ↦ u.a₃).getD 0] then 1 else 0 :=
              rfl
            simp only [Function.comp_def, heq, ih, List.getElem?_cons_zero, Option.map_some,
              Option.getD_some]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ih ⊢
            by_cases h : i = t.a₁ ∨ i = t.a₂ ∨ i = t.a₃ <;> simp [h, Nat.add_comm]
        exact hlen I.triples
      rw [hsum]; exact hCdeg ⟨i, hi⟩
    · set j₀ := (u - 3 * I.numElts) / 18
      have hj₀ : j₀ < I.triples.length := by dsimp [j₀]; omega
      have honly : ∀ j < I.triples.length, j ≠ j₀ →
          ((varClauses I.numElts (3 * I.numElts + 18 * j)
            [tripleA1 I j, tripleA2 I j, tripleA3 I j]).filter
              (fun c ↦ decide (u ∈ c))).length = 0 := by
        intro j hj hne
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro c hc; simp only [decide_eq_true_eq]; intro huc
        have htj := htri j hj
        have hlt_j : ∀ x ∈ [tripleA1 I j, tripleA2 I j, tripleA3 I j], x < I.numElts := by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro x (rfl | rfl | rfl) <;> omega
        rcases varClauses_elem_lt hlt_j hc huc with hlt | ⟨hlo, hhi⟩
        · omega
        · rw [show [tripleA1 I j, tripleA2 I j, tripleA3 I j].length = 3 from rfl,
            gadgetCount_three] at hhi; dsimp [j₀] at hne; omega
      rw [sum_range_single _ hj₀ honly]
      have htj := htri j₀ hj₀
      have hlt_j : ∀ x ∈ [tripleA1 I j₀, tripleA2 I j₀, tripleA3 I j₀], x < I.numElts := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro x (rfl | rfl | rfl) <;> omega
      exact varClauses_dummy_count (by omega) hlt_j (by simp) (by simp) (by dsimp [j₀]; omega)
        (by rw [show [tripleA1 I j₀, tripleA2 I j₀, tripleA3 I j₀].length = 3 from rfl,
          gadgetCount_three]; dsimp [j₀]; omega)

private def selVar3 (base a₁ a₂ a₃ : ℕ) (picked : Bool) : List (List ℕ) :=
  if picked then
    [[3 * a₁, 3 * a₂, base], [3 * a₃, base + 1, base + 2],
     [3 * a₁ + 1, 3 * a₂ + 1, base + 6], [3 * a₃ + 1, base + 7, base + 8],
     [3 * a₁ + 2, 3 * a₂ + 2, base + 12], [3 * a₃ + 2, base + 13, base + 14],
     [base + 3, base + 4, base + 5], [base + 9, base + 10, base + 11],
     [base + 15, base + 16, base + 17]]
  else
    [[base, base + 1, base + 2], [base + 3, base + 4, base + 5],
     [base + 6, base + 7, base + 8], [base + 9, base + 10, base + 11],
     [base + 12, base + 13, base + 14], [base + 15, base + 16, base + 17]]

private lemma selVar3_clause_count {m base a₁ a₂ a₃ i r : ℕ} (picked : Bool)
    (hbase : 3 * m ≤ base) (h12 : a₁ < a₂) (h23 : a₂ < a₃) (h3m : a₃ < m)
    (hi : i < m) (hr : r < 3) :
    ((selVar3 base a₁ a₂ a₃ picked).filter (fun c ↦ decide (3 * i + r ∈ c))).length =
      if picked ∧ (i = a₁ ∨ i = a₂ ∨ i = a₃) then 1 else 0 := by
  unfold selVar3; rw [filter_mem_length_eq_sum]
  cases picked <;> simp only [Bool.false_eq_true, ↓reduceIte, false_and, true_and,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.mem_cons,
    List.not_mem_nil, or_false]
  · grind
  · have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr3 with rfl | rfl | rfl <;>
      (by_cases h1 : i = a₁ <;> by_cases h2 : i = a₂ <;> by_cases h3 : i = a₃ <;> grind)

private lemma selVar3_dummy_count {m base a₁ a₂ a₃ u : ℕ} (picked : Bool)
    (hbase : 3 * m ≤ base) (h1m : a₁ < m) (h2m : a₂ < m) (h3m : a₃ < m)
    (hlo : base ≤ u) (hhi : u < base + 18) :
    ((selVar3 base a₁ a₂ a₃ picked).filter (fun c ↦ decide (u ∈ c))).length = 1 := by
  unfold selVar3; rw [filter_mem_length_eq_sum]
  cases picked <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.mem_cons, List.not_mem_nil, or_false]
  · grind
  · have h0 : 3 * a₁ + 2 < base := by omega
    have h1 : 3 * a₂ + 2 < base := by omega
    have h2 : 3 * a₃ + 2 < base := by omega
    have hr : ∃ r < 18, u = base + r := ⟨u - base, by omega, by omega⟩
    obtain ⟨r, hr, rfl⟩ := hr
    interval_cases r <;> grind

private lemma cubicToRXC3_mem_iff (I : ExactThreeCoverInstance) :
    cubicToRXC3 I ∈ RXC3 ↔ I ∈ cubicX3CNonEmptyLanguage := by
  by_cases hvalid : I.IsCubic ∧ 1 ≤ I.triples.length
  · rcases hvalid with ⟨hC, hpos⟩
    have hM : I.numElts = I.triples.length := hC.numElts_eq_triples_length
    obtain ⟨hCwf, _⟩ := ExactThreeCoverInstance.isCubic_iff.mp hC
    have hred : cubicToRXC3 I = ⟨7 * I.numElts, (List.range I.triples.length).flatMap fun j ↦
        varClauses I.numElts (3 * I.numElts + 18 * j)
          [tripleA1 I j, tripleA2 I j, tripleA3 I j]⟩ := by
      simp only [cubicToRXC3, decide_eq_true hC, decide_eq_true hpos, Bool.and_self, ↓reduceIte]
    have htri : ∀ j < I.triples.length,
        tripleA1 I j < tripleA2 I j ∧ tripleA2 I j < tripleA3 I j ∧ tripleA3 I j < I.numElts := by
      intro j hj
      simpa [tripleA1_of_lt hj, tripleA2_of_lt hj, tripleA3_of_lt hj] using
        hCwf (I.triples[j]'hj) (List.getElem_mem hj)
    have hwf := cubicToRXC3_isWellFormed hC hpos
    rw [mem_cubicX3CNonEmptyLanguage_iff]
    refine ⟨fun hmem ↦ ⟨hC, hpos, ?_⟩, fun ⟨_, _, hcov⟩ ↦ ⟨hwf, ?_⟩⟩
    · -- Backward: RXC3 exact cover D induces an exact cover of I
      obtain ⟨_, D, hDsub, hDcov⟩ := hmem
      rw [hred] at hDsub hDcov; dsimp only at hDsub hDcov
      have hsync : ∀ j < I.triples.length,
          [3 * tripleA1 I j, 3 * tripleA2 I j, 3 * I.numElts + 18 * j] ∈ D ↔
          [3 * tripleA3 I j, 3 * I.numElts + 18 * j + 1, 3 * I.numElts + 18 * j + 2] ∈ D := by
        intro j hj; set b := 3 * I.numElts + 18 * j
        have ht := htri j hj
        have hsub_b : ∀ c ∈ D, ∀ u, b ≤ u → u < b + 6 → u ∈ c →
            c ∈ varClauses I.numElts b [tripleA1 I j, tripleA2 I j, tripleA3 I j] := by
          intro c hcD u hlo hhi huc
          obtain ⟨j', hj', hcj'⟩ := List.mem_flatMap.mp (hDsub c hcD)
          rw [List.mem_range] at hj'
          by_cases heq : j' = j
          · subst heq; exact hcj'
          · exfalso
            have htj' := htri j' hj'
            have hlt' : ∀ x ∈ [tripleA1 I j', tripleA2 I j', tripleA3 I j'], x < I.numElts := by
              simp only [List.mem_cons, List.not_mem_nil, or_false]
              rintro x (rfl | rfl | rfl) <;> omega
            rcases varClauses_elem_lt hlt' hcj' huc with hlt | ⟨hlo', hhi'⟩
            · dsimp [b] at hlo; omega
            · rw [show [tripleA1 I j', tripleA2 I j', tripleA3 I j'].length = 3 from rfl,
                gadgetCount_three] at hhi'; dsimp [b] at hlo hhi; omega
        have hport_le : ∀ r < 3, ((D.filter (· ∈ choiceGadget b)).filter (b + r ∈ ·)).card ≤ 1 := by
          intro r hr; rw [← hDcov (b + r) (by dsimp [b]; omega)]
          exact Finset.card_le_card fun c hc ↦ by
            simp only [Finset.mem_filter] at hc ⊢; exact ⟨hc.1.1, hc.2⟩
        have hint_eq : ∀ r < 3,
            ((D.filter (· ∈ choiceGadget b)).filter (b + 3 + r ∈ ·)).card = 1 := by
          intro r hr; rw [← hDcov (b + 3 + r) (by dsimp [b]; omega)]
          congr 1; ext c; simp only [Finset.mem_filter]
          refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, ?_⟩, h.2⟩⟩
          have hcv := hsub_b c h.1 (b + 3 + r) (by omega) (by omega) h.2
          rw [varClauses3_eq] at hcv
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcv
          rcases hcv with (((rfl | rfl | rfl | rfl | rfl | rfl) | hcg) | hcg) | hcg
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
          · exact hcg
          · have := (choiceGadget_elem_range hcg h.2).1; omega
          · have := (choiceGadget_elem_range hcg h.2).1; omega
        have hcg_sync := choiceGadget_sync (b := b) (D := D) hport_le hint_eq
        let cA := [3 * tripleA1 I j, 3 * tripleA2 I j, b]
        let cB := [3 * tripleA3 I j, b + 1, b + 2]
        have hport (r : ℕ) (hr : r < 2) (cT : List ℕ)
            (hcT_mem : b + r ∈ cT) (hcT_not : cT ∉ choiceGadget b)
            (hc_cases : ∀ c ∈ D, b + r ∈ c → c = cT ∨ c ∈ choiceGadget b) :
            ((D.filter (· ∈ choiceGadget b)).filter (b + r ∈ ·)).card = 0 ↔ cT ∈ D := by
          obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (hDcov (b + r) (by dsimp [b]; omega))
          have hm : c ∈ D.filter (b + r ∈ ·) := hc ▸ Finset.mem_singleton_self c
          have hcD := (Finset.mem_filter.mp hm).1; have hbc := (Finset.mem_filter.mp hm).2
          constructor
          · intro h0
            rcases hc_cases c hcD hbc with rfl | hcg
            · exact hcD
            · exfalso; have hmem : c ∈ (D.filter (· ∈ choiceGadget b)).filter (b + r ∈ ·) := by
                simp [hcD, hcg, hbc]
              rw [Finset.card_eq_zero.mp h0] at hmem; simp at hmem
          · intro hcTD
            have heq : cT = c := Finset.mem_singleton.mp
              (hc ▸ Finset.mem_filter.mpr ⟨hcTD, hcT_mem⟩)
            rw [Finset.card_eq_zero]; ext x
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hx hxr
            have hxc : x = c := Finset.mem_singleton.mp (hc ▸ Finset.mem_filter.mpr ⟨hx.1, hxr⟩)
            rw [hxc, ← heq] at hx; exact hcT_not hx.2
        have hp0 := hport 0 (by omega) cA (by simp [cA])
          (fun h ↦ by have := (choiceGadget_elem_range h (by simp [cA] : 3 * tripleA1 I j ∈ cA)).1
                      omega)
          fun c hcD hbc ↦ by
            have hcv := hsub_b c hcD b (by omega) (by omega) (by simpa using hbc)
            rw [varClauses3_eq] at hcv
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcv
            rcases hcv with (((rfl | rfl | rfl | rfl | rfl | rfl) | hcg) | hcg) | hcg
            · exact Or.inl rfl
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbc; omega
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbc; omega
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbc; omega
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbc; omega
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbc; omega
            · exact Or.inr hcg
            · have := (choiceGadget_elem_range hcg (by simpa using hbc)).1; omega
            · have := (choiceGadget_elem_range hcg (by simpa using hbc)).1; omega
        have hp1 := hport 1 (by omega) cB (by simp [cB])
          (fun h ↦ by have := (choiceGadget_elem_range h (by simp [cB] : 3 * tripleA3 I j ∈ cB)).1
                      omega)
          fun c hcD hbc ↦ by
            have hcv := hsub_b c hcD (b + 1) (by omega) (by omega) hbc
            rw [varClauses3_eq] at hcv
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcv
            rcases hcv with (((rfl | rfl | rfl | rfl | rfl | rfl) | hcg) | hcg) | hcg
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbc; omega
            · exact Or.inl rfl
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbc; omega
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbc; omega
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbc; omega
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbc; omega
            · exact Or.inr hcg
            · have := (choiceGadget_elem_range hcg hbc).1; omega
            · have := (choiceGadget_elem_range hcg hbc).1; omega
        rw [← hp0, ← hp1]
        rcases hcg_sync with h1 | h0
        · rw [h1 0 (by omega), h1 1 (by omega)]
        · rw [h0 0 (by omega), h0 1 (by omega)]
      classical
      let J := (Finset.range I.triples.length).filter fun j ↦
        [3 * tripleA1 I j, 3 * tripleA2 I j, 3 * I.numElts + 18 * j] ∈ D
      let C := J.image fun j ↦ (I.triples.getD j ⟨0, 0, 0⟩).toFinset I.numElts
      refine ⟨C, fun S hS ↦ ?_, fun x ↦ ?_⟩
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hS
        have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        rw [List.getD_eq_getElem _ _ hj']
        exact ExactThreeCoverInstance.mem_collection_iff.mpr ⟨_, List.getElem_mem hj', rfl⟩
      · obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (hDcov (3 * x.val) (by omega))
        have hmc : c ∈ D.filter (3 * x.val ∈ ·) := hc ▸ Finset.mem_singleton_self c
        have hcD := (Finset.mem_filter.mp hmc).1; have h3x := (Finset.mem_filter.mp hmc).2
        obtain ⟨j₀, hj₀, hcj₀⟩ := List.mem_flatMap.mp (hDsub c hcD)
        rw [List.mem_range] at hj₀; have ht₀ := htri j₀ hj₀
        have hj₀_in : j₀ ∈ J ∧ x ∈ (I.triples.getD j₀ ⟨0, 0, 0⟩).toFinset I.numElts := by
          rw [varClauses3_eq] at hcj₀
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcj₀
          rcases hcj₀ with (((rfl | rfl | rfl | rfl | rfl | rfl) | hcg) | hcg) | hcg
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3x
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj₀, hcD⟩, ?_⟩
            rw [List.getD_eq_getElem _ _ hj₀, ExactThreeCoverTriple.mem_toFinset_iff]
            rw [tripleA1_of_lt hj₀, tripleA2_of_lt hj₀] at h3x; omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3x
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj₀, (hsync j₀ hj₀).mpr hcD⟩, ?_⟩
            rw [List.getD_eq_getElem _ _ hj₀, ExactThreeCoverTriple.mem_toFinset_iff]
            rw [tripleA3_of_lt hj₀] at h3x; omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3x; omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3x; omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3x; omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3x; omega
          · have := (choiceGadget_elem_range hcg h3x).1; omega
          · have := (choiceGadget_elem_range hcg h3x).1; omega
          · have := (choiceGadget_elem_range hcg h3x).1; omega
        refine ⟨(I.triples.getD j₀ ⟨0, 0, 0⟩).toFinset I.numElts,
          ⟨Finset.mem_image_of_mem _ hj₀_in.1, hj₀_in.2⟩, fun S ⟨hSC, hxS⟩ ↦ ?_⟩
        obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hSC
        have hj₁' := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
        have hcA₁ : [3 * tripleA1 I j₁, 3 * tripleA2 I j₁, 3 * I.numElts + 18 * j₁] ∈ D :=
          (Finset.mem_filter.mp hj₁).2
        have hcB₁ := (hsync j₁ hj₁').mp hcA₁
        rw [List.getD_eq_getElem _ _ hj₁', ExactThreeCoverTriple.mem_toFinset_iff] at hxS
        have hmem_c : ∃ c₁ ∈ D, 3 * x.val ∈ c₁ ∧
            c₁ ∈ varClauses I.numElts (3 * I.numElts + 18 * j₁)
              [tripleA1 I j₁, tripleA2 I j₁, tripleA3 I j₁] := by
          rcases hxS with h1 | h2 | h3
          · refine ⟨_, hcA₁, by rw [tripleA1_of_lt hj₁', ← h1]; simp, ?_⟩
            rw [varClauses3_eq]; simp
          · refine ⟨_, hcA₁, by rw [tripleA2_of_lt hj₁', ← h2]; simp, ?_⟩
            rw [varClauses3_eq]; simp
          · refine ⟨_, hcB₁, by rw [tripleA3_of_lt hj₁', ← h3]; simp, ?_⟩
            rw [varClauses3_eq]; simp
        obtain ⟨c₁, hc₁D, h3xc₁, hc₁v⟩ := hmem_c
        have hc₁_eq : c₁ = c := Finset.mem_singleton.mp
          (hc ▸ Finset.mem_filter.mpr ⟨hc₁D, h3xc₁⟩)
        subst hc₁_eq
        have hj_eq : j₁ = j₀ := by
          by_contra hne
          have hnd : ((List.range I.triples.length).flatMap fun j ↦
              varClauses I.numElts (3 * I.numElts + 18 * j)
                [tripleA1 I j, tripleA2 I j, tripleA3 I j]).Nodup := by
            rw [hred] at hwf; exact hwf.2.2.1.of_map _
          have hpw := (List.nodup_flatMap.mp hnd).2
          rw [List.pairwise_iff_getElem] at hpw
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have hd := hpw j₁ j₀ (by simpa using hj₁') (by simpa using hj₀) hlt
            simp only [List.getElem_range] at hd; exact hd hc₁v hcj₀
          · have hd := hpw j₀ j₁ (by simpa using hj₀) (by simpa using hj₁') hgt
            simp only [List.getElem_range] at hd; exact hd hcj₀ hc₁v
        subst hj_eq; rfl
    · -- Forward: exact cover C of I induces an RXC3 exact cover
      classical
      obtain ⟨C, hCsub, hCuniq⟩ := hcov
      have hexIdx : ∀ S ∈ C, ∃ j, ∃ hj : j < I.triples.length,
          (I.triples[j]'hj).toFinset I.numElts = S := fun S hS ↦ by
        obtain ⟨t, ht, rfl⟩ := ExactThreeCoverInstance.mem_collection_iff.mp (hCsub hS)
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
        exact ⟨j, hj, rfl⟩
      let pick : Finset (Fin I.numElts) → ℕ := fun S ↦ if h : S ∈ C then (hexIdx S h).choose else 0
      let J : Finset ℕ := C.image pick
      have hJ_lt : ∀ j ∈ J, j < I.triples.length := fun j hj ↦ by
        obtain ⟨S, hSC, rfl⟩ := Finset.mem_image.mp hj
        simp only [pick, hSC, ↓reduceDIte]; exact (hexIdx S hSC).choose_spec.choose
      have hJ_spec : ∀ S (hS : S ∈ C),
          (I.triples[pick S]'(by simp only [pick, hS, ↓reduceDIte]
                                 exact (hexIdx S hS).choose_spec.choose)).toFinset I.numElts = S :=
        fun S hS ↦ by
          simp only [pick, hS, ↓reduceDIte]; exact (hexIdx S hS).choose_spec.choose_spec
      let selVar (j : ℕ) : List (List ℕ) :=
        selVar3 (3 * I.numElts + 18 * j) (tripleA1 I j) (tripleA2 I j) (tripleA3 I j)
          (decide (j ∈ J))
      let selList := (List.range I.triples.length).flatMap selVar
      have hsel_sub : ∀ j, ∀ c ∈ selVar j,
          c ∈ varClauses I.numElts (3 * I.numElts + 18 * j)
            [tripleA1 I j, tripleA2 I j, tripleA3 I j] := fun j c hc ↦ by
        dsimp only [selVar, selVar3] at hc
        rw [varClauses3_eq, choiceGadget_eq, choiceGadget_eq, choiceGadget_eq]
        split_ifs at hc <;>
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢ <;> tauto
      have hsel_nd_j : ∀ j < I.triples.length, (selVar j).Nodup := fun j hj ↦ by
        have ht := htri j hj
        dsimp only [selVar, selVar3]; split_ifs <;>
          (simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            List.cons.injEq, and_true, not_or, List.nodup_nil, not_false_eq_true]; grind)
      have hred_nd : ((List.range I.triples.length).flatMap fun j ↦
          varClauses I.numElts (3 * I.numElts + 18 * j)
            [tripleA1 I j, tripleA2 I j, tripleA3 I j]).Nodup := by
        rw [hred] at hwf; exact hwf.2.2.1.of_map _
      have hsel_nd : selList.Nodup := by
        rw [List.nodup_flatMap]
        refine ⟨fun j hj ↦ hsel_nd_j j (List.mem_range.mp hj), ?_⟩
        rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simp only [List.getElem_range]
        intro c hc1 hc2
        have hpw := (List.nodup_flatMap.mp hred_nd).2; rw [List.pairwise_iff_getElem] at hpw
        have hd := hpw i j (by simpa using hi) (by simpa using hj) hij
        simp only [List.getElem_range] at hd; exact hd (hsel_sub i c hc1) (hsel_sub j c hc2)
      refine ⟨selList.toFinset, fun c hc ↦ ?_, fun u hu ↦ ?_⟩
      · rw [hred]; obtain ⟨j, hj, hcj⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hc)
        exact List.mem_flatMap.mpr ⟨j, hj, hsel_sub j c hcj⟩
      · rw [hred] at hu; dsimp only at hu
        rw [show selList.toFinset.filter (u ∈ ·) =
          (selList.filter (fun c ↦ decide (u ∈ c))).toFinset by ext c; simp,
          List.toFinset_card_of_nodup (hsel_nd.filter _), filter_flatMap_length]
        by_cases hum : u < 3 * I.numElts
        · set i := u / 3; set r := u % 3
          have hi : i < I.numElts := by omega
          have hr : r < 3 := by omega
          rw [show u = 3 * i + r by omega]
          obtain ⟨S₀, ⟨hS₀C, hiS₀⟩, hS₀uniq⟩ := hCuniq ⟨i, hi⟩
          set j₀ := pick S₀
          have hj₀J : j₀ ∈ J := Finset.mem_image_of_mem _ hS₀C
          have hj₀ : j₀ < I.triples.length := hJ_lt j₀ hj₀J
          have honly : ∀ j < I.triples.length, j ≠ j₀ →
              ((selVar j).filter (fun c ↦ decide (3 * i + r ∈ c))).length = 0 := by
            intro j hj hne; have ht := htri j hj
            rw [selVar3_clause_count _ (by omega) ht.1 ht.2.1 ht.2.2 hi hr]
            simp only [decide_eq_true_eq, ite_eq_right_iff, Nat.one_ne_zero, imp_false, not_and]
            intro hjJ hmem
            obtain ⟨S₁, hS₁C, hS₁eq⟩ := Finset.mem_image.mp hjJ
            have hiS₁ : ⟨i, hi⟩ ∈ S₁ := by
              rw [← hJ_spec S₁ hS₁C, ExactThreeCoverTriple.mem_toFinset_iff]
              have h1 := tripleA1_of_lt hj; have h2 := tripleA2_of_lt hj
              have h3 := tripleA3_of_lt hj
              simp only [hS₁eq] at h1 h2 h3 ⊢; rw [← h1, ← h2, ← h3]; exact hmem
            have : S₁ = S₀ := hS₀uniq S₁ ⟨hS₁C, hiS₁⟩
            exact hne (by rw [← hS₁eq, this])
          rw [sum_range_single _ hj₀ honly]
          have ht₀ := htri j₀ hj₀
          rw [selVar3_clause_count _ (by omega) ht₀.1 ht₀.2.1 ht₀.2.2 hi hr]
          have hmem₀ : i = tripleA1 I j₀ ∨ i = tripleA2 I j₀ ∨ i = tripleA3 I j₀ := by
            rw [← hJ_spec S₀ hS₀C, ExactThreeCoverTriple.mem_toFinset_iff] at hiS₀
            rw [tripleA1_of_lt hj₀, tripleA2_of_lt hj₀, tripleA3_of_lt hj₀]; exact hiS₀
          simp [hj₀J, hmem₀]
        · set j₀ := (u - 3 * I.numElts) / 18
          have hj₀ : j₀ < I.triples.length := by dsimp [j₀]; omega
          have honly : ∀ j < I.triples.length, j ≠ j₀ →
              ((selVar j).filter (fun c ↦ decide (u ∈ c))).length = 0 := by
            intro j hj hne
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro c hc; simp only [decide_eq_true_eq]; intro huc
            have htj := htri j hj
            have hlt_j : ∀ x ∈ [tripleA1 I j, tripleA2 I j, tripleA3 I j], x < I.numElts := by
              simp only [List.mem_cons, List.not_mem_nil, or_false]
              rintro x (rfl | rfl | rfl) <;> omega
            rcases varClauses_elem_lt hlt_j (hsel_sub j c hc) huc with hlt | ⟨hlo, hhi⟩
            · omega
            · rw [show [tripleA1 I j, tripleA2 I j, tripleA3 I j].length = 3 from rfl,
                gadgetCount_three] at hhi; dsimp [j₀] at hne; omega
          rw [sum_range_single _ hj₀ honly]
          have ht₀ := htri j₀ hj₀
          exact selVar3_dummy_count _ (by omega) (by omega) (by omega) ht₀.2.2
            (by dsimp [j₀]; omega) (by dsimp [j₀]; omega)
  · have hnot : (decide I.IsCubic && decide (1 ≤ I.triples.length)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
    simp only [cubicToRXC3, hnot, Bool.false_eq_true, ↓reduceIte, mem_cubicX3CNonEmptyLanguage_iff]
    exact ⟨fun h ↦ absurd h noInstance_notMem, fun ⟨h1, h2, _⟩ ↦ absurd ⟨h1, h2⟩ hvalid⟩

private lemma computableInPolyTime_cubicToRXC3 :
    ComputableInPolyTime encodeExactThreeCover encRXC3 cubicToRXC3 := by
  have hcond := computableInPolyTime_isCubic_exactThreeCover.and
    (ple (pconst 1) computableInPolyTime_numTriples_exactThreeCover)
  let EP := encodeProdList encodeExactThreeCover unaryUnit
  have hM : ComputableInPolyTime EP unaryUnit (fun p ↦ p.fst.numElts) :=
    pfst.comp computableInPolyTime_numElts_exactThreeCover
  have hj : ComputableInPolyTime EP unaryUnit Prod.snd := psnd
  have ha1 : ComputableInPolyTime EP unaryUnit (fun p ↦ tripleA1 p.fst p.snd) :=
    computableInPolyTime_tripleA1
  have ha2 : ComputableInPolyTime EP unaryUnit (fun p ↦ tripleA2 p.fst p.snd) :=
    computableInPolyTime_tripleA2
  have ha3 : ComputableInPolyTime EP unaryUnit (fun p ↦ tripleA3 p.fst p.snd) :=
    computableInPolyTime_tripleA3
  have hb := padd (pmul (pconst 3) hM) (pmul (pconst 18) hj)
  have encT : ∀ {f₁ f₂ f₃ : ExactThreeCoverInstance × ℕ → ℕ},
      ComputableInPolyTime EP unaryUnit f₁ → ComputableInPolyTime EP unaryUnit f₂ →
      ComputableInPolyTime EP unaryUnit f₃ →
      ComputableInPolyTime EP (id : List Bool → List Bool)
        (fun p ↦ encBinClauseList [[f₁ p, f₂ p, f₃ p]]) := fun {f₁ f₂ f₃} hf₁ hf₂ hf₃ ↦ by
    have hL : ComputableInPolyTime EP encodeBinaryNatList (fun p ↦ [f₁ p, f₂ p, f₃ p]) :=
      ((hf₁.comp computableInPolyTime_unaryUnit_to_binaryNat).prodMk
        (((hf₂.comp computableInPolyTime_unaryUnit_to_binaryNat).prodMk
          (((hf₃.comp computableInPolyTime_unaryUnit_to_binaryNat).prodMk
            (pconst ([] : List ℕ))).comp computableInPolyTime_cons_binNatList)).comp
              computableInPolyTime_cons_binNatList)).comp computableInPolyTime_cons_binNatList
    exact frameClause_pt hL
  have encCG : ∀ (off : ℕ), ComputableInPolyTime EP (id : List Bool → List Bool)
      (fun p ↦ encBinClauseList
        (choiceGadget (3 * p.fst.numElts + 18 * p.snd + off))) := fun off ↦ by
    have b' (k : ℕ) := padd (padd hb (pconst off)) (pconst k)
    have h0 := encT (b' 0) (b' 1) (b' 2)
    have h1 := encT (b' 3) (b' 4) (b' 5)
    have h2 := encT (b' 0) (b' 3) (b' 4)
    have h3 := encT (b' 1) (b' 4) (b' 5)
    have h4 := encT (b' 2) (b' 5) (b' 3)
    exact (papp h0 (papp h1 (papp h2 (papp h3 h4)))).of_eq fun p ↦ by
      rw [choiceGadget_eq]; simp only [encBinClauseList, List.map_cons, List.map_nil,
        encodeFramedBoolLists_cons, encodeFramedBoolLists_nil, List.append_nil, List.append_assoc,
        add_zero]
  have h1 := encT (pmul (pconst 3) ha1) (pmul (pconst 3) ha2) hb
  have h2 := encT (pmul (pconst 3) ha3) (padd hb (pconst 1)) (padd hb (pconst 2))
  have h3 := encT (padd (pmul (pconst 3) ha1) (pconst 1)) (padd (pmul (pconst 3) ha2) (pconst 1))
    (padd hb (pconst 6))
  have h4 := encT (padd (pmul (pconst 3) ha3) (pconst 1)) (padd hb (pconst 7)) (padd hb (pconst 8))
  have h5 := encT (padd (pmul (pconst 3) ha1) (pconst 2)) (padd (pmul (pconst 3) ha2) (pconst 2))
    (padd hb (pconst 12))
  have h6 := encT (padd (pmul (pconst 3) ha3) (pconst 2)) (padd hb (pconst 13))
    (padd hb (pconst 14))
  have hrow : ComputableInPolyTime EP (id : List Bool → List Bool)
      (fun p ↦ encBinClauseList (varClauses p.fst.numElts (3 * p.fst.numElts + 18 * p.snd)
        [tripleA1 p.fst p.snd, tripleA2 p.fst p.snd, tripleA3 p.fst p.snd])) :=
    (papp h1 (papp h2 (papp h3 (papp h4 (papp h5 (papp h6
      (papp (encCG 0) (papp (encCG 6) (encCG 12))))))))).of_eq fun p ↦ by
      rw [varClauses3_eq]
      simp only [encBinClauseList, List.map_append, List.map_cons, List.map_nil,
        encodeFramedBoolLists_append, encodeFramedBoolLists_cons, encodeFramedBoolLists_nil,
        List.append_nil, List.append_assoc, add_zero]
  have hclauses : ComputableInPolyTime encodeExactThreeCover (id : List Bool → List Bool)
      (fun I ↦ encBinClauseList ((List.range I.triples.length).flatMap fun j ↦
        varClauses I.numElts (3 * I.numElts + 18 * j)
          [tripleA1 I j, tripleA2 I j, tripleA3 I j])) :=
    (computableInPolyTime_numTriples_exactThreeCover.build_flatMap_bool hrow).of_eq fun I ↦ by
      simp only [encBinClauseList, List.map_flatMap, encodeFramedBoolLists_def, List.flatMap_assoc,
        List.flatMap_map]
  have hmain := rxc3_mk_pt
    ((pmul (pconst 7) computableInPolyTime_numElts_exactThreeCover).comp
      computableInPolyTime_unaryUnit_to_binaryNat) hclauses
  exact (ComputableInPolyTime.ite hcond hmain (pconst noInstance)).of_eq fun I ↦ by
    simp only [cubicToRXC3, Function.comp_apply, id_eq]

/-! ### Disjoint-Copy Scaling for Arbitrary `k ∣ n` and `N₀ ≤ n` -/

/-- Shift every element in every clause by `offset`. -/
def shiftClauses (offset : ℕ) (cs : List (List ℕ)) : List (List ℕ) :=
  cs.map fun c ↦ c.map (· + offset)

/-- Duplicate an `RXC3Instance` into `k` disjoint copies (`1 ≤ k`). -/
def duplicate (k : ℕ) (x : RXC3Instance) : RXC3Instance :=
  if wellFormedBool x then
    ⟨k * x.n, (List.range k).flatMap fun r ↦ shiftClauses (r * (3 * x.n)) x.clauses⟩
  else noInstance

theorem duplicate_mem_iff {k : ℕ} (hk : 1 ≤ k) (x : RXC3Instance) :
    duplicate k x ∈ RXC3 ↔ x ∈ RXC3 := by
  by_cases hw : wellFormedBool x = true
  · have hwf : x.IsWellFormed := (wellFormedBool_eq_true_iff x).mp hw
    have hdup : duplicate k x =
        ⟨k * x.n, (List.range k).flatMap fun r ↦ shiftClauses (r * (3 * x.n)) x.clauses⟩ := by
      simp [duplicate, hw]
    constructor
    · rintro ⟨_, D, hDsub, hDcov⟩; rw [hdup] at hDsub hDcov
      refine ⟨hwf, D.filter (· ∈ x.clauses), fun c hc ↦ (Finset.mem_filter.mp hc).2, fun u hu ↦ ?_⟩
      have hcov_u := hDcov u (by
        have : 3 * x.n ≤ 3 * (k * x.n) := Nat.mul_le_mul_left 3 (Nat.le_mul_of_pos_left _ hk)
        nlinarith)
      rw [← hcov_u]; congr 1; ext c; simp only [Finset.mem_filter]
      refine ⟨fun ⟨⟨hcD, _⟩, huc⟩ ↦ ⟨hcD, huc⟩, fun ⟨hcD, huc⟩ ↦ ⟨⟨hcD, ?_⟩, huc⟩⟩
      obtain ⟨r, hr, hcr⟩ := List.mem_flatMap.mp (hDsub c hcD); rw [List.mem_range] at hr
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hcr
      rcases r with _ | r'
      · simpa using hc0
      · exfalso; obtain ⟨u0, _, hu0⟩ := List.mem_map.mp huc
        have := Nat.mul_le_mul_right (3 * x.n) (Nat.succ_le_succ (Nat.zero_le r')); nlinarith
    · rintro ⟨_, D, hDsub, hDcov⟩; rw [hdup]
      have hshift_nd : ∀ r, ((shiftClauses (r * (3 * x.n)) x.clauses).map List.toFinset).Nodup := by
        intro r
        have hmap_eq : (shiftClauses (r * (3 * x.n)) x.clauses).map List.toFinset =
            (x.clauses.map List.toFinset).map (Finset.image (· + r * (3 * x.n))) := by
          simp only [shiftClauses, List.map_map]
          exact List.map_congr_left fun c _ ↦ by ext u; simp
        rw [hmap_eq]
        exact hwf.2.2.1.map fun s₁ s₂ h ↦ Finset.ext fun u ↦ by
          simpa using congrArg (u + r * (3 * x.n) ∈ ·) h
      have hdup_wf : (duplicate k x).IsWellFormed := by
        rw [hdup]; refine ⟨by have := hwf.1; nlinarith, ?_, ?_, ?_, ?_⟩
        · rw [List.length_flatMap]
          have : ((List.range k).map fun r ↦ (shiftClauses (r * (3 * x.n)) x.clauses).length) =
              (List.range k).map fun _ ↦ 3 * x.n :=
            List.map_congr_left fun _ _ ↦ by simp [shiftClauses, hwf.2.1]
          rw [this, List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]; ring
        · rw [List.map_flatMap, List.nodup_flatMap]
          refine ⟨fun r _ ↦ hshift_nd r, ?_⟩
          rw [List.pairwise_iff_getElem]; intro r1 r2 hr1 hr2 hlt; simp only [List.getElem_range]
          intro s hs1 hs2
          obtain ⟨c1', hc1', rfl⟩ := List.mem_map.mp hs1
          obtain ⟨c2', hc2', heq⟩ := List.mem_map.mp hs2
          obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc1'
          obtain ⟨c2, hc2, rfl⟩ := List.mem_map.mp hc2'
          have hne0 : c1 ≠ [] := by have := (hwf.2.2.2.1 c1 hc1).1; cases c1 <;> simp_all
          obtain ⟨u1, hu1⟩ := List.exists_mem_of_ne_nil c1 hne0
          have hu1_lt := (hwf.2.2.2.1 c1 hc1).2.2 u1 hu1
          have hmem : u1 + r1 * (3 * x.n) ∈ c2.map (· + r2 * (3 * x.n)) := by
            rw [← List.mem_toFinset, heq, List.mem_toFinset]; exact List.mem_map_of_mem hu1
          obtain ⟨u2, hu2, hu2_eq⟩ := List.mem_map.mp hmem
          have hu2_lt := (hwf.2.2.2.1 c2 hc2).2.2 u2 hu2
          have := Nat.mul_le_mul_right (3 * x.n) (Nat.succ_le_of_lt hlt); nlinarith
        · intro c hc; obtain ⟨r, hr, hcr⟩ := List.mem_flatMap.mp hc; rw [List.mem_range] at hr
          obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hcr; have h0 := hwf.2.2.2.1 c0 hc0
          refine ⟨by simp [h0.1], h0.2.1.map (add_left_injective _), fun u hu ↦ ?_⟩
          obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hu; have hu0_lt := h0.2.2 u0 hu0
          have := Nat.mul_le_mul_right (3 * x.n) (Nat.succ_le_of_lt hr); nlinarith
        · intro u hu; rw [filter_flatMap_length]
          set q := u / (3 * x.n); set rem := u % (3 * x.n)
          have hpos3n : 0 < 3 * x.n := by have := hwf.1; omega
          have hq : q < k := Nat.div_lt_of_lt_mul (by nlinarith)
          have hrem : rem < 3 * x.n := Nat.mod_lt u hpos3n
          have hu_eq : u = rem + q * (3 * x.n) := by
            have := Nat.div_add_mod u (3 * x.n); rw [Nat.mul_comm] at this
            dsimp only [q, rem]; omega
          have honly : ∀ r < k, r ≠ q →
              ((shiftClauses (r * (3 * x.n)) x.clauses).filter
                (fun c ↦ decide (u ∈ c))).length = 0 := by
            intro r _ hne; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro c hc; simp only [decide_eq_true_eq]; intro huc
            obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
            obtain ⟨u0, hu0, hu0_eq⟩ := List.mem_map.mp huc
            have hu0_lt := (hwf.2.2.2.1 c0 hc0).2.2 u0 hu0
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · have := Nat.mul_le_mul_right (3 * x.n) (Nat.succ_le_of_lt hlt); nlinarith
            · have := Nat.mul_le_mul_right (3 * x.n) (Nat.succ_le_of_lt hgt); nlinarith
          rw [sum_range_single _ hq honly]
          have hfilt_shift :
              ((shiftClauses (q * (3 * x.n)) x.clauses).filter (fun c ↦ decide (u ∈ c))).length =
              (x.clauses.filter (fun c ↦ decide (rem ∈ c))).length := by
            unfold shiftClauses; rw [List.filter_map, List.length_map]; congr 1
            refine List.filter_congr fun c _ ↦ ?_
            simp only [Function.comp_apply, decide_eq_decide, List.mem_map]
            exact ⟨fun ⟨a, ha, heq⟩ ↦ (show a = rem by omega) ▸ ha, fun h ↦ ⟨rem, h, hu_eq.symm⟩⟩
          rw [hfilt_shift]; exact hwf.2.2.2.2 rem hrem
      rw [hdup] at hdup_wf
      refine ⟨hdup_wf, (Finset.range k).biUnion fun r ↦
          D.image (fun c ↦ c.map (· + r * (3 * x.n))), ?_, ?_⟩
      · intro c hc
        obtain ⟨r, hr, c0, hc0, rfl⟩ := by
          simpa only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] using hc
        exact List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr,
          List.mem_map.mpr ⟨c0, hDsub c0 hc0, rfl⟩⟩
      · intro u hu
        have hpos3n : 0 < 3 * x.n := by have := hwf.1; omega
        set q := u / (3 * x.n); set rem := u % (3 * x.n)
        have hq : q < k := Nat.div_lt_of_lt_mul (by nlinarith)
        have hrem : rem < 3 * x.n := Nat.mod_lt u hpos3n
        have hu_eq : u = rem + q * (3 * x.n) := by
          have := Nat.div_add_mod u (3 * x.n); rw [Nat.mul_comm] at this; dsimp only [q, rem]; omega
        obtain ⟨c0, hc0⟩ := Finset.card_eq_one.mp (hDcov rem hrem)
        have hm0 : c0 ∈ D.filter (fun c ↦ rem ∈ c) := hc0 ▸ Finset.mem_singleton_self c0
        have hc0D := (Finset.mem_filter.mp hm0).1; have hrem_c0 := (Finset.mem_filter.mp hm0).2
        rw [Finset.card_eq_one]; refine ⟨c0.map (· + q * (3 * x.n)), ?_⟩
        ext c; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
          Finset.mem_singleton]
        constructor
        · rintro ⟨⟨r, hr, c1, hc1D, rfl⟩, huc⟩
          obtain ⟨u1, hu1, hu1_eq⟩ := List.mem_map.mp huc
          have hu1_lt := (hwf.2.2.2.1 c1 (hDsub c1 hc1D)).2.2 u1 hu1
          have hrq : r = q := by
            by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · have := Nat.mul_le_mul_right (3 * x.n) (Nat.succ_le_of_lt hlt); nlinarith
            · have := Nat.mul_le_mul_right (3 * x.n) (Nat.succ_le_of_lt hgt); nlinarith
          subst hrq; have hu1_rem : u1 = rem := by omega
          subst hu1_rem
          have hc1_eq : c1 = c0 := Finset.mem_singleton.mp
            (hc0 ▸ Finset.mem_filter.mpr ⟨hc1D, hu1⟩)
          rw [hc1_eq]
        · rintro rfl
          exact ⟨⟨q, hq, c0, hc0D, rfl⟩, List.mem_map.mpr ⟨rem, hrem_c0, hu_eq.symm⟩⟩
  · have hwf : ¬ x.IsWellFormed := by rwa [← wellFormedBool_eq_true_iff]
    simp only [duplicate, hw]
    exact ⟨fun h ↦ absurd h noInstance_notMem, fun h ↦ absurd h.1 hwf⟩

private lemma computableInPolyTime_duplicate (k : ℕ) :
    ComputableInPolyTime encRXC3 encRXC3 (duplicate k) := by
  let ER := encodeProdList encRXC3 unaryUnit
  let ERI := encodeProdList ER unaryUnit
  have hoff : ComputableInPolyTime ERI encodeBinaryNat
      (fun q : (RXC3Instance × ℕ) × ℕ ↦ q.fst.snd * (3 * q.fst.fst.n)) :=
    (((pfst.comp psnd).comp computableInPolyTime_unaryUnit_to_binaryNat).prodMk
      (((pconst 3).prodMk ((pfst.comp pfst).comp rxc3_n_pt)).comp
        computableInPolyTime_binaryNat_mul)).comp computableInPolyTime_binaryNat_mul
  have hclause : ComputableInPolyTime ERI encodeBinaryNatList
      (fun q : (RXC3Instance × ℕ) × ℕ ↦ q.fst.fst.clauses.getD q.snd []) :=
    ((pfst.comp pfst).prodMk psnd).comp rxc3_getClause_pt
  have hshiftC : ComputableInPolyTime ERI encodeBinaryNatList
      (fun q : (RXC3Instance × ℕ) × ℕ ↦
        (q.fst.fst.clauses.getD q.snd []).map (· + q.fst.snd * (3 * q.fst.fst.n))) := by
    have hget := ((pfst.comp hclause).prodMk psnd).comp computableInPolyTime_binaryNatList_getD
    exact (computableInPolyTime_build_binNatList
      (hclause.comp computableInPolyTime_binaryNatList_length)
      ((hget.prodMk (pfst.comp hoff)).comp computableInPolyTime_binaryNat_add)).of_eq fun q ↦ by
      refine List.ext_getElem (by simp) fun t ht₁ _ ↦ ?_
      simp only [List.length_map, List.length_range, Function.comp_apply] at ht₁
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
      rw [List.getD_eq_getElem _ _ ht₁]
  have hcopy : ComputableInPolyTime ER (id : List Bool → List Bool)
      (fun p : RXC3Instance × ℕ ↦
        encBinClauseList (shiftClauses (p.snd * (3 * p.fst.n)) p.fst.clauses)) :=
    ((pfst.comp rxc3_clausesLen_pt).build_flatMap_bool (frameClause_pt hshiftC)).of_eq fun p ↦ by
      simp only [encBinClauseList, shiftClauses, List.map_map, encodeFramedBoolLists_def,
        List.flatMap_map, List.map_singleton, List.flatMap_singleton]
      conv_rhs => rw [← map_getD_range p.fst.clauses [], List.flatMap_map]
      rfl
  have hflat : ComputableInPolyTime encRXC3 (id : List Bool → List Bool)
      (fun x : RXC3Instance ↦
        encBinClauseList ((List.range k).flatMap fun r ↦ shiftClauses (r * (3 * x.n)) x.clauses)) :=
    ((pconst k).build_flatMap_bool hcopy).of_eq fun x ↦ by
      simp only [encBinClauseList, List.map_flatMap, encodeFramedBoolLists_def, List.flatMap_assoc,
        List.flatMap_map]
  have hmain := rxc3_mk_pt
    (((pconst k).prodMk rxc3_n_pt).comp computableInPolyTime_binaryNat_mul) hflat
  exact (ComputableInPolyTime.ite computableInPolyTime_wellFormedBool hmain
    (pconst noInstance)).of_eq fun _ ↦ rfl

end RXC3

/-! ### NP-Completeness of `RXC3` and `RXC3Scaled` -/

open RXC3 in
/-- **RXC3 is in NP**: a binary mask over `x.clauses` witnesses an exact cover. -/
theorem RXC3_mem_NP : RXC3 ∈ NP encRXC3 := by
  let V : RXC3Instance × List Bool → Bool := fun p ↦
    wellFormedBool p.fst &&
      (List.range p.fst.clauses.length).all fun u ↦
        ((List.range p.fst.clauses.length).filter fun i ↦
          p.snd.getD i false && decide (u ∈ p.fst.clauses.getD i [])).length == 1
  have hV : ComputableInPolyTime (encodeProdList encRXC3 id) encodeBool V := by
    let EW := encodeProdList encRXC3 (id : List Bool → List Bool)
    have hx : ComputableInPolyTime EW encRXC3 Prod.fst := pfst
    have hw : ComputableInPolyTime EW (id : List Bool → List Bool) Prod.snd := psnd
    have hlen : ComputableInPolyTime EW unaryUnit (fun p ↦ p.fst.clauses.length) :=
      hx.comp rxc3_clausesLen_pt
    have hcnt : ComputableInPolyTime (encodeProdList EW unaryUnit) unaryUnit
        (fun q : (RXC3Instance × List Bool) × ℕ ↦
          ((List.range q.fst.fst.clauses.length).filter fun i ↦
            q.fst.snd.getD i false && decide (q.snd ∈ q.fst.fst.clauses.getD i [])).length) := by
      let EWU := encodeProdList EW unaryUnit
      let EWI := encodeProdList EWU unaryUnit
      have hq : ComputableInPolyTime EWI EWU Prod.fst := pfst
      have hi : ComputableInPolyTime EWI unaryUnit Prod.snd := psnd
      have hbit := ((hq.comp (pfst.comp hw)).prodMk hi).comp computableInPolyTime_list_getD
      have hmem := ((((hq.comp (pfst.comp hx)).prodMk hi).comp rxc3_getClause_pt).prodMk
        ((hq.comp (psnd (ea := EW) (eb := unaryUnit))).comp
          computableInPolyTime_unaryUnit_to_binaryNat)).comp mem_binNatList_pt
      exact (pfst.comp hlen).count_lt (hbit.and hmem)
    exact ((hx.comp computableInPolyTime_wellFormedBool).and
      (hlen.forall_lt (peq hcnt (pconst 1)))).of_eq fun _ ↦ rfl
  refine inNP_iff.mpr ⟨Polynomial.X, V, hV, fun x ↦ ?_⟩
  constructor
  · rintro ⟨hwf, D, hDsub, hDcov⟩
    let w : List Bool := (List.range x.clauses.length).map fun i ↦ decide (x.clauses.getD i [] ∈ D)
    have hwlen : w.length ≤ Polynomial.X.eval (encRXC3 x).length := by
      simp only [w, List.length_map, List.length_range, Polynomial.eval_X, encRXC3_apply,
        encPair_apply, List.length_append]
      exact (length_le_encList (encList rxcEncNat) x.clauses).trans (Nat.le_add_left _ _)
    refine ⟨w, hwlen, ?_⟩
    simp only [V, Bool.and_eq_true, wellFormedBool_eq_true_iff, List.all_eq_true, List.mem_range,
      beq_iff_eq]
    refine ⟨hwf, fun u hu ↦ ?_⟩
    have hndC : x.clauses.Nodup := hwf.2.2.1.of_map _
    have hinj : ∀ i j, i < x.clauses.length → j < x.clauses.length →
        x.clauses.getD i [] = x.clauses.getD j [] → i = j := fun i j hi hj heq ↦ by
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at heq
      exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hndC) (a₁ := ⟨i, hi⟩)
        (a₂ := ⟨j, hj⟩) heq)
    have hcard : ((List.range x.clauses.length).filter fun i ↦
        w.getD i false && decide (u ∈ x.clauses.getD i [])).length =
        (D.filter (u ∈ ·)).card := by
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      refine Finset.card_bij (fun i _ ↦ x.clauses.getD i []) (fun i hi ↦ ?_)
        (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun c hc ↦ ?_)
      · simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
          decide_eq_true_eq] at hi
        have hwi : w.getD i false = decide (x.clauses.getD i [] ∈ D) := by
          rw [List.getD_eq_getElem _ _ (by simp [w, hi.1]), List.getElem_map, List.getElem_range]
        rw [hwi, decide_eq_true_eq] at hi; exact Finset.mem_filter.mpr hi.2
      · simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hi₁ hi₂
        exact hinj i₁ i₂ hi₁.1 hi₂.1 h
      · obtain ⟨hcD, huc⟩ := Finset.mem_filter.mp hc
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hDsub c hcD)
        refine ⟨i, ?_, List.getD_eq_getElem _ _ hi⟩
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
          decide_eq_true_eq]
        have hwi : w.getD i false = decide (x.clauses.getD i [] ∈ D) := by
          rw [List.getD_eq_getElem _ _ (by simp [w, hi]), List.getElem_map, List.getElem_range]
        rw [hwi, decide_eq_true_eq, List.getD_eq_getElem _ _ hi]; exact ⟨hi, hcD, huc⟩
    rw [hcard]; exact hDcov u (hwf.2.1 ▸ hu)
  · rintro ⟨w, _, hVw⟩
    simp only [V, Bool.and_eq_true, wellFormedBool_eq_true_iff, List.all_eq_true, List.mem_range,
      beq_iff_eq] at hVw
    rcases hVw with ⟨hwf, hcov⟩
    let D : Finset (List ℕ) :=
      (((List.range x.clauses.length).filter fun i ↦ w.getD i false).map
        fun i ↦ x.clauses.getD i []).toFinset
    have hndC : x.clauses.Nodup := hwf.2.2.1.of_map _
    refine ⟨hwf, D, fun c hc ↦ ?_, fun u hu ↦ ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
      exact getD_mem_of_lt (List.mem_range.mp (List.mem_filter.mp hi).1)
    · have hcard : (D.filter (u ∈ ·)).card =
          ((List.range x.clauses.length).filter fun i ↦
            w.getD i false && decide (u ∈ x.clauses.getD i [])).length := by
        rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        symm
        refine Finset.card_bij (fun i _ ↦ x.clauses.getD i []) (fun i hi ↦ ?_)
          (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun c hc ↦ ?_)
        · simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
            decide_eq_true_eq] at hi
          refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
            (List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi.1, hi.2.1⟩, rfl⟩),
            hi.2.2⟩
        · simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hi₁ hi₂
          rw [List.getD_eq_getElem _ _ hi₁.1, List.getD_eq_getElem _ _ hi₂.1] at heq
          exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hndC) (a₁ := ⟨i₁, hi₁.1⟩)
            (a₂ := ⟨i₂, hi₂.1⟩) heq)
        · obtain ⟨hcD, huc⟩ := Finset.mem_filter.mp hc
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hcD)
          obtain ⟨hir, hwi⟩ := List.mem_filter.mp hi
          exact ⟨i, List.mem_toFinset.mpr
            (List.mem_filter.mpr ⟨hir, Bool.and_eq_true_iff.mpr ⟨hwi, decide_eq_true huc⟩⟩), rfl⟩
      rw [hcard]; exact hcov u (hwf.2.1.symm ▸ hu)

open RXC3 in
/-- **RXC3 is NP-hard** via Cook–Levin, Moore–Robson Cubic X3C, and the 3-copy choice gadget. -/
theorem RXC3_npHard : NPHard encRXC3 RXC3 := fun _ _ hA ↦
  ((polyTimeManyOneReducible_of_inNP_threeSAT hA).trans
    polyTimeManyOneReducible_threeSAT_cubicX3CNonEmpty).trans
    (polyTimeManyOneReducible_iff.mpr
      ⟨cubicToRXC3, computableInPolyTime_cubicToRXC3, fun I ↦ (cubicToRXC3_mem_iff I).symm⟩)

/-- **RXC3 is NP-complete** (Gonzalez 1985, Theorem A.1). -/
theorem RXC3_npComplete : NPComplete encRXC3 RXC3 :=
  ⟨RXC3_mem_NP, RXC3_npHard⟩

/-- **Scaled RXC3 is NP-complete** for any fixed modulus `k ≥ 1` and threshold `N₀`. -/
theorem RXC3Scaled_npComplete {k : ℕ} (hk : 1 ≤ k) (N₀ : ℕ) :
    NPComplete encRXC3 (RXC3Scaled k N₀) := by
  set K := k * (N₀ + 1) with hK_def
  have hK : 1 ≤ K := by nlinarith
  have hmem : RXC3Scaled k N₀ ∈ NP encRXC3 := by
    have hmod : ComputableInPolyTime encRXC3 unaryUnit (fun x : RXC3Instance ↦ x.n % k) :=
      ((RXC3.rxc3_n_pt.prodMk (pconst k)).comp computableInPolyTime_binaryNat_mod_unary_pos).of_eq
        fun x ↦ by simp [show k ≠ 0 by omega]
    have hcheck : ComputableInPolyTime encRXC3 encodeBool
        (fun x : RXC3Instance ↦ decide (x.n % k = 0) && decide (N₀ ≤ x.n)) :=
      (peq hmod (pconst 0)).and
        (((pconst N₀).prodMk RXC3.rxc3_n_pt).comp computableInPolyTime_binaryNat_le)
    obtain ⟨p, V, hV, hisV⟩ := inNP_iff.mp RXC3_mem_NP
    refine inNP_iff.mpr ⟨p, fun q ↦ (decide (q.fst.n % k = 0) && decide (N₀ ≤ q.fst.n)) && V q,
      (pfst.comp hcheck).and hV, fun x ↦ ?_⟩
    simp only [mem_RXC3Scaled_iff, Bool.and_eq_true, decide_eq_true_eq,
      Nat.dvd_iff_mod_eq_zero, hisV x]
    constructor
    · rintro ⟨⟨w, hw, hVw⟩, hmod, hle⟩; exact ⟨w, hw, ⟨hmod, hle⟩, hVw⟩
    · rintro ⟨w, hw, ⟨hmod, hle⟩, hVw⟩; exact ⟨⟨w, hw, hVw⟩, hmod, hle⟩
  refine ⟨hmem, fun encC A hA ↦ (RXC3_npHard encC A hA).trans
    (polyTimeManyOneReducible_iff.mpr
      ⟨RXC3.duplicate K, RXC3.computableInPolyTime_duplicate K, fun x ↦ ?_⟩)⟩
  constructor
  · intro hx; refine ⟨(RXC3.duplicate_mem_iff hK x).mpr hx, ?_, ?_⟩
    · have hw : RXC3.wellFormedBool x = true := (RXC3.wellFormedBool_eq_true_iff x).mpr hx.1
      simp only [RXC3.duplicate, hw, ↓reduceIte, hK_def, mul_assoc]; exact dvd_mul_right k _
    · have hw : RXC3.wellFormedBool x = true := (RXC3.wellFormedBool_eq_true_iff x).mpr hx.1
      simp only [RXC3.duplicate, hw, ↓reduceIte, hK_def]; have hx1 : 1 ≤ x.n := hx.1.1; nlinarith
  · intro hx; exact (RXC3.duplicate_mem_iff hK x).mp hx.1

end PaperLib.Complexity
