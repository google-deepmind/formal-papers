module

public import Mathlib.Data.Finset.Card
public import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge

import Mathlib.Data.List.GetD
import PaperLib.Computability.Complexity.BinaryArith.Basic
import PaperLib.Computability.Complexity.BinaryArith.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryArithmetic
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Restricted Exact Cover by 3-Sets (RXC3): Definitions and Choice Gadget

An instance of *Restricted Exact Cover by 3-Sets* (RXC3) of size `n ≥ 1` consists of `3 * n`
elements `{0, …, 3 * n - 1}` and `3 * n` distinct 3-element subsets (clauses) such that every
element occurs in exactly three clauses. It is a yes-instance when a subset of `n` clauses
partitions the `3 * n` elements.

This module defines `RXC3Instance`, its binary encoding `encRXC3`, the well-formedness predicate
`RXC3Instance.IsWellFormed` (requiring clauses to represent pairwise distinct 3-element subsets),
the decision problems `RXC3` and `RXC3Scaled`, polynomial-time verifiers, the 6-element 5-clause
choice gadget `choiceGadget`, and the 3-copy reduction `reduce` from
`PositiveOneInExactThreeSATThree`. The `NP`-completeness theorems
`PaperLib.Complexity.RXC3_mem_NP`, `PaperLib.Complexity.RXC3_npHard`,
`PaperLib.Complexity.RXC3_npComplete`, and `PaperLib.Complexity.RXC3Scaled_npComplete` are proved
in `PaperLib.Computability.Complexity.RestrictedExactCover`.

## Main definitions

* `PaperLib.Complexity.RXC3Instance`: an instance `(n, clauses)` of RXC3.
* `PaperLib.Complexity.encRXC3`: binary encoding of `RXC3Instance`.
* `PaperLib.Complexity.RXC3Instance.IsWellFormed`: structural validity of an RXC3 instance.
* `PaperLib.Complexity.RXC3Instance.IsExactCover`: an exact cover of `{0, …, 3 * n - 1}`.
* `PaperLib.Complexity.RXC3`: the decision problem RXC3.
* `PaperLib.Complexity.RXC3Scaled`: RXC3 restricted to `k ∣ n` and `N₀ ≤ n`.
* `PaperLib.Complexity.RXC3.wellFormedBool`: polynomial-time decidable well-formedness check.
* `PaperLib.Complexity.RXC3.checkCover`: polynomial-time verifier for exact covers.
* `PaperLib.Complexity.RXC3.choiceGadget`: the 6-element, 5-clause 3-regular choice gadget `H₃`.
* `PaperLib.Complexity.RXC3.reduce`: reduction from `PositiveOneInExactThreeSATThree` to `RXC3`.

## Main results

* `PaperLib.Complexity.RXC3.wellFormedBool_eq_true_iff`: soundness and completeness of
  `wellFormedBool`.
* `PaperLib.Complexity.RXC3.computableInPolyTime_wellFormedBool`: `wellFormedBool` runs in
  polynomial time.
* `PaperLib.Complexity.RXC3.computableInPolyTime_checkCover`: `checkCover` runs in polynomial time.
* `PaperLib.Complexity.RXC3.choiceGadget_sync`: synchronization lemma for `choiceGadget`.
* `PaperLib.Complexity.RXC3.reduce_isWellFormed`: `reduce` produces a well-formed RXC3 instance.
* `PaperLib.Complexity.RXC3.getD_mem_of_lt`: bounded `List.getD` membership lemma.

## References

* T. F. Gonzalez, *Clustering to minimize the maximum intercluster distance*,
  Theoret. Comput. Sci. **38** (1985), 293–306, Theorem A.1.
  doi:10.1016/0304-3975(85)90224-5
-/

public section

namespace PaperLib.Complexity

open _root_.Computability PaperLib.Computability PaperLib.Computability.PolyCombinators

/-- Propositional literal `(var, polarity)`. -/
abbrev Literal (V : Type*) := V × Bool

/-- Propositional clause as a list of literals. -/
abbrev Clause (V : Type*) := List (Literal V)

/-- Propositional CNF formula as a list of clauses. -/
abbrev CNF (V : Type*) := List (Clause V)

/-- All variable occurrences across clauses of a CNF formula. -/
@[expose] def CNF.vars {V : Type*} (φ : CNF V) : List V :=
  φ.flatten.map Prod.fst

namespace PositiveOneInExactThreeSATThree

/-- Executable syntax check for Positive 1-in-3-SAT with at most 3 occurrences per variable. -/
@[expose] def syntaxCheck (φ : CNF ℕ) : Bool :=
  φ.all (fun c => (c.length == 3) && decide (c.map Prod.fst).Nodup && c.all Prod.snd) &&
    φ.vars.all (fun v => decide (φ.vars.count v ≤ 3))

theorem syntaxCheck_iff (φ : CNF ℕ) :
    syntaxCheck φ = true ↔
      (∀ c ∈ φ, c.length = 3 ∧ (c.map Prod.fst).Nodup) ∧
      (∀ c ∈ φ, ∀ l ∈ c, l.2 = true) ∧
      (∀ v : ℕ, φ.vars.count v ≤ 3) := by
  simp only [syntaxCheck, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun c hc => (h1 c hc).1, fun c hc l hl => (h1 c hc).2 l hl, fun v => ?_⟩
    by_cases hv : v ∈ φ.vars
    · exact h2 v hv
    · rw [List.count_eq_zero.mpr hv]; omega
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun c hc => ⟨h1 c hc, fun l hl => h2 c hc l hl⟩, fun v _ => h3 v⟩

end PositiveOneInExactThreeSATThree

/-- Canonical LSB-first binary embedding of natural numbers. -/
def rxcEncNat : ℕ ↪ List Bool where
  toFun := encodeBinaryNat
  inj' := encodeBinaryNat_injective

@[simp]
theorem rxcEncNat_apply (n : ℕ) : rxcEncNat n = encodeBinaryNat n := by rfl

/-- An instance of Restricted Exact Cover by 3-Sets (RXC3): a size parameter `n` representing the
element set `{0, …, 3 * n - 1}` and a list of `3 * n` clauses, each a list of 3 elements. -/
@[ext]
structure RXC3Instance where
  /-- Size parameter `n`; the element universe has `3 * n` elements `0, …, 3 * n - 1`. -/
  n : ℕ
  /-- The list of `3 * n` clauses, each a 3-element subset of `{0, …, 3 * n - 1}`. -/
  clauses : List (List ℕ)
  deriving DecidableEq, Repr

/-- List encoding of clauses. -/
abbrev encClauseList : List (List ℕ) ↪ List Bool := encList (encList rxcEncNat)

/-- Binary encoding of an `RXC3Instance` as `(n, clauses)`. -/
def encRXC3 : RXC3Instance ↪ List Bool where
  toFun x := encPair rxcEncNat encClauseList (x.n, x.clauses)
  inj' x₁ x₂ h := by
    have hp := (encPair rxcEncNat encClauseList).injective h
    exact RXC3Instance.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)

@[simp]
theorem encRXC3_apply (x : RXC3Instance) :
    encRXC3 x = encPair rxcEncNat encClauseList (x.n, x.clauses) := by rfl

/-- A well-formed RXC3 instance has `1 ≤ n`, `3 * n` clauses representing pairwise distinct
3-element subsets of `{0, …, 3 * n - 1}`, each consisting of three distinct elements `< 3 * n`,
and every element `< 3 * n` occurring in exactly three clauses. -/
@[expose]
def RXC3Instance.IsWellFormed (x : RXC3Instance) : Prop :=
  1 ≤ x.n ∧
    x.clauses.length = 3 * x.n ∧
    (x.clauses.map List.toFinset).Nodup ∧
    (∀ c ∈ x.clauses, c.length = 3 ∧ c.Nodup ∧ ∀ u ∈ c, u < 3 * x.n) ∧
    (∀ u < 3 * x.n, (x.clauses.filter (fun c => decide (u ∈ c))).length = 3)

/-- `D` is an exact cover of the RXC3 instance `x`: every clause in `D` belongs to `x.clauses`,
and every element `u < 3 * x.n` belongs to exactly one clause in `D`. -/
@[expose]
def RXC3Instance.IsExactCover (x : RXC3Instance) (D : Finset (List ℕ)) : Prop :=
  (∀ c ∈ D, c ∈ x.clauses) ∧ ∀ u < 3 * x.n, (D.filter (u ∈ ·)).card = 1

/-- The decision problem **RXC3** (Restricted Exact Cover by 3-Sets): well-formed instances
admitting an exact cover. -/
@[expose]
def RXC3 : Set RXC3Instance :=
  {x | x.IsWellFormed ∧ ∃ D : Finset (List ℕ), x.IsExactCover D}

/-- **RXC3** restricted to instances whose size parameter `n` satisfies `k ∣ n` and `N₀ ≤ n`. -/
@[expose]
def RXC3Scaled (k N₀ : ℕ) : Set RXC3Instance :=
  {x | x ∈ RXC3 ∧ k ∣ x.n ∧ N₀ ≤ x.n}

theorem mem_RXC3_iff (x : RXC3Instance) :
    x ∈ RXC3 ↔ x.IsWellFormed ∧ ∃ D : Finset (List ℕ), x.IsExactCover D := Iff.rfl

theorem mem_RXC3Scaled_iff (k N₀ : ℕ) (x : RXC3Instance) :
    x ∈ RXC3Scaled k N₀ ↔ x ∈ RXC3 ∧ k ∣ x.n ∧ N₀ ≤ x.n := Iff.rfl

theorem isExactCover_iff (x : RXC3Instance) (D : Finset (List ℕ)) :
    x.IsExactCover D ↔
      (∀ c ∈ D, c ∈ x.clauses) ∧ ∀ u < 3 * x.n, (D.filter (u ∈ ·)).card = 1 := Iff.rfl

namespace RXC3

/-! ### Executable well-formedness check and NP membership -/

/-- Executable check that two lists represent the same finite set of natural numbers. -/
private def sameSetBool (c₁ c₂ : List ℕ) : Bool :=
  c₁.all (fun u => decide (u ∈ c₂)) && c₂.all (fun u => decide (u ∈ c₁))

private theorem sameSetBool_eq_true_iff (c₁ c₂ : List ℕ) :
    sameSetBool c₁ c₂ = true ↔ c₁.toFinset = c₂.toFinset := by
  simp only [sameSetBool, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Finset.ext_iff,
    List.mem_toFinset]
  exact ⟨fun ⟨h1, h2⟩ u => ⟨h1 u, h2 u⟩,
    fun h => ⟨fun u hu => (h u).mp hu, fun u hu => (h u).mpr hu⟩⟩

private theorem filter_sameSetBool_length (L : List (List ℕ)) (c : List ℕ) :
    (L.filter (fun c' => sameSetBool c c')).length = (L.map List.toFinset).count c.toFinset := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.map_cons, List.count_cons, beq_iff_eq]
    by_cases h : c.toFinset = a.toFinset
    · have hs : sameSetBool c a = true := (sameSetBool_eq_true_iff c a).mpr h
      simp [hs, h.symm, ih]
    · have hs : sameSetBool c a = false :=
        Bool.eq_false_iff.mpr fun ht => h ((sameSetBool_eq_true_iff c a).mp ht)
      simp [hs, Ne.symm h, ih]

private theorem all_filter_sameSetBool_iff (L : List (List ℕ)) :
    L.all (fun c => (L.filter (fun c' => sameSetBool c c')).length == 1) = true ↔
      (L.map List.toFinset).Nodup := by
  simp only [List.all_eq_true, beq_iff_eq, filter_sameSetBool_length, List.nodup_iff_count_le_one]
  constructor
  · intro h s
    by_cases hs : s ∈ L.map List.toFinset
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
      have h1 := h c hc
      omega
    · rw [List.count_eq_zero.mpr hs]
      exact Nat.zero_le 1
  · intro h c hc
    have hle := h c.toFinset
    have hpos : 0 < (L.map List.toFinset).count c.toFinset :=
      List.count_pos_iff.mpr (List.mem_map_of_mem hc)
    omega

/-- Executable check that a list has 3 distinct elements strictly less than `m`. -/
private def isTripleLt (m : ℕ) (c : List ℕ) : Bool :=
  (c.length == 3) &&
    (c.getD 0 0 != c.getD 1 0) &&
    (c.getD 0 0 != c.getD 2 0) &&
    (c.getD 1 0 != c.getD 2 0) &&
    decide (c.getD 0 0 < m) &&
    decide (c.getD 1 0 < m) &&
    decide (c.getD 2 0 < m)

private theorem isTripleLt_iff (m : ℕ) (c : List ℕ) :
    isTripleLt m c = true ↔ c.length = 3 ∧ c.Nodup ∧ ∀ u ∈ c, u < m := by
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩
  all_goals
    simp only [isTripleLt, List.length_nil, List.length_cons, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_some,
      Option.getD_none, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
      List.nodup_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Nat.reduceEqDiff, false_and, true_and, and_true,
      Nat.reduceAdd, ne_eq]
  · tauto

/-- Executable well-formedness check for `RXC3Instance`. -/
def wellFormedBool (x : RXC3Instance) : Bool :=
  decide (1 ≤ x.n) &&
    (x.clauses.length == 3 * x.n) &&
    x.clauses.all (fun c => (x.clauses.filter (fun c' => sameSetBool c c')).length == 1) &&
    x.clauses.all (isTripleLt (3 * x.n)) &&
    (List.range x.clauses.length).all fun u =>
      (x.clauses.filter (fun c => decide (u ∈ c))).length == 3

theorem wellFormedBool_eq_true_iff (x : RXC3Instance) :
    wellFormedBool x = true ↔ x.IsWellFormed := by
  simp only [wellFormedBool, RXC3Instance.IsWellFormed, Bool.and_eq_true]
  rw [all_filter_sameSetBool_iff]
  simp only [decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range, isTripleLt_iff]
  constructor
  · rintro ⟨⟨⟨⟨h1, hlen⟩, hnd⟩, htri⟩, hdeg⟩
    exact ⟨h1, hlen, hnd, htri, fun u hu => hdeg u (hlen.symm ▸ hu)⟩
  · rintro ⟨h1, hlen, hnd, htri, hdeg⟩
    exact ⟨⟨⟨⟨h1, hlen⟩, hnd⟩, htri⟩, fun u hu => hdeg u (hlen ▸ hu)⟩

private theorem encList_br {α : Type} (enc : α ↪ List Bool) :
    HasCslibEncoding (fun xs : List α => encodeFramedBoolLists (xs.map enc)) (encList enc) :=
  HasCslibEncoding.of_framedList fun xs => by
    rw [encodeFramedBoolLists_def, List.flatMap_map]

private theorem encList_len {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (encList enc) unaryUnit List.length :=
  (encList_br enc).of_cslib.comp
    (computableInPolyTime_reencode_along computableInPolyTime_framedBoolLists_length
      (List.map enc) (fun _ => rfl) (fun xs => by simp))

private theorem encList_getD {α : Type} (enc : α ↪ List Bool) (d : α) :
    ComputableInPolyTime (encodeProdList (encList enc) unaryUnit) enc
      (fun p : List α × ℕ => p.1.getD p.2 d) := by
  have h1 : ComputableInPolyTime (encodeProdList (encList enc) unaryUnit)
      (encodeProdList encodeFramedBoolLists unaryUnit) (fun p : List α × ℕ => (p.1.map enc, p.2)) :=
    (pfst.comp (computableInPolyTime_reencode_along (encList_br enc).of_cslib id
      (fun _ => rfl) (fun _ => rfl))).prodMk psnd
  have hcond := plt psnd (pfst.comp (encList_len enc))
  have hite := ComputableInPolyTime.ite hcond
    (h1.comp computableInPolyTime_framedBoolLists_getD) (pconst (enc d))
  refine computableInPolyTime_of_encode_eq hite fun p => ?_
  dsimp only [Function.comp_apply, id_eq]
  by_cases h : p.2 < p.1.length
  · simp only [h, decide_true, ↓reduceIte, List.getD_eq_getElem _ _ h]
    rw [List.getD_eq_getElem _ _ (by simp [h]), List.getElem_map]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte,
      List.getD_eq_default _ _ (Nat.le_of_not_lt h)]

private theorem natList_br : HasCslibEncoding encodeBinaryNatList (encList rxcEncNat) :=
  HasCslibEncoding.of_framedList fun xs => encodeBinaryNatList_def xs

private theorem mem_binNatList_poly :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList encodeBinaryNat) encodeBool
      (fun p : List ℕ × ℕ => decide (p.2 ∈ p.1)) := by
  have hlen : ComputableInPolyTime (encodeProdList encodeBinaryNatList encodeBinaryNat)
      unaryUnit (fun p : List ℕ × ℕ => p.1.length) :=
    pfst.comp computableInPolyTime_binaryNatList_length
  have hget : ComputableInPolyTime
      (encodeProdList (encodeProdList encodeBinaryNatList encodeBinaryNat) unaryUnit)
      encodeBinaryNat (fun q : (List ℕ × ℕ) × ℕ => q.1.1.getD q.2 0) :=
    ((pfst.comp pfst).prodMk psnd).comp computableInPolyTime_binaryNatList_getD
  have heq : ComputableInPolyTime
      (encodeProdList (encodeProdList encodeBinaryNatList encodeBinaryNat) unaryUnit)
      encodeBool (fun q : (List ℕ × ℕ) × ℕ => decide (q.1.1.getD q.2 0 = q.1.2)) :=
    (hget.prodMk (pfst.comp psnd)).comp computableInPolyTime_binaryNat_eq
  refine (hlen.exists_lt heq).of_eq fun p => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
  rw [List.mem_iff_getElem]
  exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, by rwa [List.getD_eq_getElem _ _ hi] at h⟩,
    fun ⟨i, hi, h⟩ => ⟨i, hi, by rwa [List.getD_eq_getElem _ _ hi]⟩⟩

private theorem sameSetBool_poly :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList encodeBinaryNatList) encodeBool
      (fun p : List ℕ × List ℕ => sameSetBool p.1 p.2) := by
  have hsub : ComputableInPolyTime (encodeProdList encodeBinaryNatList encodeBinaryNatList)
      encodeBool (fun p : List ℕ × List ℕ => p.1.all fun u => decide (u ∈ p.2)) := by
    have hlen : ComputableInPolyTime (encodeProdList encodeBinaryNatList encodeBinaryNatList)
        unaryUnit (fun p : List ℕ × List ℕ => p.1.length) :=
      pfst.comp computableInPolyTime_binaryNatList_length
    have hget : ComputableInPolyTime
        (encodeProdList (encodeProdList encodeBinaryNatList encodeBinaryNatList) unaryUnit)
        encodeBinaryNat (fun q : (List ℕ × List ℕ) × ℕ => q.1.1.getD q.2 0) :=
      ((pfst.comp pfst).prodMk psnd).comp computableInPolyTime_binaryNatList_getD
    have hmem := ((pfst.comp psnd).prodMk hget).comp mem_binNatList_poly
    refine (hlen.forall_lt hmem).of_eq fun p => ?_
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range, Function.comp_apply, decide_eq_true_eq]
    exact ⟨fun h u hu => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
        have h' := h i hi; rwa [List.getD_eq_getElem _ _ hi] at h',
      fun h i hi => by rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)⟩
  exact (hsub.and ((psnd.prodMk pfst).comp hsub)).of_eq fun _ => rfl

private theorem isTripleLt_poly :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNatList) encodeBool
      (fun p : ℕ × List ℕ => isTripleLt p.1 p.2) := by
  have hm := pfst (ea := encodeBinaryNat) (eb := encodeBinaryNatList)
  have hc := psnd (ea := encodeBinaryNat) (eb := encodeBinaryNatList)
  have hlen : ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNatList)
      encodeBool (fun p : ℕ × List ℕ => p.2.length == 3) :=
    (peq (hc.comp computableInPolyTime_binaryNatList_length) (pconst 3)).of_eq fun p => by
      by_cases h : p.2.length = 3 <;> simp [h]
  have hg : ∀ k : ℕ, ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNatList)
      encodeBinaryNat (fun p : ℕ × List ℕ => p.2.getD k 0) := fun k =>
    (hc.prodMk (pconst k)).comp computableInPolyTime_binaryNatList_getD
  have hne : ∀ i j : ℕ, ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNatList)
      encodeBool (fun p : ℕ × List ℕ => p.2.getD i 0 != p.2.getD j 0) := fun i j =>
    (((hg i).prodMk (hg j)).comp computableInPolyTime_binaryNat_eq).not.of_eq fun p =>
      Bool.eq_iff_iff.mpr (by simp [bne])
  have hlt : ∀ i : ℕ, ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNatList)
      encodeBool (fun p : ℕ × List ℕ => decide (p.2.getD i 0 < p.1)) := fun i =>
    ((hg i).prodMk hm).comp computableInPolyTime_binaryNat_lt
  exact ((((((hlen.and (hne 0 1)).and (hne 0 2)).and (hne 1 2)).and (hlt 0)).and
    (hlt 1)).and (hlt 2)).of_eq fun _ => rfl

private theorem filter_length_eq_count_range {α : Type*} (L : List α) (d : α) (P : α → Bool) :
    (L.filter P).length = ((List.range L.length).filter fun i => P (L.getD i d)).length := by
  have hmap : L = (List.range L.length).map fun i => L.getD i d :=
    List.ext_getElem (by simp) fun i hi _ => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  conv_lhs => rw [hmap]
  rw [List.filter_map, List.length_map]; rfl

theorem computableInPolyTime_wellFormedBool :
    MultiTapePolyTime wellFormedBool encRXC3 encBool := by
  have hp : ComputableInPolyTime encRXC3 (encodeProdList rxcEncNat encClauseList)
      (fun x : RXC3Instance => (x.n, x.clauses)) :=
    computableInPolyTime_reencode_along
      (instHasCslibEncodingProd (ea := fun a => rxcEncNat a)
        (eb := fun b => encClauseList b)).of_cslib
      (fun x : RXC3Instance => (x.n, x.clauses)) (fun _ => rfl) (fun _ => rfl)
  have hn : ComputableInPolyTime encRXC3 encodeBinaryNat RXC3Instance.n := hp.comp pfst
  have hcl : ComputableInPolyTime encRXC3 encClauseList RXC3Instance.clauses := hp.comp psnd
  have hlen : ComputableInPolyTime encRXC3 unaryUnit (fun x : RXC3Instance => x.clauses.length) :=
    hcl.comp (encList_len (encList rxcEncNat))
  have h3n : ComputableInPolyTime encRXC3 encodeBinaryNat (fun x : RXC3Instance => 3 * x.n) :=
    ((pconst 3).prodMk hn).comp computableInPolyTime_binaryNat_mul
  have h1 : ComputableInPolyTime encRXC3 encodeBool (fun x : RXC3Instance => decide (1 ≤ x.n)) :=
    ((pconst 1).prodMk hn).comp computableInPolyTime_binaryNat_le
  have h2 : ComputableInPolyTime encRXC3 encodeBool
      (fun x : RXC3Instance => x.clauses.length == 3 * x.n) :=
    (((hlen.comp computableInPolyTime_unaryUnit_to_binaryNat).prodMk h3n).comp
      computableInPolyTime_binaryNat_eq).of_eq fun x => by
        by_cases h : x.clauses.length = 3 * x.n <;> simp [h]
  have hgetC : ComputableInPolyTime (encodeProdList encRXC3 unaryUnit) encodeBinaryNatList
      (fun p : RXC3Instance × ℕ => p.1.clauses.getD p.2 []) :=
    (((pfst.comp hcl).prodMk psnd).comp (encList_getD (encList rxcEncNat) [])).comp
      natList_br.of_cslib
  have h3 : ComputableInPolyTime encRXC3 encodeBool
      (fun x : RXC3Instance =>
        x.clauses.all fun c => (x.clauses.filter fun c' => sameSetBool c c').length == 1) := by
    have hcnt : ComputableInPolyTime (encodeProdList encRXC3 unaryUnit) unaryUnit
        (fun p : RXC3Instance × ℕ =>
          ((List.range p.1.clauses.length).filter fun j =>
            sameSetBool (p.1.clauses.getD p.2 []) (p.1.clauses.getD j [])).length) :=
      (pfst.comp hlen).count_lt
        (((pfst.comp hgetC).prodMk (((pfst.comp pfst).prodMk psnd).comp hgetC)).comp
          sameSetBool_poly)
    refine (hlen.forall_lt (peq hcnt (pconst 1))).of_eq fun x => ?_
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq]
    constructor
    · intro h c hc
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      rw [filter_length_eq_count_range x.clauses [] (fun c' => sameSetBool x.clauses[i] c')]
      have h' := h i hi; rwa [List.getD_eq_getElem _ _ hi] at h'
    · intro h i hi
      rw [← filter_length_eq_count_range x.clauses []
        (fun c' => sameSetBool (x.clauses.getD i []) c'), List.getD_eq_getElem _ _ hi]
      exact h _ (List.getElem_mem hi)
  have h4 : ComputableInPolyTime encRXC3 encodeBool
      (fun x : RXC3Instance => x.clauses.all (isTripleLt (3 * x.n))) := by
    refine (hlen.forall_lt (((pfst.comp h3n).prodMk hgetC).comp isTripleLt_poly)).of_eq fun x => ?_
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range, Function.comp_apply]
    exact ⟨fun h c hc => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
        have h' := h i hi; rwa [List.getD_eq_getElem _ _ hi] at h',
      fun h i hi => by rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)⟩
  have h5 : ComputableInPolyTime encRXC3 encodeBool
      (fun x : RXC3Instance =>
        (List.range x.clauses.length).all fun u =>
          (x.clauses.filter (fun c => decide (u ∈ c))).length == 3) := by
    have hcnt : ComputableInPolyTime (encodeProdList encRXC3 unaryUnit) unaryUnit
        (fun p : RXC3Instance × ℕ =>
          ((List.range p.1.clauses.length).filter fun j =>
            decide (p.2 ∈ p.1.clauses.getD j [])).length) :=
      (pfst.comp hlen).count_lt
        (((((pfst.comp pfst).prodMk psnd).comp hgetC).prodMk
          ((pfst.comp psnd).comp computableInPolyTime_unaryUnit_to_binaryNat)).comp
            mem_binNatList_poly)
    refine (hlen.forall_lt (peq hcnt (pconst 3))).of_eq fun x => ?_
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq]
    exact ⟨fun h u hu => by
        rw [filter_length_eq_count_range x.clauses [] (fun c => decide (u ∈ c))]; exact h u hu,
      fun h u hu => by
        rw [← filter_length_eq_count_range x.clauses [] (fun c => decide (u ∈ c))]; exact h u hu⟩
  exact ((((h1.and h2).and h3).and h4).and h5).of_eq fun _ => rfl

/-- Executable verifier check for a selected sublist `p.2` of clauses of `p.1`. -/
def checkCover (p : RXC3Instance × List (List ℕ)) : Bool :=
  wellFormedBool p.1 &&
    (List.range p.1.clauses.length).all fun u =>
      (p.2.filter (fun c => decide (u ∈ c))).length == 1

theorem computableInPolyTime_checkCover :
    MultiTapePolyTime checkCover (encPair encRXC3 (encList (encList rxcEncNat))) encBool := by
  have hp := (instHasCslibEncodingProd (ea := fun a => encRXC3 a)
    (eb := fun b => encClauseList b)).of_cslib
  have hx : ComputableInPolyTime (encPair encRXC3 encClauseList) encRXC3 Prod.fst := hp.comp pfst
  have hl : ComputableInPolyTime (encPair encRXC3 encClauseList) encClauseList Prod.snd :=
    hp.comp psnd
  have hw := hx.comp computableInPolyTime_wellFormedBool
  have hclX : ComputableInPolyTime (encPair encRXC3 encClauseList) encClauseList
      (fun p : RXC3Instance × List (List ℕ) => p.1.clauses) :=
    hx.comp (computableInPolyTime_reencode_along
      ((instHasCslibEncodingProd (ea := fun a => rxcEncNat a)
        (eb := fun b => encClauseList b)).of_cslib.comp psnd)
      (fun x : RXC3Instance => (x.n, x.clauses)) (fun _ => rfl) (fun _ => rfl))
  have hlenX := hclX.comp (encList_len (encList rxcEncNat))
  have hlenL := hl.comp (encList_len (encList rxcEncNat))
  have hgetL : ComputableInPolyTime
      (encodeProdList (encPair encRXC3 encClauseList) unaryUnit) encodeBinaryNatList
      (fun q : (RXC3Instance × List (List ℕ)) × ℕ => q.1.2.getD q.2 []) :=
    (((pfst.comp hl).prodMk psnd).comp (encList_getD (encList rxcEncNat) [])).comp
      natList_br.of_cslib
  have hcnt : ComputableInPolyTime (encodeProdList (encPair encRXC3 encClauseList) unaryUnit)
      unaryUnit (fun q : (RXC3Instance × List (List ℕ)) × ℕ =>
        ((List.range q.1.2.length).filter fun j => decide (q.2 ∈ q.1.2.getD j [])).length) :=
    (pfst.comp hlenL).count_lt
      (((((pfst.comp pfst).prodMk psnd).comp hgetL).prodMk
        ((pfst.comp psnd).comp computableInPolyTime_unaryUnit_to_binaryNat)).comp
          mem_binNatList_poly)
  have hall : ComputableInPolyTime (encPair encRXC3 encClauseList) encodeBool
      (fun p : RXC3Instance × List (List ℕ) =>
        (List.range p.1.clauses.length).all fun u =>
          (p.2.filter (fun c => decide (u ∈ c))).length == 1) := by
    refine (hlenX.forall_lt (peq hcnt (pconst 1))).of_eq fun p => ?_
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq]
    exact ⟨fun h u hu => by
        rw [filter_length_eq_count_range p.2 [] (fun c => decide (u ∈ c))]; exact h u hu,
      fun h u hu => by
        rw [← filter_length_eq_count_range p.2 [] (fun c => decide (u ∈ c))]; exact h u hu⟩
  exact (hw.and hall).of_eq fun _ => rfl

theorem checkCover_iff (x : RXC3Instance) (l : List (List ℕ)) (hl : l.Nodup) :
    checkCover (x, l) = true ↔
      x.IsWellFormed ∧ ∀ u < 3 * x.n, (l.toFinset.filter (u ∈ ·)).card = 1 := by
  simp only [checkCover, Bool.and_eq_true, wellFormedBool_eq_true_iff, List.all_eq_true,
    List.mem_range, beq_iff_eq]
  have hcard : ∀ u, (l.toFinset.filter (u ∈ ·)).card = (l.filter (fun c => decide (u ∈ c))).length
      := fun u => by
    rw [show l.toFinset.filter (u ∈ ·) = (l.filter (fun c => decide (u ∈ c))).toFinset by
      ext c; simp, List.toFinset_card_of_nodup (hl.filter _)]
  exact ⟨fun ⟨hw, hc⟩ => ⟨hw, fun u hu => (hcard u).trans (hc u (hw.2.1.symm ▸ hu))⟩,
    fun ⟨hw, hc⟩ => ⟨hw, fun u hu => (hcard u).symm.trans (hc u (hw.2.1 ▸ hu))⟩⟩

theorem getD_mem_of_lt {α : Type*} {l : List α} {i : ℕ} {d : α} (h : i < l.length) :
    l.getD i d ∈ l := by rw [List.getD_eq_getElem _ d h]; exact List.getElem_mem h

theorem map_getD_range {α : Type*} (l : List α) (d : α) :
    (List.range l.length).map (fun i => l.getD i d) = l :=
  List.ext_getElem (by simp) fun i hi _ => by simp [List.getElem?_eq_getElem (by simpa using hi)]

/-- Fixed well-formed YES-instance of RXC3 of size `n = 2` (6 elements, 6 distinct clauses). -/
@[expose]
def yesInstance : RXC3Instance :=
  ⟨2, [[0, 1, 2], [3, 4, 5], [0, 1, 3], [0, 2, 4], [1, 3, 5], [2, 4, 5]]⟩

/-- Fixed well-formed NO-instance of RXC3 of size `n = 2` (6 elements, 6 intersecting clauses). -/
@[expose]
def noInstance : RXC3Instance :=
  ⟨2, [[0, 1, 2], [0, 1, 3], [0, 4, 5], [1, 4, 5], [2, 3, 4], [2, 3, 5]]⟩

theorem yesInstance_mem : yesInstance ∈ RXC3 := by
  refine ⟨by rw [← wellFormedBool_eq_true_iff]; decide, {[0, 1, 2], [3, 4, 5]}, fun c hc => ?_,
    fun u hu => ?_⟩
  · rcases Finset.mem_insert.mp hc with rfl | hc
    · simp [yesInstance]
    · rw [Finset.mem_singleton.mp hc]; simp [yesInstance]
  · simp only [yesInstance] at hu
    rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem noInstance_notMem : noInstance ∉ RXC3 := by
  rintro ⟨-, D, hDsub, hDcov⟩
  have hcov : ∀ u < 6, ∃ c ∈ D, u ∈ c := fun u hu => by
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (hDcov u (by simpa [noInstance] using hu))
    have hm : c ∈ D.filter (u ∈ ·) := hc ▸ Finset.mem_singleton_self c
    exact ⟨c, (Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2⟩
  have hdisj : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → ∀ u < 6, u ∈ a → u ∉ b := fun a ha b hb h u hu h1 h2 => by
    have hsub : ({a, b} : Finset (List ℕ)) ⊆ D.filter (u ∈ ·) := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_filter.mpr ⟨ha, h1⟩
      · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_filter.mpr ⟨hb, h2⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair h, hDcov u (by simpa [noInstance] using hu)] at hcard; omega
  obtain ⟨c0, hc0D, h0c0⟩ := hcov 0 (by omega)
  have hc0 := hDsub c0 hc0D
  simp only [noInstance, List.mem_cons, List.not_mem_nil, or_false] at hc0
  rcases hc0 with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨c3, hc3D, h3c3⟩ := hcov 3 (by omega)
    have hcl := hDsub c3 hc3D; simp only [noInstance, List.mem_cons, List.not_mem_nil] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | h' <;> first
      | exact absurd h' id | (exfalso; revert h3c3; decide)
      | (apply hdisj _ hc0D _ hc3D (by decide) 0 (by omega) <;> decide)
      | (apply hdisj _ hc0D _ hc3D (by decide) 2 (by omega) <;> decide)
  · obtain ⟨c2, hc2D, h2c2⟩ := hcov 2 (by omega)
    have hcl := hDsub c2 hc2D; simp only [noInstance, List.mem_cons, List.not_mem_nil] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | h' <;> first
      | exact absurd h' id | (exfalso; revert h2c2; decide)
      | (apply hdisj _ hc0D _ hc2D (by decide) 0 (by omega) <;> decide)
      | (apply hdisj _ hc0D _ hc2D (by decide) 3 (by omega) <;> decide)
  · obtain ⟨c1, hc1D, h1c1⟩ := hcov 1 (by omega)
    have hcl := hDsub c1 hc1D; simp only [noInstance, List.mem_cons, List.not_mem_nil] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | h' <;> first
      | exact absurd h' id | (exfalso; revert h1c1; decide)
      | (apply hdisj _ hc0D _ hc1D (by decide) 0 (by omega) <;> decide)
      | (apply hdisj _ hc0D _ hc1D (by decide) 4 (by omega) <;> decide)
  all_goals simp at h0c0

/-! ### Reduction from `PositiveOneInExactThreeSATThree` to `RXC3` -/

/-- The 5 clauses of the 6-element choice gadget `H₃` with base offset `b`:
exposed ports `b, b + 1, b + 2` (degree 2 inside `H₃`) and internal elements
`b + 3, b + 4, b + 5` (degree 3 inside `H₃`). -/
@[expose]
def choiceGadget (b : ℕ) : List (List ℕ) :=
  [[b, b + 1, b + 2], [b + 3, b + 4, b + 5],
   [b, b + 3, b + 4], [b + 1, b + 4, b + 5], [b + 2, b + 5, b + 3]]

/-- Clause indices in `φ` containing variable `v`. -/
@[expose]
def occIndices (φ : CNF ℕ) (v : ℕ) : List ℕ :=
  (List.range φ.length).filter fun i =>
    decide (v ∈ ((φ.getD i []).map Prod.fst))

/-- Number of `H₃` gadgets needed for a variable with `s` occurrences:
`2` if `s = 1`, `1` if `s = 2`, `3` if `s = 3` (and `0` otherwise). -/
@[expose]
def gadgetCount (s : ℕ) : ℕ :=
  if s = 1 then 2 else if s = 2 then 1 else if s = 3 then 3 else 0

/-- Clauses emitted for a variable occurring at indices `occ`, using `H₃` gadgets starting at
`base` (each of width 6), with `m = φ.length` total clauses in `φ`. -/
@[expose]
def varClauses (_m base : ℕ) (occ : List ℕ) : List (List ℕ) :=
  if occ.length = 1 then
    let i0 := occ.getD 0 0
    [[3 * i0, base, base + 6],
     [3 * i0 + 1, base + 1, base + 7],
     [3 * i0 + 2, base + 2, base + 8]] ++
      choiceGadget base ++ choiceGadget (base + 6)
  else if occ.length = 2 then
    let i0 := occ.getD 0 0
    let i1 := occ.getD 1 0
    [[3 * i0, 3 * i1, base],
     [3 * i0 + 1, 3 * i1 + 1, base + 1],
     [3 * i0 + 2, 3 * i1 + 2, base + 2]] ++
      choiceGadget base
  else if occ.length = 3 then
    let i0 := occ.getD 0 0
    let i1 := occ.getD 1 0
    let i2 := occ.getD 2 0
    [[3 * i0, 3 * i1, base], [3 * i2, base + 1, base + 2],
     [3 * i0 + 1, 3 * i1 + 1, base + 6], [3 * i2 + 1, base + 7, base + 8],
     [3 * i0 + 2, 3 * i1 + 2, base + 12], [3 * i2 + 2, base + 13, base + 14]] ++
      choiceGadget base ++ choiceGadget (base + 6) ++ choiceGadget (base + 12)
  else
    []

/-- Prefix sum of gadget counts for variables `vs.take k`. -/
@[expose]
def gadgetPrefix (φ : CNF ℕ) (vs : List ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => gadgetPrefix φ vs k + gadgetCount (occIndices φ (vs.getD k 0)).length

/-- Distinct variables of `φ` obtained by erasing duplicates in polynomial time. -/
@[expose]
def distinctVars (φ : CNF ℕ) : List ℕ :=
  φ.vars.eraseDupsBy (fun a b => decide (a = b))

/-- Total number of `H₃` gadgets emitted for `φ`. -/
@[expose]
def totalGadgets (φ : CNF ℕ) : ℕ :=
  let vs := distinctVars φ
  gadgetPrefix φ vs vs.length

/-- Reduction from `PositiveOneInExactThreeSATThree` to `RXC3`. -/
@[expose]
def reduce (φ : CNF ℕ) : RXC3Instance :=
  if PositiveOneInExactThreeSATThree.syntaxCheck φ then
    if φ.isEmpty then
      yesInstance
    else
      let vs := distinctVars φ
      let m := φ.length
      let G := gadgetPrefix φ vs vs.length
      let clauses := (List.range vs.length).flatMap fun k =>
        varClauses m (3 * m + 6 * gadgetPrefix φ vs k) (occIndices φ (vs.getD k 0))
      ⟨m + 2 * G, clauses⟩
  else
    noInstance

theorem choiceGadget_eq (b : ℕ) : choiceGadget b =
    [[b, b + 1, b + 2], [b + 3, b + 4, b + 5], [b, b + 3, b + 4],
     [b + 1, b + 4, b + 5], [b + 2, b + 5, b + 3]] := rfl

theorem occIndices_eq (φ : CNF ℕ) (v : ℕ) : occIndices φ v =
    (List.range φ.length).filter fun i => decide (v ∈ ((φ.getD i []).map Prod.fst)) := rfl

@[simp] theorem gadgetCount_one : gadgetCount 1 = 2 := rfl

@[simp] theorem gadgetCount_two : gadgetCount 2 = 1 := rfl

@[simp] theorem gadgetCount_three : gadgetCount 3 = 3 := rfl

theorem gadgetCount_val (s : ℕ) : gadgetCount s =
    if s = 1 then 2 else if s = 2 then 1 else if s = 3 then 3 else 0 := rfl

theorem varClauses_eq (_m base : ℕ) (occ : List ℕ) : varClauses _m base occ =
    if occ.length = 1 then
      let i0 := occ.getD 0 0
      [[3 * i0, base, base + 6], [3 * i0 + 1, base + 1, base + 7],
       [3 * i0 + 2, base + 2, base + 8]] ++ choiceGadget base ++ choiceGadget (base + 6)
    else if occ.length = 2 then
      let i0 := occ.getD 0 0; let i1 := occ.getD 1 0
      [[3 * i0, 3 * i1, base], [3 * i0 + 1, 3 * i1 + 1, base + 1],
       [3 * i0 + 2, 3 * i1 + 2, base + 2]] ++ choiceGadget base
    else if occ.length = 3 then
      let i0 := occ.getD 0 0; let i1 := occ.getD 1 0; let i2 := occ.getD 2 0
      [[3 * i0, 3 * i1, base], [3 * i2, base + 1, base + 2],
       [3 * i0 + 1, 3 * i1 + 1, base + 6], [3 * i2 + 1, base + 7, base + 8],
       [3 * i0 + 2, 3 * i1 + 2, base + 12], [3 * i2 + 2, base + 13, base + 14]] ++
        choiceGadget base ++ choiceGadget (base + 6) ++ choiceGadget (base + 12)
    else [] := rfl

@[simp] theorem gadgetPrefix_zero (φ : CNF ℕ) (vs : List ℕ) : gadgetPrefix φ vs 0 = 0 := rfl

@[simp] theorem gadgetPrefix_succ (φ : CNF ℕ) (vs : List ℕ) (k : ℕ) :
    gadgetPrefix φ vs (k + 1) =
      gadgetPrefix φ vs k + gadgetCount (occIndices φ (vs.getD k 0)).length := rfl

theorem distinctVars_eq (φ : CNF ℕ) : distinctVars φ =
    φ.vars.eraseDupsBy (fun a b => decide (a = b)) := rfl

theorem totalGadgets_eq (φ : CNF ℕ) : totalGadgets φ =
    gadgetPrefix φ (distinctVars φ) (distinctVars φ).length := rfl

theorem reduce_eq (φ : CNF ℕ) : reduce φ =
    if PositiveOneInExactThreeSATThree.syntaxCheck φ then
      if φ.isEmpty then yesInstance
      else
        let vs := distinctVars φ; let m := φ.length
        let G := gadgetPrefix φ vs vs.length
        ⟨m + 2 * G, (List.range vs.length).flatMap fun k =>
          varClauses m (3 * m + 6 * gadgetPrefix φ vs k) (occIndices φ (vs.getD k 0))⟩
    else noInstance := rfl

private theorem length_choiceGadget (b : ℕ) : (choiceGadget b).length = 5 := rfl

private theorem length_varClauses (m base : ℕ) (occ : List ℕ) (h1 : 1 ≤ occ.length)
    (h3 : occ.length ≤ 3) :
    (varClauses m base occ).length =
      (if occ.length = 3 then 6 else 3) + 5 * gadgetCount occ.length := by
  unfold varClauses gadgetCount
  rcases (show occ.length = 1 ∨ occ.length = 2 ∨ occ.length = 3 by omega) with h | h | h <;>
    simp [h, choiceGadget]

private theorem gadgetCount_eq (s : ℕ) (h1 : 1 ≤ s) (h3 : s ≤ 3) :
    6 * gadgetCount s = (if s = 3 then 6 else 3) + 5 * gadgetCount s - s := by
  unfold gadgetCount
  rcases (show s = 1 ∨ s = 2 ∨ s = 3 by omega) with rfl | rfl | rfl <;> decide

theorem count_occIndices_eq (φ : CNF ℕ) (v : ℕ)
    (hnd : ∀ c ∈ φ, (c.map Prod.fst).Nodup) :
    (occIndices φ v).length = φ.vars.count v := by
  classical
  unfold occIndices
  induction φ with
  | nil => simp [CNF.vars]
  | cons c cs ih =>
    have hnd_c : (c.map Prod.fst).Nodup := hnd c (List.mem_cons_self ..)
    have hnd_cs : ∀ c' ∈ cs, (c'.map Prod.fst).Nodup := fun c' hc' =>
      hnd c' (List.mem_cons_of_mem _ hc')
    simp only [List.length_cons, CNF.vars, List.flatten_cons, List.map_append, List.count_append]
    change _ = (c.map Prod.fst).count v + (CNF.vars cs).count v
    rw [← ih hnd_cs]
    rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
    have hcount_c : List.count v (c.map Prod.fst) = if v ∈ c.map Prod.fst then 1 else 0 := by
      by_cases hv : v ∈ c.map Prod.fst
      · simp [hv, List.Nodup.count hnd_c]
      · simp [hv, List.count_eq_zero.mpr hv]
    have hfilter_eq :
        (List.filter ((fun i => decide (v ∈ ((c :: cs)[i]?.getD []).map Prod.fst)) ∘ Nat.succ)
          (List.range cs.length)).length =
        (List.filter (fun i => decide (v ∈ (cs[i]?.getD []).map Prod.fst))
          (List.range cs.length)).length := rfl
    by_cases hv : v ∈ c.map Prod.fst
    · simp only [hv, decide_true, ↓reduceIte, List.length_cons, hcount_c, List.length_map]
      rw [hfilter_eq, Nat.add_comm]
    · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte, hcount_c, Nat.zero_add,
        List.length_map]
      exact hfilter_eq

theorem mem_occIndices_iff {φ : CNF ℕ} {v i : ℕ} :
    i ∈ occIndices φ v ↔ i < φ.length ∧ v ∈ ((φ.getD i []).map Prod.fst) := by simp [occIndices]
theorem nodup_occIndices (φ : CNF ℕ) (v : ℕ) : (occIndices φ v).Nodup := List.nodup_range.filter _
private theorem mem_choiceGadget_iff {b : ℕ} {c : List ℕ} :
    c ∈ choiceGadget b ↔
      c = [b, b + 1, b + 2] ∨ c = [b + 3, b + 4, b + 5] ∨
        c = [b, b + 3, b + 4] ∨ c = [b + 1, b + 4, b + 5] ∨ c = [b + 2, b + 5, b + 3] := by
  simp [choiceGadget]
theorem choiceGadget_elem_range {b : ℕ} {c : List ℕ} (hc : c ∈ choiceGadget b)
    {u : ℕ} (hu : u ∈ c) : b ≤ u ∧ u < b + 6 := by
  rcases mem_choiceGadget_iff.mp hc with rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu <;>
    rcases hu with rfl | rfl | rfl <;> omega

private theorem toFinset_ne_of_mem_notMem {c₁ c₂ : List ℕ} {u : ℕ}
    (h1 : u ∈ c₁) (h2 : u ∉ c₂) : c₁.toFinset ≠ c₂.toFinset :=
  fun h => h2 (List.mem_toFinset.mp (h ▸ List.mem_toFinset.mpr h1))

private theorem choiceGadget_toFinset_nodup (b : ℕ) :
    ((choiceGadget b).map List.toFinset).Nodup := by
  simp only [choiceGadget, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨⟨toFinset_ne_of_mem_notMem (u := b) (by simp) (by simp),
    toFinset_ne_of_mem_notMem (u := b + 1) (by simp) (by simp),
    toFinset_ne_of_mem_notMem (u := b) (by simp) (by simp),
    toFinset_ne_of_mem_notMem (u := b) (by simp) (by simp)⟩,
    ⟨toFinset_ne_of_mem_notMem (u := b + 5) (by simp) (by simp),
    toFinset_ne_of_mem_notMem (u := b + 3) (by simp) (by simp),
    toFinset_ne_of_mem_notMem (u := b + 4) (by simp) (by simp)⟩,
    ⟨toFinset_ne_of_mem_notMem (u := b) (by simp) (by simp),
    toFinset_ne_of_mem_notMem (u := b) (by simp) (by simp)⟩,
    toFinset_ne_of_mem_notMem (u := b + 1) (by simp) (by simp)⟩

private theorem choiceGadget_isTriple (b : ℕ) :
    ∀ c ∈ choiceGadget b, c.length = 3 ∧ c.Nodup := fun c hc => by
  rcases mem_choiceGadget_iff.mp hc with rfl | rfl | rfl | rfl | rfl <;>
    (refine ⟨rfl, ?_⟩; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil]; grind)

private theorem choiceGadget_port_count (b r : ℕ) (hr : r < 3) :
    ((choiceGadget b).filter (fun c => decide (b + r ∈ c))).length = 2 := by
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> simp [choiceGadget]

private theorem choiceGadget_internal_count (b r : ℕ) (hr : r < 3) :
    ((choiceGadget b).filter (fun c => decide (b + 3 + r ∈ c))).length = 3 := by
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
  · simp [choiceGadget]
  · simp [choiceGadget, show b + 3 + 1 = b + 4 by omega]
  · simp [choiceGadget, show b + 3 + 2 = b + 5 by omega]

/-- In any exact cover of the internal elements `{b + 3, b + 4, b + 5}` (and some subset of the
ports `{b, b + 1, b + 2}`) using subsets of `choiceGadget b`, either all three ports are covered
by `choiceGadget b` or none of them are. -/
theorem choiceGadget_sync {b : ℕ} {D : Finset (List ℕ)} :
    let Dg := D.filter (· ∈ choiceGadget b)
    (∀ r < 3, (Dg.filter (b + r ∈ ·)).card ≤ 1) →
    (∀ r < 3, (Dg.filter (b + 3 + r ∈ ·)).card = 1) →
    ((∀ r < 3, (Dg.filter (b + r ∈ ·)).card = 1) ∨
      (∀ r < 3, (Dg.filter (b + r ∈ ·)).card = 0)) := by
  intro Dg hport hint
  have hsum : ∑ c ∈ Dg, c.length =
      ∑ r ∈ Finset.range 3, (Dg.filter (b + r ∈ ·)).card +
      ∑ r ∈ Finset.range 3, (Dg.filter (b + 3 + r ∈ ·)).card := by
    have hcard3 : ∀ (P : ℕ → Prop) [DecidablePred P], ((Finset.range 3).filter P).card =
        (if P 0 then 1 else 0) + (if P 1 then 1 else 0) + (if P 2 then 1 else 0) := fun P _ => by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_range_succ,
        Finset.sum_range_zero, Nat.zero_add]
    have hcard_c : ∀ c ∈ Dg, c.length =
        ((Finset.range 3).filter (fun r => b + r ∈ c)).card +
        ((Finset.range 3).filter (fun r => b + 3 + r ∈ c)).card := fun c hc => by
      rcases mem_choiceGadget_iff.mp (Finset.mem_filter.mp hc).2 with rfl | rfl | rfl | rfl | rfl
      all_goals
        rw [hcard3, hcard3]
        simp only [List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil, or_false]
        grind
    calc ∑ c ∈ Dg, c.length
        = ∑ c ∈ Dg, (((Finset.range 3).filter (fun r => b + r ∈ c)).card +
            ((Finset.range 3).filter (fun r => b + 3 + r ∈ c)).card) := Finset.sum_congr rfl hcard_c
      _ = _ := by
        rw [Finset.sum_add_distrib]; congr 1 <;>
          (simp only [Finset.card_eq_sum_ones, Finset.sum_filter]; rw [Finset.sum_comm])
  have hlen3 : ∑ c ∈ Dg, c.length = 3 * Dg.card := by
    rw [Finset.sum_congr rfl fun c hc => (choiceGadget_isTriple b c (Finset.mem_filter.mp hc).2).1,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hint3 : ∑ r ∈ Finset.range 3, (Dg.filter (b + 3 + r ∈ ·)).card = 3 := by
    rw [Finset.sum_congr rfl fun r hr => hint r (Finset.mem_range.mp hr)]; simp
  have hport_sum : ∑ r ∈ Finset.range 3, (Dg.filter (b + r ∈ ·)).card =
      (Dg.filter (b ∈ ·)).card + (Dg.filter (b + 1 ∈ ·)).card + (Dg.filter (b + 2 ∈ ·)).card := by
    simp [Finset.sum_range_succ]
  have h0le : (Dg.filter (b ∈ ·)).card ≤ 1 := by simpa using hport 0 (by omega)
  have h1le := hport 1 (by omega); have h2le := hport 2 (by omega)
  have hcases : ((Dg.filter (b ∈ ·)).card = 1 ∧ (Dg.filter (b + 1 ∈ ·)).card = 1 ∧
      (Dg.filter (b + 2 ∈ ·)).card = 1) ∨
      ((Dg.filter (b ∈ ·)).card = 0 ∧ (Dg.filter (b + 1 ∈ ·)).card = 0 ∧
      (Dg.filter (b + 2 ∈ ·)).card = 0) := by omega
  rcases hcases with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · left; intro r hr; rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · simpa using ha
    · exact hb
    · exact hc
  · right; intro r hr; rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · simpa using ha
    · exact hb
    · exact hc

theorem gadgetPrefix_mono (φ : CNF ℕ) (vs : List ℕ) {i j : ℕ} (hij : i ≤ j) :
    gadgetPrefix φ vs i ≤ gadgetPrefix φ vs j := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)

theorem gadgetPrefix_succ_le (φ : CNF ℕ) (vs : List ℕ) {k : ℕ} (hk : k < vs.length) :
    gadgetPrefix φ vs k + gadgetCount (occIndices φ (vs.getD k 0)).length ≤
      gadgetPrefix φ vs vs.length := by
  have : gadgetPrefix φ vs (k + 1) ≤ gadgetPrefix φ vs vs.length :=
    gadgetPrefix_mono φ vs hk
  simpa only [gadgetPrefix] using this

theorem varClauses_elem_lt {m base : ℕ} {occ : List ℕ}
    (hocc : ∀ i ∈ occ, i < m) {c : List ℕ} (hc : c ∈ varClauses m base occ)
    {u : ℕ} (hu : u ∈ c) : u < 3 * m ∨ (base ≤ u ∧ u < base + 6 * gadgetCount occ.length) := by
  unfold varClauses at hc; unfold gadgetCount
  split_ifs at hc with h1 h2 h3
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rw [h1]; simp only [↓reduceIte]
    have hi0 : occ.getD 0 0 < m := hocc _ (getD_mem_of_lt (by omega))
    rcases hc with ((rfl | rfl | rfl) | hcg) | hcg <;>
      first | (simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; omega)
            | (right; have := choiceGadget_elem_range hcg hu; omega)
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rw [h2]; simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    have hi0 := hocc _ (getD_mem_of_lt (i := 0) (d := 0) (by omega))
    have hi1 := hocc _ (getD_mem_of_lt (i := 1) (d := 0) (by omega))
    rcases hc with (rfl | rfl | rfl) | hcg <;>
      first | (simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; omega)
            | (right; have := choiceGadget_elem_range hcg hu; omega)
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rw [h3]; simp only [show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have hi0 := hocc _ (getD_mem_of_lt (i := 0) (d := 0) (by omega))
    have hi1 := hocc _ (getD_mem_of_lt (i := 1) (d := 0) (by omega))
    have hi2 := hocc _ (getD_mem_of_lt (i := 2) (d := 0) (by omega))
    rcases hc with (((rfl | rfl | rfl | rfl | rfl | rfl) | hcg) | hcg) | hcg <;>
      first | (simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; omega)
            | (right; have := choiceGadget_elem_range hcg hu; omega)
  · simp at hc

private theorem varClauses_isTriple {m base : ℕ} {occ : List ℕ}
    (hbase : 3 * m ≤ base) (hnd : occ.Nodup) (hocc : ∀ i ∈ occ, i < m)
    {c : List ℕ} (hc : c ∈ varClauses m base occ) : c.length = 3 ∧ c.Nodup := by
  have hne01 : 2 ≤ occ.length → occ.getD 0 0 ≠ occ.getD 1 0 := fun hlen heq => by
    have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩)
    simp only [List.getD_eq_getElem _ 0 (by omega : 0 < occ.length),
      List.getD_eq_getElem _ 0 (by omega : 1 < occ.length)] at heq
    have := this heq; simp at this
  unfold varClauses at hc; split_ifs at hc with h1 h2 h3
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    have hi0 := hocc _ (getD_mem_of_lt (i := 0) (d := 0) (by omega))
    rcases hc with ((rfl | rfl | rfl) | hcg) | hcg <;> first | exact choiceGadget_isTriple _ _ hcg |
      (refine ⟨rfl, ?_⟩; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil]; grind)
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    have hi0 := hocc _ (getD_mem_of_lt (i := 0) (d := 0) (by omega))
    have hi1 := hocc _ (getD_mem_of_lt (i := 1) (d := 0) (by omega)); have := hne01 (by omega)
    rcases hc with (rfl | rfl | rfl) | hcg <;> first | exact choiceGadget_isTriple _ _ hcg |
      (refine ⟨rfl, ?_⟩; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil]; grind)
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    have hi0 := hocc _ (getD_mem_of_lt (i := 0) (d := 0) (by omega))
    have hi1 := hocc _ (getD_mem_of_lt (i := 1) (d := 0) (by omega))
    have hi2 := hocc _ (getD_mem_of_lt (i := 2) (d := 0) (by omega)); have := hne01 (by omega)
    rcases hc with (((rfl | rfl | rfl | rfl | rfl | rfl) | hcg) | hcg) | hcg <;> first
      | exact choiceGadget_isTriple _ _ hcg
      | (refine ⟨rfl, ?_⟩; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil]; grind)
  · simp at hc

private theorem list_toFinset_disj_of_lt {L₁ L₂ : List (List ℕ)} {k : ℕ}
    (h1 : ∀ c ∈ L₁, ∃ u ∈ c, u < k) (h2 : ∀ c ∈ L₂, ∀ u ∈ c, k ≤ u) :
    ∀ s ∈ L₁.map List.toFinset, ∀ s' ∈ L₂.map List.toFinset, s ≠ s' := by
  intro s hs s' hs' heq
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs; obtain ⟨c', hc', hce⟩ := List.mem_map.mp hs'
  obtain ⟨u, hu, hlt⟩ := h1 c hc
  exact absurd hlt (not_lt.mpr (h2 c' hc' u (List.mem_toFinset.mp
    ((heq.trans hce.symm) ▸ List.mem_toFinset.mpr hu))))

private theorem varClauses_toFinset_nodup {m base : ℕ} {occ : List ℕ}
    (hbase : 3 * m ≤ base) (hocc : ∀ i ∈ occ, i < m) :
    ((varClauses m base occ).map List.toFinset).Nodup := by
  have hCG (a b : ℕ) (hab : a + 6 ≤ b) :=
    list_toFinset_disj_of_lt (L₁ := choiceGadget a) (L₂ := choiceGadget b) (k := b)
      (fun c hc => by rcases mem_choiceGadget_iff.mp hc with rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨_, List.mem_cons_self, by omega⟩)
      (fun _ hc _ hu => (choiceGadget_elem_range hc hu).1)
  have hV_CG {V : List (List ℕ)} {b : ℕ} (hb : 3 * m ≤ b) (hV : ∀ c ∈ V, ∃ u ∈ c, u < 3 * m) :=
    list_toFinset_disj_of_lt (L₁ := V) (L₂ := choiceGadget b) (k := 3 * m) hV
      (fun _ hc _ hu => le_trans hb (choiceGadget_elem_range hc hu).1)
  unfold varClauses; split_ifs with h1 h2 h3
  · have hi0 := hocc _ (getD_mem_of_lt (i := 0) (d := 0) (by omega))
    have hV : ∀ c ∈ [[3 * occ.getD 0 0, base, base + 6],
        [3 * occ.getD 0 0 + 1, base + 1, base + 7],
        [3 * occ.getD 0 0 + 2, base + 2, base + 8]], ∃ u ∈ c, u < 3 * m := fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> exact ⟨_, List.mem_cons_self, by omega⟩
    simp only [List.map_append]; rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨?_, choiceGadget_toFinset_nodup _, hV_CG hbase hV⟩,
      choiceGadget_toFinset_nodup _, fun s hs s' hs' => ?_⟩
    · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨toFinset_ne_of_mem_notMem (u := base) (by simp)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega),
        toFinset_ne_of_mem_notMem (u := base) (by simp)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)⟩,
        toFinset_ne_of_mem_notMem (u := base + 1) (by simp)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)⟩
    · exact (List.mem_append.mp hs).elim (fun hv => hV_CG (by omega) hV s hv s' hs')
        (fun hcg => hCG _ _ (by omega) s hcg s' hs')
  · have hi0 := hocc _ (getD_mem_of_lt (i := 0) (d := 0) (by omega))
    have hi1 := hocc _ (getD_mem_of_lt (i := 1) (d := 0) (by omega))
    have hV : ∀ c ∈ [[3 * occ.getD 0 0, 3 * occ.getD 1 0, base],
        [3 * occ.getD 0 0 + 1, 3 * occ.getD 1 0 + 1, base + 1],
        [3 * occ.getD 0 0 + 2, 3 * occ.getD 1 0 + 2, base + 2]],
        ∃ u ∈ c, u < 3 * m := fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> exact ⟨_, List.mem_cons_self, by omega⟩
    simp only [List.map_append]; rw [List.nodup_append]
    refine ⟨?_, choiceGadget_toFinset_nodup _, hV_CG hbase hV⟩
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨toFinset_ne_of_mem_notMem (u := base) (by simp)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega),
      toFinset_ne_of_mem_notMem (u := base) (by simp)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)⟩,
      toFinset_ne_of_mem_notMem (u := base + 1) (by simp)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)⟩
  · have hi0 := hocc _ (getD_mem_of_lt (i := 0) (d := 0) (by omega))
    have hi1 := hocc _ (getD_mem_of_lt (i := 1) (d := 0) (by omega))
    have hi2 := hocc _ (getD_mem_of_lt (i := 2) (d := 0) (by omega))
    have hV : ∀ c ∈ [[3 * occ.getD 0 0, 3 * occ.getD 1 0, base],
        [3 * occ.getD 2 0, base + 1, base + 2],
        [3 * occ.getD 0 0 + 1, 3 * occ.getD 1 0 + 1, base + 6],
        [3 * occ.getD 2 0 + 1, base + 7, base + 8],
        [3 * occ.getD 0 0 + 2, 3 * occ.getD 1 0 + 2, base + 12],
        [3 * occ.getD 2 0 + 2, base + 13, base + 14]], ∃ u ∈ c, u < 3 * m := fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, List.mem_cons_self, by omega⟩
    simp only [List.map_append]; rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨?_, choiceGadget_toFinset_nodup _, hV_CG hbase hV⟩,
      choiceGadget_toFinset_nodup _, fun s hs s' hs' => (List.mem_append.mp hs).elim
        (fun hv => hV_CG (by omega) hV s hv s' hs') (fun hcg => hCG _ _ (by omega) s hcg s' hs')⟩,
      choiceGadget_toFinset_nodup _, fun s hs s' hs' => (List.mem_append.mp hs).elim
        (fun h12 => (List.mem_append.mp h12).elim (fun hv => hV_CG (by omega) hV s hv s' hs')
          (fun hcg1 => hCG _ _ (by omega) s hcg1 s' hs'))
        (fun hcg2 => hCG _ _ (by omega) s hcg2 s' hs')⟩
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      · refine toFinset_ne_of_mem_notMem
          (by simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inl rfl))) ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  · exact List.nodup_nil

private theorem filter_mem_length_eq_sum (a : ℕ) (L : List (List ℕ)) :
    (L.filter (fun c => decide (a ∈ c))).length =
      (L.map (fun c => if a ∈ c then 1 else 0)).sum := by
  induction L with
  | nil => simp
  | cons c cs ih => by_cases h : a ∈ c <;> simp [h, ih, Nat.add_comm]

theorem varClauses_clause_count {m base : ℕ} {occ : List ℕ}
    (hbase : 3 * m ≤ base) (hnd : occ.Nodup) (hocc : ∀ i ∈ occ, i < m)
    (h1 : 1 ≤ occ.length) (h3 : occ.length ≤ 3) {i r : ℕ} (hi : i < m) (hr : r < 3) :
    ((varClauses m base occ).filter (fun c => decide (3 * i + r ∈ c))).length =
      if i ∈ occ then 1 else 0 := by
  have hmem_cg : ∀ b, 3 * m ≤ b →
      ((choiceGadget b).filter (fun c => decide (3 * i + r ∈ c))).length = 0 := by
    intro b hb
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro c hc; simp only [decide_eq_true_eq]; intro hmem
    have := (choiceGadget_elem_range hc hmem).1; omega
  unfold varClauses
  have hlen : occ.length = 1 ∨ occ.length = 2 ∨ occ.length = 3 := by omega
  have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hlen with hl | hl | hl
  · have hget0 : occ = [occ.getD 0 0] := by rcases occ with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp_all
    have hi0 : occ.getD 0 0 < m := by rw [hget0] at hocc; exact hocc _ (by simp)
    simp only [hl, ↓reduceIte, List.filter_append, List.length_append,
      hmem_cg base hbase, hmem_cg (base + 6) (by omega), Nat.add_zero]
    have hmem_iff : i ∈ occ ↔ i = occ.getD 0 0 := by nth_rw 1 [hget0]; exact List.mem_singleton
    rw [filter_mem_length_eq_sum]; simp only [hmem_iff, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.mem_cons, List.not_mem_nil, or_false]
    rcases hr3 with rfl | rfl | rfl <;> grind
  · have hget : occ = [occ.getD 0 0, occ.getD 1 0] := by
      rcases occ with _ | ⟨a, _ | ⟨b, _ | ⟨d, t⟩⟩⟩ <;> simp_all
    have hi0 : occ.getD 0 0 < m := by rw [hget] at hocc; exact hocc _ (by simp)
    have hi1 : occ.getD 1 0 < m := by rw [hget] at hocc; exact hocc _ (by simp)
    have hne : occ.getD 0 0 ≠ occ.getD 1 0 := by rw [hget] at hnd; simpa using hnd
    simp only [hl, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, List.filter_append, List.length_append,
      hmem_cg base hbase, Nat.add_zero]
    have hmem_iff : i ∈ occ ↔ i = occ.getD 0 0 ∨ i = occ.getD 1 0 := by nth_rw 1 [hget]; simp
    rw [filter_mem_length_eq_sum]; simp only [hmem_iff, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.mem_cons, List.not_mem_nil, or_false]
    rcases hr3 with rfl | rfl | rfl <;> grind
  · have hget : occ = [occ.getD 0 0, occ.getD 1 0, occ.getD 2 0] := by
      rcases occ with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩ <;> simp_all
    have hi0 : occ.getD 0 0 < m := by rw [hget] at hocc; exact hocc _ (by simp)
    have hi1 : occ.getD 1 0 < m := by rw [hget] at hocc; exact hocc _ (by simp)
    have hi2 : occ.getD 2 0 < m := by rw [hget] at hocc; exact hocc _ (by simp)
    rw [hget] at hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have hne01 : occ.getD 0 0 ≠ occ.getD 1 0 := hnd.1.1
    have hne02 : occ.getD 0 0 ≠ occ.getD 2 0 := hnd.1.2
    have hne12 : occ.getD 1 0 ≠ occ.getD 2 0 := hnd.2.1
    simp only [hl, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte,
      List.filter_append, List.length_append, hmem_cg base hbase, hmem_cg (base + 6) (by omega),
      hmem_cg (base + 12) (by omega), Nat.add_zero]
    set i0 := occ.getD 0 0; set i1 := occ.getD 1 0; set i2 := occ.getD 2 0
    have hmem_iff : i ∈ occ ↔ i = i0 ∨ i = i1 ∨ i = i2 := by nth_rw 1 [hget]; simp [i0, i1, i2]
    rw [filter_mem_length_eq_sum]; simp only [hmem_iff, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.mem_cons, List.not_mem_nil, or_false]
    have h3i : 3 * i + 2 < base := by omega
    rcases hr3 with rfl | rfl | rfl <;>
      (by_cases h0 : i = i0 <;> by_cases h1 : i = i1 <;> by_cases h2 : i = i2 <;> grind)

theorem varClauses_dummy_count {m base : ℕ} {occ : List ℕ}
    (hbase : 3 * m ≤ base) (hocc : ∀ i ∈ occ, i < m)
    (h1 : 1 ≤ occ.length) (h3 : occ.length ≤ 3) {u : ℕ}
    (hu_lo : base ≤ u) (hu_hi : u < base + 6 * gadgetCount occ.length) :
    ((varClauses m base occ).filter (fun c => decide (u ∈ c))).length = 3 := by
  have hcount_iff := filter_mem_length_eq_sum
  have hmem_cg_zero : ∀ b, (u < b ∨ b + 6 ≤ u) →
      ((choiceGadget b).filter (fun c => decide (u ∈ c))).length = 0 := by
    intro b hb
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro c hc; simp only [decide_eq_true_eq]; intro hmem
    have := choiceGadget_elem_range hc hmem; omega
  have hcg_hit : ∀ b, b ≤ u → u < b + 6 →
      ((choiceGadget b).filter (fun c => decide (u ∈ c))).length =
        if u < b + 3 then 2 else 3 := by
    intro b hlo hhi
    by_cases hlt : u < b + 3
    · simp only [hlt, ↓reduceIte]
      have := choiceGadget_port_count b (u - b) (by omega)
      simpa [show b + (u - b) = u by omega] using this
    · simp only [hlt, ↓reduceIte]
      have := choiceGadget_internal_count b (u - (b + 3)) (by omega)
      simpa [show b + 3 + (u - (b + 3)) = u by omega] using this
  unfold varClauses
  unfold gadgetCount at hu_hi
  have hlen : occ.length = 1 ∨ occ.length = 2 ∨ occ.length = 3 := by omega
  rcases hlen with hl | hl | hl
  · have hi0 : occ.getD 0 0 < m := hocc _ (getD_mem_of_lt (by omega))
    simp only [hl, ↓reduceIte, List.filter_append, List.length_append] at hu_hi ⊢
    by_cases hlt6 : u < base + 6
    · rw [hmem_cg_zero (base + 6) (Or.inl (by omega)), hcg_hit base hu_lo hlt6]
      have : u = base ∨ u = base + 1 ∨ u = base + 2 ∨ base + 3 ≤ u := by omega
      rcases this with rfl | rfl | rfl | hge <;>
        (rw [hcount_iff]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          List.mem_cons, List.not_mem_nil, or_false]; grind)
    · rw [hmem_cg_zero base (Or.inr (by omega)),
        hcg_hit (base + 6) (by omega) (by omega)]
      have : u = base + 6 ∨ u = base + 7 ∨ u = base + 8 ∨ base + 9 ≤ u := by omega
      rcases this with rfl | rfl | rfl | hge <;>
        (rw [hcount_iff]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          List.mem_cons, List.not_mem_nil, or_false]; grind)
  · have hi0 : occ.getD 0 0 < m := hocc _ (getD_mem_of_lt (by omega))
    have hi1 : occ.getD 1 0 < m := hocc _ (getD_mem_of_lt (by omega))
    simp only [hl, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, List.filter_append,
      List.length_append] at hu_hi ⊢
    rw [hcg_hit base hu_lo (by omega)]
    have : u = base ∨ u = base + 1 ∨ u = base + 2 ∨ base + 3 ≤ u := by omega
    rcases this with rfl | rfl | rfl | hge <;>
      (rw [hcount_iff]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.mem_cons, List.not_mem_nil, or_false]; grind)
  · have hi0 : occ.getD 0 0 < m := hocc _ (getD_mem_of_lt (by omega))
    have hi1 : occ.getD 1 0 < m := hocc _ (getD_mem_of_lt (by omega))
    have hi2 : occ.getD 2 0 < m := hocc _ (getD_mem_of_lt (by omega))
    simp only [hl, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte,
      List.filter_append, List.length_append] at hu_hi ⊢
    by_cases hlt6 : u < base + 6
    · rw [hmem_cg_zero (base + 6) (Or.inl (by omega)),
        hmem_cg_zero (base + 12) (Or.inl (by omega)), hcg_hit base hu_lo hlt6]
      have : u = base ∨ u = base + 1 ∨ u = base + 2 ∨ base + 3 ≤ u := by omega
      rcases this with rfl | rfl | rfl | hge <;>
        (rw [hcount_iff]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          List.mem_cons, List.not_mem_nil, or_false]; grind)
    · by_cases hlt12 : u < base + 12
      · rw [hmem_cg_zero base (Or.inr (by omega)),
          hmem_cg_zero (base + 12) (Or.inl (by omega)), hcg_hit (base + 6) (by omega) hlt12]
        have : u = base + 6 ∨ u = base + 7 ∨ u = base + 8 ∨ base + 9 ≤ u := by omega
        rcases this with rfl | rfl | rfl | hge <;>
          (rw [hcount_iff]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            List.mem_cons, List.not_mem_nil, or_false]; grind)
      · rw [hmem_cg_zero base (Or.inr (by omega)),
          hmem_cg_zero (base + 6) (Or.inr (by omega)), hcg_hit (base + 12) (by omega) (by omega)]
        have : u = base + 12 ∨ u = base + 13 ∨ u = base + 14 ∨ base + 15 ≤ u := by omega
        rcases this with rfl | rfl | rfl | hge <;>
          (rw [hcount_iff]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            List.mem_cons, List.not_mem_nil, or_false]; grind)

private theorem sum_length_flatMap_range {α : Type*} (n : ℕ) (f : ℕ → List α) :
    ((List.range n).flatMap f).length = ((List.range n).map (fun k => (f k).length)).sum :=
  List.length_flatMap

private theorem mem_eraseDupsBy_eq {l : List ℕ} {x : ℕ} :
    x ∈ l.eraseDupsBy (fun a b => decide (a = b)) ↔ x ∈ l := by
  have hloop : ∀ (xs acc : List ℕ),
      x ∈ List.eraseDupsBy.loop (fun a b => decide (a = b)) xs acc ↔ x ∈ xs ∨ x ∈ acc := by
    intro xs; induction xs with
    | nil => intro acc; simp [List.eraseDupsBy.loop]
    | cons a xs ih =>
      intro acc; simp only [List.eraseDupsBy.loop]
      cases h : acc.any fun b => decide (a = b)
      · rw [ih]; simp only [List.mem_cons]; tauto
      · simp only [List.any_eq_true, decide_eq_true_eq] at h
        obtain ⟨b, hb, rfl⟩ := h; rw [ih]; simp only [List.mem_cons]
        exact ⟨fun hm => hm.elim (Or.inl ∘ Or.inr) Or.inr,
          fun hm => hm.elim (fun h => h.elim (fun h => Or.inr (h ▸ hb)) Or.inl) Or.inr⟩
  simpa [List.eraseDupsBy] using hloop l []

private theorem nodup_eraseDupsBy_eq (l : List ℕ) :
    (l.eraseDupsBy (fun a b => decide (a = b))).Nodup := by
  have hloop : ∀ (xs acc : List ℕ), acc.Nodup →
      (List.eraseDupsBy.loop (fun a b => decide (a = b)) xs acc).Nodup := by
    intro xs; induction xs with
    | nil => intro acc h; simpa [List.eraseDupsBy.loop] using h
    | cons a xs ih =>
      intro acc h; simp only [List.eraseDupsBy.loop]
      cases ha : acc.any fun b => decide (a = b)
      · refine ih (a :: acc) (List.nodup_cons.mpr ⟨fun hmem => ?_, h⟩)
        have : (acc.any fun b => decide (a = b)) = true :=
          List.any_eq_true.mpr ⟨a, hmem, decide_eq_true rfl⟩
        rw [ha] at this; cases this
      · exact ih acc h
  exact hloop l [] List.nodup_nil

theorem reduce_isWellFormed {φ : CNF ℕ}
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true) (hne : φ.isEmpty = false) :
    (reduce φ).IsWellFormed := by
  have ⟨hexact, hpos, hcnt⟩ := (PositiveOneInExactThreeSATThree.syntaxCheck_iff φ).mp hs
  set vs := distinctVars φ with hvs_def
  set m := φ.length with hm_def
  set G := gadgetPrefix φ vs vs.length with hG_def
  have hm_pos : 1 ≤ m := by
    cases h : φ with
    | nil => simp [h] at hne
    | cons _ _ => simp [hm_def, h]
  have hvs_mem : ∀ k < vs.length, vs.getD k 0 ∈ φ.vars := fun k hk => by
    have : vs.getD k 0 ∈ vs := by simp [List.getD_eq_getElem?_getD, hk]
    exact mem_eraseDupsBy_eq.mp this
  have hocc_bounds : ∀ k < vs.length,
      1 ≤ (occIndices φ (vs.getD k 0)).length ∧ (occIndices φ (vs.getD k 0)).length ≤ 3 := by
    intro k hk
    rw [count_occIndices_eq φ _ (fun c hc => (hexact c hc).2)]
    exact ⟨Nat.succ_le_of_lt (List.count_pos_iff.mpr (hvs_mem k hk)), hcnt _⟩
  have hocc_lt : ∀ k, ∀ i ∈ occIndices φ (vs.getD k 0), i < m := fun k i hi =>
    (mem_occIndices_iff.mp hi).1
  have hred : reduce φ = ⟨m + 2 * G, (List.range vs.length).flatMap fun k =>
      varClauses m (3 * m + 6 * gadgetPrefix φ vs k) (occIndices φ (vs.getD k 0))⟩ := by
    simp [reduce, hs, hne, hvs_def, hm_def, hG_def]
  rw [hred]
  have hbase_lt : ∀ k < vs.length,
      3 * m + 6 * gadgetPrefix φ vs k + 6 * gadgetCount (occIndices φ (vs.getD k 0)).length ≤
        3 * (m + 2 * G) := by
    intro k hk
    have := gadgetPrefix_succ_le φ vs hk
    omega
  refine ⟨by dsimp only; omega, ?_, ?_, ?_, ?_⟩
  · -- Length = 3 * (m + 2 * G)
    dsimp only
    rw [List.length_flatMap]
    have hsum_occ :
        ((List.range vs.length).map fun k => (occIndices φ (vs.getD k 0)).length).sum = 3 * m := by
      have hcount_sum :
          ((List.range vs.length).map fun k => φ.vars.count (vs.getD k 0)).sum =
            φ.vars.length := by
        have hmap : (List.range vs.length).map (fun k => φ.vars.count (vs.getD k 0)) =
            vs.map (fun v => φ.vars.count v) := by
          conv_rhs => rw [← map_getD_range vs 0, List.map_map]
          rfl
        rw [hmap]
        have hperm : ∀ (l : List ℕ),
            ((l.eraseDupsBy (fun a b => decide (a = b))).map (fun v => l.count v)).sum =
              l.length := by
          intro l
          have h1 : ∀ (s : List ℕ), s.Nodup → (∀ v ∈ l, v ∈ s) →
              (s.map (fun v => l.count v)).sum = l.length := by
            intro s hnd hs_mem
            induction l with
            | nil => simp
            | cons a t ih =>
              have ha : a ∈ s := hs_mem a (List.mem_cons_self ..)
              have ht : ∀ v ∈ t, v ∈ s := fun v hv => hs_mem v (List.mem_cons_of_mem _ hv)
              simp only [List.length_cons, List.count_cons]
              rw [← ih ht]
              have hsum_add : (s.map fun v => t.count v + (if a == v then 1 else 0)).sum =
                  (s.map fun v => t.count v).sum +
                    (s.map fun v => if a == v then 1 else 0).sum := by
                clear ih ht hs_mem hnd ha
                induction s with
                | nil => simp
                | cons x xs ihs => simp only [List.map_cons, List.sum_cons, ihs]; omega
              rw [hsum_add]
              have h1s : (s.map fun v => if a == v then 1 else 0).sum = 1 := by
                clear ih ht hs_mem hsum_add
                induction s with
                | nil => simp at ha
                | cons x xs ihs =>
                  rw [List.nodup_cons] at hnd
                  simp only [List.mem_cons] at ha
                  rcases ha with rfl | hxa
                  · have h0 : (xs.map fun v => if a == v then 1 else 0).sum = 0 :=
                      List.sum_eq_zero fun y hy => by
                        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
                        simp [show a ≠ v from fun h => hnd.1 (h ▸ hv)]
                    simp only [List.map_cons, List.sum_cons, beq_self_eq_true, ↓reduceIte, h0]
                  · have hne_xa : a ≠ x := fun h => hnd.1 (h ▸ hxa)
                    simp only [List.map_cons, List.sum_cons, beq_false_of_ne hne_xa,
                      Bool.false_eq_true, ↓reduceIte, ihs hnd.2 hxa, Nat.zero_add]
              omega
          exact h1 _ (nodup_eraseDupsBy_eq l) (fun v hv => mem_eraseDupsBy_eq.mpr hv)
        exact hperm φ.vars
      have hlen_vars : φ.vars.length = 3 * m := by
        simp only [CNF.vars, List.length_map, List.length_flatten]
        have hmap3 : φ.map List.length = φ.map (fun _ => 3) :=
          List.map_congr_left fun c hc => (hexact c hc).1
        rw [hmap3]
        have hsum3 : ∀ l : List (Clause ℕ), (l.map fun _ => 3).sum = 3 * l.length := by
          intro l; induction l with
          | nil => simp
          | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
        exact hsum3 φ
      rw [← hlen_vars, ← hcount_sum]
      refine congrArg List.sum (List.map_congr_left fun k hk => ?_)
      exact count_occIndices_eq φ _ (fun c hc => (hexact c hc).2)
    have hmain : ∀ n ≤ vs.length,
        ((List.range n).map fun k =>
          (varClauses m (3 * m + 6 * gadgetPrefix φ vs k)
            (occIndices φ (vs.getD k 0))).length).sum =
        ((List.range n).map fun k => (occIndices φ (vs.getD k 0)).length).sum +
          6 * gadgetPrefix φ vs n := by
      intro n hn
      induction n with
      | zero => simp [gadgetPrefix]
      | succ k ih =>
        have hk : k < vs.length := by omega
        have hb := hocc_bounds k hk
        simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, gadgetPrefix]
        have hvc := length_varClauses m (3 * m + 6 * gadgetPrefix φ vs k)
          (occIndices φ (vs.getD k 0)) hb.1 hb.2
        have hgc := gadgetCount_eq (occIndices φ (vs.getD k 0)).length hb.1 hb.2
        have ih' := ih (by omega)
        split_ifs at hvc hgc <;> omega
    have hfull := hmain vs.length le_rfl
    rw [hsum_occ] at hfull
    omega
  · -- Nodup of clause subsets
    dsimp only
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun k _ => varClauses_toFinset_nodup (by omega) (hocc_lt k), ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_range]
    intro s hs1 hs2
    obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hs1
    obtain ⟨c2, hc2, hce⟩ := List.mem_map.mp hs2
    have hdisj : ∀ a b, a < b → b < vs.length →
        ∀ c₁ ∈ varClauses m (3 * m + 6 * gadgetPrefix φ vs a) (occIndices φ (vs.getD a 0)),
        ∀ c₂ ∈ varClauses m (3 * m + 6 * gadgetPrefix φ vs b) (occIndices φ (vs.getD b 0)),
        c₁.toFinset ≠ c₂.toFinset := by
      intro a b hab _ c₁ hca c₂ hcb hset
      have hba : 3 * m + 6 * gadgetPrefix φ vs a +
          6 * gadgetCount (occIndices φ (vs.getD a 0)).length ≤
          3 * m + 6 * gadgetPrefix φ vs b := by
        have := gadgetPrefix_mono φ vs hab; simp only [gadgetPrefix] at this; omega
      have hhas_dummy : ∃ u ∈ c₁, 3 * m + 6 * gadgetPrefix φ vs a ≤ u ∧
          u < 3 * m + 6 * gadgetPrefix φ vs a +
            6 * gadgetCount (occIndices φ (vs.getD a 0)).length := by
        set ba := 3 * m + 6 * gadgetPrefix φ vs a
        have hcg_d : ∀ off c', c' ∈ choiceGadget (ba + off) →
            ∃ u ∈ c', ba + off ≤ u ∧ u < ba + off + 6 := fun off c' hcg => by
          rcases mem_choiceGadget_iff.mp hcg with rfl | rfl | rfl | rfl | rfl <;>
            exact ⟨_, List.mem_cons_self, by omega, by omega⟩
        unfold varClauses at hca; unfold gadgetCount
        split_ifs at hca with h1 h2 h3
        · rw [h1]; simp only [↓reduceIte]
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hca
          rcases hca with ((rfl | rfl | rfl) | hcg) | hcg
          · exact ⟨ba, by simp, by omega, by omega⟩
          · exact ⟨ba + 1, by simp, by omega, by omega⟩
          · exact ⟨ba + 2, by simp, by omega, by omega⟩
          · obtain ⟨u, hu, _, _⟩ := hcg_d 0 _ (by simpa using hcg)
            exact ⟨u, hu, by omega, by omega⟩
          · obtain ⟨u, hu, _, _⟩ := hcg_d 6 _ hcg; exact ⟨u, hu, by omega, by omega⟩
        · rw [h2]; simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hca
          rcases hca with (rfl | rfl | rfl) | hcg
          · exact ⟨ba, by simp, by omega, by omega⟩
          · exact ⟨ba + 1, by simp, by omega, by omega⟩
          · exact ⟨ba + 2, by simp, by omega, by omega⟩
          · obtain ⟨u, hu, _, _⟩ := hcg_d 0 _ (by simpa using hcg)
            exact ⟨u, hu, by omega, by omega⟩
        · rw [h3]; simp only [show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hca
          rcases hca with (((rfl | rfl | rfl | rfl | rfl | rfl) | hcg) | hcg) | hcg
          · exact ⟨ba, by simp, by omega, by omega⟩
          · exact ⟨ba + 1, by simp, by omega, by omega⟩
          · exact ⟨ba + 6, by simp, by omega, by omega⟩
          · exact ⟨ba + 7, by simp, by omega, by omega⟩
          · exact ⟨ba + 12, by simp, by omega, by omega⟩
          · exact ⟨ba + 13, by simp, by omega, by omega⟩
          · obtain ⟨u, hu, _, _⟩ := hcg_d 0 _ (by simpa using hcg)
            exact ⟨u, hu, by omega, by omega⟩
          · obtain ⟨u, hu, _, _⟩ := hcg_d 6 _ hcg; exact ⟨u, hu, by omega, by omega⟩
          · obtain ⟨u, hu, _, _⟩ := hcg_d 12 _ hcg; exact ⟨u, hu, by omega, by omega⟩
        · simp at hca
      obtain ⟨u, huc₁, hlo, hhi⟩ := hhas_dummy
      have huc₂ : u ∈ c₂ := List.mem_toFinset.mp (hset ▸ List.mem_toFinset.mpr huc₁)
      rcases varClauses_elem_lt (hocc_lt b) hcb huc₂ with hlt | ⟨hlo2, _⟩ <;> omega
    exact hdisj i j hij (by simpa using hj) c1 hc1 c2 hc2 hce.symm
  · dsimp only; intro c hc; obtain ⟨k, hk, hck⟩ := List.mem_flatMap.mp hc
    rw [List.mem_range] at hk
    have htri := varClauses_isTriple (by omega) (nodup_occIndices φ _) (hocc_lt k) hck
    refine ⟨htri.1, htri.2, fun u hu => ?_⟩
    rcases varClauses_elem_lt (hocc_lt k) hck hu with hlt | ⟨_, hhi⟩
    · omega
    · exact lt_of_lt_of_le hhi (hbase_lt k hk)
  · dsimp only; intro u hu
    have hflat_filter : ∀ (L : List ℕ) (f : ℕ → List (List ℕ)),
        ((L.flatMap f).filter (fun c => decide (u ∈ c))).length =
          (L.map fun k => ((f k).filter (fun c => decide (u ∈ c))).length).sum := fun L f => by
      induction L with | nil => simp | cons a t ih => simp [List.filter_append, ih]
    rw [hflat_filter]
    by_cases hum : u < 3 * m
    · set i := u / 3; set r := u % 3
      have hi : i < m := by omega
      have hr : r < 3 := by omega
      have hu_eq : u = 3 * i + r := by omega
      rw [hu_eq]
      have hmap_eq : ((List.range vs.length).map fun k =>
            ((varClauses m (3 * m + 6 * gadgetPrefix φ vs k)
              (occIndices φ (vs.getD k 0))).filter (fun c => decide (3 * i + r ∈ c))).length) =
          (List.range vs.length).map fun k =>
            if i ∈ occIndices φ (vs.getD k 0) then 1 else 0 :=
        List.map_congr_left fun k hk => by
          rw [List.mem_range] at hk
          exact varClauses_clause_count (by omega) (nodup_occIndices φ _) (hocc_lt k)
            (hocc_bounds k hk).1 (hocc_bounds k hk).2 hi hr
      rw [hmap_eq]
      have hci : φ.getD i [] ∈ φ := getD_mem_of_lt hi
      have hlen_ci : ((φ.getD i []).map Prod.fst).length = 3 := by
        rw [List.length_map]; exact (hexact _ hci).1
      have hnd_ci : ((φ.getD i []).map Prod.fst).Nodup := (hexact _ hci).2
      have hsub_ci : ∀ v ∈ (φ.getD i []).map Prod.fst, v ∈ vs := fun v hv => by
        rw [hvs_def, distinctVars, mem_eraseDupsBy_eq]
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
        exact List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨_, hci, hl⟩, rfl⟩
      have hsum_vs : ∀ (s : List ℕ), s.Nodup → (∀ v ∈ (φ.getD i []).map Prod.fst, v ∈ s) →
          ((List.range s.length).map fun k =>
            if s.getD k 0 ∈ (φ.getD i []).map Prod.fst then 1 else 0).sum = 3 := by
        intro s hnds hs_sub; set tgt := (φ.getD i []).map Prod.fst
        have hmap2 : ((List.range s.length).map fun k => if s.getD k 0 ∈ tgt then 1 else 0) =
            s.map fun v => if v ∈ tgt then 1 else 0 := by
          conv_rhs => rw [← map_getD_range s 0, List.map_map]
          rfl
        rw [hmap2]
        have hfilt : (s.map fun v => if v ∈ tgt then 1 else 0).sum =
            (s.filter (fun v => decide (v ∈ tgt))).length := by
          clear hnds hs_sub hmap2; induction s with
          | nil => simp | cons x xs ih => by_cases hx : x ∈ tgt <;> simp [hx, ih, Nat.add_comm]
        rw [hfilt]
        have hset : (s.filter (fun v => decide (v ∈ tgt))).toFinset = tgt.toFinset := by
          ext v; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
            and_iff_right_iff_imp]; exact hs_sub v
        have h1 := List.toFinset_card_of_nodup (hnds.filter fun v => decide (v ∈ tgt))
        have h2 := List.toFinset_card_of_nodup hnd_ci
        rw [← h1, hset, h2, hlen_ci]
      have hmap_occ : ((List.range vs.length).map fun k =>
            if i ∈ occIndices φ (vs.getD k 0) then 1 else 0) =
          ((List.range vs.length).map fun k =>
            if vs.getD k 0 ∈ (φ.getD i []).map Prod.fst then 1 else 0) :=
        List.map_congr_left fun k _ => if_congr
          ⟨fun hm => (mem_occIndices_iff.mp hm).2, fun hm => mem_occIndices_iff.mpr ⟨hi, hm⟩⟩
          rfl rfl
      rw [hmap_occ]; exact hsum_vs vs (nodup_eraseDupsBy_eq _) hsub_ci
    · have hexists_k : ∃ k < vs.length, 3 * m + 6 * gadgetPrefix φ vs k ≤ u ∧
          u < 3 * m + 6 * gadgetPrefix φ vs (k + 1) := by
        have hfind : ∀ n ≤ vs.length, 3 * m ≤ u → u < 3 * m + 6 * gadgetPrefix φ vs n →
            ∃ k < n, 3 * m + 6 * gadgetPrefix φ vs k ≤ u ∧
              u < 3 * m + 6 * gadgetPrefix φ vs (k + 1) := fun n => by
          induction n with
          | zero => intro _ _ hhi; simp [gadgetPrefix] at hhi; omega
          | succ n' ih =>
            intro hn' hlo hhi
            by_cases hlt : u < 3 * m + 6 * gadgetPrefix φ vs n'
            · obtain ⟨k, hk, h1, h2⟩ := ih (by omega) hlo hlt; exact ⟨k, by omega, h1, h2⟩
            · exact ⟨n', Nat.lt_succ_self _, by omega, hhi⟩
        exact hfind vs.length le_rfl (by omega) (by omega)
      obtain ⟨k₀, hk₀, hlo₀, hhi₀⟩ := hexists_k
      have honly : ∀ k < vs.length, k ≠ k₀ →
          ((varClauses m (3 * m + 6 * gadgetPrefix φ vs k)
            (occIndices φ (vs.getD k 0))).filter (fun c => decide (u ∈ c))).length = 0 := by
        intro k hk hne; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro c hc; simp only [decide_eq_true_eq]; intro huc
        rcases varClauses_elem_lt (hocc_lt k) hc huc with hlt | ⟨hlo, hhi⟩
        · omega
        · by_cases hlt_k : k < k₀
          · have := gadgetPrefix_mono φ vs (show k + 1 ≤ k₀ by omega)
            simp only [gadgetPrefix] at this; omega
          · have := gadgetPrefix_mono φ vs (show k₀ + 1 ≤ k by omega); omega
      have hsum_single : ∀ (n : ℕ) (f : ℕ → ℕ), k₀ < n → (∀ k < n, k ≠ k₀ → f k = 0) →
          ((List.range n).map f).sum = f k₀ := fun n f hk0 hz => by
        induction n with
        | zero => omega
        | succ n' ih =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton]
          by_cases heq : k₀ = n'
          · subst heq
            have h0 : ((List.range k₀).map f).sum = 0 := List.sum_eq_zero fun x hx => by
              obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
              exact hz j (by rw [List.mem_range] at hj; omega) (by rw [List.mem_range] at hj; omega)
            omega
          · rw [hz n' (Nat.lt_succ_self _) (Ne.symm heq), ih (by omega) fun k hk => hz k (by omega)]
            omega
      rw [hsum_single vs.length _ hk₀ honly]
      exact varClauses_dummy_count (by omega) (hocc_lt k₀) (hocc_bounds k₀ hk₀).1
        (hocc_bounds k₀ hk₀).2 hlo₀ (by simp only [gadgetPrefix] at hhi₀; omega)


end RXC3

end PaperLib.Complexity
