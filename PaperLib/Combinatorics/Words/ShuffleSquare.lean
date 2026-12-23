module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sublists

/-!
# Shuffle Squares, Twins, Deletion Distance, Cutting Distance, and Open Conjectures

This module develops the foundational combinatorics of shuffle squares, twins in words, deletion
distance, and cutting distance over arbitrary alphabets under standard Lean axioms, together with
canonical `Prop` formulations of the enumeration, extremal deletion-distance, and
cutting-distance conjectures from the combinatorics-on-words literature.

## Main declarations

- `Combinatorics.subword`, `Combinatorics.IsSquareWord`, `Combinatorics.IsEvenWord`: scattered
  subword extraction along index finsets, nonempty word squares $xx$, and even words (tangrams) in
  which every letter has even multiplicity.
- `Combinatorics.IsTwins`, `Combinatorics.twinGaps`, `Combinatorics.IsPerfectTwins`,
  `Combinatorics.IsShuffleSquare`: disjoint equal subwords (twins), gap positions, gap-free perfect
  twins, and shuffle squares, together with closure under concatenation, maps, injective pullbacks,
  and reversal, plus benchmark witnesses `Combinatorics.isShuffleSquare_false_false_true_true` and
  `Combinatorics.not_isShuffleSquare_false_true_true_false`.
- `Combinatorics.maxTwinLen`, `Combinatorics.shuffleDeletionDist`,
  `Combinatorics.maxShuffleDeletionDist`, `Combinatorics.binaryShuffleSquareCount`: maximum twin
  length $f(W)$, deletion distance $g(W) = |W| - 2 f(W)$ to shuffle squares, extremal binary
  deletion distance $g(n)$, and binary shuffle-square count $S_2(n)$.
- `Combinatorics.CanCutToShuffleSquare`, `Combinatorics.shuffleCuttingDist`: block-cutting
  reassembly into shuffle squares and minimum cutting distance $c(W)$ on even words.
- `Combinatorics.HeHuangNamThaperConjecture`, `Combinatorics.BukhSqrtDeletionConjecture`,
  `Combinatorics.CuttingDistanceConjecture`, `Combinatorics.KaryCuttingDistanceConjecture`,
  `Combinatorics.KaryCuttingDistanceConjecture.cuttingDistanceConjecture`: canonical
  conjectures on asymptotic shuffle-square density, extremal deletion distance, and binary/$k$-ary
  cutting distance, together with the unconditional specialization from $k$-ary to binary cutting
  distance. The multiletter conjecture is refuted in
  `PaperLib.Combinatorics.Words.ShuffleSquare.Counting`; the binary case is not settled there.

## References

* Jarosław Grytczuk, Bartłomiej Pawlik, Andrzej Ruciński, *Shuffle squares and ordered nest-free
  graphs*, arXiv:2503.22043 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics

/-! ### Scattered subwords, squares, and even words -/

/-- Scattered subword of a finite word $w$ supported on an index finset
$I \subseteq \mathrm{Fin}\,|w|$, enumerated in strictly increasing order of positions. -/
def subword {α : Type*} (w : List α) (I : Finset (Fin w.length)) : List α :=
  List.ofFn (fun k : Fin I.card ↦ w[(I.orderEmbOfFin rfl k).val])

theorem subword_def {α : Type*} (w : List α) (I : Finset (Fin w.length)) :
    subword w I = List.ofFn (fun k : Fin I.card ↦ w[(I.orderEmbOfFin rfl k).val]) := by rfl

@[simp, grind =]
theorem length_subword {α : Type*} (w : List α) (I : Finset (Fin w.length)) :
    (subword w I).length = I.card := by
  simp [subword]

@[simp, grind =]
theorem getElem_subword {α : Type*} (w : List α) (I : Finset (Fin w.length)) (k : ℕ)
    (hk : k < (subword w I).length) :
    (subword w I)[k] = w[(I.orderEmbOfFin rfl ⟨k, by simpa using hk⟩).val] := by
  simp [subword]

@[simp, grind =]
theorem subword_empty {α : Type*} (w : List α) : subword w ∅ = [] := by
  simp [subword]

/-- Filtering `List.finRange w.length` by membership in $I$ and reading off letters of $w$ yields
`subword w I`. -/
theorem subword_eq_map_filter_finRange {α : Type*} (w : List α) (I : Finset (Fin w.length)) :
    subword w I = ((List.finRange w.length).filter (· ∈ I)).map (fun j ↦ w[j.val]) := by
  have hp : List.Pairwise (· < ·) (List.finRange w.length) :=
    List.pairwise_iff_getElem.mpr fun _ _ _ _ hij ↦ by simpa using hij
  have hsort : I.sort (· ≤ ·) = (List.finRange w.length).filter (· ∈ I) := by
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ absurd (h₁.trans h₂) (lt_irrefl _))
      I.sortedLT_sort.pairwise (hp.filter _) ?_
    rw [List.perm_ext_iff_of_nodup (I.sort_nodup _) ((List.nodup_finRange w.length).filter _)]
    simp
  rw [← hsort, ← Finset.listMap_orderEmbOfFin_finRange I rfl, List.map_map, subword,
    List.ofFn_eq_map]
  rfl

@[simp, grind =]
theorem subword_univ {α : Type*} (w : List α) : subword w Finset.univ = w := by
  rw [subword_eq_map_filter_finRange]
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp

/-- Every scattered subword extracted by an index finset is a `List.Sublist` of $w$. -/
theorem subword_sublist {α : Type*} (w : List α) (I : Finset (Fin w.length)) :
    (subword w I).Sublist w := by
  rw [subword_eq_map_filter_finRange]
  have hw : w = (List.finRange w.length).map (fun j ↦ w[j.val]) := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp
  conv_rhs => rw [hw]
  exact (List.filter_sublist).map _

/-- Every `List.Sublist` of $w$ arises as `subword w I` for some index finset $I$. -/
theorem exists_finset_subword_eq_of_sublist {α : Type*} {u w : List α} (h : u.Sublist w) :
    ∃ I : Finset (Fin w.length), subword w I = u := by
  induction h with
  | slnil => exact ⟨∅, subword_empty []⟩
  | @cons l₁ l₂ a hsub ih =>
    obtain ⟨I, rfl⟩ := ih
    let J : Finset (Fin (a :: l₂).length) := I.map ⟨Fin.succ, Fin.succ_injective _⟩
    refine ⟨J, ?_⟩
    rw [subword_eq_map_filter_finRange, subword_eq_map_filter_finRange]
    change ((List.finRange (l₂.length + 1)).filter (· ∈ J)).map (fun j ↦ (a :: l₂)[j.val]) = _
    rw [List.finRange_succ]
    have h0 : (0 : Fin (a :: l₂).length) ∉ J := by simp [J]
    have hsucc : ∀ k : Fin l₂.length, k.succ ∈ J ↔ k ∈ I := fun k ↦ by simp [J]
    simp [h0, List.filter_map, Function.comp_def, hsucc]
  | @cons_cons l₁ l₂ a hsub ih =>
    obtain ⟨I, rfl⟩ := ih
    let J : Finset (Fin (a :: l₂).length) := insert 0 (I.map ⟨Fin.succ, Fin.succ_injective _⟩)
    refine ⟨J, ?_⟩
    rw [subword_eq_map_filter_finRange, subword_eq_map_filter_finRange]
    change ((List.finRange (l₂.length + 1)).filter (· ∈ J)).map (fun j ↦ (a :: l₂)[j.val]) = _
    rw [List.finRange_succ]
    have h0 : (0 : Fin (a :: l₂).length) ∈ J := Finset.mem_insert_self _ _
    have hsucc : ∀ k : Fin l₂.length, k.succ ∈ J ↔ k ∈ I := fun k ↦ by simp [J, Fin.succ_ne_zero]
    simp [h0, List.filter_map, Function.comp_def, hsucc]

private theorem subword_map_orderEmb {α β : Type*} (w : List α) (w' : List β)
    (I : Finset (Fin w.length)) (e : Fin w.length ↪o Fin w'.length) (f : α → β)
    (hget : ∀ i : Fin w.length, w'[(e i).val] = f w[i.val]) :
    subword w' (I.map e.toEmbedding) = (subword w I).map f := by
  let J := I.map e.toEmbedding
  change subword w' J = (subword w I).map f
  have hcard : J.card = I.card := Finset.card_map _
  have hord : J.orderEmbOfFin hcard = (I.orderEmbOfFin rfl).trans e :=
    (Finset.orderEmbOfFin_unique' hcard fun x ↦
      Finset.mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem I rfl x, rfl⟩).symm
  refine List.ext_getElem (by simp [hcard]) fun k hk₁ hk₂ ↦ ?_
  have heq := (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := J) (h := rfl) (h' := hcard)
    (i := ⟨k, by simpa using hk₁⟩) (j := ⟨k, by simpa using hk₂⟩)).mpr rfl
  simp [heq, hord, hget]

private theorem subword_append_left {α : Type*} (u v : List α) (I : Finset (Fin u.length)) :
    subword (u ++ v) (I.map ⟨Fin.castLE (by simp), Fin.castLE_injective _⟩) = subword u I := by
  have h := subword_map_orderEmb u (u ++ v) I (Fin.castLEOrderEmb (by simp)) id
    fun i ↦ List.getElem_append_left i.isLt
  rw [List.map_id] at h
  exact h

private theorem subword_append_right {α : Type*} (u v : List α) (I : Finset (Fin v.length)) :
    subword (u ++ v)
      (I.map ⟨fun i ↦ ⟨u.length + i.val, by rw [List.length_append]; omega⟩,
        fun i j h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩) =
      subword v I := by
  let e : Fin v.length ↪o Fin (u ++ v).length :=
    OrderEmbedding.ofStrictMono (fun i ↦ ⟨u.length + i.val, by rw [List.length_append]; omega⟩)
      (fun i j hij ↦ by change u.length + i.val < u.length + j.val; omega)
  have h := subword_map_orderEmb v (u ++ v) I e id fun i ↦ by
    change (u ++ v)[u.length + i.val] = v[i.val]
    rw [List.getElem_append_right (by omega)]; congr 1; omega
  rw [List.map_id] at h
  exact h

private theorem subword_map {α β : Type*} (f : α → β) (w : List α) (I : Finset (Fin w.length)) :
    subword (w.map f) (I.map (Fin.castOrderIso (List.length_map f).symm).toEquiv.toEmbedding) =
      (subword w I).map f :=
  subword_map_orderEmb w (w.map f) I (Fin.castOrderIso (List.length_map f).symm).toOrderEmbedding f
    fun i ↦ by simp

private theorem subword_reverse {α : Type*} (w : List α) (I : Finset (Fin w.length)) :
    subword w.reverse
      (I.map ⟨fun i ↦ ⟨w.length - 1 - i.val, by rw [List.length_reverse]; omega⟩,
        fun i j h ↦ Fin.ext (by
          have hv : w.length - 1 - i.val = w.length - 1 - j.val := congrArg Fin.val h
          have := i.isLt; have := j.isLt; omega)⟩) = (subword w I).reverse := by
  let f : Fin w.length ↪ Fin w.reverse.length :=
    ⟨fun i ↦ ⟨w.length - 1 - i.val, by rw [List.length_reverse]; omega⟩,
      fun i j h ↦ Fin.ext (by
        have hv : w.length - 1 - i.val = w.length - 1 - j.val := congrArg Fin.val h
        have := i.isLt; have := j.isLt; omega)⟩
  let J : Finset (Fin w.reverse.length) := I.map f
  change subword w.reverse J = (subword w I).reverse
  have hcard : J.card = I.card := Finset.card_map _
  let g : Fin I.card → Fin w.reverse.length := fun k ↦
    f (I.orderEmbOfFin rfl ⟨I.card - 1 - k.val, by omega⟩)
  have hJord : g = J.orderEmbOfFin hcard := Finset.orderEmbOfFin_unique hcard
    (fun k ↦ Finset.mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem I rfl _, rfl⟩) fun a b hab ↦ by
      have hord := (I.orderEmbOfFin rfl).strictMono
        (show (⟨I.card - 1 - b.val, by omega⟩ : Fin I.card) < ⟨I.card - 1 - a.val, by omega⟩ by
          change I.card - 1 - b.val < I.card - 1 - a.val; omega)
      have := (I.orderEmbOfFin rfl ⟨I.card - 1 - a.val, by omega⟩).isLt
      change w.length - 1 - (I.orderEmbOfFin rfl ⟨I.card - 1 - a.val, _⟩).val <
        w.length - 1 - (I.orderEmbOfFin rfl ⟨I.card - 1 - b.val, _⟩).val
      change (I.orderEmbOfFin rfl ⟨I.card - 1 - b.val, _⟩).val <
        (I.orderEmbOfFin rfl ⟨I.card - 1 - a.val, _⟩).val at hord
      omega
  refine List.ext_getElem (by simp [hcard]) fun k hk₁ hk₂ ↦ ?_
  have hkI : k < I.card := by simpa using hk₂
  have hval : (J.orderEmbOfFin rfl ⟨k, by simpa using hk₁⟩).val = (g ⟨k, hkI⟩).val := by
    rw [(Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := J) (h := rfl) (h' := hcard)
      (i := ⟨k, by simpa using hk₁⟩) (j := ⟨k, hkI⟩)).mpr rfl, ← hJord]
  simp only [getElem_subword, List.getElem_reverse, length_subword, hval]
  have hb := (I.orderEmbOfFin rfl ⟨I.card - 1 - k, by omega⟩).isLt
  change w[w.length - 1 - (w.length - 1 - (I.orderEmbOfFin rfl ⟨I.card - 1 - k, _⟩).val)] = _
  have hsub : w.length - 1 - (w.length - 1 - (I.orderEmbOfFin rfl ⟨I.card - 1 - k, by omega⟩).val) =
      (I.orderEmbOfFin rfl ⟨I.card - 1 - k, by omega⟩).val := by omega
  simp [hsub]

/-- A finite word $w$ is a nonempty square if $w = xx$ for some nonempty word $x$. -/
def IsSquareWord {α : Type*} (w : List α) : Prop :=
  ∃ x : List α, x ≠ [] ∧ w = x ++ x

theorem isSquareWord_def {α : Type*} (w : List α) :
    IsSquareWord w ↔ ∃ x : List α, x ≠ [] ∧ w = x ++ x := by rfl

@[simp, grind =]
theorem isSquareWord_iff {α : Type*} (w : List α) :
    IsSquareWord w ↔ ∃ x : List α, x ≠ [] ∧ w = x ++ x := by rfl

/-- A word $w$ is even (also called a tangram) if every letter occurs an even number of times. -/
def IsEvenWord {α : Type*} (w : List α) : Prop :=
  ∀ a : α, Even {i : Fin w.length | w[i.val] = a}.ncard

theorem isEvenWord_def {α : Type*} (w : List α) :
    IsEvenWord w ↔ ∀ a : α, Even {i : Fin w.length | w[i.val] = a}.ncard := by rfl

private theorem ncard_indices_eq_count {α : Type*} [DecidableEq α] (w : List α) (a : α) :
    {i : Fin w.length | w[i.val] = a}.ncard = w.count a := by
  have hset : {i : Fin w.length | w[i.val] = a} =
      ((Finset.univ.filter fun i : Fin w.length ↦ w[i.val] = a) : Set (Fin w.length)) := by
    ext i; simp
  rw [hset, Set.ncard_coe_finset]; clear hset
  induction w with
  | nil =>
    have hempty : (Finset.univ.filter fun i : Fin ([] : List α).length ↦ ([] : List α)[i.val] = a) =
        ∅ := by ext i; exact Fin.elim0 i
    simp
  | cons b l ih =>
    let S := Finset.univ.filter fun i : Fin (b :: l).length ↦ (b :: l)[i.val] = a
    let T := (Finset.univ.filter fun i : Fin l.length ↦ l[i.val] = a).map
      ⟨Fin.succ, Fin.succ_injective _⟩
    have hTcard : T.card = l.count a := by rw [Finset.card_map, ih]
    by_cases hba : b = a
    · have hST : S = insert (0 : Fin (b :: l).length) T := by
        ext i; refine Fin.cases (by simp [S, T, hba]) (fun _ ↦ by simp [S, T, Fin.succ_ne_zero]) i
      change S.card = (b :: l).count a
      rw [hST, Finset.card_insert_of_notMem (by simp [T]), hTcard, hba, List.count_cons_self]
    · have hST : S = T := by
        ext i; refine Fin.cases (by simp [S, T, hba]) (fun _ ↦ by simp [S, T]) i
      change S.card = (b :: l).count a
      rw [hST, hTcard, List.count_cons_of_ne hba]

@[simp, grind =]
theorem isEvenWord_iff_forall_even_count {α : Type*} [DecidableEq α] (w : List α) :
    IsEvenWord w ↔ ∀ a : α, Even (w.count a) := by
  simp [IsEvenWord, ncard_indices_eq_count]

@[simp]
theorem isEvenWord_nil {α : Type*} : IsEvenWord ([] : List α) := by
  classical
  simp

private theorem sum_toFinset_count {α : Type*} [DecidableEq α] (w : List α) :
    ∑ a ∈ w.toFinset, w.count a = w.length := by
  induction w with
  | nil => simp
  | cons b l ih =>
    have hcnt : ∀ x ∈ l.toFinset, x ≠ b → (b :: l).count x = l.count x := fun _ _ hxb ↦
      List.count_cons_of_ne (Ne.symm hxb)
    by_cases hb : b ∈ l.toFinset
    · have hto : (b :: l).toFinset = l.toFinset := by
        ext x; simp only [List.mem_toFinset, List.mem_cons]
        exact ⟨fun h ↦ h.elim (fun hxb ↦ hxb ▸ List.mem_toFinset.mp hb) id, Or.inr⟩
      rw [hto, ← Finset.add_sum_erase _ _ hb, List.count_cons_self,
        Finset.sum_congr rfl fun x hx ↦
          hcnt x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)]
      have := Finset.add_sum_erase l.toFinset (fun x ↦ l.count x) hb
      rw [List.length_cons]; omega
    · rw [List.toFinset_cons, Finset.sum_insert hb, List.count_cons_self,
        Finset.sum_congr rfl fun x hx ↦ hcnt x hx (by rintro rfl; exact hb hx), ih,
        List.count_eq_zero.mpr (by simpa using hb), List.length_cons]
      omega

private theorem even_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, Even (f i)) : Even (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every even word has even length. -/
theorem IsEvenWord.even_length {α : Type*} {w : List α} (h : IsEvenWord w) : Even w.length := by
  classical
  rw [isEvenWord_iff_forall_even_count] at h
  rw [← sum_toFinset_count w]
  exact even_sum_finset _ _ fun a _ ↦ h a

/-- The concatenation of two even words is an even word. -/
theorem IsEvenWord.append {α : Type*} {u v : List α} (hu : IsEvenWord u) (hv : IsEvenWord v) :
    IsEvenWord (u ++ v) := by
  classical
  rw [isEvenWord_iff_forall_even_count] at hu hv ⊢
  exact fun a ↦ by rw [List.count_append]; exact (hu a).add (hv a)

/-- A binary word is even if and only if both `true` and `false` occur evenly often. -/
@[grind =]
theorem isEvenWord_bool_iff (w : List Bool) :
    IsEvenWord w ↔ Even (w.count true) ∧ Even (w.count false) := by
  rw [isEvenWord_iff_forall_even_count]
  exact ⟨fun h ↦ ⟨h true, h false⟩, fun ⟨ht, hf⟩ b ↦ by cases b <;> assumption⟩

/-! ### Twins, gaps, perfect twins, and shuffle squares -/

/-- Disjoint index finsets $I, J \subseteq \mathrm{Fin}\,|w|$ form twins in $w$ if they extract
identical subwords. -/
def IsTwins {α : Type*} (w : List α) (I J : Finset (Fin w.length)) : Prop :=
  Disjoint I J ∧ subword w I = subword w J

theorem isTwins_def {α : Type*} (w : List α) (I J : Finset (Fin w.length)) :
    IsTwins w I J ↔ Disjoint I J ∧ subword w I = subword w J := by rfl

@[simp, grind =]
theorem isTwins_iff {α : Type*} (w : List α) (I J : Finset (Fin w.length)) :
    IsTwins w I J ↔ Disjoint I J ∧ subword w I = subword w J := by rfl

/-- Twins have disjoint index supports. -/
theorem IsTwins.disjoint {α : Type*} {w : List α} {I J : Finset (Fin w.length)}
    (h : IsTwins w I J) : Disjoint I J := h.1

/-- Twins extract equal scattered subwords. -/
theorem IsTwins.subword_eq {α : Type*} {w : List α} {I J : Finset (Fin w.length)}
    (h : IsTwins w I J) : subword w I = subword w J := h.2

/-- The twin relation on index supports is symmetric. -/
theorem IsTwins.symm {α : Type*} {w : List α} {I J : Finset (Fin w.length)}
    (h : IsTwins w I J) : IsTwins w J I := ⟨h.1.symm, h.2.symm⟩

/-- Twins have equal support cardinalities. -/
theorem IsTwins.card_eq {α : Type*} {w : List α} {I J : Finset (Fin w.length)}
    (h : IsTwins w I J) : I.card = J.card := by simpa using congrArg List.length h.2

/-- Twice the length of any pair of twins in $w$ is at most $|w|$. -/
theorem IsTwins.two_mul_card_le_length {α : Type*} {w : List α} {I J : Finset (Fin w.length)}
    (h : IsTwins w I J) : 2 * I.card ≤ w.length := by
  have hle := Finset.card_le_card (Finset.subset_univ (I ∪ J))
  rw [Finset.card_union_of_disjoint h.1, ← h.card_eq, Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- The empty index sets form twins in every word. -/
theorem isTwins_empty {α : Type*} (w : List α) : IsTwins w ∅ ∅ := by simp [IsTwins]

/-- Positions of $w$ outside $I \cup J$, called the gaps with respect to $(I, J)$. -/
def twinGaps {α : Type*} (w : List α) (I J : Finset (Fin w.length)) : Finset (Fin w.length) :=
  Finset.univ \ (I ∪ J)

theorem twinGaps_def {α : Type*} (w : List α) (I J : Finset (Fin w.length)) :
    twinGaps w I J = Finset.univ \ (I ∪ J) := by rfl

@[simp, grind =]
theorem mem_twinGaps {α : Type*} {w : List α} {I J : Finset (Fin w.length)} {i : Fin w.length} :
    i ∈ twinGaps w I J ↔ i ∉ I ∧ i ∉ J := by simp [twinGaps]

/-- The number of gaps left by twins $(I, J)$ in $w$ equals $|w| - 2|I|$. -/
theorem card_twinGaps_of_isTwins {α : Type*} {w : List α} {I J : Finset (Fin w.length)}
    (h : IsTwins w I J) : (twinGaps w I J).card = w.length - 2 * I.card := by
  rw [twinGaps, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    Finset.card_union_of_disjoint h.1, ← h.card_eq]
  omega

/-- Twins $(I, J)$ in $w$ are perfect if their double length equals $|w|$ (leaving no gaps). -/
def IsPerfectTwins {α : Type*} (w : List α) (I J : Finset (Fin w.length)) : Prop :=
  IsTwins w I J ∧ 2 * I.card = w.length

theorem isPerfectTwins_def {α : Type*} (w : List α) (I J : Finset (Fin w.length)) :
    IsPerfectTwins w I J ↔ IsTwins w I J ∧ 2 * I.card = w.length := by rfl

@[simp, grind =]
theorem isPerfectTwins_iff {α : Type*} (w : List α) (I J : Finset (Fin w.length)) :
    IsPerfectTwins w I J ↔ IsTwins w I J ∧ 2 * I.card = w.length := by rfl

/-- Twins are perfect if and only if their supports partition $\mathrm{Fin}\,|w|$. -/
theorem isPerfectTwins_iff_union_eq_univ {α : Type*} {w : List α} {I J : Finset (Fin w.length)} :
    IsPerfectTwins w I J ↔ IsTwins w I J ∧ I ∪ J = Finset.univ := by
  refine ⟨fun ⟨h, hlen⟩ ↦ ⟨h, Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_⟩,
    fun ⟨h, huniv⟩ ↦ ⟨h, ?_⟩⟩
  · rw [Finset.card_union_of_disjoint h.1, ← h.card_eq, Finset.card_univ, Fintype.card_fin]; omega
  · have hc := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint h.1, ← h.card_eq, Finset.card_univ, Fintype.card_fin] at hc
    omega

/-- Twins are perfect if and only if their gap set is empty. -/
theorem isPerfectTwins_iff_twinGaps_empty {α : Type*} {w : List α} {I J : Finset (Fin w.length)} :
    IsPerfectTwins w I J ↔ IsTwins w I J ∧ twinGaps w I J = ∅ := by
  rw [isPerfectTwins_iff_union_eq_univ, twinGaps]
  refine and_congr_right fun _ ↦ ?_
  rw [Finset.sdiff_eq_empty_iff_subset]
  exact ⟨fun h ↦ h ▸ Finset.Subset.refl _, fun h ↦ Finset.Subset.antisymm (Finset.subset_univ _) h⟩

/-- A word $w$ is a shuffle square if it admits perfect twins, i.e., $w$ can be partitioned into
two disjoint scattered copies of the same subword. -/
def IsShuffleSquare {α : Type*} (w : List α) : Prop :=
  ∃ I J : Finset (Fin w.length), IsPerfectTwins w I J

theorem isShuffleSquare_def {α : Type*} (w : List α) :
    IsShuffleSquare w ↔ ∃ I J : Finset (Fin w.length), IsPerfectTwins w I J := by rfl

@[simp, grind =]
theorem isShuffleSquare_iff {α : Type*} (w : List α) :
    IsShuffleSquare w ↔ ∃ I J : Finset (Fin w.length), IsPerfectTwins w I J := by rfl

/-- The empty word is a shuffle square. -/
theorem isShuffleSquare_nil {α : Type*} : IsShuffleSquare ([] : List α) :=
  ⟨∅, ∅, isTwins_empty [], by simp⟩

private theorem disjoint_map_emb {α β : Type*} (g : α ↪ β) {A B : Finset α} (h : Disjoint A B) :
    Disjoint (A.map g) (B.map g) := by
  rw [Finset.disjoint_left] at h ⊢
  rintro x hxA hxB
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hxA
  obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp hxB
  exact h ha (g.injective hab ▸ hb)

/-- Every square word $xx$ is a shuffle square. -/
theorem IsSquareWord.isShuffleSquare {α : Type*} {w : List α} (h : IsSquareWord w) :
    IsShuffleSquare w := by
  obtain ⟨x, _, rfl⟩ := h
  let eL : Fin x.length ↪ Fin (x ++ x).length := ⟨Fin.castLE (by simp), Fin.castLE_injective _⟩
  let eR : Fin x.length ↪ Fin (x ++ x).length :=
    ⟨fun i ↦ ⟨x.length + i.val, by rw [List.length_append]; omega⟩,
      fun i j h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  refine ⟨Finset.univ.map eL, Finset.univ.map eR, ⟨Finset.disjoint_left.mpr fun k hkI hkJ ↦ ?_,
    by rw [subword_append_left, subword_append_right]⟩, by simp [List.length_append]; omega⟩
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hkI
  obtain ⟨j, _, hjeq⟩ := Finset.mem_map.mp hkJ
  have hv : x.length + j.val = i.val := congrArg Fin.val hjeq
  have := i.isLt; omega

/-- Shuffle squares are closed under concatenation. -/
theorem IsShuffleSquare.append {α : Type*} {u v : List α} (hu : IsShuffleSquare u)
    (hv : IsShuffleSquare v) : IsShuffleSquare (u ++ v) := by
  obtain ⟨Iu, Ju, ⟨hdisju, hsubu⟩, hlenu⟩ := hu
  obtain ⟨Iv, Jv, ⟨hdisjv, hsubv⟩, hlenv⟩ := hv
  let eL : Fin u.length ↪o Fin (u ++ v).length := Fin.castLEOrderEmb (by simp)
  let eR : Fin v.length ↪o Fin (u ++ v).length :=
    OrderEmbedding.ofStrictMono (fun i ↦ ⟨u.length + i.val, by rw [List.length_append]; omega⟩)
      (fun i j hij ↦ by change u.length + i.val < u.length + j.val; omega)
  have hsep : ∀ {A : Finset (Fin u.length)} {B : Finset (Fin v.length)},
      Disjoint (A.map eL.toEmbedding) (B.map eR.toEmbedding) := fun {A B} ↦
    Finset.disjoint_left.mpr fun k hkA hkB ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hkA
      obtain ⟨b, _, hbeq⟩ := Finset.mem_map.mp hkB
      have hv' : u.length + b.val = a.val := congrArg Fin.val hbeq; have := a.isLt; omega
  have hsplit : ∀ (A : Finset (Fin u.length)) (B : Finset (Fin v.length)),
      subword (u ++ v) (A.map eL.toEmbedding ∪ B.map eR.toEmbedding) =
        subword u A ++ subword v B := by
    intro A B
    rw [subword_eq_map_filter_finRange, subword_eq_map_filter_finRange,
      subword_eq_map_filter_finRange]
    have hfr : List.finRange (u ++ v).length = (List.finRange u.length).map eL.toEmbedding ++
        (List.finRange v.length).map eR.toEmbedding := by
      refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
      rw [List.getElem_finRange]
      by_cases hku : k < u.length
      · rw [List.getElem_append_left (by simp [hku])]; ext; simp [eL]
      · rw [List.getElem_append_right (by simp; omega)]; ext
        simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
        change k = u.length + (k - u.length); omega
    rw [hfr, List.filter_append, List.map_append, List.filter_map, List.filter_map]
    congr 1
    · rw [List.map_map, List.filter_congr fun a _ ↦ ?_]
      · exact List.map_congr_left fun a _ ↦ List.getElem_append_left a.isLt
      · simp only [Function.comp_apply, decide_eq_decide, Finset.mem_union]
        refine ⟨fun h ↦ h.elim (fun h1 ↦ by simpa using h1) fun h2 ↦ ?_,
          fun ha ↦ Or.inl (Finset.mem_map_of_mem _ ha)⟩
        obtain ⟨b, _, hb⟩ := Finset.mem_map.mp h2
        have hv' : u.length + b.val = a.val := congrArg Fin.val hb; have := a.isLt; omega
    · rw [List.map_map, List.filter_congr fun b _ ↦ ?_]
      · refine List.map_congr_left fun b _ ↦ ?_
        change (u ++ v)[u.length + b.val] = v[b.val]
        rw [List.getElem_append_right (by omega)]; congr 1; omega
      · simp only [Function.comp_apply, decide_eq_decide, Finset.mem_union]
        refine ⟨fun h ↦ h.elim (fun h1 ↦ ?_) fun h2 ↦ by simpa using h2,
          fun hb ↦ Or.inr (Finset.mem_map_of_mem _ hb)⟩
        obtain ⟨a, _, ha⟩ := Finset.mem_map.mp h1
        have hv' : a.val = u.length + b.val := congrArg Fin.val ha; have := a.isLt; omega
  refine ⟨Iu.map eL.toEmbedding ∪ Iv.map eR.toEmbedding,
    Ju.map eL.toEmbedding ∪ Jv.map eR.toEmbedding, ⟨?_, ?_⟩, ?_⟩
  · exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨disjoint_map_emb _ hdisju, hsep⟩,
        Finset.disjoint_union_right.mpr ⟨hsep.symm, disjoint_map_emb _ hdisjv⟩⟩
  · rw [hsplit, hsplit, hsubu, hsubv]
  · rw [Finset.card_union_of_disjoint hsep, Finset.card_map, Finset.card_map, List.length_append]
    omega

/-- Applying any alphabet map preserves shuffle squares. -/
theorem IsShuffleSquare.map {α β : Type*} (f : α → β) {w : List α} (h : IsShuffleSquare w) :
    IsShuffleSquare (w.map f) := by
  obtain ⟨I, J, ⟨hdisj, hsub⟩, hlen⟩ := h
  let e : Fin w.length ↪ Fin (w.map f).length :=
    (Fin.castOrderIso (List.length_map f (as := w)).symm).toEquiv.toEmbedding
  exact ⟨I.map e, J.map e, ⟨disjoint_map_emb e hdisj, by rw [subword_map, subword_map, hsub]⟩,
    by simp [hlen]⟩

/-- Injective alphabet renamings preserve and reflect shuffle squares. -/
theorem isShuffleSquare_map_iff_of_injective {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {w : List α} : IsShuffleSquare (w.map f) ↔ IsShuffleSquare w := by
  refine ⟨fun ⟨I', J', ⟨hdisj', hsub'⟩, hlen'⟩ ↦ ?_, IsShuffleSquare.map f⟩
  let e : Fin (w.map f).length ↪ Fin w.length :=
    (Fin.castOrderIso (List.length_map f (as := w))).toEquiv.toEmbedding
  let eInv : Fin w.length ↪ Fin (w.map f).length :=
    (Fin.castOrderIso (List.length_map f (as := w)).symm).toEquiv.toEmbedding
  have hI : (I'.map e).map eInv = I' := by ext x; simp [e, eInv]
  have hJ : (J'.map e).map eInv = J' := by ext x; simp [e, eInv]
  refine ⟨I'.map e, J'.map e, ⟨disjoint_map_emb e hdisj', ?_⟩, by simpa using hlen'⟩
  exact List.map_injective_iff.mpr hf (by rw [← subword_map, ← subword_map, hI, hJ, hsub'])

/-- Reversing a shuffle square yields a shuffle square. -/
theorem IsShuffleSquare.reverse {α : Type*} {w : List α} (h : IsShuffleSquare w) :
    IsShuffleSquare w.reverse := by
  obtain ⟨I, J, ⟨hdisj, hsub⟩, hlen⟩ := h
  let f : Fin w.length ↪ Fin w.reverse.length :=
    ⟨fun i ↦ ⟨w.length - 1 - i.val, by rw [List.length_reverse]; omega⟩,
      fun i j h ↦ Fin.ext (by
        have hv : w.length - 1 - i.val = w.length - 1 - j.val := congrArg Fin.val h
        have := i.isLt; have := j.isLt; omega)⟩
  exact ⟨I.map f, J.map f, ⟨disjoint_map_emb f hdisj,
    by rw [subword_reverse, subword_reverse, hsub]⟩, by simp [hlen]⟩

private theorem count_subword_eq_card_filter {α : Type*} [DecidableEq α] (w : List α)
    (I : Finset (Fin w.length)) (a : α) :
    (subword w I).count a = (I.filter fun i ↦ w[i.val] = a).card := by
  rw [← ncard_indices_eq_count]
  have hset : {k : Fin (subword w I).length | (subword w I)[k.val] = a} =
      ((Finset.univ.filter fun k : Fin (subword w I).length ↦ (subword w I)[k.val] = a) :
        Set (Fin (subword w I).length)) := by ext k; simp
  rw [hset, Set.ncard_coe_finset]
  let φ : Fin (subword w I).length → Fin w.length := fun k ↦
    I.orderEmbOfFin rfl ⟨k.val, by simpa using k.isLt⟩
  refine Finset.card_bij (fun k _ ↦ φ k) (fun k hk ↦ ?_) (fun k₁ _ k₂ _ heq ↦ ?_) (fun i hi ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨Finset.orderEmbOfFin_mem I rfl _, by simpa [φ] using hk⟩
  · have hinj := (I.orderEmbOfFin rfl).injective heq
    exact Fin.ext (by simpa using congrArg Fin.val hinj)
  · simp only [Finset.mem_filter] at hi
    have hmem : i ∈ Set.range (I.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hi.1
    obtain ⟨k, rfl⟩ := hmem
    refine ⟨⟨k.val, by simp⟩, ?_, by simp [φ]⟩
    simp [hi.2]

/-- Every shuffle square is an even word. -/
theorem IsShuffleSquare.isEvenWord {α : Type*} {w : List α} (h : IsShuffleSquare w) :
    IsEvenWord w := by
  classical
  obtain ⟨I, J, hperf⟩ := h
  obtain ⟨⟨hdisj, hsub⟩, huniv⟩ := isPerfectTwins_iff_union_eq_univ.mp hperf
  rw [isEvenWord_iff_forall_even_count]
  intro a
  have hcnt : w.count a = (Finset.univ.filter fun i : Fin w.length ↦ w[i.val] = a).card := by
    rw [← ncard_indices_eq_count, ← Set.ncard_coe_finset]
    congr 1; ext i; simp
  rw [hcnt, ← huniv, Finset.filter_union,
    Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hI : (I.filter fun i ↦ w[i.val] = a).card = (subword w I).count a :=
    (count_subword_eq_card_filter w I a).symm
  have hJ : (J.filter fun i ↦ w[i.val] = a).card = (subword w J).count a :=
    (count_subword_eq_card_filter w J a).symm
  rw [hI, hJ, hsub]
  exact ⟨(subword w J).count a, rfl⟩

/-- The binary word $0011$ is a shuffle square (splitting into two copies of $01$). -/
theorem isShuffleSquare_false_false_true_true :
    IsShuffleSquare [false, false, true, true] :=
  ⟨({0, 2} : Finset (Fin 4)), ({1, 3} : Finset (Fin 4)),
    ⟨by decide, by rw [subword_eq_map_filter_finRange, subword_eq_map_filter_finRange]; decide⟩,
    by decide⟩

/-- The even binary word $0110$ is not a shuffle square, showing that `IsEvenWord` is not
sufficient for `IsShuffleSquare`. -/
theorem not_isShuffleSquare_false_true_true_false :
    IsEvenWord [false, true, true, false] ∧ ¬ IsShuffleSquare [false, true, true, false] := by
  refine ⟨by rw [isEvenWord_bool_iff]; decide, ?_⟩
  rw [isShuffleSquare_iff]
  rintro ⟨I, J, ⟨hdisj, hsub⟩, hcard⟩
  rw [subword_eq_map_filter_finRange, subword_eq_map_filter_finRange] at hsub
  have hfin : ∀ A B : Finset (Fin 4), ¬ (Disjoint A B ∧
      ((List.finRange 4).filter (· ∈ A)).map
        (fun j ↦ ([false, true, true, false] : List Bool)[j.val]) =
      ((List.finRange 4).filter (· ∈ B)).map
        (fun j ↦ ([false, true, true, false] : List Bool)[j.val]) ∧ 2 * A.card = 4) := by
    decide
  exact hfin I J ⟨hdisj, hsub, hcard⟩

/-! ### Maximum twin length, deletion distance, and extremal deletion-distance conjectures -/

/-- Maximum length $f(W)$ of twins in a finite word $w$. -/
noncomputable def maxTwinLen {α : Type*} (w : List α) : ℕ := by
  classical
  exact (((Finset.univ : Finset (Fin w.length)).powerset.filter
    fun I ↦ ∃ J : Finset (Fin w.length), IsTwins w I J)).sup Finset.card

theorem maxTwinLen_def {α : Type*} (w : List α) :
    maxTwinLen w = by
      classical
      exact (((Finset.univ : Finset (Fin w.length)).powerset.filter
        fun I ↦ ∃ J : Finset (Fin w.length), IsTwins w I J)).sup Finset.card := by rfl

/-- The length of any twins in $w$ is at most `maxTwinLen w`. -/
theorem IsTwins.card_le_maxTwinLen {α : Type*} {w : List α} {I J : Finset (Fin w.length)}
    (h : IsTwins w I J) : I.card ≤ maxTwinLen w := by
  classical
  rw [maxTwinLen_def]
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ I), J, h⟩)

/-- Every word $w$ attains its maximum twin length `maxTwinLen w` on some pair of twins. -/
theorem exists_isTwins_card_eq_maxTwinLen {α : Type*} (w : List α) :
    ∃ I J : Finset (Fin w.length), IsTwins w I J ∧ I.card = maxTwinLen w := by
  classical
  let S := (Finset.univ : Finset (Fin w.length)).powerset.filter
    fun I ↦ ∃ J : Finset (Fin w.length), IsTwins w I J
  have hne : S.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      ∅, isTwins_empty w⟩⟩
  obtain ⟨I, hIS, hsup⟩ := Finset.exists_mem_eq_sup S hne Finset.card
  obtain ⟨_, J, hIJ⟩ := Finset.mem_filter.mp hIS
  exact ⟨I, J, hIJ, by rw [maxTwinLen_def]; exact hsup.symm⟩

/-- Twice `maxTwinLen w` never exceeds $|w|$. -/
theorem two_mul_maxTwinLen_le_length {α : Type*} (w : List α) :
    2 * maxTwinLen w ≤ w.length := by
  obtain ⟨I, J, hIJ, hcard⟩ := exists_isTwins_card_eq_maxTwinLen w
  rw [← hcard]
  exact hIJ.two_mul_card_le_length

@[simp, grind =]
theorem maxTwinLen_eq_half_iff_isShuffleSquare {α : Type*} (w : List α) :
    2 * maxTwinLen w = w.length ↔ IsShuffleSquare w := by
  refine ⟨fun h ↦ ?_, fun ⟨I, J, hIJ, hlen⟩ ↦ ?_⟩
  · obtain ⟨I, J, hIJ, hcard⟩ := exists_isTwins_card_eq_maxTwinLen w
    exact ⟨I, J, hIJ, by omega⟩
  · have hle1 := hIJ.card_le_maxTwinLen
    have hle2 := two_mul_maxTwinLen_le_length w
    omega

/-- Deletion distance $g(W) = |W| - 2 f(W)$ from $w$ to the nearest shuffle square, equal to the
minimum number of gaps over all twins in $w$. -/
noncomputable def shuffleDeletionDist {α : Type*} (w : List α) : ℕ :=
  w.length - 2 * maxTwinLen w

theorem shuffleDeletionDist_def {α : Type*} (w : List α) :
    shuffleDeletionDist w = w.length - 2 * maxTwinLen w := by rfl

@[simp, grind =]
theorem shuffleDeletionDist_eq_zero_iff {α : Type*} (w : List α) :
    shuffleDeletionDist w = 0 ↔ IsShuffleSquare w := by
  rw [shuffleDeletionDist_def, ← maxTwinLen_eq_half_iff_isShuffleSquare]
  have hle := two_mul_maxTwinLen_le_length w
  omega

/-- Any twins $(I, J)$ in $w$ bound `shuffleDeletionDist w` above by $|w| - 2|I|$. -/
theorem shuffleDeletionDist_le_of_isTwins {α : Type*} {w : List α} {I J : Finset (Fin w.length)}
    (h : IsTwins w I J) : shuffleDeletionDist w ≤ w.length - 2 * I.card := by
  rw [shuffleDeletionDist_def]
  have hle := h.card_le_maxTwinLen
  omega

/-- Every word $w$ admits twins $(I, J)$ leaving exactly `shuffleDeletionDist w` gaps. -/
theorem exists_isTwins_shuffleDeletionDist_eq {α : Type*} (w : List α) :
    ∃ I J : Finset (Fin w.length),
      IsTwins w I J ∧ shuffleDeletionDist w = w.length - 2 * I.card := by
  obtain ⟨I, J, hIJ, hcard⟩ := exists_isTwins_card_eq_maxTwinLen w
  exact ⟨I, J, hIJ, by rw [shuffleDeletionDist_def, hcard]⟩

/-- The binary word $0110$ has deletion distance $g(0110) = 2$ to shuffle squares. -/
theorem shuffleDeletionDist_false_true_true_false :
    shuffleDeletionDist [false, true, true, false] = 2 := by
  have hnot := not_isShuffleSquare_false_true_true_false.2
  have hne0 : shuffleDeletionDist [false, true, true, false] ≠ 0 := by
    rwa [ne_eq, shuffleDeletionDist_eq_zero_iff]
  have hle : shuffleDeletionDist [false, true, true, false] ≤ 2 := by
    have htw : IsTwins [false, true, true, false] ({0} : Finset (Fin 4)) ({3} : Finset (Fin 4)) :=
      ⟨by decide, by rw [subword_eq_map_filter_finRange, subword_eq_map_filter_finRange]; decide⟩
    simpa using shuffleDeletionDist_le_of_isTwins htw
  have hev : Even (shuffleDeletionDist [false, true, true, false]) := by
    rw [shuffleDeletionDist_def]
    have h2 := two_mul_maxTwinLen_le_length [false, true, true, false]
    simp only [List.length_cons, List.length_nil] at h2 ⊢
    exact ⟨2 - maxTwinLen [false, true, true, false], by omega⟩
  obtain ⟨k, hk⟩ := hev
  omega

/-- Maximum deletion distance $g(n)$ to shuffle squares over all binary words of length $n$. -/
noncomputable def maxShuffleDeletionDist (n : ℕ) : ℕ :=
  (Finset.univ : Finset (Fin n → Bool)).sup (fun f ↦ shuffleDeletionDist (List.ofFn f))

theorem maxShuffleDeletionDist_def (n : ℕ) :
    maxShuffleDeletionDist n =
      (Finset.univ : Finset (Fin n → Bool)).sup
        (fun f ↦ shuffleDeletionDist (List.ofFn f)) := by rfl

/-- Every binary word of length $n$ has deletion distance at most `maxShuffleDeletionDist n`. -/
theorem shuffleDeletionDist_le_maxShuffleDeletionDist {n : ℕ} {w : List Bool} (hw : w.length = n) :
    shuffleDeletionDist w ≤ maxShuffleDeletionDist n := by
  subst hw
  let f : Fin w.length → Bool := fun i ↦ w[i.val]
  have hf : List.ofFn f = w := by simp [f]
  rw [maxShuffleDeletionDist_def]
  simpa [hf] using Finset.le_sup
    (f := fun g : Fin w.length → Bool ↦ shuffleDeletionDist (List.ofFn g)) (Finset.mem_univ f)

/-- For every length $n$, some binary word of length $n$ attains `maxShuffleDeletionDist n`. -/
theorem exists_word_shuffleDeletionDist_eq_maxShuffleDeletionDist (n : ℕ) :
    ∃ w : List Bool, w.length = n ∧ shuffleDeletionDist w = maxShuffleDeletionDist n := by
  obtain ⟨f, _, hsup⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n → Bool))
    Finset.univ_nonempty (fun g ↦ shuffleDeletionDist (List.ofFn g))
  exact ⟨List.ofFn f, List.length_ofFn, by rw [maxShuffleDeletionDist_def, hsup]⟩

/-- Number $S_2(n)$ of binary shuffle squares of length $2n$. -/
noncomputable def binaryShuffleSquareCount (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun w : Fin (2 * n) → Bool ↦ IsShuffleSquare (List.ofFn w)).card

theorem binaryShuffleSquareCount_def (n : ℕ) :
    binaryShuffleSquareCount n = by
      classical
      exact (Finset.univ.filter fun w : Fin (2 * n) → Bool ↦
        IsShuffleSquare (List.ofFn w)).card := by rfl

/-- **He--Huang--Nam--Thaper Conjecture** (X. He, E. Huang, I. Nam, and R. Thaper, *Shuffle Squares
and Reverse Shuffle Squares*, European J. Combin. 116 (2024), 103883): almost all even binary words
are shuffle squares, i.e., $\lim_{n \to \infty} S_2(n) / 2^{2n - 1} = 1$. -/
def HeHuangNamThaperConjecture : Prop :=
  Filter.Tendsto (fun n : ℕ ↦ (binaryShuffleSquareCount n : ℝ) / (2 ^ (2 * n - 1) : ℝ))
    Filter.atTop (nhds 1)

theorem heHuangNamThaperConjecture_def :
    HeHuangNamThaperConjecture ↔
      Filter.Tendsto (fun n : ℕ ↦ (binaryShuffleSquareCount n : ℝ) / (2 ^ (2 * n - 1) : ℝ))
        Filter.atTop (nhds 1) := by rfl

@[simp, grind =]
theorem heHuangNamThaperConjecture_iff :
    HeHuangNamThaperConjecture ↔
      Filter.Tendsto (fun n : ℕ ↦ (binaryShuffleSquareCount n : ℝ) / (2 ^ (2 * n - 1) : ℝ))
        Filter.atTop (nhds 1) := by rfl

/-- **Bukh--Basu--Ruciński Square-Root Deletion-Distance Conjecture** (B. Bukh, 2013; A. Basu and
A. Ruciński, *How far are ternary words from shuffle squares?*, Ars Math. Contemp. 25(3) (2024),
#P3.08): there exists $c > 0$ such that $g(n) \ge c \sqrt{n}$ for every $n \in \mathbb{N}$. -/
def BukhSqrtDeletionConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * Real.sqrt (n : ℝ) ≤ (maxShuffleDeletionDist n : ℝ)

theorem bukhSqrtDeletionConjecture_def :
    BukhSqrtDeletionConjecture ↔
      ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * Real.sqrt (n : ℝ) ≤ (maxShuffleDeletionDist n : ℝ) := by rfl

@[simp, grind =]
theorem bukhSqrtDeletionConjecture_iff :
    BukhSqrtDeletionConjecture ↔
      ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * Real.sqrt (n : ℝ) ≤ (maxShuffleDeletionDist n : ℝ) := by rfl

/-! ### Cutting distance to shuffle squares and cutting-distance conjectures -/

/-- A word $w$ can be cut into $c + 1$ consecutive blocks ($c$ cuts) and reassembled by permuting
those blocks into a shuffle square. -/
def CanCutToShuffleSquare {α : Type*} (w : List α) (c : ℕ) : Prop :=
  ∃ (B : List (List α)) (σ : Equiv.Perm (Fin B.length)),
    B.length = c + 1 ∧ B.flatten = w ∧
      IsShuffleSquare ((List.ofFn fun i : Fin B.length ↦ B[(σ i).val]).flatten)

theorem canCutToShuffleSquare_def {α : Type*} (w : List α) (c : ℕ) :
    CanCutToShuffleSquare w c ↔
      ∃ (B : List (List α)) (σ : Equiv.Perm (Fin B.length)),
        B.length = c + 1 ∧ B.flatten = w ∧
          IsShuffleSquare ((List.ofFn fun i : Fin B.length ↦ B[(σ i).val]).flatten) := by rfl

/-- Every shuffle square can be reassembled into a shuffle square with $0$ cuts. -/
theorem canCutToShuffleSquare_zero_of_isShuffleSquare {α : Type*} {w : List α}
    (h : IsShuffleSquare w) : CanCutToShuffleSquare w 0 :=
  ⟨[w], Equiv.refl _, rfl, by simp, by simpa [List.ofFn_succ] using h⟩

/-- Allowing one additional empty cut preserves `CanCutToShuffleSquare`. -/
theorem canCutToShuffleSquare_succ {α : Type*} {w : List α} {c : ℕ}
    (h : CanCutToShuffleSquare w c) : CanCutToShuffleSquare w (c + 1) := by
  obtain ⟨B, σ, hlen, hflat, hss⟩ := h
  let B' := B ++ [[]]
  have hB' : B.length + 1 = B'.length := by simp [B']
  let σ₀ : Equiv.Perm (Fin (B.length + 1)) :=
    { toFun := Fin.lastCases (Fin.last B.length) (fun i ↦ (σ i).castSucc)
      invFun := Fin.lastCases (Fin.last B.length) (fun i ↦ (σ.symm i).castSucc)
      left_inv := Fin.lastCases (by simp) (fun i ↦ by simp)
      right_inv := Fin.lastCases (by simp) (fun i ↦ by simp) }
  let σ' : Equiv.Perm (Fin B'.length) := Equiv.permCongr (finCongr hB') σ₀
  refine ⟨B', σ', by simp [B', hlen], by simp [B', hflat], ?_⟩
  have hreidx : (List.ofFn fun i : Fin B'.length ↦ B'[(σ' i).val]) =
      List.ofFn fun i : Fin (B.length + 1) ↦ B'[(σ₀ i).val] :=
    List.ext_getElem (by simp [hB']) fun j hj₁ _ ↦ by
      rw [List.getElem_ofFn, List.getElem_ofFn]
      have hj : j < B.length + 1 := by simp [B'] at hj₁; omega
      congr 1
  rw [hreidx, List.ofFn_succ', List.concat_eq_append]
  have hfront : (List.ofFn fun i : Fin B.length ↦ B'[(σ₀ i.castSucc).val]) =
      List.ofFn fun i : Fin B.length ↦ B[(σ i).val] :=
    List.ext_getElem (by simp) fun j hj₁ _ ↦ by
      rw [List.getElem_ofFn, List.getElem_ofFn]
      have hj : j < B.length := by simpa using hj₁
      have h0 : (σ₀ (Fin.castSucc ⟨j, hj⟩)).val = (σ ⟨j, hj⟩).val :=
        (congrArg Fin.val (Fin.lastCases_castSucc (motive := fun _ ↦ Fin (B.length + 1))
          ⟨j, hj⟩ : σ₀ (Fin.castSucc ⟨j, hj⟩) = (σ ⟨j, hj⟩).castSucc)).trans
          (Fin.val_castSucc (σ ⟨j, hj⟩))
      have hltB : (σ₀ (Fin.castSucc ⟨j, hj⟩)).val < B.length := by rw [h0]; exact (σ ⟨j, hj⟩).isLt
      dsimp only [B']; rw [List.getElem_append_left hltB]; simp only [h0]
  have hback : B'[(σ₀ (Fin.last B.length)).val]'(by simp [B', σ₀]) = [] := by
    have h0 : (σ₀ (Fin.last B.length)).val = B.length := by simp [σ₀]
    simp only [B', h0, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
  rw [hfront, hback, List.flatten_append, List.flatten_singleton, List.append_nil]; exact hss

private theorem exists_perm_equiv_of_perm {α : Type*} :
    ∀ {u w : List α}, u.Perm w →
      ∃ e : Fin u.length ≃ Fin w.length, ∀ i : Fin u.length, u[i.val] = w[(e i).val]
  | _, _, List.Perm.nil => ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | _, _, List.Perm.cons x h => by
    obtain ⟨e, he⟩ := exists_perm_equiv_of_perm h
    exact ⟨{ toFun := Fin.cases 0 (fun i ↦ (e i).succ)
             invFun := Fin.cases 0 (fun i ↦ (e.symm i).succ)
             left_inv := Fin.cases rfl (fun j ↦ by simp)
             right_inv := Fin.cases rfl (fun j ↦ by simp) },
      Fin.cases rfl (fun j ↦ by simpa using he j)⟩
  | _, _, List.Perm.swap x y l =>
    ⟨Equiv.swap 0 1, fun i ↦ by
      rcases i with ⟨_ | _ | k, hk⟩
      · rfl
      · rfl
      · have hsw : Equiv.swap (0 : Fin (l.length + 2)) 1 ⟨k + 2, hk⟩ = ⟨k + 2, hk⟩ :=
          Equiv.swap_apply_of_ne_of_ne (by intro h; simp [Fin.ext_iff] at h)
            (by intro h; simp [Fin.ext_iff] at h)
        simp only [show k + 1 + 1 = k + 2 from rfl, hsw]; rfl⟩
  | _, _, List.Perm.trans h₁ h₂ => by
    obtain ⟨e₁, he₁⟩ := exists_perm_equiv_of_perm h₁
    obtain ⟨e₂, he₂⟩ := exists_perm_equiv_of_perm h₂
    exact ⟨e₁.trans e₂, fun i ↦ (he₁ i).trans (he₂ (e₁ i))⟩

private theorem exists_perm_isShuffleSquare_of_isEvenWord {α : Type*} :
    ∀ n : ℕ, ∀ w : List α, w.length = n → IsEvenWord w →
      ∃ u : List α, u.Perm w ∧ IsShuffleSquare u
  | n, w, hlen, hev => by
    classical
    induction n using Nat.strong_induction_on generalizing w with
    | ind n ih =>
      cases w with
      | nil => exact ⟨[], List.Perm.nil, isShuffleSquare_nil⟩
      | cons a rest =>
        have ha_mem : a ∈ rest := by
          have hc := (isEvenWord_iff_forall_even_count (a :: rest)).mp hev a
          rw [List.count_cons_self] at hc; obtain ⟨m, hm⟩ := hc
          exact List.count_pos_iff.mp (by omega)
        obtain ⟨s, t, hst⟩ := List.mem_iff_append.mp ha_mem
        let rest' := s ++ t
        have hperm : rest.Perm (a :: rest') := by rw [hst]; exact List.perm_middle
        have hev' : IsEvenWord rest' := (isEvenWord_iff_forall_even_count rest').mpr fun b ↦ by
          have hc := (isEvenWord_iff_forall_even_count (a :: rest)).mp hev b
          rw [(List.Perm.cons a hperm).count_eq b] at hc
          by_cases hba : b = a
          · subst hba; simp only [List.count_cons_self] at hc
            obtain ⟨m, hm⟩ := hc; exact ⟨m - 1, by omega⟩
          · simpa [Ne.symm hba] using hc
        have hlen' : rest'.length < n := by have := hperm.length_eq; simp at hlen this; omega
        obtain ⟨u', hu'_perm, hu'_ss⟩ := ih rest'.length hlen' rest' rfl hev'
        exact ⟨[a, a] ++ u',
          (List.Perm.cons a (List.Perm.cons a hu'_perm)).trans (List.Perm.cons a hperm.symm),
          (IsSquareWord.isShuffleSquare
            ((isSquareWord_def [a, a]).mpr ⟨[a], List.cons_ne_nil a [], rfl⟩)).append hu'_ss⟩

private theorem flatten_map_singleton {α : Type*} :
    ∀ l : List α, (l.map fun x ↦ [x]).flatten = l
  | [] => rfl | x :: xs => congrArg (x :: ·) (flatten_map_singleton xs)

private theorem flatten_ofFn_singleton {α : Type*} (l : List α) :
    (List.ofFn fun i : Fin l.length ↦ [l[i.val]]).flatten = l := by
  induction l with | nil => rfl | cons a t ih => simp [List.ofFn_succ, ih]

/-- Every even word can be cut into finitely many blocks and reassembled into a shuffle square. -/
theorem exists_canCutToShuffleSquare_of_isEvenWord {α : Type*} {w : List α}
    (hev : IsEvenWord w) : ∃ c : ℕ, CanCutToShuffleSquare w c := by
  obtain ⟨u, hu_perm, hu_ss⟩ := exists_perm_isShuffleSquare_of_isEvenWord w.length w rfl hev
  cases hw : w with
  | nil => exact ⟨0, [[]], Equiv.refl _, rfl, rfl, isShuffleSquare_nil⟩
  | cons a rest =>
    rw [← hw]; obtain ⟨e, he⟩ := exists_perm_equiv_of_perm hu_perm
    let B : List (List α) := w.map fun x ↦ [x]
    have hB_len : B.length = w.length := List.length_map _
    have hlen_u : B.length = u.length := by rw [hB_len, hu_perm.length_eq]
    let σ : Equiv.Perm (Fin B.length) :=
      { toFun := fun i ↦ ⟨(e ⟨i.val, by have := i.isLt; omega⟩).val,
          by have := (e ⟨i.val, by have := i.isLt; omega⟩).isLt; omega⟩
        invFun := fun i ↦ ⟨(e.symm ⟨i.val, by have := i.isLt; omega⟩).val,
          by have := (e.symm ⟨i.val, by have := i.isLt; omega⟩).isLt; omega⟩
        left_inv := fun i ↦ by ext; simp
        right_inv := fun i ↦ by ext; simp }
    refine ⟨w.length - 1, B, σ, by rw [hB_len, hw]; simp, flatten_map_singleton w, ?_⟩
    have hof : (List.ofFn fun i : Fin B.length ↦ B[(σ i).val]) =
        List.ofFn fun i : Fin u.length ↦ [u[i.val]] := by
      refine List.ext_getElem (by simp [hlen_u]) fun k hk₁ _ ↦ ?_
      rw [List.getElem_ofFn, List.getElem_ofFn]
      have hk_u : k < u.length := by simpa [hlen_u] using hk₁
      have hb : B[(σ ⟨k, by omega⟩).val] = [w[(e ⟨k, hk_u⟩).val]'(e ⟨k, hk_u⟩).isLt] := by
        simp [B, σ]
      rw [hb, ← he ⟨k, hk_u⟩]
    rw [hof, flatten_ofFn_singleton]; exact hu_ss

/-- Cutting distance $c(W)$ to shuffle squares: minimum number of cuts needed to partition $w$ into
consecutive blocks that reassemble into a shuffle square (defaulting to $0$ when no such cut
exists, which never occurs on `IsEvenWord w` by `exists_canCutToShuffleSquare_of_isEvenWord`). -/
noncomputable def shuffleCuttingDist {α : Type*} (w : List α) : ℕ := by
  classical
  exact if h : ∃ c, CanCutToShuffleSquare w c then Nat.find h else 0

theorem shuffleCuttingDist_def {α : Type*} (w : List α) :
    shuffleCuttingDist w = by
      classical
      exact if h : ∃ c, CanCutToShuffleSquare w c then Nat.find h else 0 := by rfl

/-- Any $c$-cut reassembly of $w$ into a shuffle square bounds `shuffleCuttingDist w` by $c$. -/
theorem CanCutToShuffleSquare.shuffleCuttingDist_le {α : Type*} {w : List α} {c : ℕ}
    (h : CanCutToShuffleSquare w c) : shuffleCuttingDist w ≤ c := by
  classical
  rw [shuffleCuttingDist]; split_ifs with hex
  · exact Nat.find_le h
  · exact absurd ⟨c, h⟩ hex

/-- Lower-bound criterion for `shuffleCuttingDist w` on even words. -/
theorem le_shuffleCuttingDist_of_forall_not {α : Type*} {w : List α}
    (hev : IsEvenWord w) {c : ℕ} (hnot : ∀ k < c, ¬ CanCutToShuffleSquare w k) :
    c ≤ shuffleCuttingDist w := by
  classical
  rw [shuffleCuttingDist]; split_ifs
  · by_contra hlt; exact hnot _ (not_le.mp hlt) (Nat.find_spec ‹_›)
  · exact absurd (exists_canCutToShuffleSquare_of_isEvenWord hev) ‹_›

/-- An even word has cutting distance $0$ to shuffle squares if and only if it is already a shuffle
square. -/
theorem shuffleCuttingDist_eq_zero_iff {α : Type*} {w : List α} (hev : IsEvenWord w) :
    shuffleCuttingDist w = 0 ↔ IsShuffleSquare w := by
  refine ⟨fun h0 ↦ ?_, fun hss ↦ Nat.eq_zero_of_le_zero
    (canCutToShuffleSquare_zero_of_isShuffleSquare hss).shuffleCuttingDist_le⟩
  have hcut0 : CanCutToShuffleSquare w 0 := by
    by_contra hno
    have hge1 : 1 ≤ shuffleCuttingDist w :=
      le_shuffleCuttingDist_of_forall_not hev fun k hk ↦ by
        obtain rfl : k = 0 := by omega
        exact hno
    omega
  obtain ⟨B, σ, hlen, rfl, hss⟩ := hcut0
  rcases B with _ | ⟨B₀, _ | _⟩ <;> simp at hlen
  have hσ0 : (σ 0).val = 0 := by have hlt : (σ 0).val < 1 := (σ 0).isLt; omega
  simpa [List.ofFn_succ, hσ0] using hss

/-- **Binary Cutting Distance Conjecture** (J. Grytczuk, B. Pawlik, and A. Ruciński, *Shuffle
squares and nest-free graphs*, in WORDS 2025, Lecture Notes in Computer Science 15729 (2025),
166--178): every even binary word has cutting distance $c(W) \le 2$. -/
def CuttingDistanceConjecture : Prop := ∀ w : List Bool, IsEvenWord w → shuffleCuttingDist w ≤ 2

theorem cuttingDistanceConjecture_def :
    CuttingDistanceConjecture ↔
      ∀ w : List Bool, IsEvenWord w → shuffleCuttingDist w ≤ 2 := by rfl

@[simp, grind =]
theorem cuttingDistanceConjecture_iff :
    CuttingDistanceConjecture ↔
      ∀ w : List Bool, IsEvenWord w → shuffleCuttingDist w ≤ 2 := by rfl

/-- **$k$-ary Cutting Distance Conjecture** (J. Grytczuk, B. Pawlik, and A. Ruciński, *Shuffle
squares and nest-free graphs*, in WORDS 2025, Lecture Notes in Computer Science 15729 (2025),
166--178): for each $k \ge 2$, every even $k$-ary word has cutting distance $c(W) \le k$.
The proposition is retained as posed; see `Combinatorics.not_karyCuttingDistanceConjecture` in
`PaperLib.Combinatorics.Words.ShuffleSquare.Counting` for its disproof. -/
def KaryCuttingDistanceConjecture : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ w : List (Fin k), IsEvenWord w → shuffleCuttingDist w ≤ k

theorem karyCuttingDistanceConjecture_def :
    KaryCuttingDistanceConjecture ↔
      ∀ k : ℕ, 2 ≤ k → ∀ w : List (Fin k), IsEvenWord w → shuffleCuttingDist w ≤ k := by rfl

@[simp, grind =]
theorem karyCuttingDistanceConjecture_iff :
    KaryCuttingDistanceConjecture ↔
      ∀ k : ℕ, 2 ≤ k → ∀ w : List (Fin k), IsEvenWord w → shuffleCuttingDist w ≤ k := by rfl

/-- The $k$-ary cutting-distance conjecture implies the binary cutting-distance conjecture
($k = 2$). -/
theorem KaryCuttingDistanceConjecture.cuttingDistanceConjecture
    (h : KaryCuttingDistanceConjecture) : CuttingDistanceConjecture := by
  intro w hw
  let f : Bool → Fin 2 := fun b ↦ if b then 1 else 0
  let g : Fin 2 → Bool := fun i ↦ decide (i = 1)
  have hgf : ∀ b : Bool, g (f b) = b := fun b ↦ by cases b <;> rfl
  have hev' : IsEvenWord (w.map f) := (isEvenWord_iff_forall_even_count _).mpr fun a ↦ by
    rcases (by have := a.isLt; omega : a = 0 ∨ a = 1) with rfl | rfl
    · have hcnt : (w.map f).count 0 = w.count false := by
        clear hw; induction w with | nil => rfl | cons b t ih => cases b <;> simp [f, ih]
      rw [hcnt]; exact (isEvenWord_iff_forall_even_count w).mp hw false
    · have hcnt : (w.map f).count 1 = w.count true := by
        clear hw; induction w with | nil => rfl | cons b t ih => cases b <;> simp [f, ih]
      rw [hcnt]; exact (isEvenWord_iff_forall_even_count w).mp hw true
  have hle : shuffleCuttingDist (w.map f) ≤ 2 := h 2 le_rfl (w.map f) hev'
  obtain ⟨c, hc_cut⟩ : ∃ c ≤ 2, CanCutToShuffleSquare (w.map f) c := by
    classical
    rw [shuffleCuttingDist] at hle; split_ifs at hle with hex
    · exact ⟨Nat.find hex, hle, Nat.find_spec hex⟩
    · exact absurd (exists_canCutToShuffleSquare_of_isEvenWord hev') hex
  obtain ⟨hc2, B, σ, hlen, hflat, hss⟩ := hc_cut
  let B' := B.map (List.map g)
  have hB'_len : B'.length = B.length := List.length_map _
  let σ' : Equiv.Perm (Fin B'.length) := Equiv.permCongr (finCongr hB'_len.symm) σ
  have hcut_w : CanCutToShuffleSquare w c := by
    refine ⟨B', σ', hB'_len.trans hlen, ?_, ?_⟩
    · have hm := congrArg (List.map g) hflat
      rw [List.map_flatten, List.map_map] at hm
      simpa [B', show g ∘ f = id from funext hgf] using hm
    · have hss_map := hss.map g
      rw [List.map_flatten] at hss_map
      have hof : ((List.ofFn fun i : Fin B.length ↦ B[(σ i).val]).map (List.map g)) =
          List.ofFn fun i : Fin B'.length ↦ B'[(σ' i).val] :=
        List.ext_getElem (by simp [hB'_len]) fun j hj₁ _ ↦ by
          simp [B', σ']
      rwa [hof] at hss_map
  exact hcut_w.shuffleCuttingDist_le.trans hc2

end Combinatorics
