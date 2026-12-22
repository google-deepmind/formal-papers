module

public import PaperLib.Combinatorics.Words.SubwordPoset
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finsupp.Multiset
public import TauCeti.GroupTheory.Perm.Inversion

import Batteries.Data.List.Pairwise

/-!
# Schensted Standardization, Word Inversions, and Parity Signs

This module develops letter-occurrence partitions, abelian (Parikh) vectors, index-subset subword
extraction on `List S`, lexicographic normal forms, Schensted's standard permutation, word
inversion and co-inversion numbers, and the parity ($S$-sign) function of finite words over an
ordered alphabet:

1. **Letter-occurrence partitions, abelian vectors, and subword extraction**:
   `List.letterPositions w s` records the positions `i : Fin w.length` with `w.get i = s`, forming
   a pairwise-disjoint decomposition of `Finset.univ` of block sizes `w.count s`.
   `List.abelianVector w : S →₀ ℕ` packages letter multiplicities via `Multiset.toFinsupp` with
   additivity under `++`, invariance under `reverse` and `Perm`, and entry sum `w.length`.
   `List.extractSubword w I` extracts the subword at `I : Finset (Fin w.length)` in increasing
   index order and bridges directly to `Subword.extract`.
2. **Lexicographic normal form and Schensted standardization**:
   `List.lexNormalForm w` arranges the letters of `w` in non-decreasing order via `Tuple.sort`,
   preserving `Perm` and `abelianVector`. `List.stdPerm w := (Tuple.sort w.get).symm` is
   Schensted's standard permutation, uniquely characterized by ordering strictly smaller letters
   first (`List.stdPerm_lt_of_lt`) and breaking ties left-to-right (`List.stdPerm_lt_of_eq`,
   `List.stdPerm_lt_iff`, `List.eq_stdPerm_of_lt_iff`).
3. **Word inversions and fiberwise pair decomposition**:
   `List.wordInversions w` and `List.wordInvCount w` reuse `Finset.inversions` from `TauCeti`,
   satisfy the exact standardization bridge `w.wordInversions = Finset.univ.inversions w.stdPerm`,
   admit recursive `cons`/`append` decompositions, and decompose fiberwise over ordered letter
   pairs `a < b` in `w.toFinset ×ˢ w.toFinset` (`List.wordInvCount_eq_sum_pairs`).
4. **Co-inversions, reversal identities, order-reversing maps, and word signs**:
   `List.wordCoInversions` and `List.wordCoInvCount` count strictly increasing letter pairs,
   agreeing both with `w.reverse.wordInvCount` and with `(w.map φ).wordInvCount` for any strictly
   antitone map `φ` (`StrictAnti φ`). Partitioning all `(w.length).choose 2` index pairs yields
   the subtraction-free reversal identity `List.wordInvCount_add_reverse_add_sum_choose` and
   `List.wordInvCount_add_reverse`. Finally, `List.wordSign w := Equiv.Perm.sign w.stdPerm` equals
   `(-1 : ℤˣ) ^ w.wordInvCount` via `TauCeti.sign_eq_neg_one_pow_card_inversion`.

## Main declarations

- `List.letterPositions`, `List.mem_letterPositions`, `List.disjoint_letterPositions`,
  `List.pairwiseDisjoint_letterPositions`, `List.biUnion_letterPositions_toFinset`,
  `List.card_letterPositions`: letter-occurrence position sets and partition properties.
- `List.abelianVector`, `List.abelianVector_apply`, `List.abelianVector_append`,
  `List.abelianVector_reverse`, `List.abelianVector_eq_iff_perm`, `List.abelianVector_eq_of_perm`,
  `List.sum_abelianVector_eq_length`: abelian (Parikh) vector of a word.
- `List.extractSubword`, `List.length_extractSubword`, `List.get_extractSubword`,
  `List.toSubword_extractSubword`, `List.extractSubword_sublist`, `List.extractSubword_empty`,
  `List.extractSubword_univ`, `List.extractSubword_map`: index-subset subword extraction.
- `List.lexNormalForm`, `List.perm_lexNormalForm`, `List.abelianVector_lexNormalForm`,
  `List.pairwise_le_lexNormalForm`, `List.lexNormalForm_eq_mergeSort`,
  `List.lexNormalForm_eq_iff_perm`: lexicographic normal form.
- `List.stdPerm`, `List.stdPerm_lt_of_lt`, `List.stdPerm_lt_of_eq`, `List.stdPerm_lt_iff`,
  `List.eq_stdPerm_of_lt_iff`, `List.eq_stdPerm_iff`, `List.stdPerm_ofFn_perm`:
  Schensted standardization and uniqueness.
- `List.wordInversions`, `List.wordInvCount`, `List.wordInversions_eq_inversions_stdPerm`,
  `List.wordInvCount_eq_card_inversions_stdPerm`, `List.wordInvCount_nil`,
  `List.wordInvCount_singleton`, `List.wordInvCount_cons`, `List.wordInvCount_append`,
  `List.wordInvCount_eq_sum_pairs`: word inversions and fiberwise pair sum.
- `List.wordCoInversions`, `List.wordCoInvCount`, `List.wordInvCount_map_of_strictAnti`,
  `List.wordCoInvCount_eq_wordInvCount_reverse`,
  `List.wordInvCount_map_eq_wordInvCount_reverse_of_strictAnti`,
  `List.wordInvCount_map_orderIso_dual`, `List.wordInvCount_map_finRev`,
  `List.wordInvCount_add_reverse_add_sum_choose`, `List.wordInvCount_add_reverse`,
  `List.wordSign`, `List.wordSign_eq_neg_one_pow_wordInvCount`, `List.wordSign_ofFn_perm`,
  `List.wordSign_reverse`, `List.wordInvCount_witness_fin3`: co-inversions, reversal and
  strictly antitone invariance, word parity sign, and concrete `Fin 3` witness.
-/

@[expose] public section

namespace List

section LetterPositionsAndAbelianVector

variable {S T : Type*}

section DecidableEq

variable [DecidableEq S]

/-- Finite set of positions `i : Fin w.length` at which `w : List S` has letter `w.get i = s`. -/
def letterPositions (w : List S) (s : S) : Finset (Fin w.length) :=
  Finset.univ.filter fun i : Fin w.length ↦ w.get i = s

lemma letterPositions_def (w : List S) (s : S) :
    w.letterPositions s = Finset.univ.filter fun i : Fin w.length ↦ w.get i = s := rfl

@[simp, grind =]
theorem mem_letterPositions {w : List S} {s : S} {i : Fin w.length} :
    i ∈ w.letterPositions s ↔ w.get i = s := by simp [letterPositions]

/-- Distinct letters occupy disjoint position sets in any finite word `w : List S`. -/
theorem disjoint_letterPositions {w : List S} {s t : S} (hst : s ≠ t) :
    _root_.Disjoint (w.letterPositions s) (w.letterPositions t) := by
  rw [Finset.disjoint_left]; intro i hs ht
  exact hst ((mem_letterPositions.mp hs).symm.trans (mem_letterPositions.mp ht))

/-- The letter-position sets of `w : List S` are pairwise disjoint across any set of letters. -/
theorem pairwiseDisjoint_letterPositions (w : List S) (A : Set S) :
    A.PairwiseDisjoint w.letterPositions := fun _ _ _ _ hne ↦ disjoint_letterPositions hne

/-- The disjoint union of `w.letterPositions s` over `w.toFinset` equals `Finset.univ`. -/
@[simp]
theorem biUnion_letterPositions_toFinset (w : List S) :
    w.toFinset.biUnion w.letterPositions = Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, mem_toFinset, mem_letterPositions, Finset.mem_univ, iff_true]
  exact ⟨w.get i, w.get_mem i, rfl⟩

/-- If every letter occurring in `w` lies in `A : Finset S`, the union of `w.letterPositions s`
for `s ∈ A` is `Finset.univ`. -/
theorem biUnion_letterPositions_eq_univ {w : List S} {A : Finset S} (hA : ∀ s ∈ w, s ∈ A) :
    A.biUnion w.letterPositions = Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, mem_letterPositions, Finset.mem_univ, iff_true]
  exact ⟨w.get i, hA _ (w.get_mem i), rfl⟩

/-- On a finite alphabet, the union of `w.letterPositions s` over all `s : S` is `Finset.univ`. -/
@[simp]
theorem biUnion_univ_letterPositions [Fintype S] (w : List S) :
    Finset.univ.biUnion w.letterPositions = Finset.univ :=
  w.biUnion_letterPositions_eq_univ fun _ _ ↦ Finset.mem_univ _

/-- The number of positions `i : Fin w.length` with `w.get i = s` equals `w.count s`. -/
@[simp, grind =]
theorem card_letterPositions (w : List S) (s : S) :
    (w.letterPositions s).card = w.count s := by
  induction w with
  | nil => simp [letterPositions]
  | cons a w ih =>
    change (Finset.univ.filter fun i : Fin (w.length + 1) ↦ (a :: w).get i = s).card =
      count s (a :: w)
    rw [Finset.card_filter, Fin.sum_univ_succ]
    have hsucc (j : Fin w.length) : (a :: w).get j.succ = w.get j := rfl
    simp only [get_cons_zero, hsucc, ← Finset.card_filter, count_cons]
    rw [← letterPositions_def, ih]
    by_cases ha : a = s <;> simp [ha, Nat.add_comm]

@[simp]
theorem letterPositions_eq_empty_iff {w : List S} {s : S} :
    w.letterPositions s = ∅ ↔ s ∉ w := by
  rw [← Finset.card_eq_zero, card_letterPositions, count_eq_zero]

theorem letterPositions_nonempty_iff {w : List S} {s : S} :
    (w.letterPositions s).Nonempty ↔ s ∈ w := by
  rw [← Finset.ne_empty_iff_nonempty, ne_eq, letterPositions_eq_empty_iff, not_not]

/-- The abelian vector (Parikh vector) of a finite word `w : List S`, recording the multiplicity
`w.count s` of each letter `s : S` as a finitely supported function `S →₀ ℕ`. -/
def abelianVector (w : List S) : S →₀ ℕ := Multiset.toFinsupp (w : Multiset S)

lemma abelianVector_def (w : List S) : w.abelianVector = Multiset.toFinsupp (w : Multiset S) := rfl

@[simp, grind =]
theorem abelianVector_apply (w : List S) (s : S) : w.abelianVector s = w.count s :=
  Multiset.coe_count s w

@[simp, grind =]
theorem support_abelianVector (w : List S) : w.abelianVector.support = w.toFinset := by
  ext s; simp [Finsupp.mem_support_iff, count_eq_zero]

@[simp, grind =]
theorem abelianVector_nil : ([] : List S).abelianVector = 0 := by ext s; simp

@[grind =]
theorem abelianVector_singleton (s : S) : ([s] : List S).abelianVector = Finsupp.single s 1 := by
  simp [abelianVector]

@[simp, grind =]
theorem abelianVector_cons (s : S) (w : List S) :
    (s :: w).abelianVector = Finsupp.single s 1 + w.abelianVector := by
  ext t
  rw [abelianVector_apply, add_apply, ← abelianVector_singleton,
    abelianVector_apply, abelianVector_apply, ← singleton_append, count_append]

@[simp, grind =]
theorem abelianVector_append (u v : List S) :
    (u ++ v).abelianVector = u.abelianVector + v.abelianVector := by
  ext t; simp [count_append]

@[simp, grind =]
theorem abelianVector_reverse (w : List S) : w.reverse.abelianVector = w.abelianVector := by
  ext s; simp

/-- Two finite words are permutations of one another iff they have the same abelian vector. -/
theorem abelianVector_eq_iff_perm {u v : List S} :
    u.abelianVector = v.abelianVector ↔ u.Perm v := by
  rw [abelianVector, abelianVector, EmbeddingLike.apply_eq_iff_eq, Multiset.coe_eq_coe]

/-- Permuting the letters of a word preserves its abelian vector. -/
theorem abelianVector_eq_of_perm {u v : List S} (h : u.Perm v) :
    u.abelianVector = v.abelianVector := abelianVector_eq_iff_perm.mpr h

/-- The sum of the entries of the abelian vector of `w` equals the length `w.length`. -/
@[simp, grind =]
theorem sum_abelianVector_eq_length (w : List S) :
    (w.abelianVector.sum fun _ c ↦ c) = w.length := by
  simpa [abelianVector, Function.id_def] using Multiset.toFinsupp_sum_eq (w : Multiset S)

end DecidableEq

/-- Subword extracted from `w : List S` at a finite set of positions `I : Finset (Fin w.length)`
listed in strictly increasing index order. -/
def extractSubword (w : List S) (I : Finset (Fin w.length)) : List S :=
  List.ofFn fun k : Fin I.card ↦ w.get (I.orderEmbOfFin rfl k)

lemma extractSubword_def (w : List S) (I : Finset (Fin w.length)) :
    w.extractSubword I = List.ofFn fun k : Fin I.card ↦ w.get (I.orderEmbOfFin rfl k) := rfl

@[simp, grind =]
theorem length_extractSubword (w : List S) (I : Finset (Fin w.length)) :
    (w.extractSubword I).length = I.card := by simp [extractSubword]

@[simp, grind =]
theorem getElem_extractSubword (w : List S) (I : Finset (Fin w.length)) (k : ℕ)
    (hk : k < (w.extractSubword I).length) :
    (w.extractSubword I)[k] =
      w.get (I.orderEmbOfFin rfl ⟨k, by simpa [length_extractSubword] using hk⟩) := by
  simp [extractSubword]

@[grind =]
theorem get_extractSubword (w : List S) (I : Finset (Fin w.length))
    (k : Fin (w.extractSubword I).length) :
    (w.extractSubword I).get k =
      w.get (I.orderEmbOfFin rfl (k.cast (w.length_extractSubword I))) := by
  rw [get_eq_getElem, getElem_extractSubword]; rfl

/-- Bridge between `List.extractSubword` and `Subword.extract` from `SubwordPoset`. -/
theorem toSubword_extractSubword (w : List S) (I : Finset (Fin w.length)) :
    Subword.toSubword (w.extractSubword I) = (Subword.toSubword w).extract I := rfl

theorem extractSubword_eq_ofSubword_extract (w : List S) (I : Finset (Fin w.length)) :
    w.extractSubword I = Subword.ofSubword ((Subword.toSubword w).extract I) := rfl

/-- Every extracted subword `w.extractSubword I` is a scattered sublist (`<+`) of `w`. -/
theorem extractSubword_sublist (w : List S) (I : Finset (Fin w.length)) :
    w.extractSubword I <+ w :=
  Subword.le_iff.mp ((Subword.toSubword w).extract_le I)

theorem extractSubword_sublist_of_subset (w : List S) {I J : Finset (Fin w.length)}
    (hIJ : I ⊆ J) : w.extractSubword I <+ w.extractSubword J :=
  Subword.le_iff.mp (Subword.extract_mono (Subword.toSubword w) hIJ)

@[simp, grind =]
theorem extractSubword_empty (w : List S) : w.extractSubword ∅ = [] := by simp [extractSubword]

@[simp, grind =]
theorem extractSubword_univ (w : List S) : w.extractSubword Finset.univ = w := by
  have hex := Subword.extract_img (SubwordEmbedding.refl (Subword.toSubword w))
  rw [SubwordEmbedding.img_refl] at hex
  exact Subword.ofSubword_inj.mpr hex

@[simp, grind =]
theorem extractSubword_map (f : S → T) (w : List S) (I : Finset (Fin w.length)) :
    (w.map f).extractSubword (I.map (finCongr (w.length_map f).symm).toEmbedding) =
      (w.extractSubword I).map f := by
  have hcard : (I.map (finCongr (w.length_map f).symm).toEmbedding).card = I.card :=
    Finset.card_map _
  have hord :
      (I.map (finCongr (w.length_map f).symm).toEmbedding).orderEmbOfFin hcard =
        (I.orderEmbOfFin rfl).trans (Fin.castOrderIso (w.length_map f).symm).toOrderEmbedding := by
    symm
    refine Finset.orderEmbOfFin_unique' hcard fun k ↦ ?_
    simp [Fin.castOrderIso]
  refine ext_getElem (by simp [hcard]) fun k hk₁ hk₂ ↦ ?_
  rw [getElem_extractSubword, getElem_map, getElem_extractSubword]
  have hkI : k < I.card := by simpa using hk₂
  have happ := congrArg (fun g : Fin I.card ↪o Fin (w.map f).length ↦ g ⟨k, hkI⟩) hord
  have hlhs :
      (I.map (finCongr (w.length_map f).symm).toEmbedding).orderEmbOfFin rfl
          ⟨k, by simpa using hk₁⟩ =
        (I.map (finCongr (w.length_map f).symm).toEmbedding).orderEmbOfFin hcard ⟨k, hkI⟩ := by
    simp [Finset.orderEmbOfFin_apply]
  rw [hlhs, happ]; simp [Fin.castOrderIso]

end LetterPositionsAndAbelianVector

section StandardizationAndInversions

variable {S T : Type*} [LinearOrder S] [LinearOrder T]

/-- The lexicographic normal form (non-decreasing rearrangement) $\overline{w}$ of a finite word
`w : List S`, formed by arranging the letters of `w` via `Tuple.sort`. -/
def lexNormalForm (w : List S) : List S :=
  List.ofFn fun i : Fin w.length ↦ w.get (Tuple.sort w.get i)

lemma lexNormalForm_def (w : List S) :
    w.lexNormalForm = List.ofFn fun i : Fin w.length ↦ w.get (Tuple.sort w.get i) := rfl

@[simp, grind =]
theorem length_lexNormalForm (w : List S) : w.lexNormalForm.length = w.length := by
  simp [lexNormalForm]

@[simp, grind =]
theorem getElem_lexNormalForm (w : List S) (i : ℕ) (hi : i < w.lexNormalForm.length) :
    w.lexNormalForm[i] =
      w.get (Tuple.sort w.get ⟨i, by simpa [length_lexNormalForm] using hi⟩) := by
  simp [lexNormalForm]

@[grind =]
theorem get_lexNormalForm (w : List S) (i : Fin w.lexNormalForm.length) :
    w.lexNormalForm.get i = w.get (Tuple.sort w.get (i.cast w.length_lexNormalForm)) := by
  rw [get_eq_getElem, getElem_lexNormalForm]; rfl

/-- `w.lexNormalForm` is a permutation of `w`. -/
theorem perm_lexNormalForm (w : List S) : w.lexNormalForm.Perm w := by
  simpa only [lexNormalForm_def, Function.comp_def, ofFn_get] using
    (Tuple.sort w.get).ofFn_comp_perm w.get

/-- `w.lexNormalForm` has the same abelian vector as `w`. -/
@[simp, grind =]
theorem abelianVector_lexNormalForm (w : List S) :
    w.lexNormalForm.abelianVector = w.abelianVector :=
  abelianVector_eq_of_perm w.perm_lexNormalForm

@[simp, grind =]
theorem count_lexNormalForm (w : List S) (s : S) : w.lexNormalForm.count s = w.count s :=
  w.perm_lexNormalForm.count_eq s

/-- The letters of `w.lexNormalForm` are sorted in non-decreasing order (`Pairwise (· ≤ ·)`). -/
theorem pairwise_le_lexNormalForm (w : List S) : w.lexNormalForm.Pairwise (· ≤ ·) :=
  (Tuple.monotone_sort w.get).sortedLE_ofFn.pairwise

/-- `w.lexNormalForm` coincides with `w.mergeSort (· ≤ ·)`. -/
theorem lexNormalForm_eq_mergeSort (w : List S) : w.lexNormalForm = w.mergeSort (· ≤ ·) :=
  (w.perm_lexNormalForm.trans (w.mergeSort_perm _).symm).eq_of_pairwise'
    w.pairwise_le_lexNormalForm (pairwise_mergeSort' (· ≤ ·) w)

/-- Two finite words are permutations of each other iff their lexicographic normal forms agree. -/
theorem lexNormalForm_eq_iff_perm {u v : List S} :
    u.lexNormalForm = v.lexNormalForm ↔ u.Perm v :=
  ⟨fun h ↦ u.perm_lexNormalForm.symm.trans (h ▸ v.perm_lexNormalForm), fun h ↦
    ((u.perm_lexNormalForm.trans h).trans v.perm_lexNormalForm.symm).eq_of_pairwise'
      u.pairwise_le_lexNormalForm v.pairwise_le_lexNormalForm⟩

/-- A word equals its own lexicographic normal form iff its letters are non-decreasing. -/
theorem lexNormalForm_eq_self_iff {w : List S} : w.lexNormalForm = w ↔ w.Pairwise (· ≤ ·) :=
  ⟨fun h ↦ h ▸ w.pairwise_le_lexNormalForm,
    fun h ↦ w.perm_lexNormalForm.eq_of_pairwise' w.pairwise_le_lexNormalForm h⟩

@[simp, grind =]
theorem lexNormalForm_nil : ([] : List S).lexNormalForm = [] := by simp [lexNormalForm]

@[simp, grind =]
theorem lexNormalForm_singleton (s : S) : ([s] : List S).lexNormalForm = [s] :=
  lexNormalForm_eq_self_iff.mpr (pairwise_singleton _ s)

@[simp, grind =]
theorem lexNormalForm_idem (w : List S) : w.lexNormalForm.lexNormalForm = w.lexNormalForm :=
  lexNormalForm_eq_self_iff.mpr w.pairwise_le_lexNormalForm

@[simp, grind =]
theorem lexNormalForm_reverse (w : List S) : w.reverse.lexNormalForm = w.lexNormalForm :=
  lexNormalForm_eq_iff_perm.mpr (reverse_perm w)

/-- Schensted's standard permutation $\mathrm{std}(w) \in \mathfrak{S}_{|w|}$ of a finite word
`w : List S`, defined as `(Tuple.sort w.get).symm` so that `w.stdPerm` orders positions primarily
by strictly smaller letter and breaks ties from left to right. -/
def stdPerm (w : List S) : Equiv.Perm (Fin w.length) := (Tuple.sort w.get).symm

lemma stdPerm_def (w : List S) : w.stdPerm = (Tuple.sort w.get).symm := rfl

@[simp, grind =]
theorem symm_stdPerm (w : List S) : w.stdPerm.symm = Tuple.sort w.get := rfl

@[simp, grind =]
theorem inv_stdPerm (w : List S) : w.stdPerm⁻¹ = Tuple.sort w.get := rfl

/-- Acting on `w` by `w.stdPerm.symm` recovers the lexicographic normal form `w.lexNormalForm`. -/
theorem ofFn_get_comp_symm_stdPerm (w : List S) :
    List.ofFn (fun i : Fin w.length ↦ w.get (w.stdPerm.symm i)) = w.lexNormalForm := rfl

/-- Strictly smaller letters receive strictly smaller standardized positions under `w.stdPerm`. -/
theorem stdPerm_lt_of_lt {w : List S} {i j : Fin w.length} (h : w.get i < w.get j) :
    w.stdPerm i < w.stdPerm j := by
  by_contra hnot
  have hmono := Tuple.monotone_sort w.get (le_of_not_gt hnot)
  simp only [Function.comp_apply, ← symm_stdPerm, Equiv.symm_apply_apply] at hmono
  exact not_le_of_gt h hmono

/-- Equal letters preserve their left-to-right relative order under `w.stdPerm`. -/
theorem stdPerm_lt_of_eq {w : List S} {i j : Fin w.length} (hij : i < j)
    (heq : w.get i = w.get j) : w.stdPerm i < w.stdPerm j := by
  have hle : w.stdPerm i ≤ w.stdPerm j :=
    (Tuple.isStable_iff w.get (Tuple.sort w.get)).mp (Tuple.isStable_sort w.get) heq |>.mp hij.le
  exact lt_of_le_of_ne hle (w.stdPerm.injective.ne hij.ne)

/-- Complete strict-order characterization of Schensted's standard permutation `w.stdPerm`. -/
@[simp, grind =]
theorem stdPerm_lt_iff {w : List S} {i j : Fin w.length} :
    w.stdPerm i < w.stdPerm j ↔ w.get i < w.get j ∨ (w.get i = w.get j ∧ i < j) := by
  refine ⟨fun hlt ↦ ?_,
    fun h ↦ h.elim w.stdPerm_lt_of_lt fun ⟨heq, hij⟩ ↦ w.stdPerm_lt_of_eq hij heq⟩
  rcases lt_trichotomy (w.get i) (w.get j) with h | h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hij
    · exact absurd hlt (lt_irrefl _)
    · exact absurd (w.stdPerm_lt_of_eq hji h.symm) (asymm hlt)
  · exact absurd (w.stdPerm_lt_of_lt h) (asymm hlt)

/-- Non-strict order characterization of Schensted's standard permutation `w.stdPerm`. -/
theorem stdPerm_le_iff {w : List S} {i j : Fin w.length} :
    w.stdPerm i ≤ w.stdPerm j ↔ w.get i < w.get j ∨ (w.get i = w.get j ∧ i ≤ j) := by
  rcases eq_or_ne i j with rfl | hne
  · simp
  · have hiff : i ≤ j ↔ i < j := ⟨fun h ↦ lt_of_le_of_ne h hne, le_of_lt⟩
    have hiff' : w.stdPerm i ≤ w.stdPerm j ↔ w.stdPerm i < w.stdPerm j :=
      ⟨fun h ↦ lt_of_le_of_ne h (w.stdPerm.injective.ne hne), le_of_lt⟩
    rw [hiff, hiff', stdPerm_lt_iff]

/-- Uniqueness of Schensted standardization: `w.stdPerm` is the unique permutation of
`Fin w.length` satisfying the strict lexicographic tie-breaking condition on `(w.get i, i)`. -/
theorem eq_stdPerm_of_lt_iff {w : List S} {σ : Equiv.Perm (Fin w.length)}
    (hσ : ∀ i j : Fin w.length, σ i < σ j ↔ w.get i < w.get j ∨ (w.get i = w.get j ∧ i < j)) :
    σ = w.stdPerm := by
  have hrel (i j : Fin w.length) : σ i < σ j ↔ w.stdPerm i < w.stdPerm j :=
    (hσ i j).trans w.stdPerm_lt_iff.symm
  let e : Fin w.length ≃o Fin w.length :=
    { toEquiv := σ.symm.trans w.stdPerm
      map_rel_iff' := fun {a b} ↦ by
        rcases eq_or_ne (σ.symm a) (σ.symm b) with h | hne
        · obtain rfl := σ.symm.injective h; simp
        · simp only [Equiv.trans_apply]
          rw [le_iff_lt_or_eq, le_iff_lt_or_eq, ← hrel]
          simp [w.stdPerm.injective.eq_iff, σ.symm.injective.eq_iff] }
  have he : e = OrderIso.refl (Fin w.length) := Subsingleton.elim _ _
  ext1 i
  simpa [e] using (congrArg (fun f : Fin w.length ≃o Fin w.length ↦ f (σ i)) he).symm

/-- `σ = w.stdPerm` if and only if `σ` satisfies the strict tie-breaking order characterization. -/
theorem eq_stdPerm_iff {w : List S} {σ : Equiv.Perm (Fin w.length)} :
    σ = w.stdPerm ↔
      ∀ i j : Fin w.length, σ i < σ j ↔ w.get i < w.get j ∨ (w.get i = w.get j ∧ i < j) :=
  ⟨fun h _ _ ↦ h ▸ w.stdPerm_lt_iff, eq_stdPerm_of_lt_iff⟩

/-- A word has trivial standard permutation `1` if and only if its letters are non-decreasing. -/
theorem stdPerm_eq_one_iff {w : List S} : w.stdPerm = 1 ↔ w.Pairwise (· ≤ ·) := by
  rw [eq_comm, eq_stdPerm_iff, pairwise_iff_get]
  constructor
  · intro h i j hij
    rcases le_or_gt (w.get i) (w.get j) with hle | hgt
    · exact hle
    · exact absurd hij (asymm (by simpa using (h j i).mpr (Or.inl hgt)))
  · intro h i j
    simp only [Equiv.Perm.coe_one, id_eq]
    refine ⟨fun hij ↦ (lt_or_eq_of_le (h i j hij)).elim Or.inl fun heq ↦ Or.inr ⟨heq, hij⟩, ?_⟩
    rintro (hlt | ⟨_, hij⟩)
    · rcases lt_trichotomy i j with hij | rfl | hji
      · exact hij
      · exact absurd hlt (lt_irrefl _)
      · exact absurd (h j i hji) (not_le_of_gt hlt)
    · exact hij

/-- For a permutation `π : Equiv.Perm (Fin m)` viewed as a duplicate-free word `List.ofFn π`,
the standard permutation (conjugated along `finCongr`) is `π` itself. -/
theorem stdPerm_ofFn_perm {m : ℕ} (π : Equiv.Perm (Fin m)) :
    (List.ofFn π).stdPerm = (finCongr (length_ofFn (f := π))).symm.permCongr π := by
  symm; rw [eq_stdPerm_iff]; intro i j
  have hcast : ∀ a b : Fin m,
      (finCongr (length_ofFn (f := π))).symm a <
        (finCongr (length_ofFn (f := π))).symm b ↔ a < b := fun _ _ ↦ Iff.rfl
  simp only [Equiv.permCongr_apply, Equiv.symm_symm, finCongr_apply, get_ofFn, hcast,
    π.injective.eq_iff]
  refine ⟨Or.inl, ?_⟩
  rintro (h | ⟨heq, hij⟩)
  · exact h
  · exact absurd (Fin.ext (by simpa [Fin.ext_iff] using heq)) hij.ne

/-- The finite set of inversions of a word `w : List S`: pairs `(i, j)` of positions with
`i < j` and `w.get j < w.get i`, reusing `Finset.inversions` from `TauCeti`. -/
def wordInversions (w : List S) : Finset (Fin w.length × Fin w.length) :=
  Finset.univ.inversions fun i : Fin w.length ↦ w.get i

lemma wordInversions_def (w : List S) :
    w.wordInversions = Finset.univ.inversions fun i : Fin w.length ↦ w.get i := rfl

@[simp, grind =]
theorem mem_wordInversions {w : List S} {p : Fin w.length × Fin w.length} :
    p ∈ w.wordInversions ↔ p.1 < p.2 ∧ w.get p.2 < w.get p.1 := by simp [wordInversions]

/-- The inversion number $\mathrm{inv}(w)$ of a finite word `w : List S`. -/
def wordInvCount (w : List S) : ℕ := w.wordInversions.card

lemma wordInvCount_def (w : List S) : w.wordInvCount = w.wordInversions.card := rfl

/-- **Key standardization bridge**: a finite word `w` has the exact same inversion set as its
Schensted standard permutation `w.stdPerm`. -/
theorem wordInversions_eq_inversions_stdPerm (w : List S) :
    w.wordInversions = Finset.univ.inversions w.stdPerm := by
  ext ⟨i, j⟩
  simp only [mem_wordInversions, Finset.mem_inversions, Finset.mem_univ, true_and, stdPerm_lt_iff]
  exact ⟨fun ⟨hij, hgt⟩ ↦ ⟨hij, Or.inl hgt⟩,
    fun ⟨hij, h⟩ ↦ h.elim (fun hgt ↦ ⟨hij, hgt⟩) fun ⟨_, hji⟩ ↦ absurd hji (asymm hij)⟩

/-- The inversion number `w.wordInvCount` equals the permutation inversion count of `w.stdPerm`. -/
theorem wordInvCount_eq_card_inversions_stdPerm (w : List S) :
    w.wordInvCount = (Finset.univ.inversions w.stdPerm).card := by
  rw [wordInvCount_def, w.wordInversions_eq_inversions_stdPerm]

/-- A word has zero inversions iff its letters are non-decreasing (`Pairwise (· ≤ ·)`). -/
@[simp, grind =]
theorem wordInvCount_eq_zero_iff {w : List S} : w.wordInvCount = 0 ↔ w.Pairwise (· ≤ ·) := by
  rw [wordInvCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, pairwise_iff_get]
  refine ⟨fun h i j hij ↦ by_contra fun hnot ↦
    h (i, j) (mem_wordInversions.mpr ⟨hij, lt_of_not_ge hnot⟩), ?_⟩
  rintro h ⟨i, j⟩ hp
  obtain ⟨hij, hgt⟩ := mem_wordInversions.mp hp
  exact not_le_of_gt hgt (h i j hij)

@[simp, grind =]
theorem wordInvCount_nil : ([] : List S).wordInvCount = 0 :=
  wordInvCount_eq_zero_iff.mpr Pairwise.nil

@[grind =]
theorem wordInvCount_singleton (s : S) : ([s] : List S).wordInvCount = 0 :=
  wordInvCount_eq_zero_iff.mpr (pairwise_singleton _ s)

@[simp, grind =]
theorem wordInvCount_lexNormalForm (w : List S) : w.lexNormalForm.wordInvCount = 0 :=
  wordInvCount_eq_zero_iff.mpr w.pairwise_le_lexNormalForm

/-- Prepending a letter `a` to `w` adds the count of letters in `w` strictly smaller than `a`. -/
@[simp, grind =]
theorem wordInvCount_cons (a : S) (w : List S) :
    (a :: w).wordInvCount = w.countP (· < a) + w.wordInvCount := by
  have hcard := Finset.card_univ_inversions_eq_comp_succAbove (a :: w).get 0
  have hcomp : (a :: w).get ∘ Fin.succAbove 0 = w.get := funext fun _ ↦ rfl
  have h0 : (Finset.univ.filter fun i : Fin (w.length + 1) ↦
      i < 0 ∧ (a :: w).get 0 < (a :: w).get i).card = 0 := by simp
  have hfirst : (Finset.univ.filter fun j : Fin (w.length + 1) ↦
      0 < j ∧ (a :: w).get j < (a :: w).get 0).card = w.countP (· < a) := by
    rw [Finset.card_filter, Fin.sum_univ_succ]
    have hsucc (j : Fin w.length) : (a :: w).get j.succ = w.get j := rfl
    simp only [lt_self_iff_false, false_and, ite_false, zero_add, Fin.succ_pos, true_and,
      get_cons_zero, hsucc, ← Finset.card_filter]
    clear hcard hcomp h0 hsucc
    induction w with
    | nil => simp
    | cons b u ih =>
      change (Finset.univ.filter fun j : Fin (u.length + 1) ↦ (b :: u).get j < a).card =
        countP (· < a) (b :: u)
      rw [Finset.card_filter, Fin.sum_univ_succ]
      have hsucc' (k : Fin u.length) : (b :: u).get k.succ = u.get k := rfl
      simp only [get_cons_zero, hsucc', ← Finset.card_filter, ih, countP_cons]
      by_cases hba : b < a <;> simp [hba, Nat.add_comm]
  rw [wordInvCount_def, wordInversions_def]
  change (Finset.univ.inversions (a :: w).get).card = _
  rw [hcard, hcomp, h0, add_zero, hfirst, ← wordInversions_def, ← wordInvCount_def, Nat.add_comm]

/-- Concatenating `u` and `v` decomposes inversions into internal inversions of `u`, internal
inversions of `v`, and cross-inversions `(x, y)` with `x ∈ u`, `y ∈ v`, and `y < x`. -/
theorem wordInvCount_append (u v : List S) :
    (u ++ v).wordInvCount =
      u.wordInvCount + v.wordInvCount + (u.map fun x ↦ v.countP (· < x)).sum := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [cons_append, wordInvCount_cons, ih, wordInvCount_cons, countP_append, map_cons, sum_cons]
    omega

/-- Decomposition of `w.wordInvCount` as a fiberwise sum over ordered letter pairs `(a, b)` in
`w.toFinset ×ˢ w.toFinset` with `a < b`, counting position pairs `i < j` with `w.get i = b` and
`w.get j = a`. -/
theorem wordInvCount_eq_sum_pairs (w : List S) :
    w.wordInvCount =
      ∑ p ∈ (w.toFinset ×ˢ w.toFinset).filter (fun p : S × S ↦ p.1 < p.2),
        (Finset.univ.filter fun ij : Fin w.length × Fin w.length ↦
          ij.1 < ij.2 ∧ w.get ij.1 = p.2 ∧ w.get ij.2 = p.1).card := by
  let g : Fin w.length × Fin w.length → S × S := fun ij ↦ (w.get ij.2, w.get ij.1)
  let P : Finset (S × S) := (w.toFinset ×ˢ w.toFinset).filter fun p : S × S ↦ p.1 < p.2
  have hmaps : ∀ ij ∈ w.wordInversions, g ij ∈ P := fun ij hij ↦ by
    simp only [P, g, Finset.mem_filter, Finset.mem_product, mem_toFinset]
    exact ⟨⟨w.get_mem ij.2, w.get_mem ij.1⟩, (mem_wordInversions.mp hij).2⟩
  rw [wordInvCount_def, Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun p hp ↦ congrArg Finset.card ?_
  ext ij
  simp only [Finset.mem_filter, mem_wordInversions, Finset.mem_univ, true_and, g, Prod.ext_iff]
  obtain ⟨_, hplt⟩ := Finset.mem_filter.mp hp
  exact ⟨fun ⟨⟨hij, _⟩, h2, h1⟩ ↦ ⟨hij, h1, h2⟩,
    fun ⟨hij, h1, h2⟩ ↦ ⟨⟨hij, by rw [h2, h1]; exact hplt⟩, h2, h1⟩⟩

/-- Every strictly monotone alphabet map preserves `wordInversions` and `wordInvCount`. -/
theorem wordInvCount_map_of_strictMono {f : S → T} (hf : StrictMono f) (w : List S) :
    (w.map f).wordInvCount = w.wordInvCount := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [map_cons, wordInvCount_cons, wordInvCount_cons, ih, countP_map]
    exact congrArg (· + w.wordInvCount) (countP_congr fun _ _ ↦ by simp [hf.lt_iff_lt])

/-- The finite set of co-inversions (strictly increasing letter pairs) of `w : List S`: pairs
`(i, j)` of positions with `i < j` and `w.get i < w.get j`, i.e., inversions with respect to the
reversed alphabet order `OrderDual S`. -/
def wordCoInversions (w : List S) : Finset (Fin w.length × Fin w.length) :=
  Finset.univ.inversions fun i : Fin w.length ↦ OrderDual.toDual (w.get i)

lemma wordCoInversions_def (w : List S) :
    w.wordCoInversions =
      Finset.univ.inversions fun i : Fin w.length ↦ OrderDual.toDual (w.get i) := rfl

@[simp, grind =]
theorem mem_wordCoInversions {w : List S} {p : Fin w.length × Fin w.length} :
    p ∈ w.wordCoInversions ↔ p.1 < p.2 ∧ w.get p.1 < w.get p.2 := by simp [wordCoInversions]

/-- The co-inversion number $\overleftarrow{\mathrm{inv}}(w)$ of `w : List S`: the number of
position pairs `i < j` with `w.get i < w.get j`. -/
def wordCoInvCount (w : List S) : ℕ := w.wordCoInversions.card

lemma wordCoInvCount_def (w : List S) : w.wordCoInvCount = w.wordCoInversions.card := rfl

/-- `w.wordCoInvCount` equals the inversion count of `w` over `OrderDual S`. -/
theorem wordCoInvCount_eq_wordInvCount_toDual (w : List S) :
    w.wordCoInvCount = (w.map OrderDual.toDual).wordInvCount := by
  let e : Fin w.length ≃ Fin (w.map OrderDual.toDual).length :=
    finCongr (w.length_map OrderDual.toDual).symm
  rw [wordCoInvCount_def, wordInvCount_def]
  refine Finset.card_equiv (Equiv.prodCongr e e) fun ⟨i, j⟩ ↦ ?_
  simp only [mem_wordCoInversions, mem_wordInversions, Equiv.prodCongr_apply,
    get_eq_getElem, getElem_map]
  rfl

/-- For any strictly antitone alphabet map `φ : S → T`, `(w.map φ).wordInvCount` equals
`w.wordCoInvCount`. -/
theorem wordInvCount_map_of_strictAnti {φ : S → T} (hφ : StrictAnti φ) (w : List S) :
    (w.map φ).wordInvCount = w.wordCoInvCount := by
  let ψ : Sᵒᵈ → T := φ ∘ OrderDual.ofDual
  have hψ : StrictMono ψ := fun _ _ hab ↦ hφ hab
  calc
    (w.map φ).wordInvCount = ((w.map OrderDual.toDual).map ψ).wordInvCount := by rw [map_map]; rfl
    _ = (w.map OrderDual.toDual).wordInvCount := wordInvCount_map_of_strictMono hψ _
    _ = w.wordCoInvCount := w.wordCoInvCount_eq_wordInvCount_toDual.symm

/-- Reversing a word exchanges co-inversions with inversions:
`w.wordCoInvCount = w.reverse.wordInvCount`. -/
theorem wordCoInvCount_eq_wordInvCount_reverse (w : List S) :
    w.wordCoInvCount = w.reverse.wordInvCount := by
  let r : Fin w.length ≃ Fin w.reverse.length :=
    Fin.revPerm.trans (finCongr w.length_reverse.symm)
  have hr_lt (i j : Fin w.length) : i < j ↔ r j < r i := Fin.rev_lt_rev.symm
  have hr_get (i : Fin w.length) : w.reverse.get (r i) = w.get i := by
    simp only [r, Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply, get_eq_getElem,
      Fin.val_cast, getElem_reverse, Fin.val_rev]
    congr 1; omega
  rw [wordCoInvCount_def, wordInvCount_def]
  refine Finset.card_equiv ((Equiv.prodComm _ _).trans (Equiv.prodCongr r r)) fun ⟨i, j⟩ ↦ ?_
  simp only [mem_wordCoInversions, mem_wordInversions, Equiv.trans_apply, Equiv.prodComm_apply,
    Equiv.prodCongr_apply, Prod.swap_prod_mk, Prod.map_apply, hr_get, ← hr_lt]

/-- For any strictly antitone map `φ : S → T`, `(w.map φ).wordInvCount = w.reverse.wordInvCount`. -/
theorem wordInvCount_map_eq_wordInvCount_reverse_of_strictAnti {φ : S → T} (hφ : StrictAnti φ)
    (w : List S) : (w.map φ).wordInvCount = w.reverse.wordInvCount :=
  (w.wordInvCount_map_of_strictAnti hφ).trans w.wordCoInvCount_eq_wordInvCount_reverse

/-- Specialization to an order-reversing bijection `φ : S ≃o Tᵒᵈ`. -/
theorem wordInvCount_map_orderIso_dual (φ : S ≃o Tᵒᵈ) (w : List S) :
    (w.map (OrderDual.ofDual ∘ φ)).wordInvCount = w.reverse.wordInvCount := by
  have hanti : StrictAnti (OrderDual.ofDual ∘ φ : S → T) := fun _ _ h ↦ φ.strictMono h
  exact w.wordInvCount_map_eq_wordInvCount_reverse_of_strictAnti hanti

/-- Specialization to `Fin.rev : Fin n → Fin n`. -/
@[simp, grind =]
theorem wordInvCount_map_finRev {n : ℕ} (w : List (Fin n)) :
    (w.map Fin.rev).wordInvCount = w.reverse.wordInvCount :=
  w.wordInvCount_map_eq_wordInvCount_reverse_of_strictAnti Fin.rev_strictAnti

/-- **Subtraction-free reversal sum identity**: the inversions of `w`, the inversions of
`w.reverse`, and the equal-letter position pairs `∑ s ∈ w.toFinset, (w.count s).choose 2`
partition all `(w.length).choose 2` strictly ordered position pairs `i < j`. -/
theorem wordInvCount_add_reverse_add_sum_choose (w : List S) :
    w.wordInvCount + w.reverse.wordInvCount + ∑ s ∈ w.toFinset, (w.count s).choose 2 =
      w.length.choose 2 := by
  rw [← w.wordCoInvCount_eq_wordInvCount_reverse]
  let U := Finset.univ.filter fun p : Fin w.length × Fin w.length ↦ p.1 < p.2
  let E :=
    Finset.univ.filter fun p : Fin w.length × Fin w.length ↦ p.1 < p.2 ∧ w.get p.1 = w.get p.2
  have hU : U.card = w.length.choose 2 := by
    simpa [U] using Fintype.card_product_filter_lt (α := Fin w.length)
  have hdisj₁ : _root_.Disjoint w.wordInversions w.wordCoInversions :=
    Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦
      asymm (mem_wordInversions.mp hp₁).2 (mem_wordCoInversions.mp hp₂).2
  have hdisj₂ : _root_.Disjoint (w.wordInversions ∪ w.wordCoInversions) E := by
    rw [Finset.disjoint_left]; intro p hp hE
    obtain ⟨_, heq⟩ := (Finset.mem_filter.mp hE).2
    exact (Finset.mem_union.mp hp).elim
      (fun hp₁ ↦ (mem_wordInversions.mp hp₁).2.ne heq.symm)
      (fun hp₂ ↦ (mem_wordCoInversions.mp hp₂).2.ne heq)
  have hunion : w.wordInversions ∪ w.wordCoInversions ∪ E = U := by
    ext p
    simp only [Finset.mem_union, mem_wordInversions, mem_wordCoInversions, E, U,
      Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ by rcases h with ((⟨hlt, _⟩ | ⟨hlt, _⟩) | ⟨hlt, _⟩) <;> exact hlt, fun hlt ↦ ?_⟩
    rcases lt_trichotomy (w.get p.1) (w.get p.2) with h | h | h
    · exact Or.inl (Or.inr ⟨hlt, h⟩)
    · exact Or.inr ⟨hlt, h⟩
    · exact Or.inl (Or.inl ⟨hlt, h⟩)
  have hE : E.card = ∑ s ∈ w.toFinset, (w.count s).choose 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (t := w.toFinset)
      (fun p _ ↦ mem_toFinset.mpr (w.get_mem p.1))]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hfib : E.filter (fun p ↦ w.get p.1 = s) =
        ((w.letterPositions s) ×ˢ (w.letterPositions s)).filter (fun p ↦ p.1 < p.2) := by
      ext ⟨i, j⟩
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        mem_letterPositions]
      exact ⟨fun ⟨⟨hij, heq⟩, hi⟩ ↦ ⟨⟨hi, heq.symm.trans hi⟩, hij⟩,
        fun ⟨⟨hi, hj⟩, hij⟩ ↦ ⟨⟨hij, hi.trans hj.symm⟩, hi⟩⟩
    rw [hfib, Finset.card_product_filter_lt, card_letterPositions]
  rw [← hU, ← hunion, Finset.card_union_of_disjoint hdisj₂, Finset.card_union_of_disjoint hdisj₁,
    hE, ← wordInvCount_def, ← wordCoInvCount_def]

/-- Sum of equal-letter pair counts in `w` never exceeds `(w.length).choose 2`. -/
theorem sum_choose_two_count_le_choose_two_length (w : List S) :
    ∑ s ∈ w.toFinset, (w.count s).choose 2 ≤ w.length.choose 2 := by
  have := w.wordInvCount_add_reverse_add_sum_choose; omega

/-- Reversal sum formula for word inversions in terms of `w.length.choose 2` and repeated-letter
pair counts. -/
theorem wordInvCount_add_reverse (w : List S) :
    w.wordInvCount + w.reverse.wordInvCount =
      w.length.choose 2 - ∑ s ∈ w.toFinset, (w.count s).choose 2 := by
  have := w.wordInvCount_add_reverse_add_sum_choose; omega

/-- Parity comparison between `w.wordInvCount` and `w.reverse.wordInvCount`. -/
theorem even_wordInvCount_iff_even_reverse (w : List S) :
    (Even w.wordInvCount ↔ Even w.reverse.wordInvCount) ↔
      Even (w.length.choose 2 - ∑ s ∈ w.toFinset, (w.count s).choose 2) := by
  rw [← w.wordInvCount_add_reverse, Nat.even_add]

/-- The $S$-sign $\sigma(w) \in \mathbb{Z}^\times$ of a finite word `w : List S`, defined as the
permutation sign `Equiv.Perm.sign w.stdPerm` of Schensted's standard permutation. -/
def wordSign (w : List S) : ℤˣ := Equiv.Perm.sign w.stdPerm

lemma wordSign_def (w : List S) : w.wordSign = Equiv.Perm.sign w.stdPerm := rfl

/-- **Key $S$-sign formula**: `w.wordSign = (-1 : ℤˣ) ^ w.wordInvCount`, proved via
`TauCeti.sign_eq_neg_one_pow_card_inversion` and `w.wordInvCount_eq_card_inversions_stdPerm`. -/
theorem wordSign_eq_neg_one_pow_wordInvCount (w : List S) :
    w.wordSign = (-1 : ℤˣ) ^ w.wordInvCount := by
  rw [wordSign_def, TauCeti.sign_eq_neg_one_pow_card_inversion,
    w.wordInvCount_eq_card_inversions_stdPerm]

@[simp, grind =]
theorem wordSign_nil : ([] : List S).wordSign = 1 := by
  rw [wordSign_eq_neg_one_pow_wordInvCount, wordInvCount_nil, pow_zero]

@[simp, grind =]
theorem wordSign_singleton (s : S) : ([s] : List S).wordSign = 1 := by
  rw [wordSign_eq_neg_one_pow_wordInvCount, wordInvCount_singleton, pow_zero]

@[simp, grind =]
theorem wordSign_lexNormalForm (w : List S) : w.lexNormalForm.wordSign = 1 := by
  rw [wordSign_eq_neg_one_pow_wordInvCount, wordInvCount_lexNormalForm, pow_zero]

theorem wordSign_mul_self (w : List S) : w.wordSign * w.wordSign = 1 :=
  Int.units_mul_self w.wordSign

/-- For a permutation `π : Equiv.Perm (Fin m)` viewed as a word `List.ofFn π`, `wordSign`
coincides with the usual permutation sign `Equiv.Perm.sign π`. -/
@[simp, grind =]
theorem wordSign_ofFn_perm {m : ℕ} (π : Equiv.Perm (Fin m)) :
    (List.ofFn π).wordSign = Equiv.Perm.sign π := by
  rw [wordSign_def, stdPerm_ofFn_perm, Equiv.Perm.sign_permCongr]

/-- Reversal transformation law for `wordSign` in terms of the abelian vector of `w`. -/
theorem wordSign_reverse (w : List S) :
    w.reverse.wordSign =
      (-1 : ℤˣ) ^ (w.length.choose 2 - ∑ s ∈ w.toFinset, (w.count s).choose 2) * w.wordSign := by
  rw [wordSign_eq_neg_one_pow_wordInvCount, wordSign_eq_neg_one_pow_wordInvCount,
    ← w.wordInvCount_add_reverse, pow_add, mul_right_comm, ← pow_add, ← two_mul, pow_mul]
  simp

/-- Strictly monotone alphabet maps preserve `wordSign`. -/
theorem wordSign_map_of_strictMono {f : S → T} (hf : StrictMono f) (w : List S) :
    (w.map f).wordSign = w.wordSign := by
  rw [wordSign_eq_neg_one_pow_wordInvCount, wordSign_eq_neg_one_pow_wordInvCount,
    wordInvCount_map_of_strictMono hf]

/-- Strictly antitone alphabet maps send `wordSign` to `w.reverse.wordSign`. -/
theorem wordSign_map_of_strictAnti {φ : S → T} (hφ : StrictAnti φ) (w : List S) :
    (w.map φ).wordSign = w.reverse.wordSign := by
  rw [wordSign_eq_neg_one_pow_wordInvCount, wordSign_eq_neg_one_pow_wordInvCount,
    wordInvCount_map_eq_wordInvCount_reverse_of_strictAnti hφ]

end StandardizationAndInversions

section ConcreteWitnesses

/-- Concrete non-vacuity witness on `[2, 0, 1, 0, 1] : List (Fin 3)` (with repeated letters over a
nontrivial three-letter alphabet), verifying `lexNormalForm`, `wordInvCount = 5`,
`wordSign = -1`, `reverse.wordInvCount = 3`, `wordCoInvCount = 3`, the reversal sum identity
`5 + 3 + (1 + 1 + 0) = 10`, and invariance under `Fin.rev`. -/
theorem wordInvCount_witness_fin3 :
    let w : List (Fin 3) := [2, 0, 1, 0, 1]
    w.lexNormalForm = [0, 0, 1, 1, 2] ∧
      w.wordInvCount = 5 ∧ w.wordSign = -1 ∧
      w.reverse.wordInvCount = 3 ∧ w.wordCoInvCount = 3 ∧ (w.map Fin.rev).wordInvCount = 3 ∧
      w.wordInvCount + w.reverse.wordInvCount + ∑ s ∈ w.toFinset, (w.count s).choose 2 =
        w.length.choose 2 := by
  intro w
  have hperm : w.Perm [0, 0, 1, 1, 2] := perm_iff_count.mpr fun a ↦ by fin_cases a <;> decide
  have hsorted : ([0, 0, 1, 1, 2] : List (Fin 3)).Pairwise (· ≤ ·) := by decide
  have hlex : w.lexNormalForm = [0, 0, 1, 1, 2] :=
    (w.perm_lexNormalForm.trans hperm).eq_of_pairwise' w.pairwise_le_lexNormalForm hsorted
  have hinv : w.wordInvCount = 5 := by simp [w, wordInvCount_cons]
  have hsign : w.wordSign = -1 := by rw [wordSign_eq_neg_one_pow_wordInvCount, hinv]; decide
  have hrev : w.reverse.wordInvCount = 3 := by simp [w, wordInvCount_cons]
  exact ⟨hlex, hinv, hsign, hrev, w.wordCoInvCount_eq_wordInvCount_reverse.trans hrev,
    (w.wordInvCount_map_finRev).trans hrev, w.wordInvCount_add_reverse_add_sum_choose⟩

end ConcreteWitnesses

end List
