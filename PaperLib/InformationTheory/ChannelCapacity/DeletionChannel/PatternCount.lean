module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Tactic.FinCases

/-!
# Deletion Channel: Bounded-Length Words, Deletion Patterns, and Row/Column Sums

This module develops the foundational finite-word, deletion-pattern, and combinatorial counting
infrastructure for deletion channels over an alphabet $\alpha$:

1. **Bounded-length words (`PaperLib.InformationTheory.BoundedWord`)**: bundles lists of length
   at most $n$ (`BoundedWord α n`), equips them with `Inhabited`, `DecidableEq`, and `Fintype`
   instances via the canonical graded bijection `BoundedWord.equivSigma`, and provides
   fixed-length word equivalences `BoundedWord.wordsOfLengthEquiv`, `BoundedWord.ofLengthEquiv`,
   and the cardinality identity `BoundedWord.card_length_eq`.
2. **Deletion along subsets and Boolean masks**: defines
   `PaperLib.InformationTheory.deletePositions` on $x : \mathrm{Fin}\,n \to \alpha$ along a
   deleted index finset $S \subseteq \mathrm{Fin}\,n$, together with length, sublist, empty,
   universal, `Fin.cons`, and `Fin.append` identities; bundles mask-driven deletion into
   `PaperLib.InformationTheory.deleteMask` producing a `BoundedWord α n` and proves its
   concatenation law `PaperLib.InformationTheory.deleteMask_append`.
3. **Pattern-count scalar (`PaperLib.InformationTheory.deletionPatternCount`)**: counts the
   deletion subsets of size $n - |y|$ mapping $x$ to $y$, establishes equivalence with unrestricted
   subset and Boolean mask counts, proves boundary formulas for $|y| > n$, $y = []$, $|y| = n$,
   and $y = \mathrm{ofFn}\,x$, and derives the head-deletion recurrence
   `PaperLib.InformationTheory.deletionPatternCount_cons_cons`.
4. **Row sums, column sums, and adjacent-distinct words**: proves the binomial row-sum identities
   `PaperLib.InformationTheory.sum_deletionPatternCount_row` and
   `PaperLib.InformationTheory.sum_boundedWord_deletionPatternCount_row`, the column-sum identity
   `PaperLib.InformationTheory.sum_deletionPatternCount_col`, the enumeration
   `PaperLib.InformationTheory.card_adjacentDistinctWords` of adjacent-distinct words
   `PaperLib.InformationTheory.adjacentDistinctWords`, and concrete non-vacuity witnesses on
   `Fin 2`.

## Main declarations

* `PaperLib.InformationTheory.BoundedWord`, `PaperLib.InformationTheory.BoundedWord.instInhabited`,
  `PaperLib.InformationTheory.BoundedWord.instDecidableEq`,
  `PaperLib.InformationTheory.BoundedWord.equivSigma`,
  `PaperLib.InformationTheory.BoundedWord.equivSigma_apply`,
  `PaperLib.InformationTheory.BoundedWord.equivSigma_symm_apply`,
  `PaperLib.InformationTheory.BoundedWord.instFintype`,
  `PaperLib.InformationTheory.BoundedWord.wordsOfLengthEquiv`,
  `PaperLib.InformationTheory.BoundedWord.wordsOfLengthEquiv_apply`,
  `PaperLib.InformationTheory.BoundedWord.wordsOfLengthEquiv_symm_apply`,
  `PaperLib.InformationTheory.BoundedWord.ofLengthEquiv`,
  `PaperLib.InformationTheory.BoundedWord.ofLengthEquiv_apply`,
  `PaperLib.InformationTheory.BoundedWord.ofLengthEquiv_symm_apply`,
  `PaperLib.InformationTheory.BoundedWord.card_length_eq`:
  words of length at most $n$, graded sigma equivalences, and fixed-length counting.
* `PaperLib.InformationTheory.deletePositions`, `PaperLib.InformationTheory.deletePositions_def`,
  `PaperLib.InformationTheory.length_deletePositions`,
  `PaperLib.InformationTheory.deletePositions_sublist`,
  `PaperLib.InformationTheory.deletePositions_empty`,
  `PaperLib.InformationTheory.deletePositions_univ`,
  `PaperLib.InformationTheory.deletePositions_cons`,
  `PaperLib.InformationTheory.deletePositions_append_addCases`,
  `PaperLib.InformationTheory.deletePositions_append`, `PaperLib.InformationTheory.deleteMask`,
  `PaperLib.InformationTheory.deleteMask_def`, `PaperLib.InformationTheory.val_deleteMask`,
  `PaperLib.InformationTheory.val_deleteMask_cons`, `PaperLib.InformationTheory.deleteMask_append`:
  index-subset and Boolean-mask deletions.
* `PaperLib.InformationTheory.deletionPatternCount`,
  `PaperLib.InformationTheory.deletionPatternCount_def`,
  `PaperLib.InformationTheory.deletionPatternCount_eq_card_filter_eq`,
  `PaperLib.InformationTheory.deletionPatternCount_eq_card_filter_mask`,
  `PaperLib.InformationTheory.deletionPatternCount_eq_zero_of_lt`,
  `PaperLib.InformationTheory.deletionPatternCount_nil`,
  `PaperLib.InformationTheory.deletionPatternCount_of_length_eq`,
  `PaperLib.InformationTheory.deletionPatternCount_self`,
  `PaperLib.InformationTheory.deletionPatternCount_cons_cons`:
  deletion pattern-count scalar, mask characterization, boundary values, and Pascal recurrence.
* `PaperLib.InformationTheory.sum_deletionPatternCount_row`,
  `PaperLib.InformationTheory.sum_boundedWord_deletionPatternCount_row`,
  `PaperLib.InformationTheory.sum_deletionPatternCount_col`,
  `PaperLib.InformationTheory.adjacentDistinctWords`,
  `PaperLib.InformationTheory.adjacentDistinctWords_def`,
  `PaperLib.InformationTheory.mem_adjacentDistinctWords`,
  `PaperLib.InformationTheory.card_adjacentDistinctWords`,
  `PaperLib.InformationTheory.deletionPatternCount_const_zero_fin_two`,
  `PaperLib.InformationTheory.exists_deletionPatternCount_two_eq_two`,
  `PaperLib.InformationTheory.card_adjacentDistinctWords_fin_two_three`:
  row-sum, column-sum, adjacent-distinct enumeration, and concrete witnesses.

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977, ISBN `0-444-85193-3`.
* Thomas M. Cover and Joy A. Thomas, *Elements of Information Theory*, Wiley, 2006,
  ISBN `978-0-471-24195-9`.
* V. I. Levenshtein, "Binary codes capable of correcting deletions, insertions, and reversals",
  *Doklady Akademii Nauk SSSR*, 1965 (English translation in *Soviet Physics Doklady*, 1966),
  zbMATH `0149.15905`.
* Michael Mitzenmacher, "A survey of results for deletion channels and related synchronization
  channels", *Probability Surveys*, 2009, `doi:10.1214/08-ps141`.
* Hassan Tavakoli, Thinh Nguyen, Bella Bose, *Combinatorial Capacity Bounds for the $q$-ary
  Deletion Channel*, arXiv:2607.19559 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped List

namespace PaperLib.InformationTheory

/-! ### 1. Bounded-length words -/

section BoundedWordSection

/-- A word over alphabet `α` of length at most `n`. -/
@[ext]
structure BoundedWord (α : Type*) (n : ℕ) where
  /-- The underlying symbol list of the bounded word. -/
  val : List α
  /-- Upper bound ensuring the word length is at most `n`. -/
  length_le : val.length ≤ n

namespace BoundedWord

/-- Default empty bounded word. -/
instance instInhabited {α : Type*} (n : ℕ) : Inhabited (BoundedWord α n) :=
  ⟨⟨[], Nat.zero_le _⟩⟩

/-- Decidable equality on `BoundedWord α n` inherited from `List α`. -/
instance instDecidableEq {α : Type*} [DecidableEq α] (n : ℕ) :
    DecidableEq (BoundedWord α n) :=
  fun a b ↦ decidable_of_iff (a.val = b.val) BoundedWord.ext_iff.symm

/-- Canonical graded bijection between `BoundedWord α n` and
`Σ k : Fin (n + 1), (Fin k.1 → α)`. -/
def equivSigma (α : Type*) (n : ℕ) :
    BoundedWord α n ≃ Σ k : Fin (n + 1), (Fin k.val → α) where
  toFun w := ⟨⟨w.val.length, Nat.lt_succ_of_le w.length_le⟩, fun i ↦ w.val[i]⟩
  invFun p := ⟨List.ofFn p.2, (List.length_ofFn).trans_le (Nat.le_of_lt_succ p.1.isLt)⟩
  left_inv w := by
    ext1
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, f⟩
    have hlen : (List.ofFn f).length = k := List.length_ofFn
    refine Sigma.ext (Fin.ext hlen) ?_
    refine Function.hfunext (congrArg Fin hlen) fun i j hij ↦ ?_
    dsimp only
    apply heq_of_eq
    simp only [Fin.getElem_fin, List.getElem_ofFn]
    congr 1
    exact Fin.ext ((Fin.heq_ext_iff hlen).mp hij)

/-- Application formula for `BoundedWord.equivSigma`. -/
@[simp, grind =]
theorem equivSigma_apply (α : Type*) (n : ℕ) (w : BoundedWord α n) :
    equivSigma α n w = ⟨⟨w.val.length, Nat.lt_succ_of_le w.length_le⟩, fun i ↦ w.val[i]⟩ := by
  rfl

/-- Inverse application formula for `BoundedWord.equivSigma`. -/
@[simp, grind =]
theorem equivSigma_symm_apply (α : Type*) (n : ℕ)
    (p : Σ k : Fin (n + 1), (Fin k.val → α)) :
    (equivSigma α n).symm p =
      ⟨List.ofFn p.2, (List.length_ofFn).trans_le (Nat.le_of_lt_succ p.1.isLt)⟩ := by
  rfl

/-- `Fintype` instance on `BoundedWord α n` transported along `BoundedWord.equivSigma`. -/
instance instFintype {α : Type*} [Fintype α] (n : ℕ) : Fintype (BoundedWord α n) :=
  Fintype.ofEquiv _ (equivSigma α n).symm

/-- Bijection between lists of length `k` over `α` and tuples `Fin k → α`. -/
def wordsOfLengthEquiv (α : Type*) (k : ℕ) :
    {y : List α // y.length = k} ≃ (Fin k → α) where
  toFun y := fun i ↦ y.val[Fin.cast y.property.symm i]
  invFun f := ⟨List.ofFn f, List.length_ofFn⟩
  left_inv y := by
    ext1
    refine List.ext_getElem (by simp [y.property]) fun i hi₁ hi₂ ↦ ?_
    simp
  right_inv f := by
    ext i
    simp

/-- Application formula for `BoundedWord.wordsOfLengthEquiv`. -/
@[simp, grind =]
theorem wordsOfLengthEquiv_apply (α : Type*) (k : ℕ) (y : {y : List α // y.length = k})
    (i : Fin k) :
    wordsOfLengthEquiv α k y i = y.val[Fin.cast y.property.symm i] := by
  rfl

/-- Inverse application formula for `BoundedWord.wordsOfLengthEquiv`. -/
@[simp, grind =]
theorem wordsOfLengthEquiv_symm_apply (α : Type*) (k : ℕ) (f : Fin k → α) :
    (wordsOfLengthEquiv α k).symm f = ⟨List.ofFn f, List.length_ofFn⟩ := by
  rfl

/-- Bijection between bounded words of exact length `k ≤ n` and tuples `Fin k → α`. -/
def ofLengthEquiv {α : Type*} {k n : ℕ} (hk : k ≤ n) :
    {y : BoundedWord α n // y.val.length = k} ≃ (Fin k → α) where
  toFun y := fun i ↦ y.val.val[Fin.cast y.property.symm i]
  invFun f := ⟨⟨List.ofFn f, (List.length_ofFn).trans_le hk⟩, List.length_ofFn⟩
  left_inv y := by
    ext1
    ext1
    refine List.ext_getElem (by simp [y.property]) fun i hi₁ hi₂ ↦ ?_
    simp
  right_inv f := by
    ext i
    simp

/-- Application formula for `BoundedWord.ofLengthEquiv`. -/
@[simp, grind =]
theorem ofLengthEquiv_apply {α : Type*} {k n : ℕ} (hk : k ≤ n)
    (y : {y : BoundedWord α n // y.val.length = k}) (i : Fin k) :
    ofLengthEquiv hk y i = y.val.val[Fin.cast y.property.symm i] := by
  rfl

/-- Inverse application formula for `BoundedWord.ofLengthEquiv`. -/
@[simp, grind =]
theorem ofLengthEquiv_symm_apply {α : Type*} {k n : ℕ} (hk : k ≤ n) (f : Fin k → α) :
    (ofLengthEquiv hk).symm f =
      ⟨⟨List.ofFn f, (List.length_ofFn).trans_le hk⟩, List.length_ofFn⟩ := by
  rfl

/-- The number of bounded words of exact length `k ≤ n` over a finite alphabet `α` equals
`(Fintype.card α) ^ k`. -/
theorem card_length_eq {α : Type*} [Fintype α] {k n : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun y : BoundedWord α n ↦ y.val.length = k).card =
      (Fintype.card α) ^ k := by
  rw [← Fintype.card_subtype, Fintype.card_congr (ofLengthEquiv hk), Fintype.card_fun,
    Fintype.card_fin]

end BoundedWord

end BoundedWordSection

/-! ### 2. Deletion along subsets and Boolean masks -/

section DeletionMaps

/-- Delete the coordinates in `S : Finset (Fin n)` from the word `x : Fin n → α`, preserving the
relative order of surviving coordinates. -/
def deletePositions {α : Type*} {n : ℕ} (x : Fin n → α) (S : Finset (Fin n)) : List α :=
  ((List.finRange n).filter (· ∉ S)).map x

/-- Definitional unfolding of `deletePositions`. -/
theorem deletePositions_def {α : Type*} {n : ℕ} (x : Fin n → α) (S : Finset (Fin n)) :
    deletePositions x S = ((List.finRange n).filter (· ∉ S)).map x := by
  rfl

private theorem toFinset_filter_notMem_finRange {n : ℕ} (S : Finset (Fin n)) :
    ((List.finRange n).filter fun i ↦ !decide (i ∈ S)).toFinset = Sᶜ := by
  ext i
  simp

/-- The length of `deletePositions x S` equals `n - S.card`. -/
@[simp, grind =]
theorem length_deletePositions {α : Type*} {n : ℕ} (x : Fin n → α) (S : Finset (Fin n)) :
    (deletePositions x S).length = n - S.card := by
  have hnodup : ((List.finRange n).filter fun i ↦ !decide (i ∈ S)).Nodup :=
    (List.nodup_finRange n).filter _
  calc
    (deletePositions x S).length
        = ((List.finRange n).filter fun i ↦ !decide (i ∈ S)).length := by
          simp [deletePositions]
    _ = ((List.finRange n).filter fun i ↦ !decide (i ∈ S)).toFinset.card :=
          (List.toFinset_card_of_nodup hnodup).symm
    _ = (Sᶜ).card := by rw [toFinset_filter_notMem_finRange]
    _ = n - S.card := by simp [Finset.card_compl]

/-- Deleting any index subset produces a sublist of `List.ofFn x`. -/
theorem deletePositions_sublist {α : Type*} {n : ℕ} (x : Fin n → α) (S : Finset (Fin n)) :
    deletePositions x S <+ List.ofFn x := by
  rw [deletePositions, List.ofFn_eq_map]
  exact (List.filter_sublist).map x

/-- Deleting no coordinates from `x` returns `List.ofFn x`. -/
@[simp]
theorem deletePositions_empty {α : Type*} {n : ℕ} (x : Fin n → α) :
    deletePositions x ∅ = List.ofFn x := by
  simp [deletePositions, List.ofFn_eq_map]

/-- Deleting all coordinates from `x` returns the empty list `[]`. -/
@[simp]
theorem deletePositions_univ {α : Type*} {n : ℕ} (x : Fin n → α) :
    deletePositions x Finset.univ = [] := by
  simp [deletePositions]

/-- Recurrence for `deletePositions` on `Fin.cons s x'` according to whether index `0` is
deleted. -/
theorem deletePositions_cons {α : Type*} {n : ℕ} (s : α) (x' : Fin n → α)
    (S : Finset (Fin (n + 1))) :
    deletePositions (Fin.cons s x') S =
      if (0 : Fin (n + 1)) ∈ S then
        deletePositions x' (Finset.univ.filter fun i : Fin n ↦ i.succ ∈ S)
      else
        s :: deletePositions x' (Finset.univ.filter fun i : Fin n ↦ i.succ ∈ S) := by
  have hfilter :
      (List.finRange n).filter (fun i ↦ !decide (i.succ ∈ S)) =
        (List.finRange n).filter
          (fun i ↦ !decide (i ∈ Finset.univ.filter fun k : Fin n ↦ k.succ ∈ S)) := by
    refine List.filter_congr fun i _ ↦ ?_
    simp
  rw [deletePositions, List.finRange_succ, List.filter_cons]
  by_cases h0 : (0 : Fin (n + 1)) ∈ S
  · simp [h0, List.filter_map, hfilter, deletePositions, Function.comp_def]
  · simp [h0, List.filter_map, hfilter, deletePositions, Function.comp_def]

private theorem list_finRange_add (m n : ℕ) :
    List.finRange (m + n) =
      (List.finRange m).map (Fin.castAdd n) ++ (List.finRange n).map (Fin.natAdd m) := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  by_cases him : i < m
  · simp [List.getElem_append_left, him]
  · have hmle : m ≤ i := Nat.le_of_not_lt him
    simp only [List.length_finRange] at hi₁
    rw [List.getElem_append_right (by simpa using hmle)]
    simp only [List.getElem_finRange, List.getElem_map]
    ext
    simp [Nat.add_sub_of_le hmle]

/-- Concatenation compatibility of `deletePositions` with `Fin.append` and `Fin.addCases`. -/
theorem deletePositions_append_addCases {α : Type*} {m n : ℕ} (x₁ : Fin m → α) (x₂ : Fin n → α)
    (S₁ : Finset (Fin m)) (S₂ : Finset (Fin n)) :
    deletePositions (Fin.append x₁ x₂)
        (Finset.univ.filter fun i ↦
          Fin.addCases (fun a ↦ decide (a ∈ S₁)) (fun b ↦ decide (b ∈ S₂)) i = true) =
      deletePositions x₁ S₁ ++ deletePositions x₂ S₂ := by
  let S : Finset (Fin (m + n)) :=
    Finset.univ.filter fun i ↦
      Fin.addCases (fun a ↦ decide (a ∈ S₁)) (fun b ↦ decide (b ∈ S₂)) i = true
  have h1 :
      ((List.finRange m).map (Fin.castAdd n)).filter (· ∉ S) =
        ((List.finRange m).filter (· ∉ S₁)).map (Fin.castAdd n) := by
    rw [List.filter_map]
    congr 1
    refine List.filter_congr fun i _ ↦ ?_
    simp [S]
  have h2 :
      ((List.finRange n).map (Fin.natAdd m)).filter (· ∉ S) =
        ((List.finRange n).filter (· ∉ S₂)).map (Fin.natAdd m) := by
    rw [List.filter_map]
    congr 1
    refine List.filter_congr fun i _ ↦ ?_
    simp [S]
  have hx1 : Fin.append x₁ x₂ ∘ Fin.castAdd n = x₁ := by
    ext i
    simp
  have hx2 : Fin.append x₁ x₂ ∘ Fin.natAdd m = x₂ := by
    ext i
    simp
  change deletePositions (Fin.append x₁ x₂) S = deletePositions x₁ S₁ ++ deletePositions x₂ S₂
  rw [deletePositions, list_finRange_add, List.filter_append, h1, h2, List.map_append,
    List.map_map, List.map_map, hx1, hx2]
  rfl

/-- Concatenation compatibility of `deletePositions` with `Fin.append` and `Finset.disjSum`
along `finSumFinEquiv`. -/
theorem deletePositions_append {α : Type*} {m n : ℕ} (x₁ : Fin m → α) (x₂ : Fin n → α)
    (S₁ : Finset (Fin m)) (S₂ : Finset (Fin n)) :
    deletePositions (Fin.append x₁ x₂) ((S₁.disjSum S₂).map finSumFinEquiv.toEmbedding) =
      deletePositions x₁ S₁ ++ deletePositions x₂ S₂ := by
  have hset :
      (S₁.disjSum S₂).map finSumFinEquiv.toEmbedding =
        Finset.univ.filter fun i ↦
          Fin.addCases (fun a ↦ decide (a ∈ S₁)) (fun b ↦ decide (b ∈ S₂)) i = true := by
    ext i
    cases i using Fin.addCases <;> simp
  rw [hset, deletePositions_append_addCases]

/-- Apply a Boolean deletion mask `D : Fin n → Bool` (`true` marks deleted positions) to
`x : Fin n → α`, yielding a `BoundedWord α n`. -/
def deleteMask {α : Type*} {n : ℕ} (x : Fin n → α) (D : Fin n → Bool) : BoundedWord α n :=
  ⟨deletePositions x (Finset.univ.filter fun i ↦ D i = true), by simp [Nat.sub_le]⟩

/-- Definitional unfolding of `deleteMask`. -/
theorem deleteMask_def {α : Type*} {n : ℕ} (x : Fin n → α) (D : Fin n → Bool) :
    deleteMask x D =
      ⟨deletePositions x (Finset.univ.filter fun i ↦ D i = true), by simp [Nat.sub_le]⟩ := by
  rfl

/-- Underlying list of `deleteMask x D`. -/
@[simp, grind =]
theorem val_deleteMask {α : Type*} {n : ℕ} (x : Fin n → α) (D : Fin n → Bool) :
    (deleteMask x D).val = deletePositions x (Finset.univ.filter fun i ↦ D i = true) := by
  rfl

/-- Underlying list recurrence for `deleteMask` on `Fin.cons`. -/
theorem val_deleteMask_cons {α : Type*} {n : ℕ} (s : α) (x' : Fin n → α) (b : Bool)
    (D' : Fin n → Bool) :
    (deleteMask (Fin.cons s x') (Fin.cons b D')).val =
      if b then (deleteMask x' D').val else s :: (deleteMask x' D').val := by
  let D : Fin (n + 1) → Bool := Fin.cons b D'
  have hS :
      (Finset.univ.filter fun i : Fin n ↦
          i.succ ∈ Finset.univ.filter fun j : Fin (n + 1) ↦ D j = true) =
        Finset.univ.filter fun i : Fin n ↦ D' i = true := by
    ext i
    simp [D]
  change (deleteMask (Fin.cons s x') D).val = _
  rw [val_deleteMask, deletePositions_cons, hS]
  cases b <;> simp [D, val_deleteMask]

/-- Concatenation formula for `deleteMask` on appended words and appended Boolean masks. -/
theorem deleteMask_append {α : Type*} {m n : ℕ} (x₁ : Fin m → α) (x₂ : Fin n → α)
    (D₁ : Fin m → Bool) (D₂ : Fin n → Bool) :
    deleteMask (Fin.append x₁ x₂) (Fin.append D₁ D₂) =
      ⟨(deleteMask x₁ D₁).val ++ (deleteMask x₂ D₂).val, by
        simpa using Nat.add_le_add (deleteMask x₁ D₁).length_le (deleteMask x₂ D₂).length_le⟩ := by
  let S₁ : Finset (Fin m) := Finset.univ.filter fun i ↦ D₁ i = true
  let S₂ : Finset (Fin n) := Finset.univ.filter fun j ↦ D₂ j = true
  have hset :
      (Finset.univ.filter fun i : Fin (m + n) ↦ Fin.append D₁ D₂ i = true) =
        (S₁.disjSum S₂).map finSumFinEquiv.toEmbedding := by
    ext i
    cases i using Fin.addCases <;> simp [S₁, S₂]
  ext1
  rw [val_deleteMask, hset, deletePositions_append]
  rfl

end DeletionMaps

/-! ### 3. Pattern-count scalar -/

section PatternCount

/-- Number of deletion subsets of size `n - y.length` transforming `x : Fin n → α` into
`y : List α`. -/
def deletionPatternCount {α : Type*} [DecidableEq α] {n : ℕ} (x : Fin n → α) (y : List α) : ℕ :=
  (Finset.univ.filter fun S : Finset (Fin n) ↦
    S.card = n - y.length ∧ deletePositions x S = y).card

/-- Definitional unfolding of `deletionPatternCount`. -/
theorem deletionPatternCount_def {α : Type*} [DecidableEq α] {n : ℕ} (x : Fin n → α)
    (y : List α) :
    deletionPatternCount x y =
      (Finset.univ.filter fun S : Finset (Fin n) ↦
        S.card = n - y.length ∧ deletePositions x S = y).card := by
  rfl

/-- `deletionPatternCount x y` counts all subsets `S : Finset (Fin n)` with
`deletePositions x S = y`, because `S.card = n - y.length` holds automatically whenever
`deletePositions x S = y`. -/
theorem deletionPatternCount_eq_card_filter_eq {α : Type*} [DecidableEq α] {n : ℕ}
    (x : Fin n → α) (y : List α) :
    deletionPatternCount x y =
      (Finset.univ.filter fun S : Finset (Fin n) ↦ deletePositions x S = y).card := by
  rw [deletionPatternCount]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  intro h
  have hlen : n - S.card = y.length := by
    rw [← length_deletePositions x S, h]
  have hle : S.card ≤ n := by
    simpa using Finset.card_le_univ S
  omega

private def maskEquivFinset (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun D := Finset.univ.filter fun i ↦ D i = true
  invFun S := fun i ↦ decide (i ∈ S)
  left_inv D := by
    ext i
    simp
  right_inv S := by
    ext i
    simp

/-- `deletionPatternCount x y` equals the number of Boolean deletion masks `D : Fin n → Bool`
whose output word equals `y`. -/
theorem deletionPatternCount_eq_card_filter_mask {α : Type*} [DecidableEq α] {n : ℕ}
    (x : Fin n → α) (y : List α) :
    deletionPatternCount x y =
      (Finset.univ.filter fun D : Fin n → Bool ↦ (deleteMask x D).val = y).card := by
  rw [deletionPatternCount_eq_card_filter_eq]
  symm
  refine Finset.card_bij (fun D _ ↦ maskEquivFinset n D) ?_ ?_ ?_
  · intro D hD
    rw [Finset.mem_filter] at hD ⊢
    exact ⟨Finset.mem_univ _, hD.2⟩
  · intro D₁ _ D₂ _ h
    exact (maskEquivFinset n).injective h
  · intro S hS
    rw [Finset.mem_filter] at hS
    refine ⟨(maskEquivFinset n).symm S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      (maskEquivFinset n).apply_symm_apply S⟩
    rw [val_deleteMask]
    change deletePositions x (maskEquivFinset n ((maskEquivFinset n).symm S)) = y
    rw [(maskEquivFinset n).apply_symm_apply S]
    exact hS.2

/-- If `n < y.length`, no deletion of `x : Fin n → α` can produce `y`, so
`deletionPatternCount x y = 0`. -/
@[simp]
theorem deletionPatternCount_eq_zero_of_lt {α : Type*} [DecidableEq α] {n : ℕ}
    (x : Fin n → α) {y : List α} (hy : n < y.length) :
    deletionPatternCount x y = 0 := by
  rw [deletionPatternCount_eq_card_filter_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S _ h
  have hlen : n - S.card = y.length := by rw [← length_deletePositions x S, h]
  omega

/-- Every word `x : Fin n → α` has exactly one deletion pattern producing the empty word `[]`. -/
@[simp]
theorem deletionPatternCount_nil {α : Type*} [DecidableEq α] {n : ℕ} (x : Fin n → α) :
    deletionPatternCount x [] = 1 := by
  rw [deletionPatternCount_eq_card_filter_eq]
  have hfilter :
      (Finset.univ.filter fun S : Finset (Fin n) ↦ deletePositions x S = []) = {Finset.univ} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      have hlen : n - S.card = 0 := by
        simpa [length_deletePositions] using congrArg List.length h
      have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
      have hcard : S.card = Fintype.card (Fin n) := by
        simpa using Nat.le_antisymm hle (by omega)
      exact Finset.eq_univ_of_card S hcard
    · rintro rfl
      simp
  rw [hfilter, Finset.card_singleton]

/-- When `y.length = n`, `deletionPatternCount x y` is `1` if `List.ofFn x = y` and `0`
otherwise. -/
theorem deletionPatternCount_of_length_eq {α : Type*} [DecidableEq α] {n : ℕ}
    (x : Fin n → α) {y : List α} (hy : y.length = n) :
    deletionPatternCount x y = if List.ofFn x = y then 1 else 0 := by
  rw [deletionPatternCount]
  split_ifs with hxy
  · have hfilter :
        (Finset.univ.filter fun S : Finset (Fin n) ↦
          S.card = n - y.length ∧ deletePositions x S = y) = {∅} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hy,
        Nat.sub_self, Finset.card_eq_zero]
      exact ⟨fun ⟨hS, _⟩ ↦ hS, fun hS ↦ ⟨hS, by simpa [hS] using hxy⟩⟩
    rw [hfilter, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S _ ⟨hS, hdel⟩
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    exact hxy (by simpa [hS0] using hdel)

/-- Every word `x : Fin n → α` has pattern count `1` against `List.ofFn x`. -/
@[simp]
theorem deletionPatternCount_self {α : Type*} [DecidableEq α] {n : ℕ} (x : Fin n → α) :
    deletionPatternCount x (List.ofFn x) = 1 := by
  rw [deletionPatternCount_of_length_eq x List.length_ofFn, ite_eq_left rfl]

private theorem card_filter_prod_bool {γ : Type*} [Fintype γ] (P : Bool → γ → Prop)
    [∀ b g, Decidable (P b g)] :
    (Finset.univ.filter fun p : Bool × γ ↦ P p.1 p.2).card =
      (Finset.univ.filter fun g : γ ↦ P true g).card +
        (Finset.univ.filter fun g : γ ↦ P false g).card := by
  have h1 :
      (Finset.univ.filter fun p : Bool × γ ↦ P p.1 p.2).card =
        ∑ p : Bool × γ, if P p.1 p.2 then 1 else 0 := by
    simp [Finset.card_filter]
  rw [h1, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [Finset.card_filter]

/-- Pascal-style recurrence for `deletionPatternCount` on `Fin.cons s x'` and `t :: y'`. -/
theorem deletionPatternCount_cons_cons {α : Type*} [DecidableEq α] {n : ℕ} (s t : α)
    (x' : Fin n → α) (y' : List α) :
    deletionPatternCount (Fin.cons s x') (t :: y') =
      deletionPatternCount x' (t :: y') + if s = t then deletionPatternCount x' y' else 0 := by
  rw [deletionPatternCount_eq_card_filter_mask]
  have heq :
      (Finset.univ.filter fun D : Fin (n + 1) → Bool ↦
          (deleteMask (Fin.cons s x') D).val = t :: y').card =
        (Finset.univ.filter fun p : Bool × (Fin n → Bool) ↦
          (deleteMask (Fin.cons s x') (Fin.cons p.1 p.2)).val = t :: y').card := by
    refine Finset.card_bij (fun D _ ↦ (D 0, Fin.tail D)) ?_ ?_ ?_
    · intro D hD
      rw [Finset.mem_filter] at hD ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [Fin.cons_self_tail] using hD.2
    · intro D₁ _ D₂ _ h
      have h0 : D₁ 0 = D₂ 0 := congrArg Prod.fst h
      have htail : Fin.tail D₁ = Fin.tail D₂ := congrArg Prod.snd h
      rw [← Fin.cons_self_tail D₁, ← Fin.cons_self_tail D₂, h0, htail]
    · rintro ⟨b, D'⟩ hmem
      rw [Finset.mem_filter] at hmem
      refine ⟨Fin.cons b D', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.2⟩, by simp⟩
  have htrue :
      (Finset.univ.filter fun D' : Fin n → Bool ↦
          (deleteMask (Fin.cons s x') (Fin.cons true D')).val = t :: y').card =
        deletionPatternCount x' (t :: y') := by
    simp only [val_deleteMask_cons, ite_true]
    rw [deletionPatternCount_eq_card_filter_mask]
  have hfalse :
      (Finset.univ.filter fun D' : Fin n → Bool ↦
          (deleteMask (Fin.cons s x') (Fin.cons false D')).val = t :: y').card =
        if s = t then deletionPatternCount x' y' else 0 := by
    simp only [val_deleteMask_cons, Bool.false_eq_true, ite_false, List.cons.injEq]
    rw [deletionPatternCount_eq_card_filter_mask]
    split_ifs with hst
    · congr 1
      ext D'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hst]
    · simp [hst]
  rw [heq, card_filter_prod_bool
    (fun b D' ↦ (deleteMask (Fin.cons s x') (Fin.cons b D')).val = t :: y'), htrue, hfalse]

end PatternCount

/-! ### 4. Row sums, column sums, and adjacent-distinct words -/

section RowColSums

/-- For every input word `x : Fin n → α` and target length `k ≤ n`, the deletion pattern counts
over all `y : Fin k → α` sum to `n.choose k`. -/
theorem sum_deletionPatternCount_row {α : Type*} [Fintype α] [DecidableEq α] {k n : ℕ}
    (hk : k ≤ n) (x : Fin n → α) :
    ∑ y : Fin k → α, deletionPatternCount x (List.ofFn y) = n.choose k := by
  let ℱ : Finset (Finset (Fin n)) := Finset.univ.filter fun S ↦ S.card = n - k
  have hterm : ∀ y : Fin k → α,
      deletionPatternCount x (List.ofFn y) =
        ∑ S ∈ ℱ, if deletePositions x S = List.ofFn y then 1 else 0 := by
    intro y
    rw [deletionPatternCount, Finset.card_filter]
    have hfilt :
        ∑ S : Finset (Fin n),
            (if S.card = n - (List.ofFn y).length ∧ deletePositions x S = List.ofFn y then 1
              else 0) =
          ∑ S : Finset (Fin n),
            if S ∈ ℱ then (if deletePositions x S = List.ofFn y then 1 else 0) else 0 := by
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      simp only [ℱ, Finset.mem_filter, Finset.mem_univ, true_and, List.length_ofFn]
      split_ifs <;> simp_all
    rw [hfilt, Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinner :
      ∀ S ∈ ℱ, (∑ y : Fin k → α, if deletePositions x S = List.ofFn y then 1 else 0) = 1 :=
    fun S hS ↦ by
      have hScard : S.card = n - k := (Finset.mem_filter.mp hS).2
      have hlen : (deletePositions x S).length = k := by
        rw [length_deletePositions, hScard]
        omega
      let y₀ : Fin k → α := fun i ↦ (deletePositions x S)[Fin.cast hlen.symm i]
      have hy₀ : deletePositions x S = List.ofFn y₀ := by
        refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
        simp [y₀]
      rw [Finset.sum_eq_single y₀]
      · simp [hy₀]
      · intro y _ hyne
        have hne : deletePositions x S ≠ List.ofFn y := by
          rw [hy₀]
          intro h
          exact hyne (List.ofFn_injective h).symm
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ y₀) hmem
  calc
    ∑ S ∈ ℱ, ∑ y : Fin k → α, (if deletePositions x S = List.ofFn y then 1 else 0)
        = ∑ S ∈ ℱ, (1 : ℕ) := Finset.sum_congr rfl hinner
    _ = ℱ.card := by simp
    _ = (Finset.univ.powersetCard (n - k)).card := by
          congr 1
          ext S
          simp [ℱ]
    _ = n.choose (n - k) := by simp
    _ = n.choose k := Nat.choose_symm hk

/-- Bounded-word formulation of `sum_deletionPatternCount_row`. -/
theorem sum_boundedWord_deletionPatternCount_row {α : Type*} [Fintype α] [DecidableEq α]
    {k n : ℕ} (hk : k ≤ n) (x : Fin n → α) :
    ∑ y : BoundedWord α n with y.val.length = k, deletionPatternCount x y.val = n.choose k := by
  rw [← Finset.sum_coe_sort (Finset.univ.filter fun y : BoundedWord α n ↦ y.val.length = k)]
  have hsub :
      (∑ y : {y : BoundedWord α n // y ∈ Finset.univ.filter fun y : BoundedWord α n ↦
          y.val.length = k}, deletionPatternCount x y.val.val) =
        ∑ y : {y : BoundedWord α n // y.val.length = k}, deletionPatternCount x y.val.val := by
    refine Fintype.sum_equiv
      (Equiv.subtypeEquivRight fun y ↦ by simp) _ _ fun _ ↦ rfl
  rw [hsub]
  have heq :
      (∑ y : {y : BoundedWord α n // y.val.length = k}, deletionPatternCount x y.val.val) =
        ∑ y : Fin k → α, deletionPatternCount x (List.ofFn y) := by
    refine Fintype.sum_equiv (BoundedWord.ofLengthEquiv hk) _ _ fun y ↦ ?_
    congr 1
    refine List.ext_getElem (by simp [y.property]) fun i hi₁ hi₂ ↦ ?_
    simp
  rw [heq, sum_deletionPatternCount_row hk x]

/-- For every target word `y` of length at most `n`, summing `deletionPatternCount x y` over all
input words `x : Fin n → α` yields `(Fintype.card α) ^ (n - y.length) * n.choose y.length`. -/
theorem sum_deletionPatternCount_col {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ {n : ℕ} (y : List α), y.length ≤ n →
      ∑ x : Fin n → α, deletionPatternCount x y =
        (Fintype.card α) ^ (n - y.length) * n.choose y.length
  | 0, y, hy => by
    have hynil : y = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hy)
    subst hynil
    simp
  | n + 1, [], _ => by
    simp
  | n + 1, t :: y', hy => by
    have hy' : y'.length ≤ n := Nat.succ_le_succ_iff.mp hy
    have hsplit :
        (∑ x : Fin (n + 1) → α, deletionPatternCount x (t :: y')) =
          ∑ p : α × (Fin n → α), deletionPatternCount (Fin.cons p.1 p.2) (t :: y') := by
      symm
      exact Fintype.sum_equiv (Fin.consEquiv fun _ ↦ α) _ _ fun _ ↦ rfl
    rw [hsplit, Fintype.sum_prod_type]
    simp_rw [deletionPatternCount_cons_cons, Finset.sum_add_distrib]
    have hfirst :
        (∑ s : α, ∑ x' : Fin n → α, deletionPatternCount x' (t :: y')) =
          Fintype.card α * ∑ x' : Fin n → α, deletionPatternCount x' (t :: y') := by
      simp
    have hsecond :
        (∑ s : α, ∑ x' : Fin n → α, if s = t then deletionPatternCount x' y' else 0) =
          ∑ x' : Fin n → α, deletionPatternCount x' y' := by
      have hite : ∀ s : α,
          (∑ x' : Fin n → α, if s = t then deletionPatternCount x' y' else 0) =
            if s = t then ∑ x' : Fin n → α, deletionPatternCount x' y' else 0 := by
        intro s
        split_ifs <;> simp
      simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ]
      simp
    rw [hfirst, hsecond, sum_deletionPatternCount_col y' hy']
    rcases Nat.eq_or_lt_of_le hy' with heq | hlt
    · have hzero : ∑ x' : Fin n → α, deletionPatternCount x' (t :: y') = 0 := by
        refine Finset.sum_eq_zero fun x' _ ↦ deletionPatternCount_eq_zero_of_lt x' ?_
        simp [heq]
      rw [hzero]
      simp [heq]
    · have hle : (t :: y').length ≤ n := hlt
      rw [sum_deletionPatternCount_col (t :: y') hle]
      have hpow :
          Fintype.card α * (Fintype.card α) ^ (n - (t :: y').length) =
            (Fintype.card α) ^ (n - y'.length) := by
        have hsub : n - y'.length = (n - (t :: y').length) + 1 := by
          simp only [List.length_cons]
          omega
        rw [hsub, pow_succ']
      have hsub2 : n + 1 - (t :: y').length = n - y'.length := by
        simp only [List.length_cons]
        omega
      rw [← Nat.mul_assoc, hpow, hsub2, List.length_cons, ← Nat.mul_add,
        Nat.add_comm (n.choose (y'.length + 1)), ← Nat.choose_succ_succ]

/-- The finset of length-`n` words over `α` whose adjacent coordinates are pairwise distinct. -/
def adjacentDistinctWords (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) :
    Finset (Fin n → α) :=
  Finset.univ.filter fun x ↦ ∀ i : Fin (n - 1), x ⟨i.val, by omega⟩ ≠ x ⟨i.val + 1, by omega⟩

/-- Definitional unfolding of `adjacentDistinctWords`. -/
theorem adjacentDistinctWords_def (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) :
    adjacentDistinctWords α n =
      Finset.univ.filter fun x ↦ ∀ i : Fin (n - 1), x ⟨i.val, by omega⟩ ≠
        x ⟨i.val + 1, by omega⟩ := by
  rfl

/-- Membership characterization for `adjacentDistinctWords`. -/
@[simp, grind =]
theorem mem_adjacentDistinctWords {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    {x : Fin n → α} :
    x ∈ adjacentDistinctWords α n ↔
      ∀ i : Fin (n - 1), x ⟨i.val, by omega⟩ ≠ x ⟨i.val + 1, by omega⟩ := by
  simp [adjacentDistinctWords]

private theorem mem_adjacentDistinctWords_cons_iff {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (a : α) (x' : Fin (m + 1) → α) :
    Fin.cons a x' ∈ adjacentDistinctWords α (m + 2) ↔
      x' ∈ adjacentDistinctWords α (m + 1) ∧ a ≠ x' 0 := by
  have hzero : ∀ h : 0 < m + 2, (⟨0, h⟩ : Fin (m + 2)) = 0 := fun _ ↦ rfl
  have h1 : ∀ h : 0 + 1 < m + 2, (⟨0 + 1, h⟩ : Fin (m + 2)) = Fin.succ 0 := fun _ ↦ rfl
  have hsucc : ∀ (k : ℕ) (hk : k + 1 < m + 2),
      (⟨k + 1, hk⟩ : Fin (m + 2)) = Fin.succ ⟨k, by omega⟩ := fun _ _ ↦ rfl
  simp only [mem_adjacentDistinctWords]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, ?_⟩
    · have him : i.val < m := by omega
      have hi := h ⟨i.val + 1, by omega⟩
      simp only [hsucc, Fin.cons_succ] at hi
      exact hi
    · have h0 := h ⟨0, by omega⟩
      simp only [hzero, h1, Fin.cons_zero, Fin.cons_succ] at h0
      exact h0
  · rintro ⟨hx', ha⟩ ⟨i, hi⟩
    have him : i < m + 1 := by omega
    cases i with
    | zero =>
      simp only [hzero, h1, Fin.cons_zero, Fin.cons_succ]
      exact ha
    | succ j =>
      have hjm : j < m := by omega
      simp only [hsucc, Fin.cons_succ]
      exact hx' ⟨j, hjm⟩

private theorem card_adjacentDistinctWords_succ (α : Type*) [Fintype α] [DecidableEq α] :
    ∀ m : ℕ, (adjacentDistinctWords α (m + 1)).card =
      Fintype.card α * (Fintype.card α - 1) ^ m
  | 0 => by
    have huniv : adjacentDistinctWords α 1 = Finset.univ := by
      ext x
      simp
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    simp
  | m + 1 => by
    let e :
        {x : Fin (m + 2) → α // x ∈ adjacentDistinctWords α (m + 2)} ≃
          Σ x' : {x' : Fin (m + 1) → α // x' ∈ adjacentDistinctWords α (m + 1)},
            {a : α // a ≠ x'.val 0} :=
      { toFun := fun ⟨x, hx⟩ ↦
          let p := (Fin.consEquiv fun _ ↦ α).symm x
          have hcons : Fin.cons p.1 p.2 ∈ adjacentDistinctWords α (m + 2) := by
            simpa [p] using hx
          have hp := (mem_adjacentDistinctWords_cons_iff p.1 p.2).mp hcons
          ⟨⟨p.2, hp.1⟩, ⟨p.1, hp.2⟩⟩
        invFun := fun ⟨⟨x', hx'⟩, ⟨a, ha⟩⟩ ↦
          ⟨Fin.cons a x', (mem_adjacentDistinctWords_cons_iff a x').mpr ⟨hx', ha⟩⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          ext i
          simp
        right_inv := fun ⟨⟨x', hx'⟩, ⟨a, ha⟩⟩ ↦ by
          ext <;> simp }
    have hcard_ne : ∀ c : α, Fintype.card {a : α // a ≠ c} = Fintype.card α - 1 := by
      intro c
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    calc
      (adjacentDistinctWords α (m + 2)).card
          = Fintype.card (adjacentDistinctWords α (m + 2)) :=
            (Fintype.card_coe (adjacentDistinctWords α (m + 2))).symm
      _ = Fintype.card
            (Σ x' : {x' : Fin (m + 1) → α // x' ∈ adjacentDistinctWords α (m + 1)},
              {a : α // a ≠ x'.val 0}) := Fintype.card_congr e
      _ = ∑ x' : {x' : Fin (m + 1) → α // x' ∈ adjacentDistinctWords α (m + 1)},
            Fintype.card {a : α // a ≠ x'.val 0} := Fintype.card_sigma
      _ = ∑ _x' : {x' : Fin (m + 1) → α // x' ∈ adjacentDistinctWords α (m + 1)},
            (Fintype.card α - 1) := Finset.sum_congr rfl fun x' _ ↦ hcard_ne (x'.val 0)
      _ = (adjacentDistinctWords α (m + 1)).card * (Fintype.card α - 1) := by
            simp
      _ = Fintype.card α * (Fintype.card α - 1) ^ (m + 1) := by
            rw [card_adjacentDistinctWords_succ α m, pow_succ, mul_assoc]

/-- For every `1 ≤ n`, the number of length-`n` words over a finite alphabet `α` with all adjacent
letters distinct is `Fintype.card α * (Fintype.card α - 1) ^ (n - 1)`. -/
theorem card_adjacentDistinctWords (α : Type*) [Fintype α] [DecidableEq α] {n : ℕ}
    (hn : 1 ≤ n) :
    (adjacentDistinctWords α n).card = Fintype.card α * (Fintype.card α - 1) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using card_adjacentDistinctWords_succ α m

/-! ### 5. Concrete non-vacuity witnesses -/

/-- For the binary constant word `00 : Fin 2 → Fin 2`, the symbol `[0]` occurs with deletion
pattern count `2`. -/
theorem deletionPatternCount_const_zero_fin_two :
    deletionPatternCount (Fin.cons (0 : Fin 2) (Fin.cons 0 Fin.elim0)) [0] = 2 := by
  rw [deletionPatternCount_cons_cons, ite_eq_left rfl, deletionPatternCount_nil]
  rw [deletionPatternCount_cons_cons, ite_eq_left rfl, deletionPatternCount_nil]
  simp

/-- Non-vacuity witness on `Fin 2`: there exist a word `x : Fin 2 → Fin 2` and a subword
`y : List (Fin 2)` with `deletionPatternCount x y = 2`. -/
theorem exists_deletionPatternCount_two_eq_two :
    ∃ (x : Fin 2 → Fin 2) (y : List (Fin 2)), deletionPatternCount x y = 2 :=
  ⟨Fin.cons 0 (Fin.cons 0 Fin.elim0), [0], deletionPatternCount_const_zero_fin_two⟩

/-- Concrete witness for adjacent-distinct words on `Fin 2`: `010` belongs to
`adjacentDistinctWords (Fin 2) 3` and `(adjacentDistinctWords (Fin 2) 3).card = 2`. -/
theorem card_adjacentDistinctWords_fin_two_three :
    Fin.cons (0 : Fin 2) (Fin.cons 1 (Fin.cons 0 Fin.elim0)) ∈ adjacentDistinctWords (Fin 2) 3 ∧
      (adjacentDistinctWords (Fin 2) 3).card = 2 := by
  refine ⟨?_, ?_⟩
  · rw [mem_adjacentDistinctWords]
    intro i
    fin_cases i <;> decide
  · rw [card_adjacentDistinctWords (Fin 2) (by omega)]
    simp

end RowColSums

end PaperLib.InformationTheory
