/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SetFamily.LexInitialSegment

/-!
# Fast Pascal-Binomial Lexicographic Ranking and Unranking

This module defines computable Pascal-binomial lexicographic ranking (`PaperLib.Finset.lexRank`) and
unranking (`PaperLib.Finset.lexUnrank`) for finite subsets `Finset (Fin n)` of `Fin n`, proves that
they form mutually inverse order-preserving bijections between `{A : Finset (Fin n) // #A = k}` and
`Fin (n.choose k)` (`PaperLib.Finset.lexRankEquiv`), identifies `PaperLib.Finset.lexRank A` with the
strict `Finset.lexLt`-predecessor count inside `univ.powersetCard k`, characterizes membership in
`Finset.lexInitSeg n k m` via `lexRank A < m`, and provides concrete kernel-evaluated witnesses.

## Main declarations

- `PaperLib.Finset.dropZero`, `PaperLib.Finset.dropZero_def`, `PaperLib.Finset.mem_dropZero`:
  coordinate shift-down removing `0` and decrementing positive elements of `Fin (n + 1)` into
  `Fin n`.
- `PaperLib.Finset.lexRank`, `PaperLib.Finset.lexRank_def`, `PaperLib.Finset.lexRank_zero`,
  `PaperLib.Finset.lexRank_empty`: fast computable Pascal-binomial lexicographic ranking map on
  `Finset (Fin n)`.
- `PaperLib.Finset.lexUnrank`, `PaperLib.Finset.lexUnrank_def`,
  `PaperLib.Finset.lexUnrank_zero_left`, `PaperLib.Finset.lexUnrank_zero_card`: fast computable
  Pascal-binomial lexicographic unranking map into `Finset (Fin n)`.
- `PaperLib.Finset.card_lexUnrank`, `PaperLib.Finset.lexRank_lt_choose`,
  `PaperLib.Finset.lexRank_lexUnrank`, `PaperLib.Finset.lexUnrank_lexRank`: uniformity, binomial
  rank bound, and two-sided inverse identities.
- `PaperLib.Finset.lexRank_lt_lexRank_iff_lexLt`, `PaperLib.Finset.lexRank_le_lexRank_iff`,
  `PaperLib.Finset.lexRank_eq_card_filter_lexLt`, `PaperLib.Finset.mem_lexInitSeg_iff_lexRank_lt`:
  strict and weak order-preservation with respect to `Finset.lexLt`, predecessor-count formula, and
  `Finset.lexInitSeg` membership characterization.
- `PaperLib.Finset.lexRankEquiv`, `PaperLib.Finset.lexRankEquiv_apply`,
  `PaperLib.Finset.lexRankEquiv_symm_apply`, `PaperLib.Finset.lexRankEquiv_lt_iff_lexLt`: bundled
  equivalence `{A : Finset (Fin n) // #A = k} ≃ Fin (n.choose k)`.
- `PaperLib.Finset.lexRank_lexUnrank_fin_four_two`,
  `PaperLib.Finset.lexUnrank_sixteen_twelve_twelve`,
  `PaperLib.Finset.lexRank_lexUnrank_thirtyFour_fifteen`: complete `Fin 4`, `k = 2` table and fast
  large-parameter kernel witnesses.

## References

* Ilias Kotsireas, Christoph Koutschan, Dursun Bulutoglu, David Arquette, Jonathan Turner, et
  al., *Legendre pairs of lengths $\ell\equiv0$ (mod 5)*, arXiv:2111.02105 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Finset

namespace PaperLib.Finset

/-! ### 1. Coordinate shift-down and Pascal-binomial ranking / unranking definitions -/

section Definitions

/-- Coordinate shift-down map on `Fin (n + 1)` returning `{i : Fin n | i.succ ∈ A}`. -/
@[expose] def dropZero {n : ℕ} (A : Finset (Fin (n + 1))) : Finset (Fin n) :=
  (univ : Finset (Fin n)).filter fun i : Fin n ↦ i.succ ∈ A

/-- Definitional unfolding of `PaperLib.Finset.dropZero`. -/
theorem dropZero_def {n : ℕ} (A : Finset (Fin (n + 1))) :
    dropZero A = (univ : Finset (Fin n)).filter fun i : Fin n ↦ i.succ ∈ A := rfl

/-- Membership characterization for `PaperLib.Finset.dropZero`. -/
@[simp, grind =]
theorem mem_dropZero {n : ℕ} {A : Finset (Fin (n + 1))} {i : Fin n} :
    i ∈ dropZero A ↔ i.succ ∈ A := by
  simp [dropZero_def]

/-- Shifting down the empty set gives the empty set. -/
@[simp]
theorem dropZero_empty (n : ℕ) : dropZero (∅ : Finset (Fin (n + 1))) = ∅ := by
  ext i; simp

/-- Shifting down `insert 0 (S.map (Fin.succEmb n))` recovers `S`. -/
@[simp]
theorem dropZero_insert_zero_map_succEmb {n : ℕ} (S : Finset (Fin n)) :
    dropZero (insert 0 (S.map (Fin.succEmb n))) = S := by
  ext i; simp [Fin.succ_ne_zero]

/-- Shifting down `S.map (Fin.succEmb n)` recovers `S`. -/
@[simp]
theorem dropZero_map_succEmb {n : ℕ} (S : Finset (Fin n)) :
    dropZero (S.map (Fin.succEmb n)) = S := by
  ext i; simp

/-- Reconstructing `A : Finset (Fin (n + 1))` when `0 ∈ A` from `PaperLib.Finset.dropZero A`. -/
theorem insert_zero_map_succEmb_dropZero {n : ℕ} {A : Finset (Fin (n + 1))}
    (h0 : (0 : Fin (n + 1)) ∈ A) :
    insert 0 ((dropZero A).map (Fin.succEmb n)) = A := by
  ext x
  cases x using Fin.cases with
  | zero => simp [h0]
  | succ i => simp [Fin.succ_ne_zero]

/-- Reconstructing `A : Finset (Fin (n + 1))` when `0 ∉ A` from `PaperLib.Finset.dropZero A`. -/
theorem map_succEmb_dropZero {n : ℕ} {A : Finset (Fin (n + 1))}
    (h0 : (0 : Fin (n + 1)) ∉ A) :
    (dropZero A).map (Fin.succEmb n) = A := by
  ext x
  cases x using Fin.cases with
  | zero => simp [h0]
  | succ i => simp

/-- Cardinality of `PaperLib.Finset.dropZero A` when `0 ∈ A`: `#(dropZero A) + 1 = #A`. -/
theorem card_dropZero_add_one_of_mem {n : ℕ} {A : Finset (Fin (n + 1))}
    (h0 : (0 : Fin (n + 1)) ∈ A) : #(dropZero A) + 1 = #A := by
  have h0_not : (0 : Fin (n + 1)) ∉ (dropZero A).map (Fin.succEmb n) := by
    simp [Fin.succ_ne_zero]
  have heq := congrArg card (insert_zero_map_succEmb_dropZero h0)
  rw [card_insert_of_notMem h0_not, card_map] at heq
  exact heq

/-- Cardinality of `PaperLib.Finset.dropZero A` when `0 ∈ A`: `#(dropZero A) = #A - 1`. -/
theorem card_dropZero_of_mem {n : ℕ} {A : Finset (Fin (n + 1))}
    (h0 : (0 : Fin (n + 1)) ∈ A) : #(dropZero A) = #A - 1 := by
  have hc := card_dropZero_add_one_of_mem h0
  omega

/-- Cardinality of `PaperLib.Finset.dropZero A` when `0 ∉ A`: `#(dropZero A) = #A`. -/
theorem card_dropZero_of_notMem {n : ℕ} {A : Finset (Fin (n + 1))}
    (h0 : (0 : Fin (n + 1)) ∉ A) : #(dropZero A) = #A := by
  have heq := congrArg card (map_succEmb_dropZero h0)
  rwa [card_map] at heq

private lemma fast_choose_eq_choose (n k : ℕ) : Nat.fast_choose n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

/-- Fast computable Pascal-binomial lexicographic ranking map on `Finset (Fin n)`. Recursively
adds `n.choose (#A - 1)` when `0 ∉ A` and `0 < #A`, then recurses on `PaperLib.Finset.dropZero A`.
Uses `Nat.fast_choose` internally so kernel reduction evaluates large instances in milliseconds. -/
@[expose] def lexRank : ∀ {n : ℕ}, Finset (Fin n) → ℕ
  | 0, _ => 0
  | n + 1, A =>
    (if (0 : Fin (n + 1)) ∈ A then 0
      else if 0 < #A then Nat.fast_choose n (#A - 1) else 0) +
      lexRank (dropZero A)

/-- Base case of `PaperLib.Finset.lexRank` on `Fin 0`. -/
@[simp]
theorem lexRank_zero (A : Finset (Fin 0)) : lexRank A = 0 := rfl

/-- Recursive Pascal-binomial equation for `PaperLib.Finset.lexRank` on `Fin (n + 1)`. -/
theorem lexRank_def {n : ℕ} (A : Finset (Fin (n + 1))) :
    lexRank A =
      (if (0 : Fin (n + 1)) ∈ A then 0 else if 0 < #A then n.choose (#A - 1) else 0) +
        lexRank (dropZero A) := by
  change (if (0 : Fin (n + 1)) ∈ A then 0
      else if 0 < #A then Nat.fast_choose n (#A - 1) else 0) + lexRank (dropZero A) = _
  rw [fast_choose_eq_choose]

/-- The lexicographic rank of the empty set is `0`. -/
@[simp]
theorem lexRank_empty (n : ℕ) : lexRank (∅ : Finset (Fin n)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lexRank_def]; simp [ih]

/-- Step evaluation of `PaperLib.Finset.lexRank` when `0 ∈ A`. -/
theorem lexRank_of_mem_zero {n : ℕ} {A : Finset (Fin (n + 1))}
    (h0 : (0 : Fin (n + 1)) ∈ A) : lexRank A = lexRank (dropZero A) := by
  rw [lexRank_def, ite_eq_left h0, Nat.zero_add]

/-- Step evaluation of `PaperLib.Finset.lexRank` when `0 ∉ A` and `0 < #A`. -/
theorem lexRank_of_notMem_zero {n : ℕ} {A : Finset (Fin (n + 1))}
    (h0 : (0 : Fin (n + 1)) ∉ A) (hpos : 0 < #A) :
    lexRank A = n.choose (#A - 1) + lexRank (dropZero A) := by
  rw [lexRank_def, ite_eq_right h0, ite_eq_left hpos]

/-- Fast computable Pascal-binomial lexicographic unranking map `lexUnrank n k r : Finset (Fin n)`,
returning the `r`-th `k`-element subset of `Fin n` in lexicographic order when `r < n.choose k`
(and `∅` when `n = 0` or `k = 0`). Uses `Nat.fast_choose` internally for fast kernel reduction. -/
@[expose] def lexUnrank : (n : ℕ) → ℕ → ℕ → Finset (Fin n)
  | 0, _, _ => ∅
  | _, 0, _ => ∅
  | n + 1, k + 1, r =>
    if r < Nat.fast_choose n k then
      insert 0 ((lexUnrank n k r).map (Fin.succEmb n))
    else
      (lexUnrank n (k + 1) (r - Nat.fast_choose n k)).map (Fin.succEmb n)

/-- Base case of `PaperLib.Finset.lexUnrank` on `Fin 0`. -/
@[simp]
theorem lexUnrank_zero_left (k r : ℕ) : lexUnrank 0 k r = ∅ := rfl

/-- Base case of `PaperLib.Finset.lexUnrank` for cardinality `k = 0`. -/
@[simp]
theorem lexUnrank_zero_card (n r : ℕ) : lexUnrank n 0 r = ∅ := by
  cases n <;> rfl

/-- Recursive Pascal-binomial equation for `PaperLib.Finset.lexUnrank` at `n + 1` and `k + 1`. -/
theorem lexUnrank_def (n k r : ℕ) :
    lexUnrank (n + 1) (k + 1) r =
      if r < n.choose k then
        insert 0 ((lexUnrank n k r).map (Fin.succEmb n))
      else
        (lexUnrank n (k + 1) (r - n.choose k)).map (Fin.succEmb n) := by
  change (if r < Nat.fast_choose n k then insert 0 ((lexUnrank n k r).map (Fin.succEmb n))
      else (lexUnrank n (k + 1) (r - Nat.fast_choose n k)).map (Fin.succEmb n)) = _
  rw [fast_choose_eq_choose]

end Definitions

/-! ### 2. Cardinality, bounds, and round-trip identities -/

section RoundTrip

/-- Whenever `r < n.choose k`, `PaperLib.Finset.lexUnrank n k r` has exact cardinality `k`. -/
theorem card_lexUnrank {n k r : ℕ} (hr : r < n.choose k) : #(lexUnrank n k r) = k := by
  induction n generalizing k r with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp at hr
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [lexUnrank_def]
      split_ifs with hlt
      · have h0 : (0 : Fin (n + 1)) ∉ (lexUnrank n k r).map (Fin.succEmb n) := by
          simp [Fin.succ_ne_zero]
        rw [card_insert_of_notMem h0, card_map, ih hlt]
      · rw [Nat.choose_succ_succ'] at hr
        have hlt' : r - n.choose k < n.choose (k + 1) := by omega
        rw [card_map, ih hlt']

/-- Every `k`-element subset `A ⊆ Fin n` satisfies `lexRank A < n.choose k`. -/
theorem lexRank_lt_choose {n k : ℕ} {A : Finset (Fin n)} (hA : #A = k) :
    lexRank A < n.choose k := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by rw [← hA, Subsingleton.elim A ∅, card_empty]
    subst hk; simp
  | succ n ih =>
    cases k with
    | zero =>
      have hAe : A = ∅ := card_eq_zero.mp hA
      subst hAe; simp
    | succ k =>
      by_cases h0 : (0 : Fin (n + 1)) ∈ A
      · rw [lexRank_of_mem_zero h0, Nat.choose_succ_succ']
        have hdrop : #(dropZero A) = k := by rw [card_dropZero_of_mem h0, hA]; rfl
        exact (ih hdrop).trans_le (Nat.le_add_right _ _)
      · have hpos : 0 < #A := by omega
        rw [lexRank_of_notMem_zero h0 hpos, hA, Nat.add_one_sub_one, Nat.choose_succ_succ']
        have hdrop : #(dropZero A) = k + 1 := by rw [card_dropZero_of_notMem h0, hA]
        exact Nat.add_lt_add_left (ih hdrop) _

/-- Right-inverse identity: for `r < n.choose k`, `lexRank (lexUnrank n k r) = r`. -/
@[simp]
theorem lexRank_lexUnrank {n k r : ℕ} (hr : r < n.choose k) :
    lexRank (lexUnrank n k r) = r := by
  induction n generalizing k r with
  | zero =>
    cases k with
    | zero => simp only [Nat.choose_zero_right, Nat.lt_one_iff] at hr; simp [hr]
    | succ k => simp at hr
  | succ n ih =>
    cases k with
    | zero => simp only [Nat.choose_zero_right, Nat.lt_one_iff] at hr; simp [hr]
    | succ k =>
      rw [lexUnrank_def]
      split_ifs with hlt
      · have h0 : (0 : Fin (n + 1)) ∈ insert 0 ((lexUnrank n k r).map (Fin.succEmb n)) :=
          mem_insert_self 0 _
        rw [lexRank_of_mem_zero h0, dropZero_insert_zero_map_succEmb, ih hlt]
      · rw [Nat.choose_succ_succ'] at hr
        have hlt' : r - n.choose k < n.choose (k + 1) := by omega
        have h0 : (0 : Fin (n + 1)) ∉ (lexUnrank n (k + 1) (r - n.choose k)).map (Fin.succEmb n) :=
          by simp [Fin.succ_ne_zero]
        have hcard : #((lexUnrank n (k + 1) (r - n.choose k)).map (Fin.succEmb n)) = k + 1 := by
          rw [card_map, card_lexUnrank hlt']
        rw [lexRank_of_notMem_zero h0 (by omega), hcard, Nat.add_one_sub_one,
          dropZero_map_succEmb, ih hlt']
        omega

/-- Left-inverse identity: for `#A = k`, `lexUnrank n k (lexRank A) = A`. -/
@[simp]
theorem lexUnrank_lexRank {n k : ℕ} {A : Finset (Fin n)} (hA : #A = k) :
    lexUnrank n k (lexRank A) = A := by
  induction n generalizing k with
  | zero =>
    rw [Subsingleton.elim A ∅]
    cases k <;> simp at hA ⊢
  | succ n ih =>
    cases k with
    | zero =>
      have hAe : A = ∅ := card_eq_zero.mp hA
      subst hAe; simp
    | succ k =>
      by_cases h0 : (0 : Fin (n + 1)) ∈ A
      · have hdrop : #(dropZero A) = k := by rw [card_dropZero_of_mem h0, hA]; rfl
        have hlt : lexRank (dropZero A) < n.choose k := lexRank_lt_choose hdrop
        rw [lexRank_of_mem_zero h0, lexUnrank_def, ite_eq_left hlt, ih hdrop,
          insert_zero_map_succEmb_dropZero h0]
      · have hpos : 0 < #A := by omega
        have hdrop : #(dropZero A) = k + 1 := by rw [card_dropZero_of_notMem h0, hA]
        rw [lexRank_of_notMem_zero h0 hpos, hA, Nat.add_one_sub_one, lexUnrank_def,
          ite_eq_right (by omega : ¬ (n.choose k + lexRank (dropZero A) < n.choose k)),
          Nat.add_sub_cancel_left, ih hdrop, map_succEmb_dropZero h0]

end RoundTrip

/-! ### 3. Order isomorphism, predecessor count, initial segments, and `lexRankEquiv` -/

section OrderAndEquiv

private lemma lexLt_dropZero_iff {n : ℕ} {A B : Finset (Fin (n + 1))}
    (h0 : (0 : Fin (n + 1)) ∈ A ↔ (0 : Fin (n + 1)) ∈ B) :
    lexLt A B ↔ lexLt (dropZero A) (dropZero B) := by
  rw [lexLt_iff_exists_mem_notMem_forall_lt, lexLt_iff_exists_mem_notMem_forall_lt]
  constructor
  · rintro ⟨a, haA, haB, hpre⟩
    cases a using Fin.cases with
    | zero => exact (haB (h0.mp haA)).elim
    | succ i =>
      refine ⟨i, mem_dropZero.mpr haA, fun hiB ↦ haB (mem_dropZero.mp hiB), fun j hji ↦ ?_⟩
      simpa [mem_dropZero] using hpre j.succ (Fin.succ_lt_succ_iff.mpr hji)
  · rintro ⟨i, hiA, hiB, hpre⟩
    refine ⟨i.succ, mem_dropZero.mp hiA, fun hiB' ↦ hiB (mem_dropZero.mpr hiB'), fun b hbi ↦ ?_⟩
    cases b using Fin.cases with
    | zero => exact h0
    | succ j =>
      simpa [mem_dropZero] using hpre j (Fin.succ_lt_succ_iff.mp hbi)

private lemma lexLt_of_mem_zero_notMem_zero {n : ℕ} {A B : Finset (Fin (n + 1))}
    (hA : (0 : Fin (n + 1)) ∈ A) (hB : (0 : Fin (n + 1)) ∉ B) : lexLt A B :=
  lexLt_iff_exists_mem_notMem_forall_lt.mpr
    ⟨0, hA, hB, fun b hb ↦ (Fin.not_lt_zero b hb).elim⟩

/-- Strict order isomorphism between `PaperLib.Finset.lexRank` and `Finset.lexLt` on `k`-element
subsets of `Fin n`. -/
theorem lexRank_lt_lexRank_iff_lexLt {n k : ℕ} {A B : Finset (Fin n)}
    (hA : #A = k) (hB : #B = k) :
    lexRank A < lexRank B ↔ lexLt A B := by
  induction n generalizing k with
  | zero =>
    have hAe : A = ∅ := Subsingleton.elim A ∅
    have hBe : B = ∅ := Subsingleton.elim B ∅
    subst hAe hBe
    simp [lexLt_irrefl]
  | succ n ih =>
    cases k with
    | zero =>
      have hAe : A = ∅ := card_eq_zero.mp hA
      have hBe : B = ∅ := card_eq_zero.mp hB
      subst hAe hBe
      simp [lexLt_irrefl]
    | succ k =>
      by_cases h0A : (0 : Fin (n + 1)) ∈ A <;> by_cases h0B : (0 : Fin (n + 1)) ∈ B
      · have hAd : #(dropZero A) = k := by rw [card_dropZero_of_mem h0A, hA]; rfl
        have hBd : #(dropZero B) = k := by rw [card_dropZero_of_mem h0B, hB]; rfl
        rw [lexRank_of_mem_zero h0A, lexRank_of_mem_zero h0B,
          lexLt_dropZero_iff (by simp [h0A, h0B]), ih hAd hBd]
      · have hAd : #(dropZero A) = k := by rw [card_dropZero_of_mem h0A, hA]; rfl
        have hltA : lexRank A < n.choose k := by
          rw [lexRank_of_mem_zero h0A]; exact lexRank_lt_choose hAd
        have hgeB : n.choose k ≤ lexRank B := by
          rw [lexRank_of_notMem_zero h0B (by omega), hB, Nat.add_one_sub_one]
          exact Nat.le_add_right _ _
        exact iff_of_true (hltA.trans_le hgeB) (lexLt_of_mem_zero_notMem_zero h0A h0B)
      · have hBd : #(dropZero B) = k := by rw [card_dropZero_of_mem h0B, hB]; rfl
        have hltB : lexRank B < n.choose k := by
          rw [lexRank_of_mem_zero h0B]; exact lexRank_lt_choose hBd
        have hgeA : n.choose k ≤ lexRank A := by
          rw [lexRank_of_notMem_zero h0A (by omega), hA, Nat.add_one_sub_one]
          exact Nat.le_add_right _ _
        exact iff_of_false (by omega)
          (lexLt_asymm (lexLt_of_mem_zero_notMem_zero h0B h0A))
      · have hAd : #(dropZero A) = k + 1 := by rw [card_dropZero_of_notMem h0A, hA]
        have hBd : #(dropZero B) = k + 1 := by rw [card_dropZero_of_notMem h0B, hB]
        rw [lexRank_of_notMem_zero h0A (by omega), lexRank_of_notMem_zero h0B (by omega),
          hA, hB, Nat.add_one_sub_one, Nat.add_lt_add_iff_left,
          lexLt_dropZero_iff (by simp [h0A, h0B]), ih hAd hBd]

/-- Weak order equivalence between `PaperLib.Finset.lexRank` and `Finset.lexLt` on `k`-element
subsets of `Fin n`: `lexRank A ≤ lexRank B ↔ lexLt A B ∨ A = B`. -/
theorem lexRank_le_lexRank_iff {n k : ℕ} {A B : Finset (Fin n)}
    (hA : #A = k) (hB : #B = k) :
    lexRank A ≤ lexRank B ↔ lexLt A B ∨ A = B := by
  rw [le_iff_lt_or_eq, lexRank_lt_lexRank_iff_lexLt hA hB]
  refine or_congr_right ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [← lexUnrank_lexRank hA, ← lexUnrank_lexRank hB, h]

/-- Predecessor-counting characterization of `PaperLib.Finset.lexRank`: for any `k`-element subset
`A ⊆ Fin n`, `lexRank A` equals the number of `k`-element subsets strictly preceding `A` in
`Finset.lexLt`. -/
theorem lexRank_eq_card_filter_lexLt {n k : ℕ} {A : Finset (Fin n)} (hA : #A = k) :
    lexRank A = #{B ∈ (univ : Finset (Fin n)).powersetCard k | lexLt B A} := by
  symm
  rw [← card_range (lexRank A)]
  refine card_bij (fun B _ ↦ lexRank B) (fun B hB ↦ ?_) (fun B₁ hB₁ B₂ hB₂ h ↦ ?_)
    (fun r hr ↦ ?_)
  · simp only [mem_filter, mem_powersetCard_univ] at hB
    exact mem_range.mpr ((lexRank_lt_lexRank_iff_lexLt hB.1 hA).mpr hB.2)
  · simp only [mem_filter, mem_powersetCard_univ] at hB₁ hB₂
    rw [← lexUnrank_lexRank hB₁.1, ← lexUnrank_lexRank hB₂.1, h]
  · have hr' : r < n.choose k := (mem_range.mp hr).trans (lexRank_lt_choose hA)
    refine ⟨lexUnrank n k r, mem_filter.mpr ⟨mem_powersetCard_univ.mpr (card_lexUnrank hr'), ?_⟩,
      lexRank_lexUnrank hr'⟩
    exact (lexRank_lt_lexRank_iff_lexLt (card_lexUnrank hr') hA).mp
      ((lexRank_lexUnrank hr').trans_lt (mem_range.mp hr))

/-- Characterization of `Finset.lexInitSeg` membership in terms of `PaperLib.Finset.lexRank`:
`A ∈ lexInitSeg n k m ↔ #A = k ∧ lexRank A < m`. -/
theorem mem_lexInitSeg_iff_lexRank_lt {n k m : ℕ} {A : Finset (Fin n)} :
    A ∈ lexInitSeg n k m ↔ #A = k ∧ lexRank A < m := by
  rw [mem_lexInitSeg]
  refine and_congr_right fun hA ↦ ?_
  rw [← lexRank_eq_card_filter_lexLt hA]

/-- Canonical bijection between `{A : Finset (Fin n) // #A = k}` and `Fin (n.choose k)` induced
by `PaperLib.Finset.lexRank` and `PaperLib.Finset.lexUnrank`. -/
@[expose] def lexRankEquiv (n k : ℕ) : {A : Finset (Fin n) // #A = k} ≃ Fin (n.choose k) where
  toFun A := ⟨lexRank A.val, lexRank_lt_choose A.property⟩
  invFun r := ⟨lexUnrank n k r.val, card_lexUnrank r.isLt⟩
  left_inv A := Subtype.ext (lexUnrank_lexRank A.property)
  right_inv r := Fin.ext (lexRank_lexUnrank r.isLt)

/-- Forward evaluation of `PaperLib.Finset.lexRankEquiv`. -/
@[simp]
theorem lexRankEquiv_apply {n k : ℕ} (A : {A : Finset (Fin n) // #A = k}) :
    lexRankEquiv n k A = ⟨lexRank A.val, lexRank_lt_choose A.property⟩ := rfl

/-- Inverse evaluation of `PaperLib.Finset.lexRankEquiv`. -/
@[simp]
theorem lexRankEquiv_symm_apply {n k : ℕ} (r : Fin (n.choose k)) :
    (lexRankEquiv n k).symm r = ⟨lexUnrank n k r.val, card_lexUnrank r.isLt⟩ := rfl

/-- Order preservation of `PaperLib.Finset.lexRankEquiv`: `lexRankEquiv n k A < lexRankEquiv n k B
↔ lexLt A.1 B.1`. -/
theorem lexRankEquiv_lt_iff_lexLt {n k : ℕ} {A B : {A : Finset (Fin n) // #A = k}} :
    lexRankEquiv n k A < lexRankEquiv n k B ↔ lexLt A.val B.val := by
  simp only [Fin.lt_def, lexRankEquiv_apply]
  exact lexRank_lt_lexRank_iff_lexLt A.property B.property

end OrderAndEquiv

/-! ### 4. Concrete ranking and unranking witnesses -/

section Witnesses

/-- Complete lexicographic ranking and unranking table for all `6` two-element subsets of
`Fin 4`. -/
theorem lexRank_lexUnrank_fin_four_two :
    Nontrivial (Fin 4) ∧
      lexRank ({0, 1} : Finset (Fin 4)) = 0 ∧
      lexRank ({0, 2} : Finset (Fin 4)) = 1 ∧
      lexRank ({0, 3} : Finset (Fin 4)) = 2 ∧
      lexRank ({1, 2} : Finset (Fin 4)) = 3 ∧
      lexRank ({1, 3} : Finset (Fin 4)) = 4 ∧
      lexRank ({2, 3} : Finset (Fin 4)) = 5 ∧
      lexUnrank 4 2 0 = {0, 1} ∧
      lexUnrank 4 2 1 = {0, 2} ∧
      lexUnrank 4 2 2 = {0, 3} ∧
      lexUnrank 4 2 3 = {1, 2} ∧
      lexUnrank 4 2 4 = {1, 3} ∧
      lexUnrank 4 2 5 = {2, 3} := by
  refine ⟨inferInstance, ?_⟩
  decide

/-- Fast large-parameter kernel witness for `Fin 16`, `k = 12`, `r = 12`, verifying exact
unranking, cardinality, and ranking round-trip by kernel reduction (`decide`). -/
theorem lexUnrank_sixteen_twelve_twelve :
    Nontrivial (Fin 16) ∧
      lexUnrank 16 12 12 = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14} ∧
      #(lexUnrank 16 12 12) = 12 ∧
      lexRank (lexUnrank 16 12 12) = 12 ∧
      lexRank ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14} : Finset (Fin 16)) = 12 := by
  refine ⟨inferInstance, ?_⟩
  decide

/-- Fast kernel-reduction witness on `Fin 34`, `k = 15`, `r = 1321116338`, verifying
`(34).choose 15`-uniformity and round-trip inversion in milliseconds via `decide`. -/
theorem lexRank_lexUnrank_thirtyFour_fifteen :
    1321116338 < Nat.choose 34 15 ∧
      #(lexUnrank 34 15 1321116338) = 15 ∧
      lexRank (lexUnrank 34 15 1321116338) = 1321116338 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.choose_eq_descFactorial_div_factorial]
    decide
  · decide
  · decide

end Witnesses

end PaperLib.Finset
