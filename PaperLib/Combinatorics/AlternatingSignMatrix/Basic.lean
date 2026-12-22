module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Alternating Sign Matrices

This module develops the foundational combinatorial and algebraic theory of **alternating sign
matrices** (ASMs) of order `n`, introduced by Mills, Robbins, and Rumsey (1983).

An `n × n` integer matrix `A` is an alternating sign matrix (`Matrix.IsAlternatingSign A`) if:
1. Every entry `A i j` belongs to `{-1, 0, 1}`;
2. All partial row sums `∑_{j' ≤ j} A i j'` and partial column sums `∑_{i' ≤ i} A i' j` belong to
   `{0, 1}`;
3. Every full row sum `∑_j A i j` and every full column sum `∑_i A i j` equals `1`.

## Main declarations

* `List.IsAlternatingOneList`: inductive predicate for `{-1, 1}`-lists of the form `[1]`,
  `[1, -1, 1]`, `[1, -1, 1, -1, 1]`, ..., together with `List.isAlternatingOneList_iff_explicit`
  and `List.isAlternatingOneList_filter_iff`.
* `Matrix.IsAlternatingSign`: predicate on `Matrix (Fin n) (Fin n) ℤ` characterizing alternating
  sign matrices via entry bounds, `{0, 1}` partial row/column sums, and unit full row/column sums,
  together with `Matrix.isAlternatingSign_iff_nonzero_lists` and
  `Matrix.isAlternatingSign_iff_explicit_nonzero` proving equivalence with the alternating
  nonzero-entry characterization along every row and column.
* `AlternatingSignMatrix`: bundled structure of `n × n` alternating sign matrices with `@[ext]`,
  function and matrix coercions, `DecidableEq`, and `Fintype`.
* `AlternatingSignMatrix.transpose`, `AlternatingSignMatrix.reflectRows`,
  `AlternatingSignMatrix.reflectCols`, `AlternatingSignMatrix.rotate180`, and
  `AlternatingSignMatrix.ofPerm`: dihedral symmetries and injective embedding of permutation
  matrices (`AlternatingSignMatrix.isPermMatrix_iff_negOneCount_eq_zero`).
* `AlternatingSignMatrix.oneCount`, `AlternatingSignMatrix.negOneCount`,
  `AlternatingSignMatrix.oneCount_eq_add_negOneCount`, boundary nonnegativity
  (`first_row_eq_zero_or_one`, `last_row_eq_zero_or_one`, `first_col_eq_zero_or_one`,
  `last_col_eq_zero_or_one`, `corner_eq_zero_or_one`), and exact enumerations and concrete
  witnesses for `n = 0, 1, 2, 3` (`card_zero`, `card_one`, `card_two`, `card_three`, `centerASM3`).
-/

@[expose] public section

/-! ### 1. Alternating Sign Lists and Prefix-Sum Equivalence -/

namespace List

/-- A list of integers is a **1-starting, 1-ending alternating sign list** (`[1]`, `[1, -1, 1]`,
`[1, -1, 1, -1, 1]`, ...) if it starts with `1`, ends with `1`, has entries in `{-1, 1}`, and
alternates sign at every consecutive step. -/
inductive IsAlternatingOneList : List ℤ → Prop
  /-- The singleton list `[1]` is an alternating sign list. -/
  | single : IsAlternatingOneList [1]
  /-- Prepending `1, -1` to an alternating sign list preserves the property. -/
  | cons_pair {l : List ℤ} (hl : IsAlternatingOneList l) : IsAlternatingOneList (1 :: -1 :: l)

@[simp]
theorem not_isAlternatingOneList_nil : ¬ IsAlternatingOneList [] := by rintro ⟨⟩

@[simp]
theorem isAlternatingOneList_singleton_iff (a : ℤ) :
    IsAlternatingOneList [a] ↔ a = 1 :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .single⟩

/-- Every `IsAlternatingOneList` is nonempty. -/
theorem IsAlternatingOneList.ne_nil {l : List ℤ} (h : IsAlternatingOneList l) : l ≠ [] :=
  fun hr ↦ not_isAlternatingOneList_nil (hr ▸ h)

/-- The first entry of an `IsAlternatingOneList` equals `1`. -/
theorem IsAlternatingOneList.head {l : List ℤ} (h : IsAlternatingOneList l) :
    l.head h.ne_nil = 1 := by
  cases h <;> rfl

/-- The last entry of an `IsAlternatingOneList` equals `1`. -/
theorem IsAlternatingOneList.getLast {l : List ℤ} (h : IsAlternatingOneList l) :
    l.getLast h.ne_nil = 1 := by
  induction h with
  | single => rfl
  | @cons_pair l' hl ih =>
    rw [List.getLast_cons (List.cons_ne_nil (-1) l'), List.getLast_cons hl.ne_nil]
    exact ih

/-- Every entry of an `IsAlternatingOneList` is `-1` or `1`. -/
theorem IsAlternatingOneList.mem_neg_one_or_one {l : List ℤ} (h : IsAlternatingOneList l)
    {x : ℤ} (hx : x ∈ l) : x = -1 ∨ x = 1 := by
  induction h with
  | single => exact Or.inr (List.mem_singleton.mp hx)
  | cons_pair _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx1
    · exact Or.inr rfl
    · rcases List.mem_cons.mp hx1 with rfl | hx2
      · exact Or.inl rfl
      · exact ih hx2

/-- The sum of an `IsAlternatingOneList` equals `1`. -/
theorem IsAlternatingOneList.sum_eq_one {l : List ℤ} (h : IsAlternatingOneList l) :
    l.sum = 1 := by
  induction h with
  | single => simp
  | cons_pair _ ih => simp [ih]

/-- Consecutive entries of an `IsAlternatingOneList` negate one another. -/
theorem IsAlternatingOneList.isChain_neg {l : List ℤ} (h : IsAlternatingOneList l) :
    l.IsChain (fun a b ↦ b = -a) := by
  induction h with
  | single => simp
  | @cons_pair l' hl ih =>
    rcases hl with _ | @⟨l'', _⟩
    · simp
    · simp only [List.isChain_cons_cons, neg_neg, true_and] at ih ⊢
      exact ih

/-- Reversing an `IsAlternatingOneList` yields an `IsAlternatingOneList`. -/
theorem IsAlternatingOneList.reverse {l : List ℤ} (h : IsAlternatingOneList l) :
    IsAlternatingOneList l.reverse := by
  have append_pair : ∀ {m : List ℤ}, IsAlternatingOneList m →
      IsAlternatingOneList (m ++ [-1, 1]) := by
    intro m hm
    induction hm with
    | single => exact .cons_pair .single
    | cons_pair _ ih => exact .cons_pair ih
  induction h with
  | single => exact .single
  | cons_pair _ ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] using
      append_pair ih

@[simp]
theorem isAlternatingOneList_reverse_iff (l : List ℤ) :
    IsAlternatingOneList l.reverse ↔ IsAlternatingOneList l :=
  ⟨fun h ↦ by simpa using h.reverse, IsAlternatingOneList.reverse⟩

/-- Explicit characterization of `List.IsAlternatingOneList`: a nonempty list of entries in
`{-1, 1}` starting with `1`, ending with `1`, whose consecutive entries have opposite sign. -/
theorem isAlternatingOneList_iff_explicit (l : List ℤ) :
    IsAlternatingOneList l ↔
      ∃ hne : l ≠ [],
        (∀ x ∈ l, x = -1 ∨ x = 1) ∧
        l.head hne = 1 ∧
        l.getLast hne = 1 ∧
        l.IsChain (fun a b ↦ b = -a) := by
  refine ⟨fun h ↦ ⟨h.ne_nil, fun x hx ↦ h.mem_neg_one_or_one hx, h.head, h.getLast,
    h.isChain_neg⟩, ?_⟩
  suffices ∀ n : ℕ, ∀ l : List ℤ, l.length ≤ n →
      (∃ hne : l ≠ [], (∀ x ∈ l, x = -1 ∨ x = 1) ∧ l.head hne = 1 ∧ l.getLast hne = 1 ∧
        l.IsChain (fun a b ↦ b = -a)) → IsAlternatingOneList l from
    this l.length l le_rfl
  intro n
  induction n with
  | zero =>
    rintro l hl ⟨hne, -⟩
    exact absurd (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)) hne
  | succ n ih =>
    rintro l hl ⟨hne, hmem, hhead, hlast, hchain⟩
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · exact absurd rfl hne
    · simp only [List.head_cons] at hhead; exact hhead ▸ .single
    · simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil _ _),
        List.getLast_singleton, List.isChain_cons_cons] at hhead hlast hchain
      omega
    · simp only [List.head_cons] at hhead
      subst hhead
      have hch1 : b = -1 ∧ c = -b ∧ List.IsChain (fun x y : ℤ ↦ y = -x) (c :: rest) := by
        simpa only [List.isChain_cons_cons] using hchain
      rcases hch1 with ⟨rfl, hc, hcrest⟩
      have hc1 : c = 1 := by omega
      subst hc1
      refine .cons_pair (ih (1 :: rest) (by simp only [List.length_cons] at hl ⊢; omega) ?_)
      refine ⟨List.cons_ne_nil _ _,
        fun x hx ↦ hmem x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)), rfl, ?_, hcrest⟩
      simpa only [List.getLast_cons (List.cons_ne_nil _ _)] using hlast

private theorem isAlternatingOneList_aux (l : List ℤ) :
    (∀ x ∈ l, x = -1 ∨ x = 0 ∨ x = 1) →
    ((∀ k : ℕ, k ≤ l.length → (l.take k).sum = 0 ∨ (l.take k).sum = 1) ∧ l.sum = 1 ↔
      IsAlternatingOneList (l.filter (· ≠ 0))) ∧
    ((∀ k : ℕ, k ≤ l.length → (l.take k).sum = 0 ∨ (l.take k).sum = -1) ∧ l.sum = 0 ↔
      l.filter (· ≠ 0) = [] ∨
        ∃ m : List ℤ, l.filter (· ≠ 0) = -1 :: m ∧ IsAlternatingOneList m) := by
  induction l with
  | nil =>
    intro _
    exact ⟨⟨fun ⟨_, hs⟩ ↦ by simp at hs, fun h ↦ absurd h (by simp)⟩, by simp⟩
  | cons a rest ih =>
    intro hmem
    obtain ⟨ih0, ih1⟩ := ih fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx)
    have take_forall : ∀ P : ℤ → Prop,
        (∀ k : ℕ, k ≤ (a :: rest).length → P ((a :: rest).take k).sum) ↔
        P 0 ∧ ∀ k : ℕ, k ≤ rest.length → P (a + (rest.take k).sum) := fun P ↦
      ⟨fun h ↦ ⟨by simpa using h 0 (Nat.zero_le _),
        fun k hk ↦ by simpa [List.take_succ_cons] using h (k + 1) (Nat.succ_le_succ hk)⟩,
       fun ⟨h0, hsucc⟩ k hk ↦ by
        cases k with
        | zero => simpa using h0
        | succ k => simpa [List.take_succ_cons] using hsucc k (Nat.le_of_succ_le_succ hk)⟩
    rcases hmem a List.mem_cons_self with rfl | rfl | rfl
    · have hfilt : ((-1 : ℤ) :: rest).filter (· ≠ 0) = -1 :: rest.filter (· ≠ 0) := rfl
      refine ⟨?_, ?_⟩
      · rw [take_forall (fun s ↦ s = 0 ∨ s = 1), hfilt]
        exact ⟨fun ⟨⟨_, hstep⟩, _⟩ ↦ by
            have h0 := hstep 0 (Nat.zero_le _)
            simp only [List.take_zero, List.sum_nil, add_zero] at h0; omega,
          fun h ↦ by cases h⟩
      · rw [take_forall (fun s ↦ s = 0 ∨ s = -1), hfilt, List.sum_cons]
        refine ⟨fun ⟨⟨_, hstep⟩, hsum⟩ ↦ Or.inr ⟨rest.filter (· ≠ 0), rfl,
            ih0.mp ⟨fun k hk ↦ by have hk' := hstep k hk; omega, by omega⟩⟩, ?_⟩
        rintro (hnel | ⟨m, hm_eq, hm⟩)
        · simp at hnel
        · injection hm_eq with _ hm_eq'
          obtain ⟨hstep, hsum⟩ := ih0.mpr (hm_eq' ▸ hm)
          exact ⟨⟨Or.inl rfl, fun k hk ↦ by have hk' := hstep k hk; omega⟩, by omega⟩
    · have hfilt : ((0 : ℤ) :: rest).filter (· ≠ 0) = rest.filter (· ≠ 0) := rfl
      rw [hfilt, List.sum_cons, zero_add]
      exact ⟨by rw [take_forall (fun s ↦ s = 0 ∨ s = 1), ← ih0]; simp,
        by rw [take_forall (fun s ↦ s = 0 ∨ s = -1), ← ih1]; simp⟩
    · have hfilt : ((1 : ℤ) :: rest).filter (· ≠ 0) = 1 :: rest.filter (· ≠ 0) := rfl
      refine ⟨?_, ?_⟩
      · rw [take_forall (fun s ↦ s = 0 ∨ s = 1), hfilt, List.sum_cons]
        trans ((∀ k : ℕ, k ≤ rest.length → (rest.take k).sum = 0 ∨ (rest.take k).sum = -1) ∧
            rest.sum = 0)
        · exact ⟨fun ⟨⟨_, hstep⟩, hsum⟩ ↦
              ⟨fun k hk ↦ by have hk' := hstep k hk; omega, by omega⟩,
            fun ⟨hstep, hsum⟩ ↦
              ⟨⟨Or.inl rfl, fun k hk ↦ by have hk' := hstep k hk; omega⟩, by omega⟩⟩
        · rw [ih1]
          refine ⟨?_, fun h ↦ ?_⟩
          · rintro (hnil | ⟨m, hfm, hm⟩)
            · exact hnil ▸ .single
            · exact hfm ▸ .cons_pair hm
          · generalize rest.filter (· ≠ 0) = fl at h
            rcases h with _ | @⟨m, hm⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨m, rfl, hm⟩
      · rw [take_forall (fun s ↦ s = 0 ∨ s = -1), hfilt, List.sum_cons]
        refine ⟨fun ⟨⟨_, hstep⟩, _⟩ ↦ ?_, ?_⟩
        · have h0 := hstep 0 (Nat.zero_le _)
          simp only [List.take_zero, List.sum_nil, add_zero] at h0; omega
        · rintro (hnil | ⟨m, hfm, _⟩)
          · simp at hnil
          · injection hfm with h1 _; omega

/-- For any list `l : List ℤ`, all entries lie in `{-1, 0, 1}`, all prefix sums lie in `{0, 1}`,
and `l.sum = 1` if and only if all entries lie in `{-1, 0, 1}` and the filtered list of nonzero
entries `l.filter (· ≠ 0)` is an alternating `1, -1, 1, ..., -1, 1` list. -/
theorem isAlternatingOneList_filter_iff (l : List ℤ) :
    ((∀ x ∈ l, x = -1 ∨ x = 0 ∨ x = 1) ∧
      (∀ k : ℕ, k ≤ l.length → (l.take k).sum = 0 ∨ (l.take k).sum = 1) ∧ l.sum = 1) ↔
      (∀ x ∈ l, x = -1 ∨ x = 0 ∨ x = 1) ∧ IsAlternatingOneList (l.filter (· ≠ 0)) :=
  and_congr_right fun hmem ↦ (isAlternatingOneList_aux l hmem).1

end List

/-! ### 2. Alternating Sign Vectors and `Matrix.IsAlternatingSign` -/

namespace Matrix

/-- The list of nonzero entries of a finite integer vector `v : Fin n → ℤ`, read in increasing
order of index. -/
def nonzeroVecEntries {n : ℕ} (v : Fin n → ℤ) : List ℤ :=
  (List.ofFn v).filter (· ≠ 0)

theorem nonzeroVecEntries_def {n : ℕ} (v : Fin n → ℤ) :
    nonzeroVecEntries v = (List.ofFn v).filter (· ≠ 0) :=
  rfl

@[simp]
theorem nonzeroVecEntries_zero (v : Fin 0 → ℤ) : nonzeroVecEntries v = [] :=
  rfl

private theorem sum_le_eq_take_ofFn_sum {n : ℕ} (v : Fin n → ℤ) (j : Fin n) :
    (∑ k : Fin n with k ≤ j, v k) = ((List.ofFn v).take (j.val + 1)).sum := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    rw [List.ofFn_succ, Finset.sum_filter, Fin.sum_univ_succ]
    refine Fin.cases ?_ ?_ j
    · simp only [Fin.le_zero_iff, ite_true, Fin.succ_ne_zero, ite_false, Finset.sum_const_zero,
        add_zero, Fin.val_zero, zero_add, List.take_succ_cons, List.take_zero, List.sum_singleton]
    · intro j'
      simp only [Fin.zero_le, ite_true, Fin.succ_le_succ_iff, ← Finset.sum_filter, Fin.val_succ,
        List.take_succ_cons, List.sum_cons, ih (fun i ↦ v i.succ) j']

private theorem isAlternatingOneList_nonzeroVecEntries_iff {n : ℕ} (v : Fin n → ℤ) :
    ((∀ j : Fin n, v j = -1 ∨ v j = 0 ∨ v j = 1) ∧
      (∀ j : Fin n, (∑ k : Fin n with k ≤ j, v k) = 0 ∨ (∑ k : Fin n with k ≤ j, v k) = 1) ∧
      (∑ k : Fin n, v k) = 1) ↔
    (∀ j : Fin n, v j = -1 ∨ v j = 0 ∨ v j = 1) ∧
      List.IsAlternatingOneList (nonzeroVecEntries v) := by
  have hmem_iff : (∀ x ∈ List.ofFn v, x = -1 ∨ x = 0 ∨ x = 1) ↔
      (∀ j : Fin n, v j = -1 ∨ v j = 0 ∨ v j = 1) := by simp [List.mem_ofFn]
  rw [nonzeroVecEntries, ← hmem_iff, ← List.isAlternatingOneList_filter_iff, List.sum_ofFn]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  rw [List.length_ofFn]
  refine ⟨fun h k hk ↦ ?_, fun h j ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · have hsum := sum_le_eq_take_ofFn_sum v ⟨k - 1, by omega⟩
      simp only [Nat.sub_add_cancel hkpos] at hsum
      exact hsum ▸ h ⟨k - 1, by omega⟩
  · simpa only [sum_le_eq_take_ofFn_sum] using h (j.val + 1) (Nat.succ_le_of_lt j.isLt)

/-- An `n × n` integer matrix `A` is an **alternating sign matrix** (`IsAlternatingSign A`) if:
1. Every entry `A i j` belongs to `{-1, 0, 1}`;
2. All partial row sums `∑_{j' ≤ j} A i j'` and partial column sums `∑_{i' ≤ i} A i' j` belong to
   `{0, 1}`;
3. Every full row sum `∑_j A i j` and every full column sum `∑_i A i j` equals `1`. -/
def IsAlternatingSign {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j : Fin n, A i j = -1 ∨ A i j = 0 ∨ A i j = 1) ∧
  (∀ i j : Fin n, (∑ j' : Fin n with j' ≤ j, A i j') = 0 ∨
    (∑ j' : Fin n with j' ≤ j, A i j') = 1) ∧
  (∀ i j : Fin n, (∑ i' : Fin n with i' ≤ i, A i' j) = 0 ∨
    (∑ i' : Fin n with i' ≤ i, A i' j) = 1) ∧
  (∀ i : Fin n, ∑ j : Fin n, A i j = 1) ∧
  (∀ j : Fin n, ∑ i : Fin n, A i j = 1)

theorem isAlternatingSign_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    IsAlternatingSign A ↔
      (∀ i j : Fin n, A i j = -1 ∨ A i j = 0 ∨ A i j = 1) ∧
      (∀ i j : Fin n, (∑ j' : Fin n with j' ≤ j, A i j') = 0 ∨
        (∑ j' : Fin n with j' ≤ j, A i j') = 1) ∧
      (∀ i j : Fin n, (∑ i' : Fin n with i' ≤ i, A i' j) = 0 ∨
        (∑ i' : Fin n with i' ≤ i, A i' j) = 1) ∧
      (∀ i : Fin n, ∑ j : Fin n, A i j = 1) ∧
      (∀ j : Fin n, ∑ i : Fin n, A i j = 1) :=
  Iff.rfl

@[simp, grind =]
theorem isAlternatingSign_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    IsAlternatingSign A ↔
      (∀ i j : Fin n, A i j = -1 ∨ A i j = 0 ∨ A i j = 1) ∧
      (∀ i j : Fin n, (∑ j' : Fin n with j' ≤ j, A i j') = 0 ∨
        (∑ j' : Fin n with j' ≤ j, A i j') = 1) ∧
      (∀ i j : Fin n, (∑ i' : Fin n with i' ≤ i, A i' j) = 0 ∨
        (∑ i' : Fin n with i' ≤ i, A i' j) = 1) ∧
      (∀ i : Fin n, ∑ j : Fin n, A i j = 1) ∧
      (∀ j : Fin n, ∑ i : Fin n, A i j = 1) :=
  Iff.rfl

/-- Decidability of `Matrix.IsAlternatingSign`. -/
instance instDecidableIsAlternatingSign {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    Decidable (IsAlternatingSign A) :=
  have : ∀ i : Fin n, Decidable (∀ j : Fin n, A i j = -1 ∨ A i j = 0 ∨ A i j = 1) :=
    fun _ ↦ inferInstance
  have : ∀ i : Fin n, Decidable (∀ j : Fin n, (∑ j' : Fin n with j' ≤ j, A i j') = 0 ∨
      (∑ j' : Fin n with j' ≤ j, A i j') = 1) := fun _ ↦ inferInstance
  have : ∀ i : Fin n, Decidable (∀ j : Fin n, (∑ i' : Fin n with i' ≤ i, A i' j) = 0 ∨
      (∑ i' : Fin n with i' ≤ i, A i' j) = 1) := fun _ ↦ inferInstance
  decidable_of_iff _ (isAlternatingSign_iff A).symm

/-- **Alternating nonzero-entry characterization of ASMs.** An `n × n` integer matrix `A` is an
alternating sign matrix if and only if every entry lies in `{-1, 0, 1}` and, along every row
(left to right) and every column (top to bottom), the filtered list of nonzero entries alternates
`1, -1, 1, ..., -1, 1` (starts with `1`, ends with `1`, and negates at each adjacent step). -/
theorem isAlternatingSign_iff_nonzero_lists {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    IsAlternatingSign A ↔
      (∀ i j : Fin n, A i j = -1 ∨ A i j = 0 ∨ A i j = 1) ∧
      (∀ i : Fin n, List.IsAlternatingOneList (nonzeroVecEntries (A i))) ∧
      (∀ j : Fin n, List.IsAlternatingOneList (nonzeroVecEntries (fun i ↦ A i j))) := by
  refine ⟨fun ⟨hent, hrowp, hcolp, hrow, hcol⟩ ↦ ⟨hent,
    fun i ↦ ((isAlternatingOneList_nonzeroVecEntries_iff (A i)).mp ⟨hent i, hrowp i, hrow i⟩).2,
    fun j ↦ ((isAlternatingOneList_nonzeroVecEntries_iff (fun i ↦ A i j)).mp
      ⟨fun i ↦ hent i j, fun i ↦ hcolp i j, hcol j⟩).2⟩,
    fun ⟨hent, hrowl, hcoll⟩ ↦ ⟨hent,
      fun i j ↦ ((isAlternatingOneList_nonzeroVecEntries_iff (A i)).mpr
        ⟨hent i, hrowl i⟩).2.1 j,
      fun i j ↦ ((isAlternatingOneList_nonzeroVecEntries_iff (fun i' ↦ A i' j)).mpr
        ⟨fun i' ↦ hent i' j, hcoll j⟩).2.1 i,
      fun i ↦ ((isAlternatingOneList_nonzeroVecEntries_iff (A i)).mpr ⟨hent i, hrowl i⟩).2.2,
      fun j ↦ ((isAlternatingOneList_nonzeroVecEntries_iff (fun i' ↦ A i' j)).mpr
        ⟨fun i' ↦ hent i' j, hcoll j⟩).2.2⟩⟩

/-- Explicit alternating-sign list characterization of ASMs without inductive wrappers: `A` is an
alternating sign matrix iff its entries lie in `{-1, 0, 1}` and every row's and column's nonzero
entry list is nonempty, begins with `1`, ends with `1`, and satisfies `b = -a` on consecutive
nonzero entries. -/
theorem isAlternatingSign_iff_explicit_nonzero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    IsAlternatingSign A ↔
      (∀ i j : Fin n, A i j = -1 ∨ A i j = 0 ∨ A i j = 1) ∧
      (∀ i : Fin n, ∃ hne : nonzeroVecEntries (A i) ≠ [],
        (nonzeroVecEntries (A i)).head hne = 1 ∧
        (nonzeroVecEntries (A i)).getLast hne = 1 ∧
        (nonzeroVecEntries (A i)).IsChain (fun a b ↦ b = -a)) ∧
      (∀ j : Fin n, ∃ hne : nonzeroVecEntries (fun i ↦ A i j) ≠ [],
        (nonzeroVecEntries (fun i ↦ A i j)).head hne = 1 ∧
        (nonzeroVecEntries (fun i ↦ A i j)).getLast hne = 1 ∧
        (nonzeroVecEntries (fun i ↦ A i j)).IsChain (fun a b ↦ b = -a)) := by
  rw [isAlternatingSign_iff_nonzero_lists]
  refine and_congr_right fun hent ↦ ?_
  have mem_nz : ∀ {v : Fin n → ℤ}, (∀ k : Fin n, v k = -1 ∨ v k = 0 ∨ v k = 1) →
      ∀ x ∈ nonzeroVecEntries v, x = -1 ∨ x = 1 := by
    intro v hv x hx
    simp only [nonzeroVecEntries, List.mem_filter, List.mem_ofFn, decide_eq_true_eq] at hx
    rcases hx with ⟨⟨k, rfl⟩, hne0⟩
    exact (hv k).imp id fun h ↦ h.resolve_left hne0
  refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun j ↦ ?_)
  · rw [List.isAlternatingOneList_iff_explicit]
    exact exists_congr fun _ ↦ and_iff_right (mem_nz (hent i))
  · rw [List.isAlternatingOneList_iff_explicit]
    exact exists_congr fun _ ↦ and_iff_right (mem_nz fun i ↦ hent i j)

namespace IsAlternatingSign

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}

theorem entry_mem (h : IsAlternatingSign A) (i j : Fin n) :
    A i j = -1 ∨ A i j = 0 ∨ A i j = 1 := h.1 i j

theorem entry_ge_neg_one (h : IsAlternatingSign A) (i j : Fin n) : -1 ≤ A i j := by
  rcases h.entry_mem i j with h' | h' | h' <;> omega

theorem entry_le_one (h : IsAlternatingSign A) (i j : Fin n) : A i j ≤ 1 := by
  rcases h.entry_mem i j with h' | h' | h' <;> omega

theorem partialRowSum_eq_zero_or_one (h : IsAlternatingSign A) (i j : Fin n) :
    (∑ j' : Fin n with j' ≤ j, A i j') = 0 ∨ (∑ j' : Fin n with j' ≤ j, A i j') = 1 :=
  h.2.1 i j

theorem partialColSum_eq_zero_or_one (h : IsAlternatingSign A) (i j : Fin n) :
    (∑ i' : Fin n with i' ≤ i, A i' j) = 0 ∨ (∑ i' : Fin n with i' ≤ i, A i' j) = 1 :=
  h.2.2.1 i j

theorem rowSum_eq_one (h : IsAlternatingSign A) (i : Fin n) : ∑ j : Fin n, A i j = 1 :=
  h.2.2.2.1 i

theorem colSum_eq_one (h : IsAlternatingSign A) (j : Fin n) : ∑ i : Fin n, A i j = 1 :=
  h.2.2.2.2 j

/-- Transposing an alternating sign matrix yields an alternating sign matrix. -/
theorem transpose (h : IsAlternatingSign A) : IsAlternatingSign Aᵀ :=
  ⟨fun i j ↦ h.1 j i, fun i j ↦ h.2.2.1 j i, fun i j ↦ h.2.1 j i,
    fun i ↦ h.2.2.2.2 i, fun j ↦ h.2.2.2.1 j⟩

end IsAlternatingSign

theorem isAlternatingSign_transpose_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    IsAlternatingSign Aᵀ ↔ IsAlternatingSign A :=
  ⟨IsAlternatingSign.transpose, IsAlternatingSign.transpose⟩

private theorem sum_gt_add_sum_le {n : ℕ} (v : Fin n → ℤ) (j : Fin n) :
    (∑ k : Fin n with j < k, v k) + (∑ k : Fin n with k ≤ j, v k) = ∑ k : Fin n, v k := by
  rw [← Finset.sum_union]
  · congr 1; ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
      Fin.le_def, iff_true]
    exact Nat.lt_or_ge j.val k.val
  · rw [Finset.disjoint_filter]
    exact fun _ _ h1 h2 ↦ not_le_of_gt h1 h2

private theorem sum_rev_le_eq {n : ℕ} (v : Fin n → ℤ) (j : Fin n) :
    (∑ k : Fin n with k ≤ j, v k.rev) = ∑ k : Fin n with j.rev ≤ k, v k := by
  refine Finset.sum_bij (fun k _ ↦ k.rev) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Fin.rev_injective h)
    (fun k hk ↦ ⟨k.rev, ?_, Fin.rev_rev k⟩) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact Fin.rev_le_rev.mpr hk
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    simpa only [Fin.rev_rev] using Fin.rev_le_rev.mpr hk

private theorem suffix_sum_eq_zero_or_one_of_prefix {n : ℕ} {v : Fin n → ℤ}
    (hpref : ∀ j : Fin n, (∑ k : Fin n with k ≤ j, v k) = 0 ∨ (∑ k : Fin n with k ≤ j, v k) = 1)
    (htot : ∑ k : Fin n, v k = 1) (j : Fin n) :
    (∑ k : Fin n with j ≤ k, v k) = 0 ∨ (∑ k : Fin n with j ≤ k, v k) = 1 := by
  by_cases hj : j.val = 0
  · have hset : Finset.univ.filter (fun k : Fin n ↦ j ≤ k) = Finset.univ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Fin.le_def.mpr (by omega)
    rw [hset, htot]; exact Or.inr rfl
  · let j' : Fin n := ⟨j.val - 1, by omega⟩
    have hset : Finset.univ.filter (fun k : Fin n ↦ j ≤ k) =
        Finset.univ.filter (fun k : Fin n ↦ j' < k) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def, j']
      omega
    rw [hset]
    have hadd := sum_gt_add_sum_le v j'
    have hp := hpref j'
    omega

/-- Reversing the order of rows (`i ↦ i.rev`) preserves `Matrix.IsAlternatingSign`. -/
theorem IsAlternatingSign.submatrix_rev_id {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (h : IsAlternatingSign A) : IsAlternatingSign (A.submatrix Fin.rev id) := by
  refine ⟨fun i j ↦ h.entry_mem i.rev j, fun i j ↦ h.partialRowSum_eq_zero_or_one i.rev j,
    fun i j ↦ ?_, fun i ↦ h.rowSum_eq_one i.rev, fun j ↦ ?_⟩
  · simp only [Matrix.submatrix_apply, id_eq]
    rw [sum_rev_le_eq (fun i' ↦ A i' j) i]
    exact suffix_sum_eq_zero_or_one_of_prefix (fun i' ↦ h.partialColSum_eq_zero_or_one i' j)
      (h.colSum_eq_one j) i.rev
  · simp only [Matrix.submatrix_apply, id_eq]
    exact (Equiv.sum_comp Fin.revPerm (fun i ↦ A i j)).trans (h.colSum_eq_one j)

/-- Reversing the order of columns (`j ↦ j.rev`) preserves `Matrix.IsAlternatingSign`. -/
theorem IsAlternatingSign.submatrix_id_rev {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (h : IsAlternatingSign A) : IsAlternatingSign (A.submatrix id Fin.rev) := by
  have ht : (A.submatrix id Fin.rev)ᵀ = Aᵀ.submatrix Fin.rev id := rfl
  rw [← isAlternatingSign_transpose_iff, ht]
  exact h.transpose.submatrix_rev_id

/-- Every permutation matrix over `ℤ` is an alternating sign matrix. -/
theorem isAlternatingSign_permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsAlternatingSign (σ.permMatrix ℤ) := by
  have hent : ∀ i j : Fin n, σ.permMatrix ℤ i j = if σ i = j then 1 else 0 := by
    intro i j
    simp only [PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply]
    by_cases h : j = σ i
    · subst h; simp
    · simp [h, Ne.symm h]
  have hent' : ∀ i j : Fin n, σ.permMatrix ℤ i j = if i = σ.symm j then 1 else 0 :=
    fun i j ↦ by rw [hent]; simp [Equiv.eq_symm_apply]
  refine ⟨fun i j ↦ by rw [hent]; split_ifs <;> omega,
    fun i j ↦ by
      simp_rw [hent, Finset.sum_ite_eq]
      by_cases hmem : σ i ∈ Finset.univ.filter (fun j' : Fin n ↦ j' ≤ j) <;> simp [hmem],
    fun i j ↦ by
      simp_rw [hent', Finset.sum_ite_eq']
      by_cases hmem : σ.symm j ∈ Finset.univ.filter (fun i' : Fin n ↦ i' ≤ i) <;> simp [hmem],
    fun i ↦ by simp_rw [hent, Finset.sum_ite_eq, Finset.mem_univ, ite_true],
    fun j ↦ by simp_rw [hent', Finset.sum_ite_eq', Finset.mem_univ, ite_true]⟩

/-- The identity matrix `1 : Matrix (Fin n) (Fin n) ℤ` is an alternating sign matrix. -/
theorem isAlternatingSign_one (n : ℕ) : IsAlternatingSign (1 : Matrix (Fin n) (Fin n) ℤ) := by
  rw [← permMatrix_one]; exact isAlternatingSign_permMatrix 1

end Matrix

/-! ### 3. Bundled Alternating Sign Matrices, Symmetries, and Entry Counts -/

/-- An **alternating sign matrix** of order `n` is an `n × n` integer matrix satisfying
`Matrix.IsAlternatingSign`. -/
@[ext]
structure AlternatingSignMatrix (n : ℕ) where
  /-- The underlying `n × n` integer matrix. -/
  toMatrix : Matrix (Fin n) (Fin n) ℤ
  /-- Proof that the underlying matrix satisfies the alternating sign conditions. -/
  isAlternatingSign' : toMatrix.IsAlternatingSign

namespace AlternatingSignMatrix

section BasicAPI

variable {n : ℕ}

/-- Coercion from `AlternatingSignMatrix n` to `Matrix (Fin n) (Fin n) ℤ`. -/
instance instCoeOutMatrix : CoeOut (AlternatingSignMatrix n) (Matrix (Fin n) (Fin n) ℤ) where
  coe := toMatrix

/-- Function-like entry evaluation `(A : AlternatingSignMatrix n) i j`. -/
instance instCoeFun : CoeFun (AlternatingSignMatrix n) (fun _ ↦ Fin n → Fin n → ℤ) where
  coe A := A.toMatrix

/-- The underlying matrix of an `AlternatingSignMatrix` satisfies `Matrix.IsAlternatingSign`. -/
theorem isAlternatingSign (A : AlternatingSignMatrix n) : A.toMatrix.IsAlternatingSign :=
  A.isAlternatingSign'

/-- Entrywise extensionality for `AlternatingSignMatrix`. -/
theorem ext_apply {A B : AlternatingSignMatrix n} (h : ∀ i j : Fin n, A i j = B i j) : A = B :=
  AlternatingSignMatrix.ext (Matrix.ext h)

/-- Decidable equality on `AlternatingSignMatrix n`. -/
instance instDecidableEq : DecidableEq (AlternatingSignMatrix n) :=
  fun A B ↦ decidable_of_iff (A.toMatrix = B.toMatrix) AlternatingSignMatrix.ext_iff.symm

/-- Canonical equivalence from `AlternatingSignMatrix n` onto the subtype of `{-1, 0, 1}`-valued
functions `Fin n × Fin n → Finset.Icc (-1 : ℤ) 1` whose induced matrix is alternating sign. -/
def equivBoundedGrid (n : ℕ) :
    AlternatingSignMatrix n ≃
      {f : Fin n × Fin n → Finset.Icc (-1 : ℤ) 1 //
        Matrix.IsAlternatingSign (Matrix.of fun i j ↦ (f (i, j) : ℤ))} where
  toFun A :=
    ⟨fun p ↦ ⟨A p.1 p.2, Finset.mem_Icc.mpr
      ⟨A.isAlternatingSign.entry_ge_neg_one p.1 p.2,
        A.isAlternatingSign.entry_le_one p.1 p.2⟩⟩, A.isAlternatingSign⟩
  invFun f := ⟨Matrix.of fun i j ↦ (f.val (i, j) : ℤ), f.property⟩
  left_inv A := by ext i j; rfl
  right_inv f := Subtype.ext (funext fun ⟨_, _⟩ ↦ rfl)

/-- Finite enumeration of `AlternatingSignMatrix n`. -/
instance instFintype (n : ℕ) : Fintype (AlternatingSignMatrix n) :=
  have : DecidablePred (fun f : Fin n × Fin n → Finset.Icc (-1 : ℤ) 1 ↦
      Matrix.IsAlternatingSign (Matrix.of fun i j ↦ (f (i, j) : ℤ))) :=
    fun _ ↦ Matrix.instDecidableIsAlternatingSign _
  Fintype.ofEquiv _ (equivBoundedGrid n).symm

/-- Every entry of an alternating sign matrix belongs to `{-1, 0, 1}`. -/
theorem entry_mem (A : AlternatingSignMatrix n) (i j : Fin n) :
    A i j = -1 ∨ A i j = 0 ∨ A i j = 1 := A.isAlternatingSign.entry_mem i j

/-- Partial row sums of an alternating sign matrix lie in `{0, 1}`. -/
theorem partialRowSum_eq_zero_or_one (A : AlternatingSignMatrix n) (i j : Fin n) :
    (∑ j' : Fin n with j' ≤ j, A i j') = 0 ∨ (∑ j' : Fin n with j' ≤ j, A i j') = 1 :=
  A.isAlternatingSign.partialRowSum_eq_zero_or_one i j

/-- Partial column sums of an alternating sign matrix lie in `{0, 1}`. -/
theorem partialColSum_eq_zero_or_one (A : AlternatingSignMatrix n) (i j : Fin n) :
    (∑ i' : Fin n with i' ≤ i, A i' j) = 0 ∨ (∑ i' : Fin n with i' ≤ i, A i' j) = 1 :=
  A.isAlternatingSign.partialColSum_eq_zero_or_one i j

/-- Every row of an alternating sign matrix sums to `1`. -/
@[simp]
theorem rowSum_eq_one (A : AlternatingSignMatrix n) (i : Fin n) : ∑ j : Fin n, A i j = 1 :=
  A.isAlternatingSign.rowSum_eq_one i

/-- Every column of an alternating sign matrix sums to `1`. -/
@[simp]
theorem colSum_eq_one (A : AlternatingSignMatrix n) (j : Fin n) : ∑ i : Fin n, A i j = 1 :=
  A.isAlternatingSign.colSum_eq_one j

/-- The sum of all entries in an `n × n` alternating sign matrix equals `n`. -/
theorem sum_entries_eq (A : AlternatingSignMatrix n) :
    ∑ i : Fin n, ∑ j : Fin n, A i j = n := by simp [rowSum_eq_one]

end BasicAPI

section SymmetriesAndPerm

variable {n : ℕ}

/-- Transpose of an alternating sign matrix. -/
def transpose (A : AlternatingSignMatrix n) : AlternatingSignMatrix n :=
  ⟨A.toMatrix.transpose, A.isAlternatingSign.transpose⟩

theorem transpose_def (A : AlternatingSignMatrix n) :
    A.transpose = ⟨A.toMatrix.transpose, A.isAlternatingSign.transpose⟩ := rfl

@[simp, grind =]
theorem transpose_apply (A : AlternatingSignMatrix n) (i j : Fin n) : A.transpose i j = A j i :=
  rfl

@[simp]
theorem transpose_toMatrix (A : AlternatingSignMatrix n) :
    A.transpose.toMatrix = A.toMatrix.transpose := rfl

@[simp]
theorem transpose_transpose (A : AlternatingSignMatrix n) : A.transpose.transpose = A := by
  ext i j; rfl

/-- Vertical reflection (reversing row order `i ↦ i.rev`) of an alternating sign matrix. -/
def reflectRows (A : AlternatingSignMatrix n) : AlternatingSignMatrix n :=
  ⟨A.toMatrix.submatrix Fin.rev id, A.isAlternatingSign.submatrix_rev_id⟩

theorem reflectRows_def (A : AlternatingSignMatrix n) :
    A.reflectRows = ⟨A.toMatrix.submatrix Fin.rev id, A.isAlternatingSign.submatrix_rev_id⟩ := rfl

@[simp, grind =]
theorem reflectRows_apply (A : AlternatingSignMatrix n) (i j : Fin n) :
    A.reflectRows i j = A i.rev j := rfl

@[simp]
theorem reflectRows_reflectRows (A : AlternatingSignMatrix n) : A.reflectRows.reflectRows = A := by
  ext i j; simp

/-- Horizontal reflection (reversing column order `j ↦ j.rev`) of an alternating sign matrix. -/
def reflectCols (A : AlternatingSignMatrix n) : AlternatingSignMatrix n :=
  ⟨A.toMatrix.submatrix id Fin.rev, A.isAlternatingSign.submatrix_id_rev⟩

theorem reflectCols_def (A : AlternatingSignMatrix n) :
    A.reflectCols = ⟨A.toMatrix.submatrix id Fin.rev, A.isAlternatingSign.submatrix_id_rev⟩ := rfl

@[simp, grind =]
theorem reflectCols_apply (A : AlternatingSignMatrix n) (i j : Fin n) :
    A.reflectCols i j = A i j.rev := rfl

@[simp]
theorem reflectCols_reflectCols (A : AlternatingSignMatrix n) : A.reflectCols.reflectCols = A := by
  ext i j; simp

/-- Half-turn rotation (`180°`) of an alternating sign matrix. -/
def rotate180 (A : AlternatingSignMatrix n) : AlternatingSignMatrix n :=
  A.reflectRows.reflectCols

theorem rotate180_def (A : AlternatingSignMatrix n) : A.rotate180 = A.reflectRows.reflectCols :=
  rfl

@[simp, grind =]
theorem rotate180_apply (A : AlternatingSignMatrix n) (i j : Fin n) :
    A.rotate180 i j = A i.rev j.rev := rfl

@[simp]
theorem rotate180_rotate180 (A : AlternatingSignMatrix n) : A.rotate180.rotate180 = A := by
  ext i j; simp

/-- Embedding of a permutation `σ : Equiv.Perm (Fin n)` as an alternating sign matrix via its
permutation matrix `σ.permMatrix ℤ`. -/
def ofPerm (σ : Equiv.Perm (Fin n)) : AlternatingSignMatrix n :=
  ⟨σ.permMatrix ℤ, Matrix.isAlternatingSign_permMatrix σ⟩

theorem ofPerm_def (σ : Equiv.Perm (Fin n)) :
    ofPerm σ = ⟨σ.permMatrix ℤ, Matrix.isAlternatingSign_permMatrix σ⟩ := rfl

@[simp]
theorem ofPerm_toMatrix (σ : Equiv.Perm (Fin n)) : (ofPerm σ).toMatrix = σ.permMatrix ℤ := rfl

@[simp, grind =]
theorem ofPerm_apply (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    ofPerm σ i j = if σ i = j then 1 else 0 := by
  change σ.permMatrix ℤ i j = _
  simp only [PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply]
  by_cases h : j = σ i
  · subst h; simp
  · simp [h, Ne.symm h]

/-- The permutation matrix embedding `ofPerm` is injective. -/
theorem ofPerm_injective : Function.Injective (ofPerm (n := n)) := by
  intro σ τ h
  ext i
  have hi : ofPerm σ i (σ i) = ofPerm τ i (σ i) := by rw [h]
  simp only [ofPerm_apply, ite_true] at hi
  by_cases hστ : τ i = σ i
  · exact congrArg Fin.val hστ.symm
  · simp [hστ] at hi

/-- Default inhabitant of `AlternatingSignMatrix n` (the identity matrix). -/
instance instInhabited (n : ℕ) : Inhabited (AlternatingSignMatrix n) := ⟨ofPerm 1⟩

@[simp]
theorem ofPerm_symm (σ : Equiv.Perm (Fin n)) : ofPerm σ.symm = (ofPerm σ).transpose := by
  ext i j; simp [Equiv.eq_symm_apply, eq_comm]

end SymmetriesAndPerm

section BoundaryAndCounts

variable {n : ℕ}

/-- Every entry in the top row (`0 : Fin (n + 1)`) of an alternating sign matrix belongs to
`{0, 1}` (no `-1` can occur in the first row). -/
theorem first_row_eq_zero_or_one (A : AlternatingSignMatrix (n + 1)) (j : Fin (n + 1)) :
    A 0 j = 0 ∨ A 0 j = 1 := by
  have hp := A.partialColSum_eq_zero_or_one 0 j
  have hset : Finset.univ.filter (fun i' : Fin (n + 1) ↦ i' ≤ 0) = {0} := by ext; simp
  simpa only [hset, Finset.sum_singleton] using hp

/-- Every entry in the bottom row (`Fin.last n`) of an alternating sign matrix belongs to `{0, 1}`.
-/
theorem last_row_eq_zero_or_one (A : AlternatingSignMatrix (n + 1)) (j : Fin (n + 1)) :
    A (Fin.last n) j = 0 ∨ A (Fin.last n) j = 1 := by
  simpa [Fin.rev_zero] using first_row_eq_zero_or_one A.reflectRows j

/-- Every entry in the leftmost column (`0 : Fin (n + 1)`) of an alternating sign matrix belongs
to `{0, 1}`. -/
theorem first_col_eq_zero_or_one (A : AlternatingSignMatrix (n + 1)) (i : Fin (n + 1)) :
    A i 0 = 0 ∨ A i 0 = 1 := first_row_eq_zero_or_one A.transpose i

/-- Every entry in the rightmost column (`Fin.last n`) of an alternating sign matrix belongs to
`{0, 1}`. -/
theorem last_col_eq_zero_or_one (A : AlternatingSignMatrix (n + 1)) (i : Fin (n + 1)) :
    A i (Fin.last n) = 0 ∨ A i (Fin.last n) = 1 := last_row_eq_zero_or_one A.transpose i

/-- All four corner entries of an `(n + 1) × (n + 1)` alternating sign matrix lie in `{0, 1}`. -/
theorem corner_eq_zero_or_one (A : AlternatingSignMatrix (n + 1)) :
    (A 0 0 = 0 ∨ A 0 0 = 1) ∧
    (A 0 (Fin.last n) = 0 ∨ A 0 (Fin.last n) = 1) ∧
    (A (Fin.last n) 0 = 0 ∨ A (Fin.last n) 0 = 1) ∧
    (A (Fin.last n) (Fin.last n) = 0 ∨ A (Fin.last n) (Fin.last n) = 1) :=
  ⟨first_row_eq_zero_or_one A 0, first_row_eq_zero_or_one A (Fin.last n),
    last_row_eq_zero_or_one A 0, last_row_eq_zero_or_one A (Fin.last n)⟩

/-- Number of entries equal to `1` in an alternating sign matrix `A`. -/
def oneCount (A : AlternatingSignMatrix n) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ A p.1 p.2 = 1).card

theorem oneCount_def (A : AlternatingSignMatrix n) :
    A.oneCount = (Finset.univ.filter fun p : Fin n × Fin n ↦ A p.1 p.2 = 1).card := rfl

/-- Number of entries equal to `-1` in an alternating sign matrix `A`. -/
def negOneCount (A : AlternatingSignMatrix n) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ A p.1 p.2 = -1).card

theorem negOneCount_def (A : AlternatingSignMatrix n) :
    A.negOneCount = (Finset.univ.filter fun p : Fin n × Fin n ↦ A p.1 p.2 = -1).card := rfl

/-- **Entry-count balance identity.** In every `n × n` alternating sign matrix `A`, the number of
`1` entries equals `n` plus the number of `-1` entries: `A.oneCount = n + A.negOneCount`. -/
theorem oneCount_eq_add_negOneCount (A : AlternatingSignMatrix n) :
    A.oneCount = n + A.negOneCount := by
  have hpt : ∀ p : Fin n × Fin n, A p.1 p.2 =
      (if A p.1 p.2 = 1 then (1 : ℤ) else 0) - (if A p.1 p.2 = -1 then (1 : ℤ) else 0) :=
    fun p ↦ by rcases A.entry_mem p.1 p.2 with h | h | h <;> simp [h]
  have hsum : (∑ p : Fin n × Fin n, A p.1 p.2) = (n : ℤ) :=
    (Fintype.sum_prod_type _).trans A.sum_entries_eq
  have hsplit : (∑ p : Fin n × Fin n, A p.1 p.2) = (A.oneCount : ℤ) - (A.negOneCount : ℤ) := by
    rw [Finset.sum_congr rfl fun p _ ↦ hpt p, Finset.sum_sub_distrib]
    simp [oneCount, negOneCount]
  omega

@[simp]
theorem negOneCount_ofPerm (σ : Equiv.Perm (Fin n)) : (ofPerm σ).negOneCount = 0 := by
  rw [negOneCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨i, j⟩ _; simp only [ofPerm_apply]; split_ifs <;> decide

@[simp]
theorem oneCount_ofPerm (σ : Equiv.Perm (Fin n)) : (ofPerm σ).oneCount = n := by
  rw [oneCount_eq_add_negOneCount, negOneCount_ofPerm, add_zero]

/-- An alternating sign matrix is in the image of `ofPerm` (i.e., is a permutation matrix) if and
only if it has zero `-1` entries (`A.negOneCount = 0`). -/
theorem isPermMatrix_iff_negOneCount_eq_zero (A : AlternatingSignMatrix n) :
    (∃ σ : Equiv.Perm (Fin n), ofPerm σ = A) ↔ A.negOneCount = 0 := by
  refine ⟨fun ⟨σ, hσ⟩ ↦ hσ ▸ negOneCount_ofPerm σ, fun hzero ↦ ?_⟩
  have hnonneg : ∀ i j : Fin n, A i j = 0 ∨ A i j = 1 := fun i j ↦ by
    rcases A.entry_mem i j with hm | h0 | h1
    · exfalso
      have hpos : 0 < A.negOneCount :=
        Finset.card_pos.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
      omega
    · exact Or.inl h0
    · exact Or.inr h1
  have hexists_row : ∀ i : Fin n, ∃ j : Fin n, A i j = 1 := fun i ↦ by
    by_contra! hno
    have h0 : ∀ j : Fin n, A i j = 0 := fun j ↦ (hnonneg i j).resolve_right (hno j)
    have hsum := A.rowSum_eq_one i
    simp [h0] at hsum
  choose f hf using hexists_row
  have huniq_row : ∀ (i j : Fin n), A i j = 1 ↔ f i = j := fun i j ↦
    ⟨fun hij ↦ by
      by_contra hne
      have hle : (2 : ℤ) ≤ ∑ k : Fin n, A i k := by
        have hsum2 : ∑ k ∈ ({f i, j} : Finset (Fin n)), A i k = 2 := by
          rw [Finset.sum_pair hne, hf i, hij]; norm_num
        rw [← hsum2]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ by
          rcases hnonneg i k with hk | hk <;> omega
      have hsum := A.rowSum_eq_one i; omega,
     fun hfj ↦ hfj ▸ hf i⟩
  have hinj : Function.Injective f := fun i₁ i₂ heq ↦ by
    by_contra hne
    have hle : (2 : ℤ) ≤ ∑ i : Fin n, A i (f i₁) := by
      have hsum2 : ∑ i ∈ ({i₁, i₂} : Finset (Fin n)), A i (f i₁) = 2 := by
        have h2 : A i₂ (f i₁) = 1 := heq ▸ hf i₂
        rw [Finset.sum_pair hne, hf i₁, h2]; norm_num
      rw [← hsum2]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ by
        rcases hnonneg i (f i₁) with hi | hi <;> omega
    have hcol := A.colSum_eq_one (f i₁); omega
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), ext_apply fun i j ↦ ?_⟩
  rw [ofPerm_apply]
  change (if f i = j then (1 : ℤ) else 0) = A i j
  by_cases hfj : f i = j
  · simp [hfj, (huniq_row i j).mpr hfj]
  · simp [hfj, (hnonneg i j).resolve_right (mt (huniq_row i j).mp hfj)]

end BoundaryAndCounts

section SmallOrders

/-- There is a unique `0 × 0` alternating sign matrix. -/
@[simp]
theorem card_zero : Fintype.card (AlternatingSignMatrix 0) = 1 :=
  have hsub : Subsingleton (AlternatingSignMatrix 0) := ⟨fun _ _ ↦ ext_apply fun i ↦ i.elim0⟩
  Fintype.card_eq_one_iff.mpr ⟨ofPerm 1, fun A ↦ hsub.elim A (ofPerm 1)⟩

/-- Every `1 × 1` alternating sign matrix equals `ofPerm 1` (the single entry `[1]`). -/
theorem eq_ofPerm_one_of_one (A : AlternatingSignMatrix 1) : A = ofPerm 1 := by
  ext i j; fin_cases i; fin_cases j
  simpa [Fin.sum_univ_one] using A.rowSum_eq_one 0

/-- There is a unique `1 × 1` alternating sign matrix. -/
@[simp]
theorem card_one : Fintype.card (AlternatingSignMatrix 1) = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨ofPerm 1, eq_ofPerm_one_of_one⟩

/-- Every `2 × 2` alternating sign matrix has zero `-1` entries (since all four entries lie on
the boundary). -/
@[simp]
theorem negOneCount_two (A : AlternatingSignMatrix 2) : A.negOneCount = 0 := by
  rw [negOneCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨i, j⟩ _; fin_cases i
  · rcases first_row_eq_zero_or_one A j with h | h <;> simp [h]
  · have hlast : A 1 j = 0 ∨ A 1 j = 1 := last_row_eq_zero_or_one A j
    rcases hlast with h | h <;> simp [h]

/-- Every `2 × 2` alternating sign matrix is a permutation matrix, giving an equivalence
`Equiv.Perm (Fin 2) ≃ AlternatingSignMatrix 2`. -/
noncomputable def equivPermTwo : Equiv.Perm (Fin 2) ≃ AlternatingSignMatrix 2 :=
  Equiv.ofBijective ofPerm ⟨ofPerm_injective, fun A ↦
    (isPermMatrix_iff_negOneCount_eq_zero A).mpr (negOneCount_two A)⟩

@[simp]
theorem equivPermTwo_apply (σ : Equiv.Perm (Fin 2)) : equivPermTwo σ = ofPerm σ := rfl

/-- There are exactly `2` alternating sign matrices of order `2` (the two `2 × 2` permutation
matrices). -/
@[simp]
theorem card_two : Fintype.card (AlternatingSignMatrix 2) = 2 := by
  rw [← Fintype.card_congr equivPermTwo]; decide

/-- The unique `3 × 3` alternating sign matrix that is not a permutation matrix:
`((0, 1, 0), (1, -1, 1), (0, 1, 0))`, with `-1` at the center `(1, 1)`. -/
def centerMatrix3 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j : Fin 3 ↦
    if i = 1 ∧ j = 1 then -1 else if (i.val + j.val) % 2 = 1 then 1 else 0

/-- `centerMatrix3` satisfies `Matrix.IsAlternatingSign`. -/
theorem isAlternatingSign_centerMatrix3 : centerMatrix3.IsAlternatingSign := by decide

/-- Bundled `3 × 3` alternating sign matrix with `-1` at the center `(1, 1)`. -/
def centerASM3 : AlternatingSignMatrix 3 :=
  ⟨centerMatrix3, isAlternatingSign_centerMatrix3⟩

theorem centerASM3_def : centerASM3 = ⟨centerMatrix3, isAlternatingSign_centerMatrix3⟩ := rfl

@[simp]
theorem centerASM3_toMatrix : centerASM3.toMatrix = centerMatrix3 := rfl

@[simp]
theorem centerASM3_center : centerASM3 1 1 = -1 := rfl

@[simp]
theorem negOneCount_centerASM3 : centerASM3.negOneCount = 1 := by decide

/-- `centerASM3` is not a permutation matrix. -/
theorem not_exists_ofPerm_centerASM3 : ¬ ∃ σ : Equiv.Perm (Fin 3), ofPerm σ = centerASM3 := by
  rw [isPermMatrix_iff_negOneCount_eq_zero, negOneCount_centerASM3]; decide

/-- Every `3 × 3` alternating sign matrix that is not a permutation matrix equals `centerASM3`. -/
theorem eq_centerASM3_of_negOneCount_ne_zero {A : AlternatingSignMatrix 3}
    (h : A.negOneCount ≠ 0) : A = centerASM3 := by
  obtain ⟨⟨i₀, j₀⟩, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
  have hij₀ : A i₀ j₀ = -1 := (Finset.mem_filter.mp hp).2
  have hi₀ : i₀ = 1 := by
    fin_cases i₀
    · rcases first_row_eq_zero_or_one A j₀ with h0 | h1 <;> simp_all
    · rfl
    · rcases last_row_eq_zero_or_one A j₀ with h0 | h1 <;> simp_all
  have hj₀ : j₀ = 1 := by
    fin_cases j₀
    · rcases first_col_eq_zero_or_one A i₀ with h0 | h1 <;> simp_all
    · rfl
    · rcases last_col_eq_zero_or_one A i₀ with h0 | h1 <;> simp_all
  subst hi₀ hj₀
  have hr1 : A 1 0 + A 1 1 + A 1 2 = 1 := by simpa only [Fin.sum_univ_three] using A.rowSum_eq_one 1
  have hc1 : A 0 1 + A 1 1 + A 2 1 = 1 := by simpa only [Fin.sum_univ_three] using A.colSum_eq_one 1
  have hr0 : A 0 0 + A 0 1 + A 0 2 = 1 := by simpa only [Fin.sum_univ_three] using A.rowSum_eq_one 0
  have hr2 : A 2 0 + A 2 1 + A 2 2 = 1 := by simpa only [Fin.sum_univ_three] using A.rowSum_eq_one 2
  have h10_le := A.isAlternatingSign.entry_le_one 1 0
  have h12_le := A.isAlternatingSign.entry_le_one 1 2
  have h01_le := A.isAlternatingSign.entry_le_one 0 1
  have h21_le := A.isAlternatingSign.entry_le_one 2 1
  have h10 : A 1 0 = 1 := by linarith
  have h12 : A 1 2 = 1 := by linarith
  have h01 : A 0 1 = 1 := by linarith
  have h21 : A 2 1 = 1 := by linarith
  have h00_nn : 0 ≤ A 0 0 := by rcases first_row_eq_zero_or_one A 0 with h' | h' <;> linarith
  have h02_nn : 0 ≤ A 0 2 := by rcases first_row_eq_zero_or_one A 2 with h' | h' <;> linarith
  have h20_nn : 0 ≤ A 2 0 := by
    have hl : A 2 0 = 0 ∨ A 2 0 = 1 := last_row_eq_zero_or_one A 0
    rcases hl with h' | h' <;> linarith
  have h22_nn : 0 ≤ A 2 2 := by
    have hl : A 2 2 = 0 ∨ A 2 2 = 1 := last_row_eq_zero_or_one A 2
    rcases hl with h' | h' <;> linarith
  have h00 : A 0 0 = 0 := by linarith
  have h02 : A 0 2 = 0 := by linarith
  have h20 : A 2 0 = 0 := by linarith
  have h22 : A 2 2 = 0 := by linarith
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [centerASM3, centerMatrix3, Matrix.of_apply, hij₀, h10, h12, h01, h21, h00, h02, h20, h22]

/-- Explicit decomposition of `AlternatingSignMatrix 3` as the disjoint union of the `6`
permutation matrices (`Equiv.Perm (Fin 3)`) and the unique non-permutation ASM `centerASM3`. -/
noncomputable def equivOptionPermThree : Option (Equiv.Perm (Fin 3)) ≃ AlternatingSignMatrix 3 where
  toFun
    | none => centerASM3
    | some σ => ofPerm σ
  invFun A :=
    if h : A.negOneCount = 0 then
      some (Classical.choose ((isPermMatrix_iff_negOneCount_eq_zero A).mpr h))
    else none
  left_inv
    | none => by simp [negOneCount_centerASM3]
    | some σ => by
      have h0 : (ofPerm σ).negOneCount = 0 := negOneCount_ofPerm σ
      simp only [h0, dite_true, Option.some.injEq]
      exact ofPerm_injective
        (Classical.choose_spec ((isPermMatrix_iff_negOneCount_eq_zero (ofPerm σ)).mpr h0))
  right_inv A := by
    by_cases h : A.negOneCount = 0
    · simp only [h, dite_true]
      exact Classical.choose_spec ((isPermMatrix_iff_negOneCount_eq_zero A).mpr h)
    · simp only [h, dite_false]
      exact (eq_centerASM3_of_negOneCount_ne_zero h).symm

/-- **Exact count of `3 × 3` alternating sign matrices**: there are `7` alternating sign matrices
of order `3` (`6` permutation matrices plus `centerASM3`). -/
@[simp]
theorem card_three : Fintype.card (AlternatingSignMatrix 3) = 7 := by
  rw [← Fintype.card_congr equivOptionPermThree, Fintype.card_option, Fintype.card_perm,
    Fintype.card_fin]
  decide

end SmallOrders

end AlternatingSignMatrix

namespace Matrix

/-- Positive witness on `Fin 2`: there exists a `2 × 2` integer matrix satisfying
`Matrix.IsAlternatingSign`. -/
theorem exists_isAlternatingSign_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℤ, A.IsAlternatingSign :=
  ⟨1, isAlternatingSign_one 2⟩

/-- Negative witness on `Fin 2`: there exists a `{-1, 0, 1}`-valued `2 × 2` integer matrix
`((1, -1), (0, 1))` failing `IsAlternatingSign`. -/
theorem exists_not_isAlternatingSign_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℤ,
      (∀ i j : Fin 2, A i j = -1 ∨ A i j = 0 ∨ A i j = 1) ∧ ¬ A.IsAlternatingSign :=
  ⟨Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then -1 else if i = j then 1 else 0,
    by intro i j; fin_cases i <;> fin_cases j <;> decide, by decide⟩

/-- Positive witness on `Fin 3`: there exists a `3 × 3` alternating sign matrix containing a `-1`
entry (`AlternatingSignMatrix.centerMatrix3`). -/
theorem exists_isAlternatingSign_with_neg_one_fin_three :
    ∃ A : Matrix (Fin 3) (Fin 3) ℤ, A.IsAlternatingSign ∧ ∃ i j : Fin 3, A i j = -1 :=
  ⟨AlternatingSignMatrix.centerMatrix3, AlternatingSignMatrix.isAlternatingSign_centerMatrix3,
    1, 1, rfl⟩

/-- Negative witness on `Fin 3`: the `{-1, 0, 1}` matrix with rows `(-1, 1, 1)`, `(1, 0, 0)`,
`(1, 0, 0)` has all row sums and column sums equal to `1` and entries in `{-1, 0, 1}`, yet fails
`Matrix.IsAlternatingSign` because its first partial row sum is `-1 ∉ {0, 1}`. -/
theorem exists_not_isAlternatingSign_fin_three :
    ∃ A : Matrix (Fin 3) (Fin 3) ℤ,
      (∀ i j : Fin 3, A i j = -1 ∨ A i j = 0 ∨ A i j = 1) ∧
      (∀ i : Fin 3, ∑ j : Fin 3, A i j = 1) ∧
      (∀ j : Fin 3, ∑ i : Fin 3, A i j = 1) ∧
      ¬ A.IsAlternatingSign :=
  ⟨Matrix.of fun i j : Fin 3 ↦ if i = 0 then (if j = 0 then -1 else 1)
      else (if j = 0 then 1 else 0),
    by intro i j; fin_cases i <;> fin_cases j <;> decide, by decide, by decide, by decide⟩

end Matrix
