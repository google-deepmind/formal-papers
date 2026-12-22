/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Center
public import Mathlib.Data.PNat.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import PaperLib.Combinatorics.Plactic.Basic
public import PaperLib.Combinatorics.Plactic.Greene

/-!
# Plactic Monoid Centralizers and Stability

This module defines word powers, plactic centralizers, stability (`K`-stability, stability, strong
stability), packed words over `ℕ+`, centralizer enumeration invariants, and the three associated
open conjectures, together with foundational characterizations from Sagan--Wilson (2025):

- **Centralizers and powers**: `Plactic.wordPow`, `Plactic.centralizer`,
  `Plactic.mem_centralizer_iff_placticMonoid`, `Plactic.centralizer_subset_wordPow`.
- **Stability and packed words**: `Plactic.IsKStable`, `Plactic.IsStable`,
  `Plactic.IsStronglyStable`, `Plactic.IsPacked`, `Plactic.centralizerCard`,
  `Plactic.packedCentralizerOneCard`.
- **Open conjectures**: `Plactic.SaganWilsonStabilityConjecture`,
  `Plactic.MPackedStableConjecture`, `Plactic.LogConcavePackedCentralizerConjecture`.
- **Sagan--Wilson (2025) singleton characterizations**:
  `Plactic.mem_centralizer_wordPow_singleton_iff`,
  `Plactic.mem_centralizer_singleton_iff_forall_col`, `Plactic.stronglyStable_singleton`,
  `Plactic.greeneIncEnding`, `Plactic.mem_centralizer_one_iff_forall_row0`,
  `Plactic.mem_centralizer_one_iff_greeneInc`.

## References

* C. Greene, *An extension of Schensted's theorem*, Advances in Math. 14 (1974), 254--265.
* D. E. Knuth, *Permutations, matrices, and generalized Young tableaux*, Pacific J. Math. 34
  (1970), 709--727.
* B. E. Sagan and A. N. Wilson, *Centralizers in the plactic monoid*, Semigroup Forum 110(3)
  (2025), 724--744.
* Bruce E. Sagan, Chenchen Zhao, *Properties of plactic monoid centralizers*, arXiv:2512.21401
  (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Plactic

open TauCeti

/-! ### Word powers and plactic centralizers -/

section WordPowAndCentralizer

variable {α : Type*}

/-- The `k`-fold concatenation power `u^k` of a word `u : List α`. -/
@[expose] def wordPow (u : List α) (k : ℕ) : List α :=
  (List.replicate k u).flatten

/-- Definitional unfolding of `Plactic.wordPow`. -/
theorem wordPow_def (u : List α) (k : ℕ) :
    wordPow u k = (List.replicate k u).flatten := rfl

@[simp]
theorem wordPow_zero (u : List α) : wordPow u 0 = [] := rfl

@[simp]
theorem wordPow_succ (u : List α) (k : ℕ) :
    wordPow u (k + 1) = u ++ wordPow u k := rfl

theorem wordPow_one (u : List α) : wordPow u 1 = u := by
  simp [wordPow]

theorem wordPow_succ_right (u : List α) (k : ℕ) :
    wordPow u (k + 1) = wordPow u k ++ u := by
  induction k with
  | zero => simp
  | succ k ih =>
    conv_lhs => rw [wordPow_succ, ih]
    rw [← List.append_assoc, ← wordPow_succ]

theorem wordPow_add (u : List α) (m n : ℕ) :
    wordPow u (m + n) = wordPow u m ++ wordPow u n := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, wordPow_succ, wordPow_succ, ih, List.append_assoc]

theorem wordPow_mul (u : List α) (m n : ℕ) :
    wordPow u (m * n) = wordPow (wordPow u m) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, wordPow_add, ih, wordPow_succ_right]

@[simp]
theorem length_wordPow (u : List α) (k : ℕ) :
    (wordPow u k).length = k * u.length := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih, Nat.succ_mul, Nat.add_comm]

@[simp]
theorem mem_wordPow {u : List α} {k : ℕ} {x : α} (hk : 1 ≤ k) :
    x ∈ wordPow u k ↔ x ∈ u := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction k' with
  | zero => simp
  | succ k' ih =>
    rw [show k' + 1 + 1 = (k' + 1) + 1 from rfl, wordPow_succ, List.mem_append, ih (by omega),
      or_self]

theorem wordPow_singleton (a : α) (k : ℕ) :
    wordPow [a] k = List.replicate k a := by
  induction k with
  | zero => rfl
  | succ k ih => simp [wordPow_succ, ih, List.replicate_succ]

@[simp]
theorem count_wordPow [BEq α] (u : List α) (k : ℕ) (a : α) :
    (wordPow u k).count a = k * u.count a := by
  induction k with
  | zero => simp
  | succ k ih => simp [wordPow_succ, ih, Nat.succ_mul, Nat.add_comm]

theorem wordPow_map {β : Type*} (f : α → β) (u : List α) (k : ℕ) :
    (wordPow u k).map f = wordPow (u.map f) k := by
  induction k with
  | zero => simp
  | succ k ih => simp [wordPow_succ, ih]

variable [LinearOrder α]

@[simp]
theorem placticMonoid_mk_wordPow (u : List α) (k : ℕ) :
    PlacticMonoid.mk (wordPow u k) = PlacticMonoid.mk u ^ k := by
  induction k with
  | zero => simp [PlacticMonoid.mk_nil]
  | succ k ih => rw [wordPow_succ, PlacticMonoid.mk_append, ih, pow_succ']

/-- The plactic monoid centralizer `C(u) = {w | u ++ w ≡ w ++ u}` of a word `u : List α`. -/
@[expose] def centralizer (u : List α) : Set (List α) :=
  {w : List α | KnuthEquiv (u ++ w) (w ++ u)}

/-- Definitional characterization of `Plactic.centralizer`. -/
theorem centralizer_def (u : List α) :
    centralizer u = {w : List α | KnuthEquiv (u ++ w) (w ++ u)} := rfl

@[simp]
theorem mem_centralizer_iff {u w : List α} :
    w ∈ centralizer u ↔ KnuthEquiv (u ++ w) (w ++ u) := Iff.rfl

theorem mem_centralizer_iff_insertionTableau {u w : List α} :
    w ∈ centralizer u ↔ insertionTableau (u ++ w) = insertionTableau (w ++ u) :=
  knuthEquiv_iff_insertionTableau_eq

theorem mem_centralizer_iff_placticMonoid {u w : List α} :
    w ∈ centralizer u ↔
      PlacticMonoid.mk w ∈ Set.centralizer ({PlacticMonoid.mk u} : Set (PlacticMonoid α)) := by
  simp only [mem_centralizer_iff, Set.mem_centralizer_iff, Set.mem_singleton_iff,
    forall_eq, ← PlacticMonoid.mk_append, PlacticMonoid.mk_eq_mk_iff]

theorem centralizer_eq_of_knuthEquiv {u v : List α} (h : KnuthEquiv u v) :
    centralizer u = centralizer v := by
  ext w
  simp only [mem_centralizer_iff]
  exact ⟨fun hw ↦ knuthEquiv_trans ((knuthEquiv_symm h).append_right w)
      (knuthEquiv_trans hw (h.append_left w)),
    fun hw ↦ knuthEquiv_trans (h.append_right w)
      (knuthEquiv_trans hw ((knuthEquiv_symm h).append_left w))⟩

theorem mem_centralizer_self (u : List α) : u ∈ centralizer u :=
  knuthEquiv_refl _

theorem mem_centralizer_wordPow_self (u : List α) (k : ℕ) :
    wordPow u k ∈ centralizer u := by
  rw [mem_centralizer_iff_placticMonoid, Set.mem_centralizer_iff]
  intro z hz
  rw [Set.mem_singleton_iff] at hz
  subst hz
  rw [placticMonoid_mk_wordPow]
  exact Commute.pow_right rfl k

theorem centralizer_subset_wordPow (u : List α) {k : ℕ} (_hk : 1 ≤ k) :
    centralizer u ⊆ centralizer (wordPow u k) := by
  intro w hw
  rw [mem_centralizer_iff_placticMonoid] at hw ⊢
  rw [placticMonoid_mk_wordPow]
  simp only [Set.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq] at hw ⊢
  exact Commute.pow_left hw k

/-- A word `u` is `K`-stable (`1 ≤ K`) if `C(u^k) = C(u^K)` for all `k ≥ K`. -/
@[expose] def IsKStable (u : List α) (K : ℕ) : Prop :=
  1 ≤ K ∧ ∀ k, K ≤ k → centralizer (wordPow u k) = centralizer (wordPow u K)

/-- Definitional unfolding of `Plactic.IsKStable`. -/
theorem isKStable_def (u : List α) (K : ℕ) :
    IsKStable u K =
      (1 ≤ K ∧ ∀ k, K ≤ k → centralizer (wordPow u k) = centralizer (wordPow u K)) := rfl

@[simp]
theorem isKStable_iff {u : List α} {K : ℕ} :
    IsKStable u K ↔
      1 ≤ K ∧ ∀ k, K ≤ k → centralizer (wordPow u k) = centralizer (wordPow u K) := Iff.rfl

/-- A word `u` is stable if it is `K`-stable for some positive integer `K`. -/
@[expose] def IsStable (u : List α) : Prop :=
  ∃ K, IsKStable u K

/-- Definitional unfolding of `Plactic.IsStable`. -/
theorem isStable_def (u : List α) :
    IsStable u = ∃ K, IsKStable u K := rfl

@[simp]
theorem isStable_iff {u : List α} :
    IsStable u ↔ ∃ K, IsKStable u K := Iff.rfl

/-- A word `u` is strongly stable if it is `1`-stable (`C(u^k) = C(u)` for all `k ≥ 1`). -/
@[expose] def IsStronglyStable (u : List α) : Prop :=
  IsKStable u 1

/-- Definitional unfolding of `Plactic.IsStronglyStable`. -/
theorem isStronglyStable_def (u : List α) :
    IsStronglyStable u = IsKStable u 1 := rfl

@[simp]
theorem isStronglyStable_iff {u : List α} :
    IsStronglyStable u ↔ ∀ k, 1 ≤ k → centralizer (wordPow u k) = centralizer u := by
  simp [IsStronglyStable]

theorem IsStronglyStable.isKStable {u : List α} (h : IsStronglyStable u) {K : ℕ} (hK : 1 ≤ K) :
    IsKStable u K :=
  ⟨hK, fun k hk ↦ (isStronglyStable_iff.mp h k (hK.trans hk)).trans
    (isStronglyStable_iff.mp h K hK).symm⟩

theorem IsStronglyStable.isStable {u : List α} (h : IsStronglyStable u) : IsStable u :=
  ⟨1, h⟩

theorem IsKStable.isStable {u : List α} {K : ℕ} (h : IsKStable u K) : IsStable u :=
  ⟨K, h⟩

end WordPowAndCentralizer

/-! ### Packed words, enumerative invariants, and open conjectures -/

section PackedAndConjectures

/-- A word `u : List ℕ+` is `k`-packed if its set of distinct letters is `{1, …, k}`. -/
@[expose] def IsPacked (k : ℕ) (u : List ℕ+) : Prop :=
  (∀ x ∈ u, (x : ℕ) ≤ k) ∧ ∀ a : ℕ+, (a : ℕ) ≤ k → a ∈ u

/-- Definitional unfolding of `Plactic.IsPacked`. -/
theorem isPacked_def (k : ℕ) (u : List ℕ+) :
    IsPacked k u = ((∀ x ∈ u, (x : ℕ) ≤ k) ∧ ∀ a : ℕ+, (a : ℕ) ≤ k → a ∈ u) := rfl

@[simp]
theorem isPacked_iff {k : ℕ} {u : List ℕ+} :
    IsPacked k u ↔ (∀ x ∈ u, (x : ℕ) ≤ k) ∧ ∀ a : ℕ+, (a : ℕ) ≤ k → a ∈ u := Iff.rfl

/-- Number `c_{n,m}(u)` of words `w ∈ C(u)` of length `n` with all letters at most `m`. -/
@[expose] noncomputable def centralizerCard (n m : ℕ) (u : List ℕ+) : ℕ :=
  Nat.card {w : List ℕ+ // w.length = n ∧ (∀ x ∈ w, (x : ℕ) ≤ m) ∧ w ∈ centralizer u}

/-- Definitional unfolding of `Plactic.centralizerCard`. -/
theorem centralizerCard_def (n m : ℕ) (u : List ℕ+) :
    centralizerCard n m u =
      Nat.card {w : List ℕ+ // w.length = n ∧ (∀ x ∈ w, (x : ℕ) ≤ m) ∧ w ∈ centralizer u} := rfl

/-- Number `b_{n,k}` of `k`-packed words `w ∈ C(1)` of length `n`. -/
@[expose] noncomputable def packedCentralizerOneCard (n k : ℕ) : ℕ :=
  Nat.card {w : List ℕ+ // w.length = n ∧ IsPacked k w ∧ w ∈ centralizer [(1 : ℕ+)]}

/-- Definitional unfolding of `Plactic.packedCentralizerOneCard`. -/
theorem packedCentralizerOneCard_def (n k : ℕ) :
    packedCentralizerOneCard n k =
      Nat.card {w : List ℕ+ // w.length = n ∧ IsPacked k w ∧ w ∈ centralizer [(1 : ℕ+)]} := rfl

/-- **Sagan--Wilson stability conjecture** (Sagan--Wilson 2025, Conjecture 7.2):
every word `u` over the positive integers is plactic-centralizer stable. -/
@[expose] def SaganWilsonStabilityConjecture : Prop :=
  ∀ u : List ℕ+, IsStable u

/-- Definitional unfolding of `Plactic.SaganWilsonStabilityConjecture`. -/
@[simp]
theorem saganWilsonStabilityConjecture_def :
    SaganWilsonStabilityConjecture ↔ ∀ u : List ℕ+, IsStable u := Iff.rfl

/-- **Packed stability conjecture**: every `m`-packed word (`1 ≤ m`) is `m`-stable. -/
@[expose] def MPackedStableConjecture : Prop :=
  ∀ {m : ℕ} (u : List ℕ+), 1 ≤ m → IsPacked m u → IsKStable u m

/-- Definitional unfolding of `Plactic.MPackedStableConjecture`. -/
@[simp]
theorem mPackedStableConjecture_def :
    MPackedStableConjecture ↔ ∀ {m : ℕ} (u : List ℕ+), 1 ≤ m → IsPacked m u → IsKStable u m :=
  Iff.rfl

/-- **Log-concavity conjecture for `b_{n,k}`**: for every fixed `n ≥ 1`, the sequence
`{b_{n,k}}_{k ≥ 1}` satisfies `b_{n,k} * b_{n,k+2} ≤ b_{n,k+1}^2`. -/
@[expose] def LogConcavePackedCentralizerConjecture : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
    packedCentralizerOneCard n k * packedCentralizerOneCard n (k + 2) ≤
      packedCentralizerOneCard n (k + 1) ^ 2

/-- Definitional unfolding of `Plactic.LogConcavePackedCentralizerConjecture`. -/
@[simp]
theorem logConcavePackedCentralizerConjecture_def :
    LogConcavePackedCentralizerConjecture ↔
      ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
        packedCentralizerOneCard n k * packedCentralizerOneCard n (k + 2) ≤
          packedCentralizerOneCard n (k + 1) ^ 2 :=
  Iff.rfl

end PackedAndConjectures

/-! ### Singleton centralizer and strong stability (Sagan--Wilson 2025) -/

section SingletonCentralizer

variable {α : Type*} [LinearOrder α]

private theorem rowInsert_iterate_singleton_count_row0_lt {a : α} :
    ∀ (k : ℕ) (T : List (List α)), 1 ≤ k →
      0 < (T.getD 0 []).countP (fun z ↦ decide (a < z)) →
      ((Nat.iterate (rowInsert a) k T).getD 0 []).countP (fun z ↦ decide (a < z)) <
        (T.getD 0 []).countP (fun z ↦ decide (a < z))
  | 0, _, hk, _ => by omega
  | 1, T, _, hpos => by
    cases T with
    | nil => simp at hpos
    | cons row rows =>
      rw [Function.iterate_one]
      have hne : (rowBump a row).2 ≠ none := by
        rw [ne_eq, rowBump_snd_eq_none_iff]
        intro hall
        have hzero : row.countP (fun z ↦ decide (a < z)) = 0 :=
          List.countP_eq_zero.mpr fun z hz ↦ by simp [not_lt.mpr (hall z hz)]
        simp [hzero] at hpos
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
      have hay : a < y := lt_of_rowBump_snd_eq_some hy
      rw [rowInsert_cons_of_eq_some rows hy, List.getD_cons_zero]
      have hp := (rowBump_perm a row).countP_eq (fun z ↦ decide (a < z))
      rw [hy, List.countP_append, Option.toList_some, List.countP_cons,
        List.countP_cons, List.countP_nil] at hp
      simp [hay] at hp ⊢
      omega
  | k + 2, T, _, hpos => by
    have h1 := rowInsert_iterate_singleton_count_row0_lt (k + 1) T (by omega) hpos
    have hmono : ∀ (U : List (List α)),
        ((rowInsert a U).getD 0 []).countP (fun z ↦ decide (a < z)) ≤
          (U.getD 0 []).countP (fun z ↦ decide (a < z)) := fun U ↦ by
      cases U with
      | nil => simp [rowInsert_nil]
      | cons row rows =>
        have hle_bump :
            ((rowBump a row).1).countP (fun z ↦ decide (a < z)) ≤
              row.countP (fun z ↦ decide (a < z)) := by
          have hp := (rowBump_perm a row).countP_eq (fun z ↦ decide (a < z))
          rw [List.countP_append, List.countP_cons] at hp
          simp only [lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero] at hp
          omega
        cases hb : (rowBump a row).2 with
        | none => simpa [rowInsert_cons_of_eq_none rows hb] using hle_bump
        | some y => simpa [rowInsert_cons_of_eq_some rows hb] using hle_bump
    rw [Function.iterate_succ_apply']
    exact (hmono _).trans_lt h1

private theorem rowInsert_tail_count_of_lt {x a : α} (hax : a < x) (U : List (List α)) :
    ((rowInsert x U).map (List.count a)).sum = (U.map (List.count a)).sum := by
  induction U generalizing x with
  | nil => simp [rowInsert_nil, List.count_cons, beq_false_of_ne hax.ne']
  | cons r rs ih =>
    have hperm := (rowBump_perm x r).count_eq a
    rw [List.count_append, List.count_cons, beq_false_of_ne hax.ne'] at hperm
    cases hb' : (rowBump x r).2 with
    | none =>
      rw [rowInsert_cons_of_eq_none rs hb']
      simp [hb'] at hperm
      simp [hperm]
    | some z =>
      rw [rowInsert_cons_of_eq_some rs hb']
      simp [hb', (hax.trans (lt_of_rowBump_snd_eq_some hb')).ne'] at hperm
      have ih' := ih (hax.trans (lt_of_rowBump_snd_eq_some hb'))
      simp [List.map_cons, List.sum_cons, ih', hperm]

private theorem rowInsert_iterate_singleton_count_ge_one_rows {a : α} :
    ∀ (k : ℕ) (T : List (List α)),
      ((Nat.iterate (rowInsert a) k T).tail.map (List.count a)).sum =
        (T.tail.map (List.count a)).sum
  | 0, T => rfl
  | k + 1, T => by
    rw [Function.iterate_succ_apply']
    have hstep : ∀ (U : List (List α)),
        ((rowInsert a U).tail.map (List.count a)).sum = (U.tail.map (List.count a)).sum := by
      intro U
      cases U with
      | nil => simp [rowInsert_nil]
      | cons row rows =>
        cases hb : (rowBump a row).2 with
        | none => simp [rowInsert_cons_of_eq_none rows hb]
        | some y =>
          rw [rowInsert_cons_of_eq_some rows hb, List.tail_cons, List.tail_cons]
          exact rowInsert_tail_count_of_lt (lt_of_rowBump_snd_eq_some hb) rows
    exact (hstep _).trans (rowInsert_iterate_singleton_count_ge_one_rows k T)

private theorem isTableauCols_of_append_right {P S : List (List α)}
    (h : (P ++ S).IsTableauCols) : S.IsTableauCols := by
  induction P with
  | nil => simpa using h
  | cons _ _ ih => exact ih h.tail

private theorem head_le_of_isTableauCols {D : List (List α)} (hD : D.IsTableauCols) :
    ∀ col ∈ D, ∀ d0 ∈ (D.headD []).head?, ∀ w ∈ col.head?, d0 ≤ w := by
  induction D with
  | nil => intro col hcol; simp at hcol
  | cons u us ihD =>
    intro col hcol d0 hd0 w hw
    rcases List.mem_cons.mp hcol with rfl | hus
    · rw [List.headD_cons] at hd0
      simp only [Option.mem_def] at hd0 hw
      rw [hd0] at hw
      exact (Option.some.inj hw).le
    · obtain ⟨hu_ne, _, hu_left, hus_tab⟩ := List.isTableauCols_cons.mp hD
      cases us with
      | nil => simp at hus
      | cons v vs =>
        have hv_ne := (List.isTableauCols_cons.mp hus_tab).1
        obtain ⟨u0, us0, rfl⟩ := List.exists_cons_of_ne_nil hu_ne
        obtain ⟨v0, vs0, rfl⟩ := List.exists_cons_of_ne_nil hv_ne
        have huv : u0 ≤ v0 := by
          simpa using hu_left.getElem_le 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        rw [List.headD_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hd0
        subst hd0
        exact huv.trans (ihD hus_tab col hus v0 (by simp) w hw)

private theorem colInsertCols_of_forall_gt_head {a : α} :
    ∀ {y : α} (_hay : a < y) {C : List (List α)},
      C.IsTableauCols →
      (∀ col ∈ C, ∃ z ∈ col.head?, a < z ∧ y ≤ z) →
      (colInsertCols y C).countP (fun col ↦ decide (∃ z ∈ col.head?, a < z)) = C.length + 1 ∧
        ∀ col ∈ colInsertCols y C, ∃ z ∈ col.head?, a < z := by
  intro y hay C hC hgt
  induction C generalizing y with
  | nil => simp [colInsertCols_nil, hay]
  | cons col cols ih =>
    obtain ⟨hne, _, hleft, hcols⟩ := List.isTableauCols_cons.mp hC
    obtain ⟨c0, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hmem0 := hgt (c0 :: cs) List.mem_cons_self
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq, exists_eq_left'] at hmem0
    have hyc0 : y ≤ c0 := hmem0.2
    have hac0 : a < c0 := hmem0.1
    have hcolbump : colBump y (c0 :: cs) = (y :: cs, some c0) := by
      simp [colBump_cons_of_le cs hyc0]
    have hsub := colInsertCols_cons_of_eq_some cols (congrArg Prod.snd hcolbump)
    rw [congrArg Prod.fst hcolbump] at hsub
    have hnext : ∀ col' ∈ cols, ∃ z ∈ col'.head?, a < z ∧ c0 ≤ z := by
      intro col' hcol'
      obtain ⟨z, hz, haz, _⟩ := hgt col' (List.mem_cons_of_mem _ hcol')
      refine ⟨z, hz, haz, ?_⟩
      cases cols with
      | nil => simp at hcol'
      | cons c2 cs2 =>
        have hne2 := (List.isTableauCols_cons.mp hcols).1
        obtain ⟨d0, ds, rfl⟩ := List.exists_cons_of_ne_nil hne2
        have hle0 : c0 ≤ d0 := by
          simpa using hleft.getElem_le 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        exact hle0.trans (head_le_of_isTableauCols hcols col' hcol' d0 (by simp) z hz)
    obtain ⟨ih_cnt, ih_mem⟩ := ih hac0 hcols hnext
    rw [hsub, List.countP_cons, List.length_cons, ih_cnt]
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq, exists_eq_left',
      decide_eq_true_eq, hay, ↓reduceIte]
    refine ⟨trivial, fun col' hcol' ↦ ?_⟩
    rcases List.mem_cons.mp hcol' with rfl | htail
    · exact ⟨y, rfl, hay⟩
    · exact ih_mem col' htail

private theorem colInsertCols_append_of_mem {a : α} :
    ∀ {P S : List (List α)}, (P ++ S).IsTableauCols → (∀ col ∈ P, a ∈ col) →
      colInsertCols a (P ++ S) = P ++ colInsertCols a S
  | [], _, _, _ => rfl
  | col :: P, S, hPS, hP => by
    rw [List.cons_append, colInsertCols_cons_of_mem _
        (hPS.sortedLT col (List.mem_append_left S List.mem_cons_self)) (hP col List.mem_cons_self),
      colInsertCols_append_of_mem hPS.tail fun c hc ↦ hP c (List.mem_cons_of_mem _ hc)]
    rfl

private theorem colInsertCols_iterate_countP_gt_pos {a : α} :
    ∀ (k : ℕ) (P S : List (List α)),
      (P ++ S).IsTableauCols → (∀ col ∈ P, a ∈ col) →
      S ≠ [] → (∀ col ∈ S, ∃ z ∈ col.head?, a < z) →
      ∃ P' S', (Nat.iterate (colInsertCols a) k (P ++ S) = P' ++ S') ∧
        (P' ++ S').IsTableauCols ∧ (∀ col ∈ P', a ∈ col) ∧
        (∀ col ∈ S', ∃ z ∈ col.head?, a < z) ∧ S'.length = S.length
  | 0, P, S, hPS, hP, _, hS => ⟨P, S, rfl, hPS, hP, hS, rfl⟩
  | k + 1, P, S, hPS, hP, hSne, hS => by
    rw [Function.iterate_succ_apply]
    have hStab : S.IsTableauCols := isTableauCols_of_append_right hPS
    obtain ⟨col, cols, rfl⟩ := List.exists_cons_of_ne_nil hSne
    obtain ⟨hne, _, hleft, hcols⟩ := List.isTableauCols_cons.mp hStab
    obtain ⟨c0, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hac0 : a < c0 := by
      simpa using hS (c0 :: cs) List.mem_cons_self
    have hcb : colBump a (c0 :: cs) = (a :: cs, some c0) := by
      simp [colBump_cons_of_le cs hac0.le]
    have hnext : ∀ col' ∈ cols, ∃ z ∈ col'.head?, a < z ∧ c0 ≤ z := by
      intro col' hcol'
      obtain ⟨z, hz, haz⟩ := hS col' (List.mem_cons_of_mem _ hcol')
      refine ⟨z, hz, haz, ?_⟩
      cases cols with
      | nil => simp at hcol'
      | cons c2 cs2 =>
        have hne2 := (List.isTableauCols_cons.mp hcols).1
        obtain ⟨d0, ds, rfl⟩ := List.exists_cons_of_ne_nil hne2
        have hle0 : c0 ≤ d0 := by
          simpa using hleft.getElem_le 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        exact hle0.trans (head_le_of_isTableauCols hcols col' hcol' d0 (by simp) z hz)
    obtain ⟨hlen, hmem⟩ := colInsertCols_of_forall_gt_head hac0 hcols hnext
    have hsplit : colInsertCols a (P ++ (c0 :: cs) :: cols) =
        (P ++ [a :: cs]) ++ colInsertCols c0 cols := by
      rw [colInsertCols_append_of_mem hPS hP,
        colInsertCols_cons_of_eq_some cols (congrArg Prod.snd hcb), congrArg Prod.fst hcb,
        List.append_assoc, List.singleton_append]
    have hPS' : ((P ++ [a :: cs]) ++ colInsertCols c0 cols).IsTableauCols := by
      rw [← hsplit]; exact hPS.colInsertCols a
    have hP' : ∀ c ∈ P ++ [a :: cs], a ∈ c := fun c hc ↦ by
      rcases List.mem_append.mp hc with hcP | hc1
      · exact hP c hcP
      · rw [List.mem_singleton] at hc1; subst hc1; simp
    have hS'ne : colInsertCols c0 cols ≠ [] := by
      cases cols with
      | nil => simp [colInsertCols_nil]
      | cons c2 cs2 =>
        intro h
        have hcnt : (colInsertCols c0 (c2 :: cs2)).countP
            (fun col ↦ decide (∃ z ∈ col.head?, a < z)) = 0 := by simp [h]
        rw [hlen] at hcnt
        simp at hcnt
    have hS'len : (colInsertCols c0 cols).length = ((c0 :: cs) :: cols).length := by
      have hc : (colInsertCols c0 cols).length =
          (colInsertCols c0 cols).countP (fun col ↦ decide (∃ z ∈ col.head?, a < z)) :=
        (List.countP_eq_length.mpr fun col' hcol' ↦ by simpa using hmem col' hcol').symm
      rw [hc, hlen, List.length_cons]
    obtain ⟨P'', S'', heq, hPS'', hP'', hS'', hlen''⟩ :=
      colInsertCols_iterate_countP_gt_pos k (P ++ [a :: cs]) (colInsertCols c0 cols)
        hPS' hP' hS'ne hmem
    exact ⟨P'', S'', by rw [hsplit, heq], hPS'', hP'', hS'', hlen''.trans hS'len⟩

private theorem colInsertCols_tail_count_of_lt {a x : α} (hax : a < x) (C : List (List α)) :
    ((colInsertCols x C).map (fun col ↦ col.tail.count a)).sum =
      (C.map (fun col ↦ col.tail.count a)).sum := by
  induction C generalizing x with
  | nil => simp [colInsertCols_nil]
  | cons col cols ih =>
    have hcb : (colBump x col).1.tail.count a = col.tail.count a ∧
        ∀ y, (colBump x col).2 = some y → a < y := by
      cases col with
      | nil => simp [colBump_nil]
      | cons c0 cs =>
        by_cases hxc : x ≤ c0
        · simp only [colBump_cons_of_le cs hxc, List.tail_cons, Option.some.injEq]
          exact ⟨trivial, fun y hy ↦ hy ▸ hax.trans_le hxc⟩
        · have hcx : c0 < x := lt_of_not_ge hxc
          simp only [colBump_cons_of_lt cs hcx, List.tail_cons]
          have hp := (colBump_perm x cs).count_eq a
          rw [List.count_append, List.count_cons, beq_false_of_ne hax.ne'] at hp
          cases hb : (colBump x cs).2 with
          | none =>
            simp only [hb, Option.toList_none] at hp
            exact ⟨hp, fun y hy ↦ by simp at hy⟩
          | some y =>
            have hxy : x ≤ y := le_of_colBump_snd_eq_some hb
            have hay : a < y := hax.trans_le hxy
            simp only [hb, Option.toList_some, List.count_cons, beq_false_of_ne hay.ne'] at hp
            exact ⟨hp, fun z hz ↦ (Option.some.inj hz) ▸ hay⟩
    cases hb : (colBump x col).2 with
    | none =>
      rw [colInsertCols_cons_of_eq_none cols hb, List.map_cons, List.sum_cons, List.map_cons,
        List.sum_cons, hcb.1]
    | some y =>
      rw [colInsertCols_cons_of_eq_some cols hb, List.map_cons, List.sum_cons, List.map_cons,
        List.sum_cons, hcb.1, ih (hcb.2 y hb)]

private theorem colInsertCols_tail_count_le_self (a : α) (C : List (List α)) :
    (C.map (fun col ↦ col.tail.count a)).sum ≤
      ((colInsertCols a C).map (fun col ↦ col.tail.count a)).sum := by
  induction C with
  | nil => simp [colInsertCols_nil]
  | cons col cols ih =>
    cases col with
    | nil =>
      rw [colInsertCols_cons_of_eq_none cols (by simp [colBump_nil]), colBump_nil]
      simp
    | cons c0 cs =>
      by_cases hac : a ≤ c0
      · have hcb : colBump a (c0 :: cs) = (a :: cs, some c0) := by
          simp [colBump_cons_of_le cs hac]
        rw [colInsertCols_cons_of_eq_some cols (congrArg Prod.snd hcb), congrArg Prod.fst hcb,
          List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.tail_cons,
          List.tail_cons]
        rcases eq_or_lt_of_le hac with rfl | hlt
        · exact Nat.add_le_add_left ih _
        · rw [colInsertCols_tail_count_of_lt hlt cols]
      · have hca : c0 < a := lt_of_not_ge hac
        rw [List.map_cons, List.sum_cons, List.tail_cons]
        have hcb_tail : cs.count a ≤ (colBump a cs).1.count a := by
          have hp := (colBump_perm a cs).count_eq a
          rw [List.count_append, List.count_cons, beq_self_eq_true] at hp
          simp only [↓reduceIte] at hp
          cases hb : (colBump a cs).2 with
          | none => simp [hb] at hp; omega
          | some y =>
            have hay : a ≤ y := le_of_colBump_snd_eq_some hb
            rcases eq_or_lt_of_le hay with rfl | hlt
            · simp [hb] at hp; omega
            · simp [hb, hlt.ne'] at hp; omega
        cases hb : (colBump a (c0 :: cs)).2 with
        | none =>
          rw [colInsertCols_cons_of_eq_none cols hb, List.map_cons, List.sum_cons]
          have hfst : (colBump a (c0 :: cs)).1.tail = (colBump a cs).1 := by
            simp [colBump_cons_of_lt cs hca]
          rw [hfst]; omega
        | some y =>
          rw [colInsertCols_cons_of_eq_some cols hb, List.map_cons, List.sum_cons]
          have hfst : (colBump a (c0 :: cs)).1.tail = (colBump a cs).1 := by
            simp [colBump_cons_of_lt cs hca]
          rw [hfst]
          have hay : a ≤ y := le_of_colBump_snd_eq_some hb
          rcases eq_or_lt_of_le hay with rfl | hlt
          · exact Nat.add_le_add hcb_tail ih
          · rw [colInsertCols_tail_count_of_lt hlt cols]; omega

private theorem colInsertCols_tail_count_lt_of_head_lt {a : α} :
    ∀ {P S : List (List α)}, (P ++ S).IsTableauCols → (∀ col ∈ P, a ∈ col) →
      ∀ c0 cs cols, S = (c0 :: cs) :: cols → a ∉ c0 :: cs → c0 < a →
      ((P ++ S).map (fun col ↦ col.tail.count a)).sum <
        ((colInsertCols a (P ++ S)).map (fun col ↦ col.tail.count a)).sum := by
  intro P S hPS hP c0 cs cols hS ha_not hca
  rw [colInsertCols_append_of_mem hPS hP, List.map_append, List.sum_append,
    List.map_append, List.sum_append]
  suffices hlt : (S.map (fun col ↦ col.tail.count a)).sum <
      ((colInsertCols a S).map (fun col ↦ col.tail.count a)).sum by omega
  subst hS
  have hcb_eq : colBump a (c0 :: cs) = (c0 :: (colBump a cs).1, (colBump a cs).2) := by
    simp [colBump_cons_of_lt cs hca]
  have ha_cs : a ∉ cs := fun h ↦ ha_not (List.mem_cons_of_mem _ h)
  have hcnt : ((colBump a cs).1).count a = cs.count a + 1 := by
    have hp := (colBump_perm a cs).count_eq a
    rw [List.count_append, List.count_cons, beq_self_eq_true] at hp
    simp only [↓reduceIte] at hp
    cases hb : (colBump a cs).2 with
    | none => simp [hb] at hp; omega
    | some y =>
      have hy : y ∈ cs := mem_of_colBump_snd_eq_some hb
      have hne : y ≠ a := fun h ↦ ha_cs (h ▸ hy)
      simp [hb, hne] at hp; omega
  rw [List.map_cons, List.sum_cons, List.tail_cons]
  cases hb : (colBump a cs).2 with
  | none =>
    have hb' : (colBump a (c0 :: cs)).2 = none := by rw [hcb_eq, hb]
    rw [colInsertCols_cons_of_eq_none cols hb', hcb_eq, List.map_cons, List.sum_cons,
      List.tail_cons, hcnt]
    omega
  | some y =>
    have hb' : (colBump a (c0 :: cs)).2 = some y := by rw [hcb_eq, hb]
    have hy : y ∈ cs := mem_of_colBump_snd_eq_some (by rw [hcb_eq] at hb'; exact hb')
    have hay : a < y := lt_of_le_of_ne (le_of_colBump_snd_eq_some hb')
      fun h ↦ ha_cs (h ▸ hy)
    rw [colInsertCols_cons_of_eq_some cols hb', hcb_eq, List.map_cons, List.sum_cons,
      List.tail_cons, hcnt, colInsertCols_tail_count_of_lt hay cols]
    omega

omit [LinearOrder α] in
private theorem length_filterMap_head? {C : List (List α)} (hC : [] ∉ C) :
    (C.filterMap List.head?).length = C.length := by
  induction C with
  | nil => simp
  | cons col cols ih =>
    obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil fun h ↦ hC (h ▸ List.mem_cons_self)
    simp [ih fun h ↦ hC (List.mem_cons_of_mem _ h)]

omit [LinearOrder α] in
private theorem getElem?_filterMap_head? {C : List (List α)} (hC : [] ∉ C) (j : ℕ) :
    (C.filterMap List.head?)[j]? = (C.getD j [])[0]? := by
  induction C generalizing j with
  | nil => simp
  | cons col cols ih =>
    obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil fun h ↦ hC (h ▸ List.mem_cons_self)
    cases j with
    | zero => simp
    | succ j => simpa using ih (fun h ↦ hC (List.mem_cons_of_mem _ h)) j

omit [LinearOrder α] in
private theorem getD_zero_eq_filterMap_head (T : List (List α))
    (hT : (T.map List.length).SortedGE) :
    T.getD 0 [] = (transposeTableau T).filterMap List.head? := by
  apply List.ext_getElem?
  intro j
  rw [getElem?_filterMap_head? (nil_notMem_transposeTableau T) j,
    ← getElem?_getD_transposeTableau hT j 0]

private theorem colInsert_wordPow_singleton_eq_rowInsert (a : α) (k : ℕ) (w : List α) :
    (wordPow [a] k).foldr colInsert (insertionTableau w) =
      Nat.iterate (colInsert a) k (insertionTableau w) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [wordPow_succ, List.singleton_append, List.foldr_cons, ih, Function.iterate_succ_apply']

private theorem rowInsert_wordPow_singleton_eq (a : α) (k : ℕ) (w : List α) :
    (wordPow [a] k).foldl (fun T x ↦ rowInsert x T) (insertionTableau w) =
      Nat.iterate (rowInsert a) k (insertionTableau w) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [wordPow_succ_right, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Function.iterate_succ_apply']

private theorem appendToRow_zero_eq_rowInsert_of_forall_mem_col (a : α) {T : List (List α)}
    (hT : T.IsTableauRows) (hcol : ∀ col ∈ transposeTableau T, a ∈ col) :
    appendToRow a 0 T = rowInsert a T := by
  cases T with
  | nil => simp [rowInsert_nil]
  | cons row rows =>
    have hle : ∀ z ∈ row, z ≤ a := by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
      have hjC : j < (transposeTableau (row :: rows)).length := by
        simpa [length_transposeTableau] using hj
      have ha : a ∈ (transposeTableau (row :: rows))[j] := hcol _ (List.getElem_mem hjC)
      obtain ⟨i, hi, hia⟩ := List.getElem_of_mem ha
      have hsort := (isTableauCols_transposeTableau hT).sortedLT _ (List.getElem_mem hjC)
      have hq := getElem?_getD_transposeTableau hT.sortedGE_map_length j 0
      have hi0 : 0 < (transposeTableau (row :: rows))[j].length := Nat.zero_lt_of_lt hi
      rw [List.getD_eq_getElem _ _ hjC, List.getElem?_eq_getElem hi0, List.getD_cons_zero,
        List.getElem?_eq_getElem hj] at hq
      rw [← Option.some.inj hq, ← hia]
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exact le_rfl
      · exact ((List.pairwise_iff_getElem.mp (List.sortedLT_iff_pairwise.mp hsort))
          0 i hi0 hi hipos).le
    rw [rowInsert_of_forall_le (by simpa using hle), appendToRow_zero_cons]

private theorem iterate_colInsert_eq_iterate_rowInsert_of_forall_mem (a : α) :
    ∀ (k : ℕ) (T : List (List α)), T.IsTableauRows → (∀ col ∈ transposeTableau T, a ∈ col) →
      Nat.iterate (colInsert a) k T = Nat.iterate (rowInsert a) k T
  | 0, _, _, _ => rfl
  | k + 1, T, hT, hmem => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hcol : colInsert a T = rowInsert a T := by
      rw [colInsert_of_forall_mem_transposeTableau hT hmem,
        appendToRow_zero_eq_rowInsert_of_forall_mem_col a hT hmem]
    have hmem' : ∀ col ∈ transposeTableau (rowInsert a T), a ∈ col := by
      rw [← hcol, transposeTableau_colInsert hT a]
      rw [colInsertCols_of_forall_mem (isTableauCols_transposeTableau hT).sortedLT hmem]
      intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · exact hmem c h1
      · rw [List.mem_singleton] at h2; subst h2; simp
    rw [hcol]
    exact iterate_colInsert_eq_iterate_rowInsert_of_forall_mem a k (rowInsert a T)
      (hT.rowInsert a) hmem'

private theorem isTableauRows_iterate_colInsert (a : α) (m : ℕ) {T : List (List α)}
    (hT : T.IsTableauRows) : (Nat.iterate (colInsert a) m T).IsTableauRows := by
  induction m with
  | zero => exact hT
  | succ m ih => rw [Function.iterate_succ_apply']; exact ih.colInsert a

private theorem transposeTableau_iterate_colInsert (a : α) (m : ℕ) {T : List (List α)}
    (hT : T.IsTableauRows) :
    transposeTableau (Nat.iterate (colInsert a) m T) =
      Nat.iterate (colInsertCols a) m (transposeTableau T) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply',
      transposeTableau_colInsert (isTableauRows_iterate_colInsert a m hT) a, ih,
      Function.iterate_succ_apply']

private theorem not_mem_transposeTableau_split {a : α} {C : List (List α)}
    (hC : C.IsTableauCols) (hnot : ∃ col ∈ C, a ∉ col) :
    ∃ P S, C = P ++ S ∧ (∀ col ∈ P, a ∈ col) ∧ S ≠ [] ∧
      ∃ c0 cs cols, S = (c0 :: cs) :: cols ∧ a ∉ c0 :: cs ∧ (a < c0 ∨ c0 < a) := by
  induction C with
  | nil => obtain ⟨_, hc, _⟩ := hnot; simp at hc
  | cons col cols ih =>
    by_cases ha : a ∈ col
    · obtain ⟨col', hcol', ha'⟩ := hnot
      rcases List.mem_cons.mp hcol' with rfl | hmem
      · exact absurd ha ha'
      · obtain ⟨P, S, heq, hP, hSne, c0, cs, cols', hS, ha0, hcmp⟩ := ih hC.tail ⟨col', hmem, ha'⟩
        refine ⟨col :: P, S, by rw [heq, List.cons_append], fun c hc ↦ ?_, hSne,
          c0, cs, cols', hS, ha0, hcmp⟩
        rcases List.mem_cons.mp hc with rfl | hcP
        · exact ha
        · exact hP c hcP
    · obtain ⟨hne, _, _, _⟩ := List.isTableauCols_cons.mp hC
      obtain ⟨c0, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
      have hne_ac : a ≠ c0 := fun h ↦ ha (h ▸ List.mem_cons_self)
      refine ⟨[], (c0 :: cs) :: cols, rfl, by simp, List.cons_ne_nil _ _,
        c0, cs, cols, rfl, ha, lt_or_gt_of_ne hne_ac⟩

private theorem forall_gt_head_of_not_mem_col0 {a c0 : α} {cs : List α} {cols : List (List α)}
    (hS : ((c0 :: cs) :: cols).IsTableauCols) (hac0 : a < c0) :
    ∀ col ∈ (c0 :: cs) :: cols, ∃ z ∈ col.head?, a < z := by
  intro col hcol
  have hle := head_le_of_isTableauCols hS col hcol c0 (by simp)
  have hne : col ≠ [] := fun h ↦ hS.nil_notMem (h ▸ hcol)
  obtain ⟨z, zs, rfl⟩ := List.exists_cons_of_ne_nil hne
  exact ⟨z, rfl, hac0.trans_le (hle z rfl)⟩

private theorem count_filterMap_head?_add_sum_tail (C : List (List α)) (hC : [] ∉ C) (a : α) :
    (C.flatten).count a =
      (C.filterMap List.head?).count a + (C.map fun col ↦ col.tail.count a).sum := by
  induction C with
  | nil => simp
  | cons col cols ih =>
    obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil fun h ↦ hC (h ▸ List.mem_cons_self)
    have ih' := ih fun h ↦ hC (List.mem_cons_of_mem _ h)
    simp only [List.flatten_cons, List.count_append, List.count_cons, List.filterMap_cons,
      List.head?_cons, List.map_cons, List.tail_cons, List.sum_cons] at ih' ⊢
    omega

private theorem sum_tail_count_eq_transposeTableau {U : List (List α)} (hU : U.IsTableauRows)
    (a : α) :
    (U.tail.map (List.count a)).sum =
      ((transposeTableau U).map fun col ↦ col.tail.count a).sum := by
  have hfl := (flatten_transposeTableau_perm hU.sortedGE_map_length).count_eq a
  have hcol := count_filterMap_head?_add_sum_tail (transposeTableau U)
    (nil_notMem_transposeTableau U) a
  rw [← getD_zero_eq_filterMap_head U hU.sortedGE_map_length] at hcol
  have hrow_sum : U.flatten.count a = (U.getD 0 []).count a + (U.tail.map (List.count a)).sum := by
    cases U with
    | nil => simp
    | cons r rs => simp [List.count_flatten]
  omega

/-- **Sagan--Wilson singleton centralizer characterization** (`[SW:cpm, Theorem 4.2 & 5.2]`):
for any `k ≥ 1`, a word `w` commutes with `a^k` in `PlacticMonoid α` if and only if every column
of `P(w)` contains `a`. -/
theorem mem_centralizer_wordPow_singleton_iff {a : α} {k : ℕ} (hk : 1 ≤ k) {w : List α} :
    w ∈ centralizer (wordPow [a] k) ↔ ∀ col ∈ transposeTableau (insertionTableau w), a ∈ col := by
  rw [mem_centralizer_iff_insertionTableau, insertionTableau_append_left, insertionTableau_append,
    colInsert_wordPow_singleton_eq_rowInsert, rowInsert_wordPow_singleton_eq]
  set T := insertionTableau w
  have hT : T.IsTableauRows := isTableauRows_insertionTableau w
  have hC : (transposeTableau T).IsTableauCols := isTableauCols_transposeTableau hT
  constructor
  · intro heq
    by_contra hnot
    push Not at hnot
    obtain ⟨P, S, hPS, hP, hSne, c0, cs, cols, hS, ha_not, hac0 | hca⟩ :=
      not_mem_transposeTableau_split hC hnot
    · have hS_tab : S.IsTableauCols := isTableauCols_of_append_right (hPS ▸ hC)
      have hgtS : ∀ col ∈ S, ∃ z ∈ col.head?, a < z := by
        rw [hS]; exact forall_gt_head_of_not_mem_col0 (hS ▸ hS_tab) hac0
      obtain ⟨P', S', hcol_eq, hPS', hP', hS', hlenS⟩ :=
        colInsertCols_iterate_countP_gt_pos k P S (hPS ▸ hC) hP hSne hgtS
      have hrow0_lhs :
          ((Nat.iterate (colInsert a) k T).getD 0 []).countP (fun z ↦ decide (a < z)) =
            S.length := by
        have hTabL := isTableauRows_iterate_colInsert a k hT
        have htrans := transposeTableau_iterate_colInsert a k hT
        rw [getD_zero_eq_filterMap_head _ hTabL.sortedGE_map_length, htrans, hPS, hcol_eq,
          List.filterMap_append, List.countP_append]
        have hP'0 : (P'.filterMap List.head?).countP (fun z ↦ decide (a < z)) = 0 := by
          rw [List.countP_eq_zero]
          intro z hz
          rw [List.mem_filterMap] at hz
          obtain ⟨col, hcolP, hhead⟩ := hz
          have hsort : col.SortedLT := hPS'.sortedLT col (List.mem_append_left S' hcolP)
          have ha_col : a ∈ col := hP' col hcolP
          have hne_col : col ≠ [] := fun h ↦ hPS'.nil_notMem (h ▸ List.mem_append_left S' hcolP)
          obtain ⟨c, cs', rfl⟩ := List.exists_cons_of_ne_nil hne_col
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          have hcz : c ≤ a := by
            rcases List.mem_cons.mp ha_col with rfl | htail
            · exact le_rfl
            · exact ((List.sortedLT_cons.mp hsort).1 a htail).le
          simp [not_lt.mpr hcz]
        have hS'all : (S'.filterMap List.head?).countP (fun z ↦ decide (a < z)) = S'.length := by
          have hS'ne : [] ∉ S' := fun h ↦ hPS'.nil_notMem (List.mem_append_right P' h)
          rw [← length_filterMap_head? hS'ne, List.countP_eq_length]
          intro z hz
          rw [List.mem_filterMap] at hz
          obtain ⟨col, hcolS, hhead⟩ := hz
          obtain ⟨y, hy, hay⟩ := hS' col hcolS
          rw [hhead] at hy
          obtain rfl := Option.some.inj hy
          simp [hay]
        rw [hP'0, hS'all, zero_add, hlenS]
      have hrow0_T : (T.getD 0 []).countP (fun z ↦ decide (a < z)) = S.length := by
        rw [getD_zero_eq_filterMap_head T hT.sortedGE_map_length, hPS, List.filterMap_append,
          List.countP_append]
        have hP0 : (P.filterMap List.head?).countP (fun z ↦ decide (a < z)) = 0 := by
          rw [List.countP_eq_zero]
          intro z hz
          rw [List.mem_filterMap] at hz
          obtain ⟨col, hcolP, hhead⟩ := hz
          have hC_PS : (P ++ S).IsTableauCols := hPS ▸ hC
          have hsort : col.SortedLT := hC_PS.sortedLT col (List.mem_append_left S hcolP)
          have ha_col : a ∈ col := hP col hcolP
          have hne_col : col ≠ [] := fun h ↦ hC_PS.nil_notMem (h ▸ List.mem_append_left S hcolP)
          obtain ⟨c, cs', rfl⟩ := List.exists_cons_of_ne_nil hne_col
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          have hcz : c ≤ a := by
            rcases List.mem_cons.mp ha_col with rfl | htail
            · exact le_rfl
            · exact ((List.sortedLT_cons.mp hsort).1 a htail).le
          simp [not_lt.mpr hcz]
        have hSall : (S.filterMap List.head?).countP (fun z ↦ decide (a < z)) = S.length := by
          have hSne' : [] ∉ S := fun h ↦ (hPS ▸ hC).nil_notMem (List.mem_append_right P h)
          rw [← length_filterMap_head? hSne', List.countP_eq_length]
          intro z hz
          rw [List.mem_filterMap] at hz
          obtain ⟨col, hcolS, hhead⟩ := hz
          obtain ⟨y, hy, hay⟩ := hgtS col hcolS
          rw [hhead] at hy
          obtain rfl := Option.some.inj hy
          simp [hay]
        rw [hP0, hSall, zero_add]
      have hpos : 0 < (T.getD 0 []).countP (fun z ↦ decide (a < z)) := by
        rw [hrow0_T]
        exact List.length_pos_of_ne_nil hSne
      have hlt := rowInsert_iterate_singleton_count_row0_lt k T hk hpos
      rw [← heq, hrow0_lhs, hrow0_T] at hlt
      exact lt_irrefl _ hlt
    · have htail_inc : ∀ m, 1 ≤ m →
          ((transposeTableau T).map (fun col ↦ col.tail.count a)).sum <
            ((Nat.iterate (colInsertCols a) m (transposeTableau T)).map
              (fun col ↦ col.tail.count a)).sum := by
        intro m hm
        obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
        clear hm heq hk
        induction m' with
        | zero =>
          rw [Nat.zero_add, Function.iterate_one, hPS]
          exact colInsertCols_tail_count_lt_of_head_lt (hPS ▸ hC) hP c0 cs cols hS ha_not hca
        | succ m' ihm =>
          rw [show m' + 1 + 1 = (m' + 1) + 1 from rfl, Function.iterate_succ_apply']
          exact ihm.trans_le (colInsertCols_tail_count_le_self a _)
      have hTabL := isTableauRows_iterate_colInsert a k hT
      have htrans := transposeTableau_iterate_colInsert a k hT
      have hlt := htail_inc k hk
      rw [← htrans, ← sum_tail_count_eq_transposeTableau hTabL a,
        ← sum_tail_count_eq_transposeTableau hT a, heq,
        rowInsert_iterate_singleton_count_ge_one_rows k T] at hlt
      exact lt_irrefl _ hlt
  · intro hcol
    exact iterate_colInsert_eq_iterate_rowInsert_of_forall_mem a k T hT hcol

/-- **Sagan--Wilson singleton centralizer characterization** (`[SW:cpm, Theorem 4.2]`):
a word `w` commutes with `[a]` iff every column of `P(w)` contains `a`. -/
theorem mem_centralizer_singleton_iff_forall_col {a : α} {w : List α} :
    w ∈ centralizer [a] ↔ ∀ col ∈ transposeTableau (insertionTableau w), a ∈ col := by
  simpa using mem_centralizer_wordPow_singleton_iff (a := a) (k := 1) le_rfl (w := w)

/-- **Strong stability of singletons** (`[SW:cpm, Theorem 5.2]`):
every one-letter word `[a]` is strongly stable (`C(a^k) = C(a)` for all `k ≥ 1`). -/
theorem stronglyStable_singleton (a : α) : IsStronglyStable [a] := by
  rw [isStronglyStable_iff]
  intro k hk
  ext w
  rw [mem_centralizer_wordPow_singleton_iff hk, mem_centralizer_singleton_iff_forall_col]

end SingletonCentralizer

/-! ### Centralizer of the minimum letter `1` -/

section OneCentralizer

/-- Length `lwi(w, a)` of a longest weakly increasing subsequence of `w` ending in `a`
(returning `0` when no subsequence ends in `a`). -/
@[expose] noncomputable def greeneIncEnding {α : Type*} [LinearOrder α] (w : List α) (a : α) : ℕ :=
  (@Finset.filter (Finset (Fin w.length))
    (fun S ↦ IsKIncreasingSubword w 1 S ∧
      (S = ∅ ∨ ∃ m ∈ S, w[m.val] = a ∧ ∀ i ∈ S, i ≤ m))
    (Classical.decPred _) Finset.univ).sup Finset.card

/-- Definitional unfolding of `Plactic.greeneIncEnding`. -/
theorem greeneIncEnding_def {α : Type*} [LinearOrder α] (w : List α) (a : α) :
    greeneIncEnding w a =
      (@Finset.filter (Finset (Fin w.length))
        (fun S ↦ IsKIncreasingSubword w 1 S ∧
          (S = ∅ ∨ ∃ m ∈ S, w[m.val] = a ∧ ∀ i ∈ S, i ≤ m))
        (Classical.decPred _) Finset.univ).sup Finset.card := rfl

theorem greeneIncEnding_le_greeneInc_one {α : Type*} [LinearOrder α] (w : List α) (a : α) :
    greeneIncEnding w a ≤ greeneInc w 1 := by
  rw [greeneIncEnding]
  refine Finset.sup_le fun S hS ↦ ?_
  rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hS
  exact card_le_greeneInc hS.2.1

private theorem card_filter_fin_eq_count {α : Type*} [DecidableEq α] (w : List α) (a : α) :
    (Finset.univ.filter (fun i : Fin w.length ↦ w[i.val] = a)).card = w.count a := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    rw [Finset.card_filter]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ, List.count_cons]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    rw [← Finset.card_filter, ih, Nat.add_comm]
    by_cases h : x = a <;> simp [h]

private theorem exists_max_of_nonempty {α : Type*} [LinearOrder α] {S : Finset α}
    (hS : S.Nonempty) : ∃ m ∈ S, ∀ i ∈ S, i ≤ m := by
  classical
  induction S using Finset.induction with
  | empty => simp at hS
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨a, Finset.mem_insert_self a ∅, fun i hi ↦ by simp_all⟩
    · obtain ⟨m, hm, hmax⟩ := ih hs
      rcases le_total a m with ham | hma
      · exact ⟨m, Finset.mem_insert_of_mem hm, fun i hi ↦ by
          rcases Finset.mem_insert.mp hi with rfl | his
          · exact ham
          · exact hmax i his⟩
      · exact ⟨a, Finset.mem_insert_self a s, fun i hi ↦ by
          rcases Finset.mem_insert.mp hi with rfl | his
          · exact le_rfl
          · exact (hmax i his).trans hma⟩

private theorem greeneIncEnding_le_count_of_forall_le {α : Type*} [LinearOrder α]
    {w : List α} {a : α} (hmin : ∀ x ∈ w, a ≤ x) :
    greeneIncEnding w a ≤ w.count a := by
  rw [greeneIncEnding]
  refine Finset.sup_le fun S hS ↦ ?_
  rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hS
  obtain ⟨⟨c, hc⟩, hEmpty | ⟨m, hmS, hwm, hmmax⟩⟩ := hS.2
  · subst hEmpty; simp
  · rw [← card_filter_fin_eq_count]
    refine Finset.card_le_card fun i hiS ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hle_m : i ≤ m := hmmax i hiS
    have hw_le : w[i.val] ≤ a := by
      rcases eq_or_lt_of_le hle_m with rfl | hlt
      · exact hwm.le
      · exact (hc ⟨i, hiS⟩ ⟨m, hmS⟩ hlt (Subsingleton.elim _ _)).trans hwm.le
    exact le_antisymm hw_le (hmin _ (List.getElem_mem _))

private theorem count_le_greeneIncEnding {α : Type*} [LinearOrder α] (w : List α) (a : α) :
    w.count a ≤ greeneIncEnding w a := by
  let S : Finset (Fin w.length) := Finset.univ.filter fun i ↦ w[i.val] = a
  rw [← card_filter_fin_eq_count, greeneIncEnding]
  refine Finset.le_sup
    ((@Finset.mem_filter _ _ (Classical.decPred _)).mpr ⟨Finset.mem_univ S, ?_, ?_⟩)
  · refine (isKIncreasingSubword_iff w 1 S).mpr ⟨fun _ ↦ 0, fun i j _ _ ↦ ?_⟩
    have hi := (Finset.mem_filter.mp i.property).2
    have hj := (Finset.mem_filter.mp j.property).2
    exact hi ▸ hj ▸ le_rfl
  · by_cases hne : S.Nonempty
    · obtain ⟨m, hmS, hmmax⟩ := exists_max_of_nonempty hne
      exact Or.inr ⟨m, hmS, (Finset.mem_filter.mp hmS).2, hmmax⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact Or.inl hne

private theorem gt_of_mem_tail_of_isTableauRows {α : Type*} [LinearOrder α]
    {T : List (List α)} (hT : T.IsTableauRows) {a : α} (hmin : ∀ z ∈ T.flatten, a ≤ z)
    {row : List α} (hrow : row ∈ T.tail) {z : α} (hz : z ∈ row) : a < z := by
  cases T with
  | nil => simp at hrow
  | cons r0 rs =>
    rw [List.tail_cons] at hrow
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrow
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    have habove : r0.IsRowAbove rs[i] := by
      have hpw := List.pairwise_iff_getElem.mp hT.isChain.pairwise
      exact hpw 0 (i + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hi) (Nat.succ_pos i)
    have hj0 : j < r0.length := hj.trans_le habove.length_le
    have hr0 : a ≤ r0[j] :=
      hmin _ (List.mem_flatten.mpr ⟨r0, List.mem_cons_self, List.getElem_mem hj0⟩)
    exact hr0.trans_lt (habove.getElem_lt j hj0 hj)

private theorem count_eq_row0_count_of_forall_le {α : Type*} [LinearOrder α]
    {w : List α} {a : α} (hmin : ∀ x ∈ w, a ≤ x) :
    w.count a = ((insertionTableau w).getD 0 []).count a := by
  have hT := isTableauRows_insertionTableau w
  have hperm := flatten_insertionTableau_perm w
  have hminT : ∀ z ∈ (insertionTableau w).flatten, a ≤ z := fun z hz ↦ hmin z (hperm.subset hz)
  rw [← hperm.count_eq a]
  cases htab : insertionTableau w with
  | nil => simp
  | cons r0 rs =>
    have htail : (rs.map (List.count a)).sum = 0 := by
      have hrs : ∀ row ∈ rs, row.count a = 0 := by
        intro row hrow
        rw [List.count_eq_zero]
        intro ha_mem
        have hrow_tail : row ∈ (insertionTableau w).tail := by rw [htab, List.tail_cons]; exact hrow
        exact absurd (gt_of_mem_tail_of_isTableauRows hT hminT hrow_tail ha_mem) (lt_irrefl a)
      clear hT hperm hminT htab
      induction rs with
      | nil => simp
      | cons r rs ih =>
        simp [hrs r List.mem_cons_self, ih fun row hr ↦ hrs row (List.mem_cons_of_mem _ hr)]
    simp [List.count_flatten, htail]

/-- Over any linearly ordered alphabet, if every letter of `w` is at least `a`, then `w ∈ C(a)`
iff row `0` of `P(w)` consists entirely of `a`s. -/
theorem mem_centralizer_singleton_iff_forall_row0_of_forall_le {α : Type*} [LinearOrder α]
    {w : List α} {a : α} (hmin : ∀ x ∈ w, a ≤ x) :
    w ∈ centralizer [a] ↔ ∀ x ∈ (insertionTableau w).getD 0 [], x = a := by
  rw [mem_centralizer_singleton_iff_forall_col]
  set T := insertionTableau w
  have hT := isTableauRows_insertionTableau w
  have hperm := flatten_insertionTableau_perm w
  have hminT : ∀ z ∈ T.flatten, a ≤ z := fun z hz ↦ hmin z (hperm.subset hz)
  rw [getD_zero_eq_filterMap_head T hT.sortedGE_map_length]
  have hC := isTableauCols_transposeTableau hT
  have hfl_col : ∀ z ∈ (transposeTableau T).flatten, a ≤ z := fun z hz ↦
    hminT z ((flatten_transposeTableau_perm hT.sortedGE_map_length).subset hz)
  constructor
  · intro hcol x hx
    rw [List.mem_filterMap] at hx
    obtain ⟨col, hcol_mem, hxhead⟩ := hx
    have ha_col : a ∈ col := hcol col hcol_mem
    have hsort : col.SortedLT := hC.sortedLT col hcol_mem
    have hne : col ≠ [] := fun h ↦ hC.nil_notMem (h ▸ hcol_mem)
    obtain ⟨c0, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [List.head?_cons, Option.some.injEq] at hxhead
    subst hxhead
    have hac : a ≤ c0 := hfl_col c0 (List.mem_flatten.mpr ⟨c0 :: cs, hcol_mem, List.mem_cons_self⟩)
    have hca : c0 ≤ a := by
      rcases List.mem_cons.mp ha_col with rfl | htail
      · exact le_rfl
      · exact ((List.sortedLT_cons.mp hsort).1 a htail).le
    exact le_antisymm hca hac
  · intro hrow0 col hcol_mem
    have hne : col ≠ [] := fun h ↦ hC.nil_notMem (h ▸ hcol_mem)
    obtain ⟨c0, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hc0 : c0 ∈ (transposeTableau T).filterMap List.head? :=
      List.mem_filterMap.mpr ⟨c0 :: cs, hcol_mem, by simp⟩
    rw [hrow0 c0 hc0]
    exact List.mem_cons_self

private theorem list_count_eq_length_iff {α : Type*} [DecidableEq α]
    (l : List α) (a : α) : l.count a = l.length ↔ ∀ x ∈ l, x = a := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    have hle := ys.count_le_length (a := a)
    rw [List.count_cons, List.length_cons]
    by_cases hy : y = a
    · subst hy; simp [ih]
    · simp only [hy, beq_iff_eq, ↓reduceIte, Nat.add_zero]
      constructor
      · intro h; omega
      · intro hall; exact absurd (hall y List.mem_cons_self) hy

/-- Over any linearly ordered alphabet, if every letter of `w` is at least `a`, then `w ∈ C(a)`
iff `lwi(w) = lwi(w, a)`. -/
theorem mem_centralizer_singleton_iff_greeneInc_of_forall_le {α : Type*} [LinearOrder α]
    {w : List α} {a : α} (hmin : ∀ x ∈ w, a ≤ x) :
    w ∈ centralizer [a] ↔ greeneInc w 1 = greeneIncEnding w a := by
  rw [mem_centralizer_singleton_iff_forall_row0_of_forall_le hmin,
    greeneInc_one w, ← insertionTableau_def]
  have hrow0 : (insertionTableau w).headD [] = (insertionTableau w).getD 0 [] := by
    cases insertionTableau w <;> simp
  rw [hrow0, ← list_count_eq_length_iff]
  have hle : ((insertionTableau w).getD 0 []).count a ≤ ((insertionTableau w).getD 0 []).length :=
    List.count_le_length
  have hcnt : w.count a = ((insertionTableau w).getD 0 []).count a :=
    count_eq_row0_count_of_forall_le hmin
  constructor
  · intro hcount_eq
    exact le_antisymm
      (by rw [← hcount_eq, ← hcnt]; exact count_le_greeneIncEnding w a)
      (by
        refine (greeneIncEnding_le_greeneInc_one w a).trans_eq ?_
        rw [greeneInc_one, ← insertionTableau_def, hrow0])
  · intro hgr
    have hge :
        ((insertionTableau w).getD 0 []).length ≤ ((insertionTableau w).getD 0 []).count a := by
      rw [hgr, ← hcnt]
      exact greeneIncEnding_le_count_of_forall_le hmin
    exact le_antisymm hle hge

/-- **Sagan--Wilson characterization of `C(1)` (`[SW:cpm, Corollary 4.3]`, row-0 form)**:
a word `w : List ℕ+` commutes with `1` iff every entry of row `0` of `P(w)` equals `1`. -/
theorem mem_centralizer_one_iff_forall_row0 (w : List ℕ+) :
    w ∈ centralizer [(1 : ℕ+)] ↔ ∀ x ∈ (insertionTableau w).getD 0 [], x = 1 :=
  mem_centralizer_singleton_iff_forall_row0_of_forall_le fun _ _ ↦ one_le

/-- **Sagan--Wilson characterization of `C(1)` (`[SW:cpm, Corollary 4.3]`, Greene form)**:
a word `w : List ℕ+` commutes with `1` iff `lwi(w) = lwi(w, 1)`. -/
theorem mem_centralizer_one_iff_greeneInc (w : List ℕ+) :
    w ∈ centralizer [(1 : ℕ+)] ↔ greeneInc w 1 = greeneIncEnding w (1 : ℕ+) :=
  mem_centralizer_singleton_iff_greeneInc_of_forall_le fun _ _ ↦ one_le

end OneCentralizer

/-! ### Concrete witnesses -/

section Witnesses

/-- Non-degenerate centralizer membership witness: `[1, 2, 1] ∈ C(1)`
(`P([1, 2, 1]) = [[1, 1], [2]]`) while `[2, 1, 2] ∉ C(1)` (`P([2, 1, 2]) = [[1, 2], [2]]`), and
`[1, 2, 1]` is `2`-packed. -/
theorem centralizer_one_witness :
    ([1, 2, 1] : List ℕ+) ∈ centralizer [(1 : ℕ+)] ∧
      ([2, 1, 2] : List ℕ+) ∉ centralizer [(1 : ℕ+)] ∧
      IsPacked 2 ([1, 2, 1] : List ℕ+) := by
  have h121 : insertionTableau ([1, 2, 1] : List ℕ+) = [[1, 1], [2]] := by
    rw [show ([1, 2, 1] : List ℕ+) = ([1] ++ [2]) ++ [1] by rfl,
      insertionTableau_append_singleton, insertionTableau_append_singleton,
      insertionTableau_singleton, rowInsert_cons_of_eq_none [] (by simp),
      rowBump_of_forall_le _ _ (by simp [show (1 : ℕ+) ≤ 2 by decide]),
      rowInsert_cons_of_eq_some [] (y := 2) (by
        simp [rowBump_cons_of_lt, show (1 : ℕ+) < 2 by decide])]
    simp [rowBump_cons_of_lt, show (1 : ℕ+) < 2 by decide]
  have h212 : insertionTableau ([2, 1, 2] : List ℕ+) = [[1, 2], [2]] := by
    rw [show ([2, 1, 2] : List ℕ+) = ([2] ++ [1]) ++ [2] by rfl,
      insertionTableau_append_singleton, insertionTableau_append_singleton,
      insertionTableau_singleton,
      rowInsert_cons_of_eq_some [] (y := 2) (by
        simp [rowBump_cons_of_lt, show (1 : ℕ+) < 2 by decide]),
      rowInsert_cons_of_eq_none _ (by
        simp [rowBump_cons_of_lt, show (1 : ℕ+) < 2 by decide]),
      rowBump_of_forall_le _ _ (by simp [rowBump_cons_of_lt, show (1 : ℕ+) < 2 by decide])]
    simp [rowBump_cons_of_lt, show (1 : ℕ+) < 2 by decide]
  have h1 : ([1, 2, 1] : List ℕ+) ∈ centralizer [(1 : ℕ+)] := by
    rw [mem_centralizer_one_iff_forall_row0, h121]
    simp
  have h2 : ([2, 1, 2] : List ℕ+) ∉ centralizer [(1 : ℕ+)] := by
    rw [mem_centralizer_one_iff_forall_row0, h212]
    decide
  have h3 : IsPacked 2 ([1, 2, 1] : List ℕ+) := by
    rw [isPacked_iff]
    refine ⟨by decide, fun a ha ↦ ?_⟩
    have ha' : a = 1 ∨ a = 2 := by
      rcases ha.eq_or_lt with heq | hlt
      · exact Or.inr (Subtype.ext heq)
      · exact Or.inl (Subtype.ext (by
          exact le_antisymm (Nat.lt_succ_iff.mp hlt) a.pos))
    rcases ha' with rfl | rfl <;> decide
  exact ⟨h1, h2, h3⟩

end Witnesses

end Plactic
