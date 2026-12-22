module

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution

import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Positive and Weak Compositions, Power Series Substitution, and Triangular Recurrence Inversion

This module develops positive and weak integer compositions as `Finset (List ℕ)`, links them to
formal power series powers and substitution coefficients, and proves closed-form inversion of
unitriangular linear recurrences and formal power series division.

- **Positive compositions (`posCompositions`, `posCompositionsOfLength`)**: Lists of positive
  integers summing to `n` (and optionally of exact length `ℓ`), with canonical bijection
  `compositionEquivPosCompositions` from `Composition n`, length bounds, low-degree evaluations,
  head (`cons`) and tail (`concat`) `Finset.biUnion` decompositions, and length stratification.
- **Weak compositions (`weakCompositions`) and power series substitution**: Lists of nonnegative
  integers of length `ℓ` summing to `m`, inductive product-weighted sums, exact degree `0`/`1`/`2`
  evaluations, reduction to positive compositions when `a 0 = 0`, power-series power coefficients
  (`coeff_pow_powerSeries_eq_sum_weakCompositions`,
  `coeff_pow_powerSeries_eq_sum_posCompositionsOfLength`), and formal power series substitution
  (`coeff_subst_eq_sum_posCompositionsOfLength`, `coeff_subst_eq_sum_Icc`).
- **Triangular recurrence inversion (`posCompositionSignedSum`, `triangularRecurrenceClosedForm`)**:
  Over any ring `R`, the signed positive-composition sum inverts `Y = 1 + ∑_{k ≥ 1} y_k X^k` in
  `R⟦X⟧`, giving the exact `iff` characterization between `mk θ * Y = mk x`, unitriangular linear
  recurrences `θ n = x n - ∑_{i < n} θ i * y (n - i)`, and `triangularRecurrenceClosedForm x y n`.

## Main declarations

- `Combinatorics.posCompositions`, `Combinatorics.posCompositionsOfLength`,
  `Combinatorics.mem_posCompositions_iff`, `Combinatorics.mem_posCompositionsOfLength_iff`,
  `Combinatorics.compositionEquivPosCompositions`, `Combinatorics.length_le_sum_of_forall_pos`,
  `Combinatorics.length_le_of_mem_posCompositions`, `Combinatorics.posCompositions_eq_biUnion_cons`,
  `Combinatorics.posCompositions_eq_biUnion_concat`,
  `Combinatorics.sum_posCompositions_eq_sum_posCompositionsOfLength_of_le`,
  `Combinatorics.sum_posCompositions_eq_sum_posCompositionsOfLength`.
- `Combinatorics.weakCompositions`, `Combinatorics.mem_weakCompositions_iff`,
  `Combinatorics.weakCompositions_zero_left`, `Combinatorics.weakCompositions_zero_right`,
  `Combinatorics.weakCompositions_succ_left`, `Combinatorics.weakCompositions_one_right`,
  `Combinatorics.sum_weakCompositions_succ`, `Combinatorics.sum_weakCompositions_zero_right`,
  `Combinatorics.sum_weakCompositions_one_right`, `Combinatorics.sum_weakCompositions_two_right`,
  `Combinatorics.sum_weakCompositions_eq_sum_posCompositionsOfLength`.
- `Combinatorics.coeff_pow_powerSeries_eq_sum_weakCompositions`,
  `Combinatorics.coeff_pow_powerSeries_eq_sum_posCompositionsOfLength`,
  `Combinatorics.coeff_subst_eq_sum_posCompositionsOfLength`,
  `Combinatorics.coeff_subst_eq_sum_Icc`.
- `Combinatorics.posCompositionSignedSum`, `Combinatorics.triangularRecurrenceClosedForm`,
  `Combinatorics.invOfUnit_one_add_eq_mk_posCompositionSignedSum`,
  `Combinatorics.coeff_invOfUnit_eq_posCompositionSignedSum`,
  `Combinatorics.mk_mul_one_add_eq_iff_eq_triangularRecurrenceClosedForm`,
  `Combinatorics.forall_eq_triangularRecurrenceClosedForm_iff`,
  `Combinatorics.triangularRecurrenceClosedForm_rec`,
  `Combinatorics.eq_triangularRecurrenceClosedForm_of_rec`,
  `Combinatorics.triangularRecurrenceClosedForm_rec_Icc`,
  `Combinatorics.eq_triangularRecurrenceClosedForm_of_rec_Icc`.
- `Combinatorics.exists_weakComposition_and_triangularRecurrence_witness_int`: concrete
  non-vacuity and separation witness over `ℤ`.

## References

* Kalyan Chakraborty, Takao Komatsu, *Generalized hypergeometric Bernoulli numbers*,
  arXiv:2103.16124 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped Finset

namespace Combinatorics

/-! ### Positive integer compositions as `Finset (List ℕ)` -/

/-- The finite set of all positive integer compositions of `n`, represented as lists `K : List ℕ`
whose entries are all at least `1` and sum to `n`. -/
def posCompositions (n : ℕ) : Finset (List ℕ) :=
  (Finset.univ : Finset (Composition n)).map
    ⟨Composition.blocks, fun _ _ h ↦ Composition.ext h⟩

/-- Definitional unfolding of `Combinatorics.posCompositions`. -/
theorem posCompositions_def (n : ℕ) :
    posCompositions n =
      (Finset.univ : Finset (Composition n)).map
        ⟨Composition.blocks, fun _ _ h ↦ Composition.ext h⟩ :=
  rfl

/-- The finite set of all positive integer compositions of `n` having exact length `ℓ`. -/
def posCompositionsOfLength (ℓ n : ℕ) : Finset (List ℕ) :=
  (posCompositions n).filter fun K ↦ K.length = ℓ

/-- Definitional unfolding of `Combinatorics.posCompositionsOfLength`. -/
theorem posCompositionsOfLength_def (ℓ n : ℕ) :
    posCompositionsOfLength ℓ n = (posCompositions n).filter fun K ↦ K.length = ℓ :=
  rfl

/-- Membership characterization for `posCompositions n`: positive parts summing to `n`. -/
@[simp, grind =]
theorem mem_posCompositions_iff {n : ℕ} {K : List ℕ} :
    K ∈ posCompositions n ↔ (∀ k ∈ K, 1 ≤ k) ∧ K.sum = n := by
  simp only [posCompositions, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨c, h⟩ ↦ h ▸ ⟨fun _ hk ↦ c.one_le_blocks hk, c.blocks_sum⟩,
    fun ⟨hpos, hsum⟩ ↦ ⟨⟨K, fun hk ↦ hpos _ hk, hsum⟩, rfl⟩⟩

/-- Membership characterization for `posCompositionsOfLength ℓ n`: length `ℓ`, positive parts,
and sum `n`. -/
@[simp, grind =]
theorem mem_posCompositionsOfLength_iff {ℓ n : ℕ} {K : List ℕ} :
    K ∈ posCompositionsOfLength ℓ n ↔ K.length = ℓ ∧ (∀ k ∈ K, 1 ≤ k) ∧ K.sum = n := by
  simp only [posCompositionsOfLength, Finset.mem_filter, mem_posCompositions_iff]
  tauto

/-- Canonical bijection between `Composition n` and `{K : List ℕ // K ∈ posCompositions n}`
sending a composition to its underlying list of block sizes. -/
def compositionEquivPosCompositions (n : ℕ) :
    Composition n ≃ {K : List ℕ // K ∈ posCompositions n} where
  toFun c := ⟨c.blocks, mem_posCompositions_iff.mpr ⟨fun _ hk ↦ c.one_le_blocks hk, c.blocks_sum⟩⟩
  invFun K :=
    ⟨K.val, fun hk ↦ (mem_posCompositions_iff.mp K.property).1 _ hk,
      (mem_posCompositions_iff.mp K.property).2⟩
  left_inv _ := Composition.ext rfl
  right_inv _ := Subtype.ext rfl

@[simp]
theorem compositionEquivPosCompositions_apply (n : ℕ) (c : Composition n) :
    ((compositionEquivPosCompositions n c : {K : List ℕ // K ∈ posCompositions n}) : List ℕ) =
      c.blocks :=
  rfl

@[simp]
theorem compositionEquivPosCompositions_symm_apply_blocks (n : ℕ)
    (K : {K : List ℕ // K ∈ posCompositions n}) :
    ((compositionEquivPosCompositions n).symm K).blocks = K.val :=
  rfl

/-- The cardinality of `posCompositions n` is `2 ^ (n - 1)`. -/
theorem card_posCompositions (n : ℕ) : #(posCompositions n) = 2 ^ (n - 1) := by
  rw [posCompositions, Finset.card_map, Finset.card_univ, composition_card]

/-- Every list of positive natural numbers has length at most its sum. -/
theorem length_le_sum_of_forall_pos {K : List ℕ} (hK : ∀ k ∈ K, 1 ≤ k) : K.length ≤ K.sum :=
  List.length_le_sum_of_one_le K hK

/-- Every positive composition of `n` has length at most `n`. -/
theorem length_le_of_mem_posCompositions {n : ℕ} {K : List ℕ} (hK : K ∈ posCompositions n) :
    K.length ≤ n := by
  rcases mem_posCompositions_iff.mp hK with ⟨hpos, hsum⟩
  exact hsum ▸ length_le_sum_of_forall_pos hpos

/-- The unique positive composition of `0` is the empty list `[]`. -/
@[simp]
theorem posCompositions_zero : posCompositions 0 = {[]} := by
  ext K
  simp only [mem_posCompositions_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hpos, hsum⟩ ↦ ?_, fun h ↦ by simp [h]⟩
  have hlen := length_le_sum_of_forall_pos hpos
  rwa [hsum, Nat.le_zero, List.length_eq_zero_iff] at hlen

/-- Head (`cons`) decomposition of `posCompositions n` for `1 ≤ n`: every positive composition of
`n` decomposes uniquely as `k :: L` with `1 ≤ k ≤ n` and `L ∈ posCompositions (n - k)`. -/
theorem posCompositions_eq_biUnion_cons {n : ℕ} (hn : 1 ≤ n) :
    posCompositions n =
      (Finset.Icc 1 n).biUnion fun k ↦ (posCompositions (n - k)).image (List.cons k) := by
  ext K
  simp only [mem_posCompositions_iff, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨hpos, hsum⟩
    rcases K with _ | ⟨k, L⟩
    · simp at hsum; omega
    · simp only [List.sum_cons] at hsum
      have hk : 1 ≤ k := hpos k (by simp)
      exact ⟨k, ⟨hk, by omega⟩, L, ⟨fun j hj ↦ hpos j (by simp [hj]), by omega⟩, rfl⟩
  · rintro ⟨k, ⟨hk1, hkn⟩, L, ⟨hLpos, hLsum⟩, rfl⟩
    refine ⟨fun j hj ↦ ?_, by simp only [List.sum_cons, hLsum]; omega⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hk1
    · exact hLpos j hj

/-- Tail (`concat`) decomposition of `posCompositions n` for `1 ≤ n`: every positive composition of
`n` decomposes uniquely as `L.concat k` with `1 ≤ k ≤ n` and `L ∈ posCompositions (n - k)`. -/
theorem posCompositions_eq_biUnion_concat {n : ℕ} (hn : 1 ≤ n) :
    posCompositions n =
      (Finset.Icc 1 n).biUnion fun k ↦ (posCompositions (n - k)).image fun L ↦ L.concat k := by
  ext K
  simp only [mem_posCompositions_iff, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨hpos, hsum⟩
    rcases List.eq_nil_or_concat K with rfl | ⟨L, k, rfl⟩
    · simp at hsum; omega
    · simp only [List.concat_eq_append, List.sum_append, List.sum_cons, List.sum_nil,
        add_zero] at hsum
      have hk : 1 ≤ k := hpos k (by simp)
      exact ⟨k, ⟨hk, by omega⟩, L, ⟨fun j hj ↦ hpos j (by simp [hj]), by omega⟩, rfl⟩
  · rintro ⟨k, ⟨hk1, hkn⟩, L, ⟨hLpos, hLsum⟩, rfl⟩
    refine ⟨fun j hj ↦ ?_, by simp [List.concat_eq_append, hLsum]; omega⟩
    simp only [List.concat_eq_append, List.mem_append, List.mem_singleton] at hj
    exact hj.elim (hLpos j) (fun h ↦ h ▸ hk1)

/-- The unique positive composition of `1` is `[1]`. -/
theorem posCompositions_one : posCompositions 1 = {[1]} := by
  rw [posCompositions_eq_biUnion_cons le_rfl]
  simp

/-- The positive compositions of `2` are `[2]` and `[1, 1]`. -/
theorem posCompositions_two : posCompositions 2 = {[2], [1, 1]} := by
  rw [posCompositions_eq_biUnion_cons (by decide : 1 ≤ 2)]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.biUnion_insert, Finset.singleton_biUnion]
  simp only [Nat.reduceSub, posCompositions_one, posCompositions_zero, Finset.image_singleton]
  ext K; simp [or_comm]

/-- The positive compositions of `3` are `[3]`, `[2, 1]`, `[1, 2]`, and `[1, 1, 1]`. -/
theorem posCompositions_three : posCompositions 3 = {[3], [2, 1], [1, 2], [1, 1, 1]} := by
  rw [posCompositions_eq_biUnion_cons (by decide : 1 ≤ 3)]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc, Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion]
  simp only [Nat.reduceSub, posCompositions_two, posCompositions_one, posCompositions_zero,
    Finset.image_insert, Finset.image_singleton]
  ext K; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

/-- The length-`0` positive compositions of `n` are `{[]}` when `n = 0` and empty otherwise. -/
@[simp]
theorem posCompositionsOfLength_zero_left (n : ℕ) :
    posCompositionsOfLength 0 n = if n = 0 then {[]} else ∅ := by
  ext K
  split_ifs with hn
  · subst hn
    simp only [mem_posCompositionsOfLength_iff, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ by simp [h]⟩
  · simp only [mem_posCompositionsOfLength_iff, Finset.notMem_empty, iff_false]
    rintro ⟨hlen, _, hsum⟩
    rw [List.length_eq_zero_iff.mp hlen] at hsum
    exact hn hsum.symm

/-- The positive compositions of `n` of length `1` are `{[n]}` for `n ≥ 1` and empty for `n = 0`. -/
theorem posCompositionsOfLength_one_left (n : ℕ) :
    posCompositionsOfLength 1 n = if n = 0 then ∅ else {[n]} := by
  ext K
  split_ifs with hn
  · subst hn
    simp only [mem_posCompositionsOfLength_iff, Finset.notMem_empty, iff_false]
    rintro ⟨hlen, hpos, hsum⟩
    have := length_le_sum_of_forall_pos hpos
    omega
  · simp only [mem_posCompositionsOfLength_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hlen, _, hsum⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases List.length_eq_one_iff.mp hlen with ⟨a, rfl⟩
      simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
      rw [hsum]
    · subst h
      simp only [List.length_singleton, List.mem_singleton, forall_eq, List.sum_singleton, eq_self,
        true_and, and_true]
      omega

/-- The positive compositions of `0` of length `ℓ` are `{[]}` for `ℓ = 0` and empty otherwise. -/
theorem posCompositionsOfLength_zero_right (ℓ : ℕ) :
    posCompositionsOfLength ℓ 0 = if ℓ = 0 then {[]} else ∅ := by
  ext K
  split_ifs with hℓ
  · subst hℓ; simp
  · simp only [mem_posCompositionsOfLength_iff, Finset.notMem_empty, iff_false]
    rintro ⟨hlen, hpos, hsum⟩
    have := length_le_sum_of_forall_pos hpos
    omega

/-- There are no positive compositions of `n` of length strictly greater than `n`. -/
theorem posCompositionsOfLength_eq_empty_of_lt {ℓ n : ℕ} (h : n < ℓ) :
    posCompositionsOfLength ℓ n = ∅ := by
  ext K
  simp only [mem_posCompositionsOfLength_iff, Finset.notMem_empty, iff_false]
  rintro ⟨hlen, hpos, hsum⟩
  have := length_le_sum_of_forall_pos hpos
  omega

/-- Splitting a sum over `posCompositions n` (`1 ≤ n`) by the first part `k ∈ {1, ..., n}`. -/
theorem sum_posCompositions_cons {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 1 ≤ n)
    (f : List ℕ → M) :
    ∑ K ∈ posCompositions n, f K =
      ∑ k ∈ Finset.Icc 1 n, ∑ L ∈ posCompositions (n - k), f (k :: L) := by
  rw [posCompositions_eq_biUnion_cons hn, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun k _ ↦
      Finset.sum_image fun _ _ _ _ h ↦ (List.cons.inj h).2
  · intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun K h₁ h₂ ↦ ?_
    rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨_, _, h⟩
    exact hne (List.cons.inj h).1.symm

/-- Splitting a sum over `posCompositions n` (`1 ≤ n`) by the last part `k ∈ {1, ..., n}`. -/
theorem sum_posCompositions_concat {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 1 ≤ n)
    (f : List ℕ → M) :
    ∑ K ∈ posCompositions n, f K =
      ∑ k ∈ Finset.Icc 1 n, ∑ L ∈ posCompositions (n - k), f (L.concat k) := by
  rw [posCompositions_eq_biUnion_concat hn, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_image fun _ _ _ _ h ↦ ?_
    simp only [List.concat_eq_append] at h
    exact (List.append_cancel_right_eq _ _ _).mp h
  · intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun K h₁ h₂ ↦ ?_
    rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨_, _, h⟩
    simp only [List.concat_eq_append] at h
    have hlast := congrArg List.getLast? h
    simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
      Option.some.injEq] at hlast
    exact hne hlast.symm

/-- Length stratification of sums over `posCompositions n` up to any bound `N ≥ n`. -/
theorem sum_posCompositions_eq_sum_posCompositionsOfLength_of_le {M : Type*} [AddCommMonoid M]
    {n N : ℕ} (hnN : n ≤ N) (f : List ℕ → M) :
    ∑ K ∈ posCompositions n, f K =
      ∑ ℓ ∈ Finset.range (N + 1), ∑ K ∈ posCompositionsOfLength ℓ n, f K := by
  have hpart : posCompositions n =
      (Finset.range (N + 1)).biUnion fun ℓ ↦ posCompositionsOfLength ℓ n := by
    ext K
    simp only [Finset.mem_biUnion, Finset.mem_range, mem_posCompositionsOfLength_iff]
    refine ⟨fun hK ↦ ?_, fun ⟨_, _, _, hpos, hsum⟩ ↦ mem_posCompositions_iff.mpr ⟨hpos, hsum⟩⟩
    have hlen : K.length ≤ n := length_le_of_mem_posCompositions hK
    rcases mem_posCompositions_iff.mp hK with ⟨hpos, hsum⟩
    exact ⟨K.length, by omega, rfl, hpos, hsum⟩
  rw [hpart, Finset.sum_biUnion]
  intro ℓ₁ _ ℓ₂ _ hne
  refine Finset.disjoint_left.mpr fun K h₁ h₂ ↦ ?_
  rw [mem_posCompositionsOfLength_iff] at h₁ h₂
  exact hne (h₁.1.symm.trans h₂.1)

/-- Length stratification of sums over `posCompositions n` across `ℓ ∈ {0, ..., n}`. -/
theorem sum_posCompositions_eq_sum_posCompositionsOfLength {M : Type*} [AddCommMonoid M]
    (n : ℕ) (f : List ℕ → M) :
    ∑ K ∈ posCompositions n, f K =
      ∑ ℓ ∈ Finset.range (n + 1), ∑ K ∈ posCompositionsOfLength ℓ n, f K :=
  sum_posCompositions_eq_sum_posCompositionsOfLength_of_le le_rfl f

/-! ### Weak integer compositions and power series substitution -/

/-- The finite set of all weak integer compositions of `m` into `ℓ` nonnegative parts,
represented as lists `K : List ℕ` with `K.length = ℓ` and `K.sum = m`. -/
def weakCompositions : ℕ → ℕ → Finset (List ℕ)
  | 0, 0 => {[]}
  | 0, _ + 1 => ∅
  | ℓ + 1, m =>
    (Finset.range (m + 1)).biUnion fun k ↦ (weakCompositions ℓ (m - k)).image (List.cons k)

/-- Membership characterization for `weakCompositions ℓ m`: length `ℓ` and sum `m`. -/
@[simp, grind =]
theorem mem_weakCompositions_iff {ℓ m : ℕ} {K : List ℕ} :
    K ∈ weakCompositions ℓ m ↔ K.length = ℓ ∧ K.sum = m := by
  induction ℓ generalizing m K with
  | zero =>
    cases m with
    | zero =>
      simp only [weakCompositions, Finset.mem_singleton]
      exact ⟨fun h ↦ by simp [h], fun ⟨hlen, _⟩ ↦ List.length_eq_zero_iff.mp hlen⟩
    | succ m =>
      simp only [weakCompositions, Finset.notMem_empty, false_iff]
      rintro ⟨hlen, hsum⟩
      rw [List.length_eq_zero_iff.mp hlen] at hsum
      simp at hsum
  | succ ℓ ih =>
    simp only [weakCompositions, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, ih]
    constructor
    · rintro ⟨k, hk, L, ⟨hLlen, hLsum⟩, rfl⟩
      exact ⟨by simp [hLlen], by simp [hLsum]; omega⟩
    · rintro ⟨hlen, hsum⟩
      rcases K with _ | ⟨k, L⟩
      · simp at hlen
      · simp only [List.length_cons, Nat.succ.injEq, List.sum_cons] at hlen hsum
        exact ⟨k, by omega, L, ⟨hlen, by omega⟩, rfl⟩

/-- The length-`0` weak compositions of `m` are `{[]}` when `m = 0` and empty otherwise. -/
@[simp]
theorem weakCompositions_zero_left (m : ℕ) :
    weakCompositions 0 m = if m = 0 then {[]} else ∅ := by
  cases m <;> rfl

/-- The unique weak composition of `0` into `ℓ` parts is the all-zeros list `List.replicate ℓ 0`. -/
@[simp]
theorem weakCompositions_zero_right (ℓ : ℕ) :
    weakCompositions ℓ 0 = {List.replicate ℓ 0} := by
  ext K
  simp only [mem_weakCompositions_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hlen, hsum⟩ ↦ List.eq_replicate_iff.mpr ⟨hlen, fun k hk ↦ ?_⟩, fun h ↦ by simp [h]⟩
  have hle : k ≤ K.sum := List.le_sum_of_mem hk
  omega

/-- Recursive head-splitting formula for `weakCompositions (ℓ + 1) m`. -/
theorem weakCompositions_succ_left (ℓ m : ℕ) :
    weakCompositions (ℓ + 1) m =
      (Finset.range (m + 1)).biUnion fun k ↦ (weakCompositions ℓ (m - k)).image (List.cons k) :=
  rfl

/-- There is a unique weak composition of `m` of length `1`, namely `[m]`. -/
theorem weakCompositions_one_left (m : ℕ) : weakCompositions 1 m = {[m]} := by
  ext K
  simp only [mem_weakCompositions_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hlen, hsum⟩ ↦ ?_, fun h ↦ by simp [h]⟩
  rcases List.length_eq_one_iff.mp hlen with ⟨a, rfl⟩
  simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
  rw [hsum]

/-- The weak compositions of `1` into `ℓ` parts are the `ℓ` standard basis lists having a single
`1` at position `i < ℓ` and `0` elsewhere. -/
theorem weakCompositions_one_right (ℓ : ℕ) :
    weakCompositions ℓ 1 =
      (Finset.range ℓ).image fun i ↦ List.replicate i 0 ++ 1 :: List.replicate (ℓ - 1 - i) 0 := by
  ext K
  simp only [mem_weakCompositions_iff, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hlen, hsum⟩
    have h1mem : (1 : ℕ) ∈ K := by
      by_contra h1
      have hK0 : K = List.replicate K.length 0 := List.eq_replicate_iff.mpr ⟨rfl, fun k hk ↦ by
        have hle : k ≤ 1 := hsum ▸ List.le_sum_of_mem hk
        have hne : k ≠ 1 := fun heq ↦ h1 (heq ▸ hk)
        omega⟩
      rw [hK0] at hsum
      simp at hsum
    rcases List.append_of_mem h1mem with ⟨L₁, L₂, rfl⟩
    simp only [List.length_append, List.length_cons, List.sum_append, List.sum_cons] at hlen hsum
    have hL₁0 : L₁ = List.replicate L₁.length 0 :=
      List.eq_replicate_iff.mpr ⟨rfl, fun k hk ↦ by have := List.le_sum_of_mem hk; omega⟩
    have hL₂0 : L₂ = List.replicate L₂.length 0 :=
      List.eq_replicate_iff.mpr ⟨rfl, fun k hk ↦ by have := List.le_sum_of_mem hk; omega⟩
    refine ⟨L₁.length, by omega, ?_⟩
    have hlen₂ : ℓ - 1 - L₁.length = L₂.length := by omega
    rw [hlen₂, ← hL₁0, ← hL₂0]
  · rintro ⟨i, hi, rfl⟩
    simp only [List.length_append, List.length_replicate, List.length_cons, List.sum_append,
      List.sum_replicate, smul_eq_mul, mul_zero, List.sum_cons, zero_add, add_zero]
    exact ⟨by omega, trivial⟩

section WeakCompositionSums

section Semiring

variable {R : Type*} [Semiring R]

/-- Head-splitting recurrence for product-weighted sums over `weakCompositions (ℓ + 1) m`. -/
theorem sum_weakCompositions_succ (ℓ m : ℕ) (a : ℕ → R) :
    ∑ K ∈ weakCompositions (ℓ + 1) m, (K.map a).prod =
      ∑ k ∈ Finset.range (m + 1), a k * ∑ L ∈ weakCompositions ℓ (m - k), (L.map a).prod := by
  rw [weakCompositions_succ_left, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2), Finset.mul_sum]
    simp only [List.map_cons, List.prod_cons]
  · intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun K h₁ h₂ ↦ ?_
    rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨_, _, h⟩
    exact hne (List.cons.inj h).1.symm

/-- The product-weighted sum over `weakCompositions ℓ 0` equals `a 0 ^ ℓ`. -/
theorem sum_weakCompositions_zero_right (ℓ : ℕ) (a : ℕ → R) :
    ∑ K ∈ weakCompositions ℓ 0, (K.map a).prod = a 0 ^ ℓ := by
  rw [weakCompositions_zero_right, Finset.sum_singleton, List.map_replicate, List.prod_replicate]

/-- When `a 0 = 0`, summing `(K.map a).prod` over weak compositions of length `ℓ` and sum `m`
reduces to summing over positive compositions of length `ℓ` and sum `m`. -/
theorem sum_weakCompositions_eq_sum_posCompositionsOfLength {a : ℕ → R} (ha0 : a 0 = 0)
    (ℓ m : ℕ) :
    ∑ K ∈ weakCompositions ℓ m, (K.map a).prod =
      ∑ K ∈ posCompositionsOfLength ℓ m, (K.map a).prod := by
  symm
  refine Finset.sum_subset (fun K hK ↦ ?_) (fun K hKw hKp ↦ ?_)
  · rw [mem_posCompositionsOfLength_iff] at hK
    exact mem_weakCompositions_iff.mpr ⟨hK.1, hK.2.2⟩
  · rw [mem_weakCompositions_iff] at hKw
    rw [mem_posCompositionsOfLength_iff] at hKp
    have hnotpos : ¬ ∀ k ∈ K, 1 ≤ k := fun hpos ↦ hKp ⟨hKw.1, hpos, hKw.2⟩
    push Not at hnotpos
    rcases hnotpos with ⟨k, hk, hk0⟩
    have hk_eq : k = 0 := by omega
    refine List.prod_eq_zero ?_
    rw [← ha0, ← hk_eq]
    exact List.mem_map_of_mem hk

/-- The `n`-th coefficient of `g ^ ℓ` in `R⟦X⟧` equals the sum of coefficient products over
all weak compositions of `n` into `ℓ` parts. -/
theorem coeff_pow_powerSeries_eq_sum_weakCompositions (g : PowerSeries R) (ℓ n : ℕ) :
    PowerSeries.coeff n (g ^ ℓ) =
      ∑ K ∈ weakCompositions ℓ n, (K.map fun k ↦ PowerSeries.coeff k g).prod := by
  induction ℓ generalizing n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one, weakCompositions_zero_left]
    split_ifs <;> simp
  | succ ℓ ih =>
    rw [pow_succ', PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i g * PowerSeries.coeff j (g ^ ℓ)),
      sum_weakCompositions_succ]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [ih (n - k)]

/-- When `PowerSeries.constantCoeff g = 0`, the `n`-th coefficient of `g ^ ℓ` in `R⟦X⟧` equals the
sum of coefficient products over positive compositions of `n` of length `ℓ`. -/
theorem coeff_pow_powerSeries_eq_sum_posCompositionsOfLength {g : PowerSeries R}
    (hg : PowerSeries.constantCoeff g = 0) (ℓ n : ℕ) :
    PowerSeries.coeff n (g ^ ℓ) =
      ∑ K ∈ posCompositionsOfLength ℓ n, (K.map fun k ↦ PowerSeries.coeff k g).prod := by
  rw [coeff_pow_powerSeries_eq_sum_weakCompositions]
  exact sum_weakCompositions_eq_sum_posCompositionsOfLength
    (by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hg]) ℓ n

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The product-weighted sum over `weakCompositions ℓ 1` equals `ℓ * a 0 ^ (ℓ - 1) * a 1` for all
`ℓ : ℕ` (including `ℓ = 0`). -/
theorem sum_weakCompositions_one_right (ℓ : ℕ) (a : ℕ → R) :
    ∑ K ∈ weakCompositions ℓ 1, (K.map a).prod = (ℓ : R) * a 0 ^ (ℓ - 1) * a 1 := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [sum_weakCompositions_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, ih, sum_weakCompositions_zero_right,
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    cases ℓ with
    | zero => simp
    | succ ℓ => simp only [Nat.add_sub_cancel]; ring

/-- For `2 ≤ ℓ`, the product-weighted sum over `weakCompositions ℓ 2` equals
`ℓ * a 0 ^ (ℓ - 1) * a 2 + (ℓ.choose 2) * a 0 ^ (ℓ - 2) * a 1 ^ 2`. -/
theorem sum_weakCompositions_two_right {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : ℕ → R) :
    ∑ K ∈ weakCompositions ℓ 2, (K.map a).prod =
      (ℓ : R) * a 0 ^ (ℓ - 1) * a 2 + (ℓ.choose 2 : R) * a 0 ^ (ℓ - 2) * a 1 ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  clear hℓ
  induction k with
  | zero =>
    rw [zero_add, sum_weakCompositions_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.reduceSub, Nat.sub_self, weakCompositions_one_left,
      Finset.sum_singleton, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Nat.cast_ofNat, Nat.choose_self, Nat.cast_one, pow_zero, pow_one]
    ring
  | succ k ih =>
    have hsucc : k + 1 + 2 = (k + 2) + 1 := by omega
    rw [hsucc, sum_weakCompositions_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.reduceSub, Nat.sub_self, sum_weakCompositions_one_right,
      sum_weakCompositions_zero_right]
    rw [ih]
    have hsub1 : k + 2 - 1 = k + 1 := by omega
    have hsub2 : k + 2 - 2 = k := by omega
    have hsub3 : k + 2 + 1 - 1 = k + 2 := by omega
    have hsub4 : k + 2 + 1 - 2 = k + 1 := by omega
    have hch : ((k + 2 + 1).choose 2 : R) = ((k + 2).choose 2 : R) + (k + 2 : R) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, add_comm]
      simp
    rw [hsub1, hsub2, hsub3, hsub4, hch]
    push_cast
    ring

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Formal power series substitution coefficient formula: when `PowerSeries.constantCoeff g = 0`,
the `n`-th coefficient of `f.subst g` expands over positive compositions of `n` stratified by
length `ℓ ∈ {0, ..., n}`. -/
theorem coeff_subst_eq_sum_posCompositionsOfLength (f : PowerSeries R) {g : PowerSeries R}
    (hg : PowerSeries.constantCoeff g = 0) (n : ℕ) :
    PowerSeries.coeff n (f.subst g) =
      ∑ ℓ ∈ Finset.range (n + 1), PowerSeries.coeff ℓ f *
        ∑ K ∈ posCompositionsOfLength ℓ n, (K.map fun k ↦ PowerSeries.coeff k g).prod := by
  rw [PowerSeries.coeff_subst_eq_sum_range f hg n]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by
    rw [smul_eq_mul, coeff_pow_powerSeries_eq_sum_posCompositionsOfLength hg ℓ n]

/-- For `1 ≤ n` and `PowerSeries.constantCoeff g = 0`, the `ℓ = 0` term vanishes and the `n`-th
coefficient of `f.subst g` sums over lengths `ℓ ∈ Finset.Icc 1 n`. -/
theorem coeff_subst_eq_sum_Icc (f : PowerSeries R) {g : PowerSeries R}
    (hg : PowerSeries.constantCoeff g = 0) {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (f.subst g) =
      ∑ ℓ ∈ Finset.Icc 1 n, PowerSeries.coeff ℓ f *
        ∑ K ∈ posCompositionsOfLength ℓ n, (K.map fun k ↦ PowerSeries.coeff k g).prod := by
  rw [coeff_subst_eq_sum_posCompositionsOfLength f hg n, Finset.sum_range_eq_add_Ico _ (by omega),
    posCompositionsOfLength_zero_left, ite_eq_right (by omega), Finset.sum_empty, mul_zero,
    zero_add]
  rfl

end CommRing

end WeakCompositionSums

/-! ### Closed-form inversion of triangular linear recurrences and power series division -/

section TriangularRecurrence

section Ring

variable {R : Type*} [Ring R]

/-- The signed positive-composition sum `∑_{K ∈ posCompositions m} (-1)^{|K|} ∏_{k ∈ K} y k`,
which gives the `m`-th coefficient of the formal power series inverse of
`1 + ∑_{k ≥ 1} y k * X ^ k`. -/
def posCompositionSignedSum (y : ℕ → R) (m : ℕ) : R :=
  ∑ K ∈ posCompositions m, (-1 : R) ^ K.length * (K.map y).prod

/-- Definitional unfolding of `Combinatorics.posCompositionSignedSum`. -/
theorem posCompositionSignedSum_def (y : ℕ → R) (m : ℕ) :
    posCompositionSignedSum y m =
      ∑ K ∈ posCompositions m, (-1 : R) ^ K.length * (K.map y).prod :=
  rfl

@[simp]
theorem posCompositionSignedSum_zero (y : ℕ → R) : posCompositionSignedSum y 0 = 1 := by
  simp [posCompositionSignedSum]

@[simp]
theorem posCompositionSignedSum_one (y : ℕ → R) : posCompositionSignedSum y 1 = -y 1 := by
  simp [posCompositionSignedSum, posCompositions_one]

/-- Degree-`2` evaluation of `Combinatorics.posCompositionSignedSum`. -/
theorem posCompositionSignedSum_two (y : ℕ → R) :
    posCompositionSignedSum y 2 = -y 2 + y 1 ^ 2 := by
  rw [posCompositionSignedSum, posCompositions_two, Finset.sum_pair (by decide)]
  simp [sq]

/-- Head recurrence for `posCompositionSignedSum`: for `1 ≤ m`,
`posCompositionSignedSum y m = - ∑ k ∈ Finset.Icc 1 m, y k * posCompositionSignedSum y (m - k)`. -/
theorem posCompositionSignedSum_eq_neg_sum_Icc (y : ℕ → R) {m : ℕ} (hm : 1 ≤ m) :
    posCompositionSignedSum y m =
      -∑ k ∈ Finset.Icc 1 m, y k * posCompositionSignedSum y (m - k) := by
  rw [posCompositionSignedSum, sum_posCompositions_cons hm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [posCompositionSignedSum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ', neg_one_mul]
  rw [neg_mul, ← mul_assoc, (Commute.neg_one_left (y k)).pow_left L.length, mul_assoc]

/-- Tail recurrence for `posCompositionSignedSum`: for `1 ≤ m`,
`posCompositionSignedSum y m = - ∑ i ∈ Finset.range m, posCompositionSignedSum y i * y (m - i)`. -/
theorem posCompositionSignedSum_eq_neg_sum_range (y : ℕ → R) {m : ℕ} (hm : 1 ≤ m) :
    posCompositionSignedSum y m =
      -∑ i ∈ Finset.range m, posCompositionSignedSum y i * y (m - i) := by
  rw [posCompositionSignedSum, sum_posCompositions_concat hm]
  have hreidx :
      ∑ k ∈ Finset.Icc 1 m,
          ∑ L ∈ posCompositions (m - k), (-1 : R) ^ (L.concat k).length * ((L.concat k).map y).prod
        = ∑ i ∈ Finset.range m, -(posCompositionSignedSum y i * y (m - i)) := by
    refine Finset.sum_bij (fun k _ ↦ m - k)
      (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
      (fun _ hk₁ _ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun i hi ↦ ⟨m - i, Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hi; omega, by omega⟩,
        by rw [Finset.mem_range] at hi; omega⟩)
      (fun k hk ↦ ?_)
    rw [Finset.mem_Icc] at hk
    have hsub : m - (m - k) = k := by omega
    rw [hsub, posCompositionSignedSum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    simp only [List.concat_eq_append, List.length_append, List.length_singleton, List.map_append,
      List.map_singleton, List.prod_append, List.prod_singleton, pow_succ, mul_neg_one, neg_mul,
      mul_assoc]
  rw [hreidx, Finset.sum_neg_distrib]

private theorem coeff_mk_mul_mk (a b : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk a * PowerSeries.mk b) =
      ∑ i ∈ Finset.range (n + 1), a i * b (n - i) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (PowerSeries.mk a) * PowerSeries.coeff j (PowerSeries.mk b))]
  simp only [PowerSeries.coeff_mk]

private theorem coeff_mk_mul_one_add (θ y : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk θ * PowerSeries.mk fun k ↦ if k = 0 then (1 : R) else y k)
      = θ n + ∑ i ∈ Finset.range n, θ i * y (n - i) := by
  rw [coeff_mk_mul_mk, Finset.sum_range_succ, Nat.sub_self, ite_eq_left rfl, mul_one, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [ite_eq_right (by omega)]

private theorem coeff_one_add_mul_mk (y θ : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.mk fun k ↦ if k = 0 then (1 : R) else y k) * PowerSeries.mk θ)
      = θ n + ∑ k ∈ Finset.Icc 1 n, y k * θ (n - k) := by
  rw [coeff_mk_mul_mk]
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (n + 1)), ite_eq_left rfl, Nat.sub_zero,
      one_mul]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [ite_eq_right (by omega)]

/-- The formal power series `PowerSeries.mk (posCompositionSignedSum y)` is a left inverse to
`1 + ∑_{k ≥ 1} y k * X ^ k` in `R⟦X⟧`. -/
theorem mk_posCompositionSignedSum_mul_one_add (y : ℕ → R) :
    PowerSeries.mk (posCompositionSignedSum y) *
        PowerSeries.mk (fun n ↦ if n = 0 then (1 : R) else y n) = 1 := by
  ext n
  rw [coeff_mk_mul_one_add, PowerSeries.coeff_one]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [posCompositionSignedSum_eq_neg_sum_range y (Nat.succ_pos n), neg_add_cancel]

/-- The formal power series `PowerSeries.mk (posCompositionSignedSum y)` is a right inverse to
`1 + ∑_{k ≥ 1} y k * X ^ k` in `R⟦X⟧`. -/
theorem one_add_mul_mk_posCompositionSignedSum (y : ℕ → R) :
    PowerSeries.mk (fun n ↦ if n = 0 then (1 : R) else y n) *
        PowerSeries.mk (posCompositionSignedSum y) = 1 := by
  ext n
  rw [coeff_one_add_mul_mk, PowerSeries.coeff_one]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [posCompositionSignedSum_eq_neg_sum_Icc y (Nat.succ_pos n), neg_add_cancel]

/-- The formal power series inverse `PowerSeries.invOfUnit Y 1` of
`Y = 1 + ∑_{k ≥ 1} y k * X ^ k` has coefficients given by `posCompositionSignedSum y`. -/
theorem invOfUnit_one_add_eq_mk_posCompositionSignedSum (y : ℕ → R) :
    PowerSeries.invOfUnit (PowerSeries.mk fun n ↦ if n = 0 then (1 : R) else y n) 1 =
      PowerSeries.mk (posCompositionSignedSum y) := by
  let Y : PowerSeries R := PowerSeries.mk fun n ↦ if n = 0 then (1 : R) else y n
  have hY0 : PowerSeries.constantCoeff Y = (1 : Rˣ) := rfl
  calc
    PowerSeries.invOfUnit Y 1
      = (PowerSeries.mk (posCompositionSignedSum y) * Y) * PowerSeries.invOfUnit Y 1 := by
          rw [mk_posCompositionSignedSum_mul_one_add, one_mul]
    _ = PowerSeries.mk (posCompositionSignedSum y) := by
          rw [mul_assoc, PowerSeries.mul_invOfUnit Y 1 hY0, mul_one]

/-- Every formal power series `φ : PowerSeries R` with constant coefficient `1` has inverse
coefficients given by `posCompositionSignedSum (fun k ↦ PowerSeries.coeff k φ)`. -/
theorem coeff_invOfUnit_eq_posCompositionSignedSum {φ : PowerSeries R}
    (hφ : PowerSeries.constantCoeff φ = 1) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.invOfUnit φ 1) =
      posCompositionSignedSum (fun k ↦ PowerSeries.coeff k φ) n := by
  have hφ_eq : φ = PowerSeries.mk fun k ↦ if k = 0 then (1 : R) else PowerSeries.coeff k φ := by
    ext k
    rw [PowerSeries.coeff_mk]
    cases k with
    | zero => simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hφ
    | succ k => simp
  conv_lhs => rw [hφ_eq]
  rw [invOfUnit_one_add_eq_mk_posCompositionSignedSum, PowerSeries.coeff_mk]

/-- Closed-form solution of the unitriangular linear recurrence
`θ n = x n - ∑_{i < n} θ i * y (n - i)`, given by the discrete convolution of `x` with
`posCompositionSignedSum y`. -/
def triangularRecurrenceClosedForm (x y : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range (n + 1), x i * posCompositionSignedSum y (n - i)

/-- Definitional unfolding of `Combinatorics.triangularRecurrenceClosedForm`. -/
theorem triangularRecurrenceClosedForm_def (x y : ℕ → R) (n : ℕ) :
    triangularRecurrenceClosedForm x y n =
      ∑ i ∈ Finset.range (n + 1), x i * posCompositionSignedSum y (n - i) :=
  rfl

/-- Degree-`0` evaluation of `Combinatorics.triangularRecurrenceClosedForm`. -/
@[simp]
theorem triangularRecurrenceClosedForm_zero (x y : ℕ → R) :
    triangularRecurrenceClosedForm x y 0 = x 0 := by
  simp [triangularRecurrenceClosedForm]

/-- Degree-`1` evaluation of `Combinatorics.triangularRecurrenceClosedForm`. -/
theorem triangularRecurrenceClosedForm_one (x y : ℕ → R) :
    triangularRecurrenceClosedForm x y 1 = x 1 - x 0 * y 1 := by
  rw [triangularRecurrenceClosedForm, Finset.sum_range_succ, Finset.sum_range_one]
  simp [sub_eq_add_neg, add_comm]

/-- Degree-`2` evaluation of `Combinatorics.triangularRecurrenceClosedForm`. -/
theorem triangularRecurrenceClosedForm_two (x y : ℕ → R) :
    triangularRecurrenceClosedForm x y 2 = x 2 - x 1 * y 1 - x 0 * y 2 + x 0 * y 1 ^ 2 := by
  rw [triangularRecurrenceClosedForm, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.reduceSub, Nat.sub_self, posCompositionSignedSum_zero,
    posCompositionSignedSum_one, posCompositionSignedSum_two, mul_one, mul_neg, mul_add]
  abel

/-- The generating series of `triangularRecurrenceClosedForm x y` is the product of
`PowerSeries.mk x` with `PowerSeries.mk (posCompositionSignedSum y)`. -/
theorem mk_triangularRecurrenceClosedForm (x y : ℕ → R) :
    PowerSeries.mk (triangularRecurrenceClosedForm x y) =
      PowerSeries.mk x * PowerSeries.mk (posCompositionSignedSum y) := by
  ext n
  rw [PowerSeries.coeff_mk, coeff_mk_mul_mk, triangularRecurrenceClosedForm]

/-- Power-series division characterization of `triangularRecurrenceClosedForm`: letting
`Y = 1 + ∑_{k ≥ 1} y k * X ^ k`, a sequence `θ` satisfies `PowerSeries.mk θ * Y = PowerSeries.mk x`
if and only if `θ n = triangularRecurrenceClosedForm x y n` for every `n : ℕ`. -/
theorem mk_mul_one_add_eq_iff_eq_triangularRecurrenceClosedForm (x y θ : ℕ → R) :
    PowerSeries.mk θ * PowerSeries.mk (fun n ↦ if n = 0 then (1 : R) else y n) = PowerSeries.mk x ↔
      ∀ n, θ n = triangularRecurrenceClosedForm x y n := by
  let Y : PowerSeries R := PowerSeries.mk fun n ↦ if n = 0 then (1 : R) else y n
  constructor
  · intro h n
    have hθ : PowerSeries.mk θ = PowerSeries.mk (triangularRecurrenceClosedForm x y) := by
      calc
        PowerSeries.mk θ
          = PowerSeries.mk θ * (Y * PowerSeries.mk (posCompositionSignedSum y)) := by
              rw [one_add_mul_mk_posCompositionSignedSum, mul_one]
        _ = PowerSeries.mk x * PowerSeries.mk (posCompositionSignedSum y) := by
              rw [← mul_assoc, h]
        _ = PowerSeries.mk (triangularRecurrenceClosedForm x y) :=
              (mk_triangularRecurrenceClosedForm x y).symm
    simpa only [PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff n) hθ
  · intro h
    have hθ : PowerSeries.mk θ = PowerSeries.mk (triangularRecurrenceClosedForm x y) := by
      ext n
      simpa only [PowerSeries.coeff_mk] using h n
    rw [hθ, mk_triangularRecurrenceClosedForm, mul_assoc, mk_posCompositionSignedSum_mul_one_add,
      mul_one]

/-- Bidirectional characterization of the unitriangular linear recurrence: a sequence `θ` equals
`triangularRecurrenceClosedForm x y` pointwise if and only if
`θ n = x n - ∑ i ∈ Finset.range n, θ i * y (n - i)` for every `n : ℕ`. -/
theorem forall_eq_triangularRecurrenceClosedForm_iff (x y θ : ℕ → R) :
    (∀ n, θ n = triangularRecurrenceClosedForm x y n) ↔
      ∀ n, θ n = x n - ∑ i ∈ Finset.range n, θ i * y (n - i) := by
  rw [← mk_mul_one_add_eq_iff_eq_triangularRecurrenceClosedForm, PowerSeries.ext_iff]
  refine forall_congr' fun n ↦ ?_
  rw [coeff_mk_mul_one_add, PowerSeries.coeff_mk, eq_sub_iff_add_eq]

/-- `triangularRecurrenceClosedForm x y` satisfies the unitriangular linear recurrence
`θ n = x n - ∑ i ∈ Finset.range n, θ i * y (n - i)`. -/
theorem triangularRecurrenceClosedForm_rec (x y : ℕ → R) (n : ℕ) :
    triangularRecurrenceClosedForm x y n =
      x n - ∑ i ∈ Finset.range n, triangularRecurrenceClosedForm x y i * y (n - i) :=
  (forall_eq_triangularRecurrenceClosedForm_iff x y (triangularRecurrenceClosedForm x y)).mp
    (fun _ ↦ rfl) n

/-- Any solution of the unitriangular recurrence `θ n = x n - ∑_{i < n} θ i * y (n - i)` equals
`triangularRecurrenceClosedForm x y n`. -/
theorem eq_triangularRecurrenceClosedForm_of_rec {x y θ : ℕ → R}
    (hrec : ∀ n, θ n = x n - ∑ i ∈ Finset.range n, θ i * y (n - i)) (n : ℕ) :
    θ n = triangularRecurrenceClosedForm x y n :=
  (forall_eq_triangularRecurrenceClosedForm_iff x y θ).mpr hrec n

private theorem sum_range_mul_eq_sum_Icc (θ y : ℕ → R) (n : ℕ) :
    ∑ i ∈ Finset.range n, θ i * y (n - i) = ∑ k ∈ Finset.Icc 1 n, θ (n - k) * y k := by
  refine Finset.sum_bij (fun i _ ↦ n - i)
    (fun i hi ↦ Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hi; omega, by omega⟩)
    (fun _ hi₁ _ hi₂ h ↦ by rw [Finset.mem_range] at hi₁ hi₂; omega)
    (fun k hk ↦ ⟨n - k, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
      by rw [Finset.mem_Icc] at hk; omega⟩)
    (fun i hi ↦ by rw [Finset.mem_range] at hi; rw [show n - (n - i) = i by omega])

/-- `Finset.Icc 1 n` form of `triangularRecurrenceClosedForm_rec`:
`θ n = x n - ∑ k ∈ Finset.Icc 1 n, θ (n - k) * y k`. -/
theorem triangularRecurrenceClosedForm_rec_Icc (x y : ℕ → R) (n : ℕ) :
    triangularRecurrenceClosedForm x y n =
      x n - ∑ k ∈ Finset.Icc 1 n, triangularRecurrenceClosedForm x y (n - k) * y k := by
  rw [← sum_range_mul_eq_sum_Icc]
  exact triangularRecurrenceClosedForm_rec x y n

/-- Uniqueness for the `Finset.Icc 1 n` form of the unitriangular linear recurrence. -/
theorem eq_triangularRecurrenceClosedForm_of_rec_Icc {x y θ : ℕ → R}
    (hrec : ∀ n, θ n = x n - ∑ k ∈ Finset.Icc 1 n, θ (n - k) * y k) (n : ℕ) :
    θ n = triangularRecurrenceClosedForm x y n :=
  eq_triangularRecurrenceClosedForm_of_rec
    (fun m ↦ by rw [sum_range_mul_eq_sum_Icc]; exact hrec m) n

end Ring

section CommRing

variable {R : Type*} [CommRing R]

/-- Degree-`3` evaluation of `Combinatorics.posCompositionSignedSum` over a commutative ring. -/
theorem posCompositionSignedSum_three (y : ℕ → R) :
    posCompositionSignedSum y 3 = -y 3 + 2 * y 1 * y 2 - y 1 ^ 3 := by
  rw [posCompositionSignedSum, posCompositions_three]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  ring

end CommRing

end TriangularRecurrence

/-! ### Concrete witnesses over `ℤ` -/

/-- Non-vacuity and separation witness over the nontrivial commutative ring `ℤ`:
`[0, 2]` separates weak from positive compositions, `[1, 1]` lies in both, power-series
substitution of `X + 2 * X ^ 2` into `1 + X + X ^ 2` has quadratic coefficient `3`, and the
unitriangular recurrence with `x n = 2 ^ n` and `y _ = 1` evaluates to `(1, 1, 2)` at degrees
`0, 1, 2`. -/
theorem exists_weakComposition_and_triangularRecurrence_witness_int :
    Nontrivial ℤ ∧
      ([0, 2] ∈ weakCompositions 2 2 ∧ [0, 2] ∉ posCompositions 2) ∧
      ([1, 1] ∈ posCompositionsOfLength 2 2 ∧ [1, 1] ∈ weakCompositions 2 2) ∧
      PowerSeries.coeff 2
          ((1 + PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries ℤ).subst
            (PowerSeries.X + 2 * PowerSeries.X ^ 2 : PowerSeries ℤ)) = 3 ∧
      (triangularRecurrenceClosedForm (fun n : ℕ ↦ (2 : ℤ) ^ n) (fun _ ↦ (1 : ℤ)) 0 = 1 ∧
        triangularRecurrenceClosedForm (fun n : ℕ ↦ (2 : ℤ) ^ n) (fun _ ↦ (1 : ℤ)) 1 = 1 ∧
        triangularRecurrenceClosedForm (fun n : ℕ ↦ (2 : ℤ) ^ n) (fun _ ↦ (1 : ℤ)) 2 = 2) := by
  refine ⟨inferInstance, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, ?_, ?_⟩
  · let f : PowerSeries ℤ := 1 + PowerSeries.X + PowerSeries.X ^ 2
    let g : PowerSeries ℤ := PowerSeries.X + 2 * PowerSeries.X ^ 2
    have hg0 : PowerSeries.constantCoeff g = 0 := by simp [g]
    have hg1 : PowerSeries.coeff 1 g = 1 := by simp [g]
    have hg2 : PowerSeries.coeff 2 g = 2 := by simp [g, PowerSeries.coeff_X]
    have hf1 : PowerSeries.coeff 1 f = 1 := by simp [f]
    have hf2 : PowerSeries.coeff 2 f = 1 := by simp [f, PowerSeries.coeff_X]
    have hlen2 : posCompositionsOfLength 2 2 = {[1, 1]} := by
      ext K
      simp only [posCompositionsOfLength, posCompositions_two, Finset.mem_filter,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h, hlen⟩ ↦ h.elim (fun h ↦ by simp [h] at hlen) id, fun h ↦ by simp [h]⟩
    change PowerSeries.coeff 2 (f.subst g) = 3
    rw [coeff_subst_eq_sum_Icc f hg0 (by decide : 1 ≤ 2)]
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide), posCompositionsOfLength_one_left,
      ite_eq_right (by decide), hlen2, Finset.sum_singleton, Finset.sum_singleton]
    simp [hf1, hf2, hg1, hg2]
  · refine ⟨by simp, ?_, ?_⟩
    · rw [triangularRecurrenceClosedForm_one]; norm_num
    · rw [triangularRecurrenceClosedForm_two]; norm_num

end Combinatorics
