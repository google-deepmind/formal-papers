/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Sym.Sym2
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.Combinatorics.Enumerative.PerfectMatching.Pairing

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FinCases

/-!
# Matrix Hafnians

This file defines the pair set `Matrix.matchingPairs` of a perfect matching, the unordered pair
weight `Matrix.hafnianPairWeight`, and the matrix hafnian `Matrix.hafnian` over arbitrary
commutative semirings using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Matrix.matchingPairs`: the `Finset (Sym2 α)` of unordered pairs `{a, ν a}` of a perfect
  matching `ν : TauCeti.PerfectMatching α`.
* `Matrix.hafnianPairWeight`: the entry of `W : Matrix α α R` evaluated at an unordered pair
  `e : Sym2 α` via `Quot.out e`.
* `Matrix.hafnian`: the hafnian of `W : Matrix α α R`, defined as the sum over all perfect
  matchings of `α` of the product of `Matrix.hafnianPairWeight W` over `Matrix.matchingPairs ν`.

## Main results

* `Matrix.matchingPairs_def`, `Matrix.mem_matchingPairs_iff`, `Matrix.card_matchingPairs`,
  `Matrix.not_isDiag_of_mem_matchingPairs`.
* `Matrix.hafnianPairWeight_def`, `Matrix.hafnianPairWeight_symm_apply`,
  `Matrix.hafnianPairWeight_smul`, `Matrix.hafnianPairWeight_nonneg`,
  `Matrix.hafnianPairWeight_le_hafnianPairWeight`, `Matrix.hafnianPairWeight_map`.
* `Matrix.hafnian_def`, `Matrix.hafnian_eq_sum_of_isSymm`, `Matrix.hafnian_isEmpty`,
  `Matrix.hafnian_of_odd_card`, `Matrix.hafnian_fin_two`, `Matrix.hafnian_smul`,
  `Matrix.hafnian_transpose`, `Matrix.hafnian_nonneg`, `Matrix.hafnian_mono`,
  `Matrix.hafnian_submatrix_equiv`, `Matrix.hafnian_reindex`, `Matrix.hafnian_congr`,
  `Matrix.hafnian_hadamard_transpose`, `Matrix.hafnian_eq_sum_fiber`,
  `Matrix.hafnian_allOnes_eq_doubleFactorial`, `Matrix.hafnian_fin_four`.

## References

* Yair Lavi, *The Maximum of $\operatorname{per}(I-A)$ in Odd Order*, arXiv:2608.08933 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Nat

namespace Matrix

/-! ### 1. Matching pairs -/

section MatchingPairs

variable {α β : Type*} [Fintype α] [DecidableEq α]

/-- The finite set of unordered pairs `{a, ν.val a}` formed by a perfect matching `ν`. -/
def matchingPairs (ν : TauCeti.PerfectMatching α) : Finset (Sym2 α) :=
  Finset.univ.image fun a ↦ s(a, ν.val a)

/-- Definitional expansion of `Matrix.matchingPairs`. -/
theorem matchingPairs_def (ν : TauCeti.PerfectMatching α) :
    matchingPairs ν = Finset.univ.image fun a ↦ s(a, ν.val a) := by
  rfl

/-- An unordered pair belongs to `Matrix.matchingPairs ν` iff it is of the form
`s(a, ν.val a)`. -/
@[simp]
theorem mem_matchingPairs_iff {ν : TauCeti.PerfectMatching α} {e : Sym2 α} :
    e ∈ matchingPairs ν ↔ ∃ a : α, s(a, ν.val a) = e := by
  simp [matchingPairs_def]

/-- The pair `s(a, b)` belongs to `Matrix.matchingPairs ν` iff `ν` maps `a` to `b`. -/
theorem mk_mem_matchingPairs_iff {ν : TauCeti.PerfectMatching α} {a b : α} :
    s(a, b) ∈ matchingPairs ν ↔ ν.val a = b := by
  rw [mem_matchingPairs_iff]
  constructor
  · rintro ⟨c, hc⟩
    rcases Sym2.eq_iff.mp hc with ⟨rfl, h⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact ν.apply_apply c
  · rintro rfl
    exact ⟨a, rfl⟩

/-- Every element and its partner under `ν` form a pair in `Matrix.matchingPairs ν`. -/
theorem mem_matchingPairs_self (ν : TauCeti.PerfectMatching α) (a : α) :
    s(a, ν.val a) ∈ matchingPairs ν :=
  mem_matchingPairs_iff.mpr ⟨a, rfl⟩

/-- No pair in `Matrix.matchingPairs ν` lies on the diagonal. -/
theorem not_isDiag_of_mem_matchingPairs {ν : TauCeti.PerfectMatching α} {e : Sym2 α}
    (he : e ∈ matchingPairs ν) : ¬e.IsDiag := by
  obtain ⟨a, rfl⟩ := mem_matchingPairs_iff.mp he
  rw [Sym2.mk_isDiag_iff]
  exact (ν.apply_ne a).symm

private theorem filter_pair_eq (ν : TauCeti.PerfectMatching α) (a : α) :
    Finset.univ.filter (fun x ↦ s(x, ν.val x) = s(a, ν.val a)) = {a, ν.val a} := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, ν.apply_apply a⟩

/-- Twice the number of pairs in `Matrix.matchingPairs ν` equals `Fintype.card α`. -/
theorem two_mul_card_matchingPairs (ν : TauCeti.PerfectMatching α) :
    2 * (matchingPairs ν).card = Fintype.card α := by
  have hsum : Fintype.card α =
      ∑ e ∈ matchingPairs ν, (Finset.univ.filter fun x ↦ s(x, ν.val x) = e).card := by
    rw [← Finset.card_univ, matchingPairs_def]
    exact Finset.card_eq_sum_card_image (fun x ↦ s(x, ν.val x)) Finset.univ
  have hconst : ∀ e ∈ matchingPairs ν,
      (Finset.univ.filter fun x ↦ s(x, ν.val x) = e).card = 2 := by
    intro e he
    obtain ⟨a, rfl⟩ := mem_matchingPairs_iff.mp he
    rw [filter_pair_eq, Finset.card_pair (ν.apply_ne a).symm]
  rw [hsum, Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]

/-- A perfect matching on `α` has `Fintype.card α / 2` pairs. -/
theorem card_matchingPairs (ν : TauCeti.PerfectMatching α) :
    (matchingPairs ν).card = Fintype.card α / 2 := by
  have h := two_mul_card_matchingPairs ν
  omega

/-- On an empty type, `Matrix.matchingPairs ν` is empty. -/
@[simp]
theorem matchingPairs_isEmpty [IsEmpty α] (ν : TauCeti.PerfectMatching α) :
    matchingPairs ν = ∅ := by
  ext e
  simp

/-- Transporting a perfect matching along an equivalence maps its matching pairs along
`Sym2.map e`. -/
theorem matchingPairs_congr [Fintype β] [DecidableEq β] (e : α ≃ β)
    (ν : TauCeti.PerfectMatching α) :
    matchingPairs (TauCeti.PerfectMatching.congr e ν) =
      (matchingPairs ν).image (Sym2.map e) := by
  ext p
  induction p using Sym2.ind with
  | _ x y =>
    simp only [mk_mem_matchingPairs_iff, Finset.mem_image]
    constructor
    · intro h
      refine ⟨s(e.symm x, e.symm y), ?_, ?_⟩
      · rw [mk_mem_matchingPairs_iff]
        have hc := TauCeti.PerfectMatching.congr_val_apply e ν x
        rw [h] at hc
        exact (e.symm_apply_eq.mpr hc).symm
      · simp
    · rintro ⟨q, hq, hqp⟩
      obtain ⟨a, rfl⟩ := mem_matchingPairs_iff.mp hq
      rw [Sym2.map_mk, ← TauCeti.PerfectMatching.congr_val_apply_apply e ν a] at hqp
      rcases Sym2.eq_iff.mp hqp with ⟨rfl, rfl⟩ | ⟨h₁, h₂⟩
      · rfl
      · rw [← h₂, ← h₁]
        exact (TauCeti.PerfectMatching.congr e ν).apply_apply _

end MatchingPairs

/-! ### 2. Pair weights -/

section PairWeight

variable {α β R S : Type*}

/-- The matrix entry `W` evaluated at the ordered representative `Quot.out e` of an unordered
pair `e : Sym2 α`. -/
noncomputable def hafnianPairWeight (W : Matrix α α R) (e : Sym2 α) : R :=
  let p := Quot.out e
  W p.1 p.2

/-- Definitional expansion of `Matrix.hafnianPairWeight`. -/
theorem hafnianPairWeight_def (W : Matrix α α R) (e : Sym2 α) :
    hafnianPairWeight W e = W (Quot.out e).1 (Quot.out e).2 := by
  rfl

/-- For a symmetric matrix `W`, `Matrix.hafnianPairWeight W s(a, b)` equals `W a b`. -/
theorem hafnianPairWeight_symm_apply {W : Matrix α α R} (hW : W.IsSymm) (a b : α) :
    hafnianPairWeight W s(a, b) = W a b := by
  rw [hafnianPairWeight_def]
  have hrel : Sym2.Rel α (Quot.out s(a, b)) (a, b) := Sym2.exact (Quot.out_eq s(a, b))
  rcases Sym2.rel_iff'.mp hrel with h | h
  · rw [h]
  · rw [h, Prod.swap]
    exact hW.apply a b

/-- For a symmetric matrix `W`, `Matrix.hafnianPairWeight W` agrees with `Sym2.lift` of `W`. -/
theorem hafnianPairWeight_eq_sym2Lift {W : Matrix α α R} (hW : W.IsSymm) (e : Sym2 α) :
    hafnianPairWeight W e = Sym2.lift ⟨W, fun a b ↦ (hW.apply a b).symm⟩ e := by
  induction e using Sym2.ind with
  | _ a b => simp [hafnianPairWeight_symm_apply hW]

/-- Scalar multiplication commutes with `Matrix.hafnianPairWeight`. -/
@[simp]
theorem hafnianPairWeight_smul [SMul S R] (c : S) (W : Matrix α α R) (e : Sym2 α) :
    hafnianPairWeight (c • W) e = c • hafnianPairWeight W e := by
  rfl

/-- The pair weight of the zero matrix vanishes. -/
@[simp]
theorem hafnianPairWeight_zero [Zero R] (e : Sym2 α) :
    hafnianPairWeight (0 : Matrix α α R) e = 0 := by
  rfl

/-- The pair weight of a matrix with nonnegative entries is nonnegative. -/
theorem hafnianPairWeight_nonneg [Zero R] [LE R] {W : Matrix α α R}
    (hW : ∀ i j, 0 ≤ W i j) (e : Sym2 α) :
    0 ≤ hafnianPairWeight W e := by
  rw [hafnianPairWeight_def]
  exact hW _ _

/-- Entrywise inequality of matrices implies inequality of pair weights. -/
theorem hafnianPairWeight_le_hafnianPairWeight [LE R] {W₁ W₂ : Matrix α α R}
    (h12 : ∀ i j, W₁ i j ≤ W₂ i j) (e : Sym2 α) :
    hafnianPairWeight W₁ e ≤ hafnianPairWeight W₂ e := by
  rw [hafnianPairWeight_def, hafnianPairWeight_def]
  exact h12 _ _

/-- Entrywise mapping of a matrix commutes with `Matrix.hafnianPairWeight`. -/
@[simp]
theorem hafnianPairWeight_map (W : Matrix α α R) (f : R → S) (e : Sym2 α) :
    hafnianPairWeight (W.map f) e = f (hafnianPairWeight W e) := by
  rfl

/-- For a symmetric matrix `W`, the pair weight of a principal submatrix `W.submatrix f f` at
`e` equals the pair weight of `W` at `e.map f`. -/
theorem hafnianPairWeight_submatrix_symm {W : Matrix α α R} (hW : W.IsSymm) (f : β → α)
    (e : Sym2 β) :
    hafnianPairWeight (W.submatrix f f) e = hafnianPairWeight W (e.map f) := by
  induction e using Sym2.ind with
  | _ a b =>
    simp [Sym2.map_mk, hafnianPairWeight_symm_apply hW,
      hafnianPairWeight_symm_apply (hW.submatrix f)]

/-- Transposing a symmetric matrix leaves `Matrix.hafnianPairWeight` unchanged. -/
theorem hafnianPairWeight_transpose {W : Matrix α α R} (hW : W.IsSymm) (e : Sym2 α) :
    hafnianPairWeight Wᵀ e = hafnianPairWeight W e := by
  rw [hafnianPairWeight_def, hafnianPairWeight_def, transpose_apply, hW.apply]

end PairWeight

/-! ### 3. Matrix hafnian and fundamental properties -/

section Hafnian

variable {α β R S : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]

/-- The **hafnian** of a square matrix `W : Matrix α α R`, defined as the sum over all perfect
matchings of `α` of the product of pair weights `Matrix.hafnianPairWeight W` over the matching
pairs. -/
noncomputable def hafnian (W : Matrix α α R) : R :=
  ∑ ν : TauCeti.PerfectMatching α, ∏ e ∈ matchingPairs ν, hafnianPairWeight W e

/-- Definitional expansion of `Matrix.hafnian`. -/
theorem hafnian_def (W : Matrix α α R) :
    W.hafnian = ∑ ν : TauCeti.PerfectMatching α,
      ∏ e ∈ matchingPairs ν, hafnianPairWeight W e := by
  rfl

/-- For a symmetric matrix `W`, `Matrix.hafnian` can be evaluated directly via `Sym2.lift` on
unordered pairs `s(a, ν.val a)`. -/
theorem hafnian_eq_sum_of_isSymm {W : Matrix α α R} (hW : W.IsSymm) :
    W.hafnian = ∑ ν : TauCeti.PerfectMatching α,
      ∏ e ∈ matchingPairs ν, Sym2.lift ⟨W, fun a b ↦ (hW.apply a b).symm⟩ e := by
  rw [hafnian_def]
  exact Finset.sum_congr rfl fun ν _ ↦
    Finset.prod_congr rfl fun e _ ↦ hafnianPairWeight_eq_sym2Lift hW e

/-- The hafnian of a matrix indexed by an empty type is `1`. -/
@[simp]
theorem hafnian_isEmpty [IsEmpty α] (W : Matrix α α R) : W.hafnian = 1 := by
  let ν₀ : TauCeti.PerfectMatching α :=
    TauCeti.PerfectMatching.mk 1 (fun a ↦ isEmptyElim a) (fun a ↦ isEmptyElim a)
  have huniq : ∀ ν : TauCeti.PerfectMatching α, ν = ν₀ :=
    fun ν ↦ Subtype.ext (Equiv.ext fun a ↦ isEmptyElim a)
  rw [hafnian_def, Finset.sum_eq_single ν₀ (fun ν _ hne ↦ (hne (huniq ν)).elim)
    (fun h ↦ (h (Finset.mem_univ ν₀)).elim)]
  simp

/-- The hafnian of a matrix of order zero is `1`. -/
theorem hafnian_eq_one_of_card_eq_zero (W : Matrix α α R) (h : Fintype.card α = 0) :
    W.hafnian = 1 := by
  have : IsEmpty α := Fintype.card_eq_zero_iff.mp h
  exact W.hafnian_isEmpty

/-- The hafnian of any odd-order matrix vanishes, as there are no perfect matchings. -/
theorem hafnian_of_odd_card (hodd : ¬Even (Fintype.card α)) (W : Matrix α α R) :
    W.hafnian = 0 := by
  have : IsEmpty (TauCeti.PerfectMatching α) :=
    TauCeti.isEmpty_perfectMatching_of_not_even hodd
  rw [hafnian_def, Fintype.sum_empty]

/-- The hafnian of a `1 × 1` (or `Unique`-indexed) matrix is `0`. -/
@[simp]
theorem hafnian_unique [Unique α] (W : Matrix α α R) : W.hafnian = 0 :=
  hafnian_of_odd_card (by simp) W

/-- Two matrices agreeing on all off-diagonal entries have the same hafnian. -/
theorem hafnian_eq_of_offDiag_eq {W₁ W₂ : Matrix α α R}
    (h : ∀ i j, i ≠ j → W₁ i j = W₂ i j) : W₁.hafnian = W₂.hafnian := by
  rw [hafnian_def, hafnian_def]
  refine Finset.sum_congr rfl fun ν _ ↦ Finset.prod_congr rfl fun e he ↦ ?_
  have hne : (Quot.out e).1 ≠ (Quot.out e).2 := by
    intro heq
    apply not_isDiag_of_mem_matchingPairs he
    rw [← Sym2.mk_fst_out_snd_out e, Sym2.mk_isDiag_iff]
    exact heq
  rw [hafnianPairWeight_def, hafnianPairWeight_def, h _ _ hne]

/-- The hafnian of any diagonal matrix on a nonempty index type is `0`. -/
@[simp]
theorem hafnian_diagonal [Nonempty α] (d : α → R) : (diagonal d).hafnian = 0 := by
  rw [hafnian_def]
  refine Finset.sum_eq_zero fun ν _ ↦ ?_
  obtain ⟨a⟩ := ‹Nonempty α›
  refine Finset.prod_eq_zero (mem_matchingPairs_self ν a) ?_
  have hne : (Quot.out s(a, ν.val a)).1 ≠ (Quot.out s(a, ν.val a)).2 := by
    intro heq
    apply not_isDiag_of_mem_matchingPairs (mem_matchingPairs_self ν a)
    rw [← Sym2.mk_fst_out_snd_out s(a, ν.val a), Sym2.mk_isDiag_iff]
    exact heq
  rw [hafnianPairWeight_def, diagonal_apply_ne _ hne]

/-- The hafnian of the zero matrix on a nonempty index type is `0`. -/
@[simp]
theorem hafnian_zero [Nonempty α] : (0 : Matrix α α R).hafnian = 0 := by
  have h := hafnian_diagonal (fun _ : α ↦ (0 : R))
  simpa using h

/-- The hafnian of the identity matrix on a nonempty index type is `0`. -/
@[simp]
theorem hafnian_one [Nonempty α] : (1 : Matrix α α R).hafnian = 0 := by
  rw [← diagonal_one]
  exact hafnian_diagonal _

/-- The hafnian of a symmetric `2 × 2` matrix `W` is `W 0 1`. -/
theorem hafnian_fin_two (W : Matrix (Fin 2) (Fin 2) R) (hW : W.IsSymm) :
    W.hafnian = W 0 1 := by
  let ν₀ : TauCeti.PerfectMatching (Fin 2) :=
    TauCeti.PerfectMatching.mk (Equiv.swap 0 1)
      (fun a ↦ by fin_cases a <;> decide)
      (fun a ↦ by fin_cases a <;> decide)
  have huniq : ∀ ν : TauCeti.PerfectMatching (Fin 2), ν = ν₀ := by
    intro ν
    apply Subtype.ext
    apply Equiv.ext
    intro i
    rw [TauCeti.PerfectMatching.val_mk]
    fin_cases i
    · have h0 := ν.apply_ne 0
      change ν.val 0 ≠ 0 at h0
      have hval : ν.val 0 = 1 := by omega
      exact hval
    · have h1 := ν.apply_ne 1
      change ν.val 1 ≠ 1 at h1
      have hval : ν.val 1 = 0 := by omega
      exact hval
  have hpairs : matchingPairs ν₀ = {s(0, 1)} := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [mk_mem_matchingPairs_iff, Finset.mem_singleton]
      fin_cases x <;> fin_cases y <;> simp [ν₀, Sym2.eq_swap]
  rw [hafnian_def, Finset.sum_eq_single ν₀ (fun ν _ hne ↦ (hne (huniq ν)).elim)
    (fun h ↦ (h (Finset.mem_univ ν₀)).elim), hpairs, Finset.prod_singleton]
  exact hafnianPairWeight_symm_apply hW 0 1

/-- Scaling a matrix by `c` multiplies its hafnian by `c ^ (Fintype.card α / 2)`. -/
@[simp]
theorem hafnian_smul (c : R) (W : Matrix α α R) :
    (c • W).hafnian = c ^ (Fintype.card α / 2) * W.hafnian := by
  rw [hafnian_def, hafnian_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  simp only [hafnianPairWeight_smul, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const]
  rw [card_matchingPairs ν]

/-- Transposing a symmetric matrix preserves its hafnian. -/
theorem hafnian_transpose {W : Matrix α α R} (hW : W.IsSymm) : Wᵀ.hafnian = W.hafnian := by
  rw [hW.eq]

/-- A ring homomorphism commutes with `Matrix.hafnian`. -/
theorem hafnian_map [CommSemiring S] (W : Matrix α α R) (f : R →+* S) :
    (W.map f).hafnian = f W.hafnian := by
  rw [hafnian_def, hafnian_def, map_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [map_prod]
  exact Finset.prod_congr rfl fun e _ ↦ hafnianPairWeight_map W f e

/-- The hafnian of a matrix with nonnegative entries in an ordered semiring is nonnegative. -/
theorem hafnian_nonneg [PartialOrder R] [IsOrderedRing R] {W : Matrix α α R}
    (hW : ∀ i j, 0 ≤ W i j) : 0 ≤ W.hafnian := by
  rw [hafnian_def]
  exact Finset.sum_nonneg fun ν _ ↦
    Finset.prod_nonneg fun e _ ↦ hafnianPairWeight_nonneg hW e

/-- The hafnian is entrywise monotone on matrices with nonnegative entries. -/
theorem hafnian_mono [PartialOrder R] [IsOrderedRing R] {W₁ W₂ : Matrix α α R}
    (h1 : ∀ i j, 0 ≤ W₁ i j) (h12 : ∀ i j, W₁ i j ≤ W₂ i j) :
    W₁.hafnian ≤ W₂.hafnian := by
  rw [hafnian_def, hafnian_def]
  exact Finset.sum_le_sum fun ν _ ↦ Finset.prod_le_prod₀
    (fun e _ ↦ hafnianPairWeight_nonneg h1 e)
    (fun e _ ↦ hafnianPairWeight_le_hafnianPairWeight h12 e)

/-- Relabeling rows and columns of a symmetric matrix by the same equivalence `e : β ≃ α`
preserves its hafnian. -/
theorem hafnian_submatrix_equiv [Fintype β] [DecidableEq β] {W : Matrix α α R}
    (e : β ≃ α) (hW : W.IsSymm) : (W.submatrix e e).hafnian = W.hafnian := by
  rw [hafnian_def, hafnian_def]
  refine Fintype.sum_equiv (TauCeti.PerfectMatching.congr e) _ _ fun ν ↦ ?_
  rw [matchingPairs_congr e ν, Finset.prod_image]
  · refine Finset.prod_congr rfl fun p _ ↦ ?_
    exact hafnianPairWeight_submatrix_symm hW e p
  · intro p _ q _ hpq
    exact Sym2.map.injective e.injective hpq

/-- Reindexing a symmetric matrix along an equivalence `e : α ≃ β` preserves its hafnian. -/
theorem hafnian_reindex [Fintype β] [DecidableEq β] {W : Matrix α α R}
    (e : α ≃ β) (hW : W.IsSymm) : (W.reindex e e).hafnian = W.hafnian := by
  rw [reindex_apply]
  exact hafnian_submatrix_equiv e.symm hW

/-- Congruence of hafnians under an equivalence `e : α ≃ β` relating symmetric matrices. -/
theorem hafnian_congr [Fintype β] [DecidableEq β] {W₁ : Matrix α α R} {W₂ : Matrix β β R}
    (e : α ≃ β) (hW₂ : W₂.IsSymm) (h : ∀ i j, W₁ i j = W₂ (e i) (e j)) :
    W₁.hafnian = W₂.hafnian := by
  have hsub : W₁ = W₂.submatrix e e := ext h
  rw [hsub]
  exact hafnian_submatrix_equiv e hW₂

/-- The hafnian of a symmetric matrix indexed by a type equivalent to `Fin 2` equals
`W (e 0) (e 1)`. -/
theorem hafnian_of_equiv_fin_two {W : Matrix α α R} (e : Fin 2 ≃ α) (hW : W.IsSymm) :
    W.hafnian = W (e 0) (e 1) := by
  rw [← hafnian_submatrix_equiv e hW]
  exact hafnian_fin_two (W.submatrix e e) (hW.submatrix e)

/-- For any square matrix `M` and perfect matching `ν`, the product of pair weights of `M ⊙ Mᵀ`
over `Matrix.matchingPairs ν` equals the product `∏ x, M x (ν.val x)`. -/
theorem prod_hafnianPairWeight_hadamard_transpose (M : Matrix α α R)
    (ν : TauCeti.PerfectMatching α) :
    (∏ e ∈ matchingPairs ν, hafnianPairWeight (M ⊙ Mᵀ) e) = ∏ x : α, M x (ν.val x) := by
  have hsymm : (M ⊙ Mᵀ).IsSymm := by
    apply IsSymm.ext
    intro i j
    simp [mul_comm]
  have hmaps : ∀ x ∈ (Finset.univ : Finset α), s(x, ν.val x) ∈ matchingPairs ν :=
    fun x _ ↦ mem_matchingPairs_self ν x
  rw [← Finset.prod_fiberwise_of_maps_to hmaps fun x ↦ M x (ν.val x)]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  obtain ⟨a, rfl⟩ := mem_matchingPairs_iff.mp he
  rw [filter_pair_eq, Finset.prod_pair (ν.apply_ne a).symm, ν.apply_apply,
    hafnianPairWeight_symm_apply hsymm a (ν.val a), hadamard_apply, transpose_apply]

/-- **Hafnian of `M ⊙ Mᵀ`**: `(M ⊙ Mᵀ).hafnian` equals the sum over all perfect matchings `ν`
of `∏ x, M x (ν.val x)`. -/
theorem hafnian_hadamard_transpose (M : Matrix α α R) :
    (M ⊙ Mᵀ).hafnian = ∑ ν : TauCeti.PerfectMatching α, ∏ x : α, M x (ν.val x) := by
  rw [hafnian_def]
  exact Finset.sum_congr rfl fun ν _ ↦ prod_hafnianPairWeight_hadamard_transpose M ν

private theorem matchingPairs_extend {a b : α} (hab : a ≠ b)
    (E : TauCeti.PerfectMatching {x : α // x ≠ a ∧ x ≠ b}) :
    matchingPairs (TauCeti.PerfectMatching.extend hab E) =
      insert s(a, b) ((matchingPairs E).image (Sym2.map Subtype.val)) := by
  ext e
  rw [Finset.mem_insert, Finset.mem_image, mem_matchingPairs_iff]
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : x ≠ a ∧ x ≠ b
    · right
      refine ⟨s(⟨x, hx⟩, E.val ⟨x, hx⟩), mem_matchingPairs_self E ⟨x, hx⟩, ?_⟩
      rw [Sym2.map_mk, TauCeti.PerfectMatching.extend_apply_of_mem hab E hx]
    · rcases not_and_or.mp hx with hx' | hx'
      · left
        rw [not_ne_iff.mp hx', TauCeti.PerfectMatching.extend_apply_left]
      · left
        rw [not_ne_iff.mp hx', TauCeti.PerfectMatching.extend_apply_right, Sym2.eq_swap]
  · rintro (rfl | ⟨q, hq, rfl⟩)
    · refine ⟨a, ?_⟩
      rw [TauCeti.PerfectMatching.extend_apply_left]
    · obtain ⟨y, rfl⟩ := mem_matchingPairs_iff.mp hq
      refine ⟨y.val, ?_⟩
      rw [Sym2.map_mk, TauCeti.PerfectMatching.extend_apply_of_mem hab E y.property]

private theorem pair_not_mem_image_matchingPairs {a b : α}
    (E : TauCeti.PerfectMatching {x : α // x ≠ a ∧ x ≠ b}) :
    s(a, b) ∉ (matchingPairs E).image (Sym2.map Subtype.val) := by
  intro hmem
  rw [Finset.mem_image] at hmem
  obtain ⟨q, _, hq⟩ := hmem
  have ha : a ∈ Sym2.map (Subtype.val : {x : α // x ≠ a ∧ x ≠ b} → α) q := by
    rw [hq]
    exact Sym2.mem_mk_left a b
  rw [Sym2.mem_map] at ha
  obtain ⟨y, _, hy⟩ := ha
  exact y.property.1 hy

/-- **Laplace-type fiber expansion of the hafnian**: fixing any index `a : α` and summing over
all possible partners `b ≠ a` gives
`W.hafnian = ∑ b, W a b * (W.submatrix Subtype.val Subtype.val).hafnian`. -/
theorem hafnian_eq_sum_fiber {W : Matrix α α R} (hW : W.IsSymm) (a : α) :
    W.hafnian = ∑ b : {b : α // b ≠ a},
      W a b.val *
        (W.submatrix (Subtype.val : {x : α // x ≠ a ∧ x ≠ b.val} → α) Subtype.val).hafnian := by
  let e₁ : (Σ b : {b : α // b ≠ a}, {ν : TauCeti.PerfectMatching α // ν.val a = b.val}) ≃
      TauCeti.PerfectMatching α :=
    { toFun := fun x ↦ x.2.val
      invFun := fun ν ↦ ⟨⟨ν.val a, ν.apply_ne a⟩, ⟨ν, rfl⟩⟩
      left_inv := fun ⟨⟨b, hb⟩, ⟨ν, hν⟩⟩ ↦ by dsimp at hν; subst b; rfl
      right_inv := fun _ ↦ rfl }
  let e₂ : (Σ b : {b : α // b ≠ a}, TauCeti.PerfectMatching {x : α // x ≠ a ∧ x ≠ b.val}) ≃
      (Σ b : {b : α // b ≠ a}, {ν : TauCeti.PerfectMatching α // ν.val a = b.val}) :=
    Equiv.sigmaCongrRight fun b ↦ (TauCeti.PerfectMatching.fiberEquiv b.property.symm).symm
  let e := e₂.trans e₁
  rw [hafnian_def, ← Fintype.sum_equiv e _ (fun ν ↦ ∏ p ∈ matchingPairs ν, hafnianPairWeight W p)
    (fun _ ↦ rfl), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hafnian_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun E _ ↦ ?_
  have he : e ⟨b, E⟩ = TauCeti.PerfectMatching.extend b.property.symm E := by
    dsimp [e, e₁, e₂]
    exact TauCeti.PerfectMatching.fiberEquiv_symm_apply b.property.symm E
  rw [he, matchingPairs_extend b.property.symm E,
    Finset.prod_insert (pair_not_mem_image_matchingPairs E),
    Finset.prod_image (fun p _ q _ hpq ↦ Sym2.map.injective Subtype.val_injective hpq),
    hafnianPairWeight_symm_apply hW a b.val]
  congr 1
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  exact (hafnianPairWeight_submatrix_symm hW Subtype.val q).symm

/-- The hafnian of the all-ones matrix on a type of cardinality `2 * m` equals `(2 * m - 1)‼`. -/
theorem hafnian_allOnes_eq_doubleFactorial_of_card {m : ℕ}
    (hcard : Fintype.card α = 2 * m) :
    (Matrix.of (fun _ _ : α ↦ (1 : R))).hafnian = ((2 * m - 1)‼ : R) := by
  rw [hafnian_def]
  have hterm : ∀ ν : TauCeti.PerfectMatching α,
      (∏ e ∈ matchingPairs ν, hafnianPairWeight (Matrix.of (fun _ _ : α ↦ (1 : R))) e) = 1 :=
    fun ν ↦ Finset.prod_eq_one fun e _ ↦ by rw [hafnianPairWeight_def]; rfl
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    TauCeti.card_perfectMatching α hcard]

/-- The hafnian of the `2m × 2m` all-ones matrix equals `(2 * m - 1)‼`. -/
theorem hafnian_allOnes_eq_doubleFactorial (m : ℕ) :
    (Matrix.of (fun _ _ : Fin (2 * m) ↦ (1 : R))).hafnian = ((2 * m - 1)‼ : R) :=
  hafnian_allOnes_eq_doubleFactorial_of_card (Fintype.card_fin (2 * m))

/-- Explicit expansion of the hafnian of a symmetric `4 × 4` matrix:
`W.hafnian = W 0 1 * W 2 3 + W 0 2 * W 1 3 + W 0 3 * W 1 2`. -/
theorem hafnian_fin_four {W : Matrix (Fin 4) (Fin 4) R} (hW : W.IsSymm) :
    W.hafnian = W 0 1 * W 2 3 + W 0 2 * W 1 3 + W 0 3 * W 1 2 := by
  rw [hafnian_eq_sum_fiber hW 0]
  let e₃ : Fin 3 ≃ {b : Fin 4 // b ≠ 0} :=
    { toFun := ![⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
      invFun := fun b ↦ b.val.pred b.property
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨b, hb⟩ ↦ by fin_cases b <;> first | exact (hb rfl).elim | rfl }
  rw [← Fintype.sum_equiv e₃ _ (fun b ↦
    W 0 b.val * (W.submatrix (Subtype.val : {x : Fin 4 // x ≠ 0 ∧ x ≠ b.val} → Fin 4)
      Subtype.val).hafnian) (fun _ ↦ rfl), Fin.sum_univ_three]
  let e₁ : Fin 2 ≃ {x : Fin 4 // x ≠ 0 ∧ x ≠ (1 : Fin 4)} :=
    { toFun := ![⟨2, by decide⟩, ⟨3, by decide⟩]
      invFun := fun x ↦ if x.val = 2 then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨x, hx0, hx1⟩ ↦ by
        fin_cases x <;> first | exact (hx0 rfl).elim | exact (hx1 rfl).elim | rfl }
  let e₂ : Fin 2 ≃ {x : Fin 4 // x ≠ 0 ∧ x ≠ (2 : Fin 4)} :=
    { toFun := ![⟨1, by decide⟩, ⟨3, by decide⟩]
      invFun := fun x ↦ if x.val = 1 then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨x, hx0, hx2⟩ ↦ by
        fin_cases x <;> first | exact (hx0 rfl).elim | exact (hx2 rfl).elim | rfl }
  let e₀₃ : Fin 2 ≃ {x : Fin 4 // x ≠ 0 ∧ x ≠ (3 : Fin 4)} :=
    { toFun := ![⟨1, by decide⟩, ⟨2, by decide⟩]
      invFun := fun x ↦ if x.val = 1 then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨x, hx0, hx3⟩ ↦ by
        fin_cases x <;> first | exact (hx0 rfl).elim | exact (hx3 rfl).elim | rfl }
  have he0 : e₃ 0 = ⟨1, by decide⟩ := rfl
  have he1 : e₃ 1 = ⟨2, by decide⟩ := rfl
  have he2 : e₃ 2 = ⟨3, by decide⟩ := rfl
  have h1 : (W.submatrix (Subtype.val : {x : Fin 4 // x ≠ 0 ∧ x ≠ (1 : Fin 4)} → Fin 4)
      Subtype.val).hafnian = W 2 3 :=
    hafnian_of_equiv_fin_two e₁ (hW.submatrix _)
  have h2 : (W.submatrix (Subtype.val : {x : Fin 4 // x ≠ 0 ∧ x ≠ (2 : Fin 4)} → Fin 4)
      Subtype.val).hafnian = W 1 3 :=
    hafnian_of_equiv_fin_two e₂ (hW.submatrix _)
  have h3 : (W.submatrix (Subtype.val : {x : Fin 4 // x ≠ 0 ∧ x ≠ (3 : Fin 4)} → Fin 4)
      Subtype.val).hafnian = W 1 2 :=
    hafnian_of_equiv_fin_two e₀₃ (hW.submatrix _)
  rw [he0, he1, he2]
  dsimp only
  rw [h1, h2, h3]

/-! ### 4. Concrete witnesses -/

/-- Concrete `Fin 4` symmetric integer matrix witness demonstrating `Matrix.hafnian_fin_four`
and diagonal independence: `1 * 6 + 2 * 5 + 3 * 4 = 28`. -/
theorem hafnian_fin_four_witness :
    (Matrix.of ![![(9 : ℤ), 1, 2, 3], ![1, 9, 4, 5], ![2, 4, 9, 6], ![3, 5, 6, 9]]).hafnian =
      28 := by
  have hsymm :
      (Matrix.of ![![(9 : ℤ), 1, 2, 3], ![1, 9, 4, 5], ![2, 4, 9, 6], ![3, 5, 6, 9]]).IsSymm := by
    apply IsSymm.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hafnian_fin_four hsymm]
  norm_num

/-- Concrete `Fin 3` odd-order zero witness demonstrating `Matrix.hafnian_of_odd_card`. -/
theorem hafnian_fin_three_witness :
    (Matrix.of ![![(1 : ℕ), 2, 3], ![2, 1, 4], ![3, 4, 1]]).hafnian = 0 :=
  hafnian_of_odd_card (by decide) _

end Hafnian

end Matrix
