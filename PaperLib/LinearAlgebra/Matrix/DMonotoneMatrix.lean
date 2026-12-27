/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Order.Defs.LinearOrder

import Mathlib.Order.OrderDual

/-!
# $d$-Monotone Matrices

A square matrix $A$ indexed by a linearly ordered type $\iota$ with entries in a preordered type
$R$ is *$d$-monotone* if in every row $i$, entries strictly increase along columns up to the
diagonal ($j_1 < j_2 \le i \implies A_{i, j_1} < A_{i, j_2}$) and strictly decrease along columns
past the diagonal ($i \le j_1 < j_2 \implies A_{i, j_2} < A_{i, j_1}$).

## Main declarations

- `Matrix.IsDMonotone`, `Matrix.isDMonotone_def`, `Matrix.isDMonotone_iff`: predicate and
  definitional characterizations of $d$-monotonicity.
- `Matrix.isDMonotone_fin_iff`: consecutive-entry characterization on `Fin n`.
- `Matrix.IsDMonotone.lt_diag_of_ne`: strict dominance of the diagonal entry over all
  off-diagonal entries in the same row.
- `Matrix.IsDMonotone.col_of_isSymm`: column-wise strict monotonicity up to and past the diagonal
  for symmetric $d$-monotone matrices.

## References

* Enide Andrade, Geir Dahl, *Doubly stochastic matrices and modified Laplacian matrices of
  graphs*, Linear Algebra and its Applications 739 (2026), 43–67,
  DOI: 10.1016/j.laa.2026.03.016 (also arXiv:2509.18773v1, CC BY 4.0).
  Section 2, between Lemma 2.1 and Theorem 2.2, defines this diagonal-based row
  monotonicity and states its diagonal-maximum and symmetric-column consequences.
  The definitions here extend the finite scalar-matrix presentation to ordered types;
  they are not a formalization of the path-inverse result of Theorem 2.2.
-/

namespace Matrix

section IsDMonotone

/-- A square matrix `A` indexed by a linearly ordered type `ι` is *$d$-monotone* if in every row
`i`, entries strictly increase along columns up to the diagonal (`j₁ < j₂ ≤ i → A i j₁ < A i j₂`)
and strictly decrease along columns past the diagonal (`i ≤ j₁ < j₂ → A i j₂ < A i j₁`). -/
@[expose] public def IsDMonotone {ι R : Type*} [LinearOrder ι] [Preorder R]
    (A : Matrix ι ι R) : Prop :=
  (∀ i j₁ j₂ : ι, j₂ ≤ i → j₁ < j₂ → A i j₁ < A i j₂) ∧
    (∀ i j₁ j₂ : ι, i ≤ j₁ → j₁ < j₂ → A i j₂ < A i j₁)

/-- Definitional formula for `Matrix.IsDMonotone`. -/
public theorem isDMonotone_def {ι R : Type*} [LinearOrder ι] [Preorder R] (A : Matrix ι ι R) :
    A.IsDMonotone =
      ((∀ i j₁ j₂ : ι, j₂ ≤ i → j₁ < j₂ → A i j₁ < A i j₂) ∧
        (∀ i j₁ j₂ : ι, i ≤ j₁ → j₁ < j₂ → A i j₂ < A i j₁)) := rfl

/-- Characterization of `Matrix.IsDMonotone` in terms of row-wise strict monotonicity up to and
past the diagonal. -/
public theorem isDMonotone_iff {ι R : Type*} [LinearOrder ι] [Preorder R] {A : Matrix ι ι R} :
    A.IsDMonotone ↔
      (∀ i j₁ j₂ : ι, j₂ ≤ i → j₁ < j₂ → A i j₁ < A i j₂) ∧
        (∀ i j₁ j₂ : ι, i ≤ j₁ → j₁ < j₂ → A i j₂ < A i j₁) := Iff.rfl

private lemma fin_lt_of_consec {n : ℕ} {R : Type*} [Preorder R] (f : Fin n → R) (a b : ℕ)
    (hb : b < n) (hstep : ∀ k : Fin n, a ≤ (k : ℕ) → (hk : (k : ℕ) < b) →
      f k < f ⟨(k : ℕ) + 1, Nat.lt_of_le_of_lt hk hb⟩)
    {j₁ j₂ : Fin n} (haj₁ : a ≤ (j₁ : ℕ)) (hj₂b : (j₂ : ℕ) ≤ b) (hj₁₂ : j₁ < j₂) :
    f j₁ < f j₂ := by
  have hj₁_lt : (j₁ : ℕ) < (j₂ : ℕ) := Fin.lt_def.mp hj₁₂
  have hchain : ∀ m : ℕ, (hm : (j₁ : ℕ) + (m + 1) ≤ b) →
      f j₁ < f ⟨(j₁ : ℕ) + (m + 1), by omega⟩ := by
    intro m
    induction m with
    | zero => intro hm; exact hstep j₁ haj₁ (by omega)
    | succ m ih =>
      intro hm
      have hst := hstep ⟨(j₁ : ℕ) + (m + 1), by omega⟩ (by dsimp; omega) (by dsimp; omega)
      have heq : (⟨(j₁ : ℕ) + (m + 1) + 1, by omega⟩ : Fin n) =
          ⟨(j₁ : ℕ) + (m + 1 + 1), by omega⟩ := Fin.ext (Nat.add_assoc _ _ _)
      rw [heq] at hst
      exact (ih (by omega)).trans hst
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (j₂ : ℕ) = (j₁ : ℕ) + (d + 1) :=
    ⟨(j₂ : ℕ) - (j₁ : ℕ) - 1, by omega⟩
  rw [show j₂ = ⟨(j₁ : ℕ) + (d + 1), by omega⟩ from Fin.ext hd]
  exact hchain d (by omega)

/-- Consecutive-entry characterization of `Matrix.IsDMonotone` on `Fin n`: in each row `i`,
entries strictly increase step-by-step up to column `i` and strictly decrease step-by-step from
column `i` onward. -/
public theorem isDMonotone_fin_iff {n : ℕ} {R : Type*} [Preorder R]
    {A : Matrix (Fin n) (Fin n) R} :
    A.IsDMonotone ↔
      (∀ i j : Fin n, (hji : (j : ℕ) < (i : ℕ)) →
        A i j < A i ⟨(j : ℕ) + 1, Nat.lt_of_le_of_lt hji i.isLt⟩) ∧
      (∀ i j : Fin n, (i : ℕ) ≤ (j : ℕ) → (hj : (j : ℕ) + 1 < n) →
        A i ⟨(j : ℕ) + 1, hj⟩ < A i j) := by
  refine ⟨fun ⟨hl, hr⟩ ↦ ⟨fun i j hji ↦ hl i j _ (Fin.le_def.mpr hji)
    (Fin.lt_def.mpr (Nat.lt_succ_self _)),
    fun i j hij hj ↦ hr i j _ (Fin.le_def.mpr hij) (Fin.lt_def.mpr (Nat.lt_succ_self _))⟩, ?_⟩
  rintro ⟨hl, hr⟩
  refine ⟨fun i j₁ j₂ hj₂i hj₁₂ ↦ ?_, fun i j₁ j₂ hij₁ hj₁₂ ↦ ?_⟩
  · exact fin_lt_of_consec (A i) 0 (i : ℕ) i.isLt (fun k _ hk ↦ hl i k hk)
      (Nat.zero_le _) (Fin.le_def.mp hj₂i) hj₁₂
  · exact fin_lt_of_consec (f := fun k : Fin n ↦ OrderDual.toDual (A i k)) (i : ℕ) (j₂ : ℕ)
      j₂.isLt (fun k hik hk ↦ hr i k hik (Nat.lt_of_le_of_lt hk j₂.isLt))
      (Fin.le_def.mp hij₁) le_rfl hj₁₂

/-- In a $d$-monotone matrix, every off-diagonal entry in row `i` is strictly smaller than the
diagonal entry `A i i`. -/
public theorem IsDMonotone.lt_diag_of_ne {ι R : Type*} [LinearOrder ι] [Preorder R]
    {A : Matrix ι ι R} (hA : A.IsDMonotone) {i j : ι} (hji : j ≠ i) :
    A i j < A i i :=
  hji.lt_or_gt.elim (hA.1 i j i le_rfl) (hA.2 i i j le_rfl)

/-- If a $d$-monotone matrix `A` is symmetric, every column `j` strictly increases down to the
diagonal entry `A j j` and strictly decreases below `A j j`. -/
public theorem IsDMonotone.col_of_isSymm {ι R : Type*} [LinearOrder ι] [Preorder R]
    {A : Matrix ι ι R} (hA : A.IsDMonotone) (hsym : A.IsSymm) :
    (∀ j i₁ i₂ : ι, i₂ ≤ j → i₁ < i₂ → A i₁ j < A i₂ j) ∧
      (∀ j i₁ i₂ : ι, j ≤ i₁ → i₁ < i₂ → A i₂ j < A i₁ j) :=
  ⟨fun j i₁ i₂ hi₂ hi₁₂ ↦ by rw [hsym.apply j i₁, hsym.apply j i₂]; exact hA.1 j i₁ i₂ hi₂ hi₁₂,
   fun j i₁ i₂ hi₁ hi₁₂ ↦ by rw [hsym.apply j i₂, hsym.apply j i₁]; exact hA.2 j i₁ i₂ hi₁ hi₁₂⟩

end IsDMonotone

end Matrix
