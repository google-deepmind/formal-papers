/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Explicit Real Hadamard Matrices of Order `12 * 2^m`

Constructs an explicit `12 × 12` Paley-type Hadamard matrix `H12`, the `2^m × 2^m` Walsh–Hadamard
matrices `walsh m`, and their Kronecker product `hadamardMat m` of order `12 * 2^m`, proving
`±1` entry bounds and row/column orthogonality.

## References

* Neophytos Charalambides, Mert Pilanci, Alfred O. Hero III, *Approximate Matrix Multiplication
  through Joint Leverage Score Sampling*, arXiv:2610.29466 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped BigOperators

namespace NormedSpace

namespace JohnsonSzankowski

/-- Integer entries of the `12 × 12` Paley-type Hadamard matrix. -/
def h12Z (i j : Fin 12) : ℤ :=
  if i.val = 0 ∨ j.val = 0 then 1
  else if i.val = j.val then -1
  else
    let d := (i.val - 1 + 11 - (j.val - 1)) % 11
    if d = 1 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 9 then 1 else -1

theorem h12Z_pm (i j : Fin 12) : h12Z i j = 1 ∨ h12Z i j = -1 := by
  revert i j
  decide

theorem h12Z_row_ortho (i j : Fin 12) :
    ∑ k : Fin 12, h12Z i k * h12Z j k = if i = j then 12 else 0 := by
  revert i j
  decide

theorem h12Z_col_ortho (i j : Fin 12) :
    ∑ k : Fin 12, h12Z k i * h12Z k j = if i = j then 12 else 0 := by
  revert i j
  decide

/-- Real `12 × 12` Hadamard matrix. -/
def h12 (i j : Fin 12) : ℝ := (h12Z i j : ℝ)

theorem abs_h12 (i j : Fin 12) : |h12 i j| = 1 := by
  rcases h12Z_pm i j with h | h <;> simp [h12, h]

theorem h12_row_ortho (i j : Fin 12) :
    ∑ k : Fin 12, h12 i k * h12 j k = if i = j then 12 else 0 := by
  have h := congrArg (Int.cast (R := ℝ)) (h12Z_row_ortho i j)
  push_cast at h
  simpa [h12] using h

theorem h12_col_ortho (i j : Fin 12) :
    ∑ k : Fin 12, h12 k i * h12 k j = if i = j then 12 else 0 := by
  have h := congrArg (Int.cast (R := ℝ)) (h12Z_col_ortho i j)
  push_cast at h
  simpa [h12] using h

/-- Product equivalence `Fin 2 × Fin (2 ^ m) ≃ Fin (2 ^ (m + 1))` for Walsh–Hadamard indexing. -/
def pow2Equiv (m : ℕ) : Fin 2 × Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) :=
  finProdFinEquiv.trans (Fin.castOrderIso (by ring)).toEquiv

/-- Real `2^m × 2^m` Walsh–Hadamard matrix. -/
def walsh : ∀ m : ℕ, Fin (2 ^ m) → Fin (2 ^ m) → ℝ
  | 0, _, _ => 1
  | m + 1, i, j =>
      let pi := (pow2Equiv m).symm i
      let pj := (pow2Equiv m).symm j
      (if pi.1 = 1 ∧ pj.1 = 1 then (-1 : ℝ) else 1) * walsh m pi.2 pj.2

theorem abs_walsh : ∀ (m : ℕ) (i j : Fin (2 ^ m)), |walsh m i j| = 1
  | 0, _, _ => by simp [walsh]
  | m + 1, i, j => by
      simp only [walsh, abs_mul, abs_walsh m, mul_one]
      split_ifs <;> norm_num

theorem walsh_symm : ∀ (m : ℕ) (i j : Fin (2 ^ m)), walsh m i j = walsh m j i
  | 0, _, _ => rfl
  | m + 1, i, j => by
      simp only [walsh, walsh_symm m]
      congr 1
      by_cases h1 : ((pow2Equiv m).symm i).1 = 1 <;>
        by_cases h2 : ((pow2Equiv m).symm j).1 = 1 <;> simp [h1, h2]

/-- Orthogonality of a product indexed by an equivalence. The Walsh recursion uses
the two-point sign matrix as the first factor; the final Hadamard construction uses
the same identity for the factors or their transposes. -/
private theorem reindexedProduct_ortho {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] (e : ι × κ ≃ τ)
    (A : ι → ι → ℝ) (B : κ → κ → ℝ) {a b : ℝ}
    (hA : ∀ i j, (∑ k, A i k * A j k) = if i = j then a else 0)
    (hB : ∀ i j, (∑ k, B i k * B j k) = if i = j then b else 0) (i j : τ) :
    (∑ k, (A (e.symm i).1 (e.symm k).1 * B (e.symm i).2 (e.symm k).2) *
      (A (e.symm j).1 (e.symm k).1 * B (e.symm j).2 (e.symm k).2)) =
      if i = j then a * b else 0 := by
  let u := e.symm i
  let v := e.symm j
  let entry (i k : τ) := A (e.symm i).1 (e.symm k).1 * B (e.symm i).2 (e.symm k).2
  change (∑ k, entry i k * entry j k) = _
  have hsum : (∑ k, entry i k * entry j k) =
      (∑ k, A u.1 k * A v.1 k) * (∑ k, B u.2 k * B v.2 k) := by
    rw [← Fintype.sum_equiv e (fun p ↦ entry i (e p) * entry j (e p))
      (fun k ↦ entry i k * entry j k) (fun _ ↦ rfl), Fintype.sum_prod_type]
    simp only [entry, Equiv.symm_apply_apply, u, v]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k₂ _ ↦ by ring
  rw [hsum, hA, hB]
  have hij : i = j ↔ u.1 = v.1 ∧ u.2 = v.2 := by
    rw [← e.symm.apply_eq_iff_eq]
    exact Prod.ext_iff
  by_cases h₁ : u.1 = v.1 <;> by_cases h₂ : u.2 = v.2 <;> simp [hij, h₁, h₂]

theorem walsh_row_ortho : ∀ (m : ℕ) (i j : Fin (2 ^ m)),
    ∑ k : Fin (2 ^ m), walsh m i k * walsh m j k = if i = j then (2 ^ m : ℝ) else 0
  | 0, i, j => by
      have hi : i = ⟨0, by norm_num⟩ := Fin.ext (by omega)
      have hj : j = ⟨0, by norm_num⟩ := Fin.ext (by omega)
      subst hi; subst hj
      simp [walsh]
  | m + 1, i, j => by
      let sign (i j : Fin 2) : ℝ := if i = 1 ∧ j = 1 then -1 else 1
      have hsign (i j : Fin 2) :
          (∑ k : Fin 2, sign i k * sign j k) = if i = j then 2 else 0 := by
        have cases₂ (p : Fin 2) : p = 1 ∨ p = 0 := by
          by_cases h : p = 1
          · exact Or.inl h
          · exact Or.inr (Fin.ext (by omega))
        rcases cases₂ i with rfl | rfl <;> rcases cases₂ j with rfl | rfl <;>
          norm_num [sign, Fin.sum_univ_two]
      simpa only [walsh, sign, pow_succ (2 : ℝ) m, mul_comm (2 : ℝ) (2 ^ m)] using
        reindexedProduct_ortho (pow2Equiv m) sign (walsh m) hsign (walsh_row_ortho m) i j

theorem walsh_col_ortho (m : ℕ) (i j : Fin (2 ^ m)) :
    ∑ k : Fin (2 ^ m), walsh m k i * walsh m k j = if i = j then (2 ^ m : ℝ) else 0 := by
  simpa only [walsh_symm m] using walsh_row_ortho m i j

/-- Explicit `(12 * 2^m) × (12 * 2^m)` real Hadamard matrix. -/
def hadamardMat (m : ℕ) (i j : Fin (12 * 2 ^ m)) : ℝ :=
  let pi := finProdFinEquiv.symm i
  let pj := finProdFinEquiv.symm j
  h12 pi.1 pj.1 * walsh m pi.2 pj.2

theorem abs_hadamardMat (m : ℕ) (i j : Fin (12 * 2 ^ m)) : |hadamardMat m i j| = 1 := by
  simp [hadamardMat, abs_mul, abs_h12, abs_walsh]

theorem hadamardMat_row_ortho (m : ℕ) (i j : Fin (12 * 2 ^ m)) :
    ∑ k : Fin (12 * 2 ^ m), hadamardMat m i k * hadamardMat m j k =
      if i = j then (12 * 2 ^ m : ℝ) else 0 :=
  reindexedProduct_ortho finProdFinEquiv h12 (walsh m) h12_row_ortho (walsh_row_ortho m) i j

theorem hadamardMat_col_ortho (m : ℕ) (i j : Fin (12 * 2 ^ m)) :
    ∑ k : Fin (12 * 2 ^ m), hadamardMat m k i * hadamardMat m k j =
      if i = j then (12 * 2 ^ m : ℝ) else 0 :=
  reindexedProduct_ortho finProdFinEquiv (fun i k ↦ h12 k i) (fun i k ↦ walsh m k i)
    h12_col_ortho (walsh_col_ortho m) i j

@[simp] theorem hadamardMat_sq (m : ℕ) (i j : Fin (12 * 2 ^ m)) :
    hadamardMat m i j ^ 2 = 1 := by
  rw [← sq_abs, abs_hadamardMat, one_pow]

end JohnsonSzankowski

end NormedSpace
