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

theorem walsh_row_ortho : ∀ (m : ℕ) (i j : Fin (2 ^ m)),
    ∑ k : Fin (2 ^ m), walsh m i k * walsh m j k = if i = j then (2 ^ m : ℝ) else 0
  | 0, i, j => by
      have hi : i = ⟨0, by norm_num⟩ := Fin.ext (by omega)
      have hj : j = ⟨0, by norm_num⟩ := Fin.ext (by omega)
      subst hi; subst hj
      simp [walsh]
  | m + 1, i, j => by
      let pi := (pow2Equiv m).symm i
      let pj := (pow2Equiv m).symm j
      have hsum :
          ∑ k : Fin (2 ^ (m + 1)), walsh (m + 1) i k * walsh (m + 1) j k =
            (∑ bk : Fin 2,
              (if pi.1 = 1 ∧ bk = 1 then (-1 : ℝ) else 1) *
                (if pj.1 = 1 ∧ bk = 1 then (-1 : ℝ) else 1)) *
              (∑ k' : Fin (2 ^ m), walsh m pi.2 k' * walsh m pj.2 k') := by
        rw [← Fintype.sum_equiv (pow2Equiv m)
          (fun p ↦ walsh (m + 1) i (pow2Equiv m p) * walsh (m + 1) j (pow2Equiv m p))
          (fun k ↦ walsh (m + 1) i k * walsh (m + 1) j k) (fun _ ↦ rfl)]
        rw [Fintype.sum_prod_type]
        simp only [walsh, Equiv.symm_apply_apply, pi, pj]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun bk _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ ↦ by ring
      rw [hsum, walsh_row_ortho m pi.2 pj.2]
      have h2 : ∑ bk : Fin 2,
          (if pi.1 = 1 ∧ bk = 1 then (-1 : ℝ) else 1) *
            (if pj.1 = 1 ∧ bk = 1 then (-1 : ℝ) else 1) =
          if pi.1 = pj.1 then (2 : ℝ) else 0 := by
        by_cases h1 : pi.1 = 1 <;> by_cases h2 : pj.1 = 1
        · rw [Fin.sum_univ_two]
          simp [h1, h2]
          norm_num
        · have h20 : pj.1 = 0 := Fin.ext (by omega)
          rw [Fin.sum_univ_two]
          simp [h1, h20]
        · have h10 : pi.1 = 0 := Fin.ext (by omega)
          rw [Fin.sum_univ_two]
          simp [h10, h2]
        · have h10 : pi.1 = 0 := Fin.ext (by omega)
          have h20 : pj.1 = 0 := Fin.ext (by omega)
          rw [Fin.sum_univ_two]
          simp [h10, h20]
          norm_num
      rw [show (∑ bk : Fin 2,
          (if pi.1 = 1 ∧ bk = 1 then (-1 : ℝ) else 1) *
            (if pj.1 = 1 ∧ bk = 1 then (-1 : ℝ) else 1)) =
          if pi.1 = pj.1 then (2 : ℝ) else 0 from h2]
      have hij : i = j ↔ pi.1 = pj.1 ∧ pi.2 = pj.2 := by
        rw [← (pow2Equiv m).symm.apply_eq_iff_eq]
        exact Prod.ext_iff
      by_cases hb : pi.1 = pj.1 <;> by_cases hk : pi.2 = pj.2
      · have heq : i = j := hij.mpr ⟨hb, hk⟩
        simp [hb, hk, heq, pow_succ, mul_comm]
      · have hne : i ≠ j := fun h ↦ hk (hij.mp h).2
        simp [hb, hk, hne]
      · have hne : i ≠ j := fun h ↦ hb (hij.mp h).1
        simp [hb, hk, hne]
      · have hne : i ≠ j := fun h ↦ hb (hij.mp h).1
        simp [hb, hk, hne]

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
      if i = j then (12 * 2 ^ m : ℝ) else 0 := by
  let pi := finProdFinEquiv.symm i
  let pj := finProdFinEquiv.symm j
  have hsum :
      ∑ k : Fin (12 * 2 ^ m), hadamardMat m i k * hadamardMat m j k =
        (∑ k1 : Fin 12, h12 pi.1 k1 * h12 pj.1 k1) *
          (∑ k2 : Fin (2 ^ m), walsh m pi.2 k2 * walsh m pj.2 k2) := by
    rw [← Fintype.sum_equiv finProdFinEquiv
      (fun p ↦ hadamardMat m i (finProdFinEquiv p) * hadamardMat m j (finProdFinEquiv p))
      (fun k ↦ hadamardMat m i k * hadamardMat m j k) (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    simp only [hadamardMat, Equiv.symm_apply_apply, pi, pj]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k1 _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k2 _ ↦ by ring
  rw [hsum, h12_row_ortho pi.1 pj.1, walsh_row_ortho m pi.2 pj.2]
  have hij : i = j ↔ pi.1 = pj.1 ∧ pi.2 = pj.2 := by
    rw [← finProdFinEquiv.symm.apply_eq_iff_eq]
    exact Prod.ext_iff
  by_cases h1 : pi.1 = pj.1 <;> by_cases h2 : pi.2 = pj.2
  · have heq : i = j := hij.mpr ⟨h1, h2⟩
    simp [h1, h2, heq]
  · have hne : i ≠ j := fun h ↦ h2 (hij.mp h).2
    simp [h1, h2, hne]
  · have hne : i ≠ j := fun h ↦ h1 (hij.mp h).1
    simp [h1, h2, hne]
  · have hne : i ≠ j := fun h ↦ h1 (hij.mp h).1
    simp [h1, h2, hne]

theorem hadamardMat_col_ortho (m : ℕ) (i j : Fin (12 * 2 ^ m)) :
    ∑ k : Fin (12 * 2 ^ m), hadamardMat m k i * hadamardMat m k j =
      if i = j then (12 * 2 ^ m : ℝ) else 0 := by
  let pi := finProdFinEquiv.symm i
  let pj := finProdFinEquiv.symm j
  have hsum :
      ∑ k : Fin (12 * 2 ^ m), hadamardMat m k i * hadamardMat m k j =
        (∑ k1 : Fin 12, h12 k1 pi.1 * h12 k1 pj.1) *
          (∑ k2 : Fin (2 ^ m), walsh m k2 pi.2 * walsh m k2 pj.2) := by
    rw [← Fintype.sum_equiv finProdFinEquiv
      (fun p ↦ hadamardMat m (finProdFinEquiv p) i * hadamardMat m (finProdFinEquiv p) j)
      (fun k ↦ hadamardMat m k i * hadamardMat m k j) (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    simp only [hadamardMat, Equiv.symm_apply_apply, pi, pj]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k1 _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k2 _ ↦ by ring
  rw [hsum, h12_col_ortho pi.1 pj.1, walsh_col_ortho m pi.2 pj.2]
  have hij : i = j ↔ pi.1 = pj.1 ∧ pi.2 = pj.2 := by
    rw [← finProdFinEquiv.symm.apply_eq_iff_eq]
    exact Prod.ext_iff
  by_cases h1 : pi.1 = pj.1 <;> by_cases h2 : pi.2 = pj.2
  · have heq : i = j := hij.mpr ⟨h1, h2⟩
    simp [h1, h2, heq]
  · have hne : i ≠ j := fun h ↦ h2 (hij.mp h).2
    simp [h1, h2, hne]
  · have hne : i ≠ j := fun h ↦ h1 (hij.mp h).1
    simp [h1, h2, hne]
  · have hne : i ≠ j := fun h ↦ h1 (hij.mp h).1
    simp [h1, h2, hne]

@[simp] theorem hadamardMat_sq (m : ℕ) (i j : Fin (12 * 2 ^ m)) :
    hadamardMat m i j ^ 2 = 1 := by
  rw [← sq_abs, abs_hadamardMat, one_pow]

end JohnsonSzankowski

end NormedSpace
