/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Complex.FrankRouthHurwitz.LowDegree
public import PaperLib.Analysis.Complex.FrankRouthHurwitz.Matrix

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# General Real Routh–Hurwitz Determinant Criterion

This module develops the classical real Hurwitz matrix `Polynomial.hurwitzMatrixOfDeg` and Hurwitz
determinants `Polynomial.hurwitzDet` for polynomials of arbitrary degree `n` over any commutative
ring `R`, proves the exact degree-reduction determinant identity under Frank–Routh elimination, and
establishes the general-degree real Routh–Hurwitz criterion for both monic real polynomials and real
square matrices of arbitrary finite size:

1. **Hurwitz matrix and determinants (`Polynomial.hurwitzMatrixOfDeg`, `Polynomial.hurwitzDet`)**:
   ring-homomorphism naturality, boundary identities (`k = 0`, `k = 1`, `k = n`), and explicit
   low-order determinant formulas (`k = 2, 3, 4`).
2. **Real Routh–Hurwitz coefficient reduction and determinant identity**:
   explicit coefficient formulas for the monic real degree-`(n - 1)` polynomial `q` realizing
   `frankElim (p.map (algebraMap ℝ ℂ)) = q.map (algebraMap ℝ ℂ)` and the exact row-reduction
   identity `p.hurwitzDet n (k + 1) = (p.coeff (n - 1)) ^ (k + 1) * q.hurwitzDet (n - 1) k`.
3. **General-degree Routh–Hurwitz criterion (`Polynomial` and `Matrix`)**:
   - `Polynomial.isHurwitzStable_iff_forall_hurwitzDet_pos`: a monic real polynomial `p` of degree
     `n` is Hurwitz-stable if and only if `0 < p.hurwitzDet n k` for every `1 ≤ k ≤ n`.
   - `Polynomial.IsHurwitzStable.monic_coeff_pos`: every coefficient `p.coeff i` (`i ≤ n`) of a
     monic Hurwitz-stable real polynomial is strictly positive.
   - `Matrix.isHurwitzStable_iff_forall_hurwitzDet_pos` and
     `Matrix.IsHurwitzStable.charpoly_coeff_pos`: exact matrix formulations for any finite real
     square matrix `M : Matrix ι ι ℝ`.
4. **Non-vacuity and sharpness witnesses**: concrete degree-`5` positive and sharpness witnesses
   exhibiting a Hurwitz-stable polynomial `(X + 1)^5` with all five Hurwitz determinants strictly
   positive and a non-Hurwitz-stable polynomial `(X + 1)(X^2 + 1)^2` whose coefficients are all
   strictly positive while its second Hurwitz determinant vanishes.

## Main declarations

* `Polynomial.hurwitzMatrixOfDeg`, `Polynomial.hurwitzMatrixOfDeg_def`,
  `Polynomial.hurwitzMatrixOfDeg_apply`, `Polynomial.hurwitzMatrixOfDeg_apply_int`,
  `Polynomial.hurwitzMatrixOfDeg_submatrix_castLE`, `Polynomial.hurwitzMatrixOfDeg_map`,
  `Polynomial.hurwitzMatrixOfDeg_C_mul`, `Polynomial.hurwitzDet`, `Polynomial.hurwitzDet_def`,
  `Polynomial.hurwitzDet_map`, `Polynomial.hurwitzDet_C_mul`, `Polynomial.hurwitzDet_zero`,
  `Polynomial.hurwitzDet_of_lt`, `Polynomial.hurwitzDet_one`, `Polynomial.hurwitzDet_two`,
  `Polynomial.hurwitzDet_three`, `Polynomial.hurwitzDet_self`.
* `Polynomial.hurwitzDet_succ_eq_pow_mul_frankElim`.
* `Polynomial.isHurwitzStable_iff_forall_hurwitzDet_pos`,
  `Polynomial.IsHurwitzStable.monic_coeff_pos`,
  `Polynomial.IsHurwitzStable.hurwitzDet_pos`.
* `Matrix.isHurwitzStable_iff_forall_hurwitzDet_pos`,
  `Matrix.IsHurwitzStable.charpoly_coeff_pos`,
  `Matrix.IsHurwitzStable.hurwitzDet_pos`.

## References

* Türkü Özlüm Çelik, Pierre A. Haas, Georgy Scholten, Kexin Wang, Giulio Zucal, *Strata of
  Ecological Coexistence via Grassmannians*, arXiv:2509.00165 (2025) (source licensed under CC
  BY 4.0).
-/

open Matrix Polynomial

namespace Polynomial

/-! ### 1. Hurwitz Matrix and Hurwitz Determinants -/

section HurwitzMatrix

variable {R S : Type*}

/-- The `k × k` **Hurwitz matrix** of a degree-`n` polynomial `p : R[X]`, whose `(i, j)` entry is
`p.coeff (n - (2 * j + 1 - i))` when `i ≤ 2 * j + 1` and `2 * j + 1 - i ≤ n`, and `0` otherwise.
For a monic polynomial `p(X) = X^n + c_{n-1} X^{n-1} + ⋯ + c_0`, row `0` is `(c_{n-1}, c_{n-3}, …)`,
row `1` is `(1, c_{n-2}, c_{n-4}, …)`, and each subsequent pair of rows shifts one column right. -/
@[expose]
public def hurwitzMatrixOfDeg [Semiring R] (p : R[X]) (n k : ℕ) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j : Fin k ↦
    if i.val ≤ 2 * j.val + 1 ∧ 2 * j.val + 1 - i.val ≤ n then
      p.coeff (n - (2 * j.val + 1 - i.val))
    else 0

/-- Definitional expansion of `Polynomial.hurwitzMatrixOfDeg`. -/
public theorem hurwitzMatrixOfDeg_def [Semiring R] (p : R[X]) (n k : ℕ) :
    p.hurwitzMatrixOfDeg n k = Matrix.of fun i j : Fin k ↦
      if i.val ≤ 2 * j.val + 1 ∧ 2 * j.val + 1 - i.val ≤ n then
        p.coeff (n - (2 * j.val + 1 - i.val))
      else 0 := rfl

/-- Entrywise evaluation of `Polynomial.hurwitzMatrixOfDeg`. -/
@[simp, grind =]
public theorem hurwitzMatrixOfDeg_apply [Semiring R] (p : R[X]) (n k : ℕ) (i j : Fin k) :
    p.hurwitzMatrixOfDeg n k i j =
      if i.val ≤ 2 * j.val + 1 ∧ 2 * j.val + 1 - i.val ≤ n then
        p.coeff (n - (2 * j.val + 1 - i.val))
      else 0 := rfl

/-- Signed-integer index characterization of `Polynomial.hurwitzMatrixOfDeg` at degree
`p.natDegree`. -/
public theorem hurwitzMatrixOfDeg_apply_int [Semiring R] (p : R[X]) (k : ℕ) (i j : Fin k) :
    p.hurwitzMatrixOfDeg p.natDegree k i j =
      if 0 ≤ (p.natDegree : ℤ) + (i : ℤ) - 2 * (j : ℤ) - 1 then
        p.coeff ((p.natDegree : ℤ) + (i : ℤ) - 2 * (j : ℤ) - 1).toNat
      else 0 := by
  rw [hurwitzMatrixOfDeg_apply]
  by_cases h1 : i.val ≤ 2 * j.val + 1
  · by_cases h2 : 2 * j.val + 1 - i.val ≤ p.natDegree
    · have hnn : (0 : ℤ) ≤ (p.natDegree : ℤ) + (i : ℤ) - 2 * (j : ℤ) - 1 := by omega
      have hidx : p.natDegree - (2 * j.val + 1 - i.val) =
          ((p.natDegree : ℤ) + (i : ℤ) - 2 * (j : ℤ) - 1).toNat := by omega
      rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left hnn, hidx]
    · have hneg : ¬ ((0 : ℤ) ≤ (p.natDegree : ℤ) + (i : ℤ) - 2 * (j : ℤ) - 1) := by omega
      rw [ite_eq_right (fun h ↦ h2 h.2), ite_eq_right hneg]
  · have hnn : (0 : ℤ) ≤ (p.natDegree : ℤ) + (i : ℤ) - 2 * (j : ℤ) - 1 := by omega
    have hgt : p.natDegree < ((p.natDegree : ℤ) + (i : ℤ) - 2 * (j : ℤ) - 1).toNat := by omega
    rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_left hnn, coeff_eq_zero_of_natDegree_lt hgt]

/-- Taking the top-left `m × m` leading principal submatrix of `p.hurwitzMatrixOfDeg n k` (for
`m ≤ k`) yields `p.hurwitzMatrixOfDeg n m`. -/
public theorem hurwitzMatrixOfDeg_submatrix_castLE [Semiring R] (p : R[X]) (n : ℕ) {m k : ℕ}
    (hm : m ≤ k) :
    (p.hurwitzMatrixOfDeg n k).submatrix (Fin.castLE hm) (Fin.castLE hm) =
      p.hurwitzMatrixOfDeg n m := by
  ext i j
  simp [Matrix.submatrix_apply, hurwitzMatrixOfDeg_apply]

/-- `Polynomial.hurwitzMatrixOfDeg` commutes with ring homomorphisms `φ : R →+* S`. -/
public theorem hurwitzMatrixOfDeg_map [Semiring R] [Semiring S] (φ : R →+* S) (p : R[X])
    (n k : ℕ) :
    (p.map φ).hurwitzMatrixOfDeg n k = (p.hurwitzMatrixOfDeg n k).map φ := by
  ext i j
  simp only [hurwitzMatrixOfDeg_apply, Matrix.map_apply, coeff_map]
  split_ifs <;> simp

/-- Scaling a polynomial by a constant `c : R` scales `p.hurwitzMatrixOfDeg n k` by `c`. -/
public theorem hurwitzMatrixOfDeg_C_mul [Semiring R] (c : R) (p : R[X]) (n k : ℕ) :
    (C c * p).hurwitzMatrixOfDeg n k = c • p.hurwitzMatrixOfDeg n k := by
  ext i j
  simp only [hurwitzMatrixOfDeg_apply, Matrix.smul_apply, smul_eq_mul, coeff_C_mul]
  split_ifs <;> simp

/-- The `k`-th **Hurwitz determinant** of a degree-`n` polynomial `p : R[X]`. -/
@[expose]
public def hurwitzDet [CommRing R] (p : R[X]) (n k : ℕ) : R :=
  (p.hurwitzMatrixOfDeg n k).det

/-- Definitional expansion of `Polynomial.hurwitzDet`. -/
public theorem hurwitzDet_def [CommRing R] (p : R[X]) (n k : ℕ) :
    p.hurwitzDet n k = (p.hurwitzMatrixOfDeg n k).det := rfl

/-- `Polynomial.hurwitzDet` commutes with ring homomorphisms `φ : R →+* S`. -/
public theorem hurwitzDet_map [CommRing R] [CommRing S] (φ : R →+* S) (p : R[X]) (n k : ℕ) :
    (p.map φ).hurwitzDet n k = φ (p.hurwitzDet n k) := by
  rw [hurwitzDet_def, hurwitzDet_def, hurwitzMatrixOfDeg_map, RingHom.map_det]
  rfl

/-- Scaling a polynomial by `c : R` scales its `k`-th Hurwitz determinant by `c ^ k`. -/
public theorem hurwitzDet_C_mul [CommRing R] (c : R) (p : R[X]) (n k : ℕ) :
    (C c * p).hurwitzDet n k = c ^ k * p.hurwitzDet n k := by
  rw [hurwitzDet_def, hurwitzDet_def, hurwitzMatrixOfDeg_C_mul, Matrix.det_smul, Fintype.card_fin]

/-- The `0`-th Hurwitz determinant equals `1`. -/
@[simp, grind =]
public theorem hurwitzDet_zero [CommRing R] (p : R[X]) (n : ℕ) : p.hurwitzDet n 0 = 1 := by
  rw [hurwitzDet_def, Matrix.det_fin_zero]

/-- Any Hurwitz determinant of order `m > n` vanishes identically. -/
public theorem hurwitzDet_of_lt [CommRing R] (p : R[X]) {n m : ℕ} (hm : n < m) :
    p.hurwitzDet n m = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [hurwitzDet_def]
  refine Matrix.det_eq_zero_of_column_eq_zero (Fin.last k) fun i ↦ ?_
  rw [hurwitzMatrixOfDeg_apply, Fin.val_last]
  have hgt : ¬ (2 * k + 1 - i.val ≤ n) := by omega
  simp [hgt]

/-- For `1 ≤ n`, the first Hurwitz determinant equals `p.coeff (n - 1)`. -/
@[simp, grind =]
public theorem hurwitzDet_one [CommRing R] (p : R[X]) {n : ℕ} (hn : 1 ≤ n) :
    p.hurwitzDet n 1 = p.coeff (n - 1) := by
  rw [hurwitzDet_def, Matrix.det_fin_one, hurwitzMatrixOfDeg_apply]
  simp [hn]

/-- For `2 ≤ n`, the second Hurwitz determinant equals
`p.coeff (n - 1) * p.coeff (n - 2) - p.coeff n * p.coeff (n - 3)` (with the last term `0` if
`n = 2`). -/
public theorem hurwitzDet_two [CommRing R] (p : R[X]) {n : ℕ} (hn : 2 ≤ n) :
    p.hurwitzDet n 2 =
      p.coeff (n - 1) * p.coeff (n - 2) -
        p.coeff n * (if 3 ≤ n then p.coeff (n - 3) else 0) := by
  have h00 : p.hurwitzMatrixOfDeg n 2 0 0 = p.coeff (n - 1) := by
    rw [hurwitzMatrixOfDeg_apply]; simp [show 1 ≤ n by omega]
  have h01 : p.hurwitzMatrixOfDeg n 2 0 1 = if 3 ≤ n then p.coeff (n - 3) else 0 := by
    rw [hurwitzMatrixOfDeg_apply]; simp
  have h10 : p.hurwitzMatrixOfDeg n 2 1 0 = p.coeff n := by
    rw [hurwitzMatrixOfDeg_apply]; simp
  have h11 : p.hurwitzMatrixOfDeg n 2 1 1 = p.coeff (n - 2) := by
    rw [hurwitzMatrixOfDeg_apply]; simp [hn]
  rw [hurwitzDet_def, Matrix.det_fin_two, h00, h01, h10, h11]
  ring

/-- For `3 ≤ n`, the third Hurwitz determinant equals the classical `3 × 3` Hurwitz determinant. -/
public theorem hurwitzDet_three [CommRing R] (p : R[X]) {n : ℕ} (hn : 3 ≤ n) :
    p.hurwitzDet n 3 =
      p.coeff (n - 1) *
          (p.coeff (n - 2) * p.coeff (n - 3) -
            p.coeff (n - 1) * (if 4 ≤ n then p.coeff (n - 4) else 0)) -
        p.coeff (n - 3) * (p.coeff n * p.coeff (n - 3)) +
        (if 5 ≤ n then p.coeff (n - 5) else 0) * (p.coeff n * p.coeff (n - 1)) := by
  have h00 : p.hurwitzMatrixOfDeg n 3 0 0 = p.coeff (n - 1) := by
    rw [hurwitzMatrixOfDeg_apply]; simp [show 1 ≤ n by omega]
  have h01 : p.hurwitzMatrixOfDeg n 3 0 1 = p.coeff (n - 3) := by
    rw [hurwitzMatrixOfDeg_apply]; simp [hn]
  have h02 : p.hurwitzMatrixOfDeg n 3 0 2 = if 5 ≤ n then p.coeff (n - 5) else 0 := by
    rw [hurwitzMatrixOfDeg_apply]; simp
  have h10 : p.hurwitzMatrixOfDeg n 3 1 0 = p.coeff n := by
    rw [hurwitzMatrixOfDeg_apply]; simp
  have h11 : p.hurwitzMatrixOfDeg n 3 1 1 = p.coeff (n - 2) := by
    rw [hurwitzMatrixOfDeg_apply]; simp [show 2 ≤ n by omega]
  have h12 : p.hurwitzMatrixOfDeg n 3 1 2 = if 4 ≤ n then p.coeff (n - 4) else 0 := by
    rw [hurwitzMatrixOfDeg_apply]; simp
  have h20 : p.hurwitzMatrixOfDeg n 3 2 0 = 0 := by
    rw [hurwitzMatrixOfDeg_apply]; simp
  have h21 : p.hurwitzMatrixOfDeg n 3 2 1 = p.coeff (n - 1) := by
    rw [hurwitzMatrixOfDeg_apply]; simp [show 1 ≤ n by omega]
  have h22 : p.hurwitzMatrixOfDeg n 3 2 2 = p.coeff (n - 3) := by
    rw [hurwitzMatrixOfDeg_apply]; simp [hn]
  rw [hurwitzDet_def, Matrix.det_fin_three, h00, h01, h02, h10, h11, h12, h20, h21, h22]
  ring

/-- For `1 ≤ n`, the `n`-th Hurwitz determinant factors through the constant term:
`p.hurwitzDet n n = p.coeff 0 * p.hurwitzDet n (n - 1)`. -/
public theorem hurwitzDet_self [CommRing R] (p : R[X]) {n : ℕ} (hn : 1 ≤ n) :
    p.hurwitzDet n n = p.coeff 0 * p.hurwitzDet n (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [hurwitzDet_def, hurwitzDet_def, Nat.succ_sub_one]
  rw [Matrix.det_succ_column (p.hurwitzMatrixOfDeg (m + 1) (m + 1)) (Fin.last m)]
  rw [Finset.sum_eq_single (Fin.last m)]
  · have hlast : p.hurwitzMatrixOfDeg (m + 1) (m + 1) (Fin.last m) (Fin.last m) = p.coeff 0 := by
      rw [hurwitzMatrixOfDeg_apply, Fin.val_last]
      have hle1 : m ≤ 2 * m + 1 := by omega
      have hle2 : 2 * m + 1 - m ≤ m + 1 := by omega
      have hsub : m + 1 - (2 * m + 1 - m) = 0 := by omega
      simp [hle1, hle2, hsub]
    have hsign : (-1 : R) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 := by
      rw [Fin.val_last, ← two_mul, pow_mul]; norm_num
    have hsubm : (p.hurwitzMatrixOfDeg (m + 1) (m + 1)).submatrix
        (Fin.last m).succAbove (Fin.last m).succAbove = p.hurwitzMatrixOfDeg (m + 1) m := by
      ext i j
      simp [Matrix.submatrix_apply, Fin.succAbove_last, hurwitzMatrixOfDeg_apply]
    rw [hlast, hsign, one_mul, hsubm]
  · intro i _ hi
    have hzero : p.hurwitzMatrixOfDeg (m + 1) (m + 1) i (Fin.last m) = 0 := by
      rw [hurwitzMatrixOfDeg_apply, Fin.val_last]
      have hilt : i.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h ↦ hi (Fin.ext h))
      have hgt : ¬ (2 * m + 1 - i.val ≤ m + 1) := by omega
      simp [hgt]
    rw [hzero, mul_zero, zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

end HurwitzMatrix

/-! ### 2. Coefficient Formulas and Determinant Reduction under Frank–Routh Elimination -/

section RouthReduction

/-- Given a monic real polynomial `p : ℝ[X]` of degree `n ≥ 1` with `a₁ := p.coeff (n - 1) ≠ 0`,
and its real Frank elimination `q : ℝ[X]` (`frankElim (p.map ℝ → ℂ) = q.map ℝ → ℂ`), the even-offset
and odd-offset coefficients of `q` satisfy the classical Routh table recurrence:
- `q.coeff (n - 1 - 2 * m) = p.coeff (n - (2 * m + 1)) / a₁`,
- `q.coeff (n - 1 - (2 * m + 1)) =`
  `(a₁ * p.coeff (n - (2 * m + 2)) - p.coeff (n - (2 * m + 3))) / a₁ ^ 2`
(with out-of-range coefficients `0`). -/
private lemma coeff_frankElim_real {p q : ℝ[X]} (hp : p.Monic) (hn : 1 ≤ p.natDegree)
    (hp1 : p.coeff (p.natDegree - 1) ≠ 0) (hq_deg : q.natDegree = p.natDegree - 1)
    (hq_eq : frankElim (p.map (algebraMap ℝ ℂ)) = q.map (algebraMap ℝ ℂ)) :
    let n := p.natDegree
    let a₁ := p.coeff (n - 1)
    (∀ r : ℕ, r ≤ n - 1 → Even r →
      q.coeff (n - 1 - r) = a₁⁻¹ * p.coeff (n - (r + 1))) ∧
    (∀ r : ℕ, r ≤ n - 1 → Odd r →
      q.coeff (n - 1 - r) =
        a₁⁻¹ * (p.coeff (n - (r + 1)) -
          a₁⁻¹ * (if r + 2 ≤ n then p.coeff (n - (r + 2)) else 0))) := by
  intro n a₁
  set P : ℂ[X] := p.map (algebraMap ℝ ℂ)
  have hPmon : P.Monic := hp.map (algebraMap ℝ ℂ)
  have hPdeg : P.natDegree = n := natDegree_map_eq_of_injective Complex.ofReal_injective p
  have hlead : frankLeadCoeff P = a₁ := frankLeadCoeff_map_real p hn
  have hlead_ne : frankLeadCoeff P ≠ 0 := by rwa [hlead]
  obtain ⟨_, _, hpair⟩ := monic_natDegree_frankElim hPmon (hPdeg ▸ hn) hlead_ne
  rw [hq_eq, hlead] at hpair
  set Q₀ := (frankPolyPair P).1
  set Q₁ := (frankPolyPair P).2
  set Q₂ := (frankStep Q₀ Q₁).2
  have hQ₀_coeff : ∀ k : ℕ, Q₀.coeff k =
      if k ≤ n ∧ (n - k) % 2 = 0 then (-1 : ℝ) ^ ((n - k) / 2) * p.coeff k else 0 :=
    coeff_frankPolyPair_map_real_fst p
  have hQ₁_coeff : ∀ k : ℕ, Q₁.coeff k =
      if k ≤ n ∧ (n - k) % 2 = 1 then (-1 : ℝ) ^ ((n - k) / 2) * p.coeff k else 0 :=
    coeff_frankPolyPair_map_real_snd p
  -- Prove Q₀ % Q₁ = Q₀ - C a₁⁻¹ * X * Q₁ directly by degree bound!
  have hQ₁_deg : Q₁.natDegree = n - 1 := by
    refine le_antisymm (by simpa [hPdeg] using natDegree_frankPolyPair_snd_lt hPmon (hPdeg ▸ hn)) ?_
    refine le_natDegree_of_ne_zero ?_
    rw [hQ₁_coeff (n - 1)]
    have h1 : n - 1 ≤ n := Nat.sub_le n 1
    have h2 : n - (n - 1) = 1 := by omega
    simpa [h1, h2] using hp1
  have hQ₁_ne : Q₁ ≠ 0 := by
    intro h0
    have := hQ₁_coeff (n - 1)
    rw [h0, coeff_zero] at this
    have h1 : n - 1 ≤ n := Nat.sub_le n 1
    have h2 : n - (n - 1) = 1 := by omega
    simp [h1, h2] at this
    exact hp1 this.symm
  set Rrem : ℝ[X] := Q₀ - C a₁⁻¹ * X * Q₁
  have hRrem_coeff_ge : ∀ k : ℕ, n - 1 ≤ k → Rrem.coeff k = 0 := by
    intro k hk
    have hQ₀_deg_le : Q₀.natDegree ≤ n := by
      have := (monic_frankPolyPair_fst hPmon).2
      rw [hPdeg] at this; exact this.le
    by_cases hkn : k = n
    · subst hkn
      have hQ₀n : Q₀.coeff n = 1 := by
        rw [hQ₀_coeff n]; simpa [n] using hp.coeff_natDegree
      have hQ₁n1 : Q₁.coeff (n - 1) = a₁ := by
        rw [hQ₁_coeff (n - 1)]
        have h2 : n - (n - 1) = 1 := by omega
        simp [h2, a₁]
      have hmul : (C a₁⁻¹ * X * Q₁).coeff n = a₁⁻¹ * Q₁.coeff (n - 1) := by
        rw [mul_assoc, coeff_C_mul]
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        rw [hm, coeff_X_mul]; simp
      simp only [Rrem, coeff_sub, hQ₀n, hmul, hQ₁n1]
      rw [inv_mul_cancel₀ hp1, sub_self]
    · by_cases hkn1 : k = n - 1
      · subst hkn1
        have hQ₀k : Q₀.coeff (n - 1) = 0 := by
          rw [hQ₀_coeff (n - 1)]
          have h2 : n - (n - 1) = 1 := by omega
          simp [h2]
        have hmul : (C a₁⁻¹ * X * Q₁).coeff (n - 1) = 0 := by
          by_cases hn1 : n - 1 = 0
          · rw [hn1, mul_assoc, coeff_C_mul, coeff_X_mul_zero, mul_zero]
          · rw [mul_assoc, coeff_C_mul]
            have hpred : (X * Q₁).coeff (n - 1) = Q₁.coeff (n - 2) := by
              cases h : n - 1 with
              | zero => exact absurd h hn1
              | succ m => rw [coeff_X_mul]; congr 1; omega
            rw [hpred, hQ₁_coeff (n - 2)]
            have h2 : n - (n - 2) = 2 := by omega
            simp [h2]
        simp [Rrem, hQ₀k, hmul]
      · have hkgt : n < k := by omega
        have hQ₀k : Q₀.coeff k = 0 := by rw [hQ₀_coeff k]; simp [Nat.not_le.mpr hkgt]
        have hmul : (C a₁⁻¹ * X * Q₁).coeff k = 0 := by
          rw [mul_assoc, coeff_C_mul]
          cases k with
          | zero => omega
          | succ m =>
            rw [coeff_X_mul, hQ₁_coeff m]
            have hmgt : ¬ (m ≤ n ∧ (n - m) % 2 = 1) := by omega
            simp [hmgt]
        simp [Rrem, hQ₀k, hmul]
  have hQ₂_eq : Q₂ = -Rrem := by
    have hdeg_lt : Rrem.degree < Q₁.degree := by
      rw [degree_eq_natDegree hQ₁_ne, hQ₁_deg]
      by_cases hR0 : Rrem = 0
      · rw [hR0, degree_zero]; exact WithBot.bot_lt_coe _
      · rw [degree_eq_natDegree hR0, Nat.cast_lt]
        by_contra hge
        push Not at hge
        exact leadingCoeff_ne_zero.mpr hR0 (by rw [leadingCoeff]; exact hRrem_coeff_ge _ hge)
    have hmod : Q₀ % Q₁ = Rrem := by
      have hdm := EuclideanDomain.div_add_mod Q₀ Q₁
      have hdiff : Q₁ * (Q₀ / Q₁ - C a₁⁻¹ * X) = Rrem - Q₀ % Q₁ := by
        dsimp [Rrem]; linear_combination hdm
      have hsub_zero : Q₀ / Q₁ - C a₁⁻¹ * X = 0 := by
        by_contra hne
        have hlt : (Rrem - Q₀ % Q₁).degree < Q₁.degree :=
          lt_of_le_of_lt (degree_sub_le _ _) (max_lt hdeg_lt (degree_mod_lt Q₀ hQ₁_ne))
        have hge : Q₁.degree ≤ (Q₁ * (Q₀ / Q₁ - C a₁⁻¹ * X)).degree := by
          rw [degree_mul, degree_eq_natDegree hQ₁_ne, degree_eq_natDegree hne]
          exact le_add_of_nonneg_right (by simp)
        rw [hdiff] at hge
        exact not_lt_of_ge hge hlt
      have hzero : Rrem - Q₀ % Q₁ = 0 := by rw [← hdiff, hsub_zero, mul_zero]
      exact (sub_eq_zero.mp hzero).symm
    simp [Q₂, frankStep_def, hmod]
  -- Now read off coefficients of q from hpair!
  have hq1_pair : (frankPolyPair (q.map (algebraMap ℝ ℂ))).1 = C a₁⁻¹ * Q₁ :=
    congrArg Prod.fst hpair
  have hq2_pair : (frankPolyPair (q.map (algebraMap ℝ ℂ))).2 = C a₁⁻¹ * Q₂ :=
    congrArg Prod.snd hpair
  have hq_deg' : q.natDegree = n - 1 := hq_deg
  constructor
  · intro r hr hreven
    obtain ⟨m, hm⟩ := hreven
    have hL := congrArg (fun f : ℝ[X] ↦ f.coeff (n - 1 - r)) hq1_pair
    rw [coeff_frankPolyPair_map_real_fst q (n - 1 - r), hq_deg', coeff_C_mul, hQ₁_coeff] at hL
    have hsub1 : n - 1 - (n - 1 - r) = r := by omega
    have hsub2 : n - (n - 1 - r) = r + 1 := by omega
    have hdiv1 : r / 2 = m := by omega
    have hdiv2 : (r + 1) / 2 = m := by omega
    have hmod1 : r % 2 = 0 := by omega
    have hmod2 : (r + 1) % 2 = 1 := by omega
    have hle1 : n - 1 - r ≤ n - 1 := Nat.sub_le _ _
    have hle2 : n - 1 - r ≤ n := by omega
    simp only [hle1, hsub1, hmod1, hdiv1, hle2, hsub2, hmod2, hdiv2, and_self, ↓reduceIte] at hL
    have hsign_ne : (-1 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    have hL' : (-1 : ℝ) ^ m * q.coeff (n - 1 - r) =
        (-1 : ℝ) ^ m * (a₁⁻¹ * p.coeff (n - (r + 1))) := by
      rw [show n - 1 - r = n - (r + 1) by omega] at hL ⊢
      linarith
    exact mul_left_cancel₀ hsign_ne hL'
  · intro r hr hrodd
    obtain ⟨m, hm⟩ := hrodd
    have hL := congrArg (fun f : ℝ[X] ↦ f.coeff (n - 1 - r)) hq2_pair
    rw [coeff_frankPolyPair_map_real_snd q (n - 1 - r), hq_deg', coeff_C_mul, hQ₂_eq,
      coeff_neg] at hL
    have hsub1 : n - 1 - (n - 1 - r) = r := by omega
    have hsub2 : n - (n - 1 - r) = r + 1 := by omega
    have hdiv1 : r / 2 = m := by omega
    have hdiv2 : (r + 1) / 2 = m + 1 := by omega
    have hmod1 : r % 2 = 1 := by omega
    have hmod2 : (r + 1) % 2 = 0 := by omega
    have hle1 : n - 1 - r ≤ n - 1 := Nat.sub_le _ _
    have hle2 : n - 1 - r ≤ n := by omega
    simp only [hle1, hsub1, hmod1, hdiv1, and_self, ↓reduceIte] at hL
    have hRval : Rrem.coeff (n - 1 - r) =
        (-1 : ℝ) ^ (m + 1) * (p.coeff (n - (r + 1)) -
          a₁⁻¹ * (if r + 2 ≤ n then p.coeff (n - (r + 2)) else 0)) := by
      dsimp only [Rrem]
      rw [coeff_sub, hQ₀_coeff (n - 1 - r), mul_assoc, coeff_C_mul]
      simp only [hle2, hsub2, hmod2, hdiv2, and_self, ↓reduceIte]
      have hidx_eq : n - 1 - r = n - (r + 1) := by omega
      rw [hidx_eq]
      by_cases hr2 : r + 2 ≤ n
      · have hpos : n - (r + 1) = (n - (r + 2)) + 1 := by omega
        rw [hpos, coeff_X_mul, hQ₁_coeff (n - (r + 2))]
        have hle3 : n - (r + 2) ≤ n := Nat.sub_le _ _
        have hsub3 : n - (n - (r + 2)) = r + 2 := by omega
        have hmod3 : (r + 2) % 2 = 1 := by omega
        have hdiv3 : (r + 2) / 2 = m + 1 := by omega
        simp only [hle3, hsub3, hmod3, hdiv3, and_self, ↓reduceIte, hr2]
        ring
      · have hzero : n - (r + 1) = 0 := by omega
        rw [hzero, coeff_X_mul_zero, mul_zero, sub_zero, ite_eq_right hr2, mul_zero, sub_zero]
    rw [hRval] at hL
    have hsign_ne : (-1 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    have hL' : (-1 : ℝ) ^ m * q.coeff (n - 1 - r) =
        (-1 : ℝ) ^ m * (a₁⁻¹ * (p.coeff (n - (r + 1)) -
          a₁⁻¹ * (if r + 2 ≤ n then p.coeff (n - (r + 2)) else 0))) := by
      rw [pow_succ] at hL
      linarith
    exact mul_left_cancel₀ hsign_ne hL'

/-- **Routh–Hurwitz determinant reduction identity**: if `p : ℝ[X]` is monic of degree `n ≥ 1` with
`a₁ := p.coeff (n - 1) ≠ 0`, and `q : ℝ[X]` is its real monic degree-`(n - 1)` Frank elimination
(`frankElim (p.map ℝ → ℂ) = q.map ℝ → ℂ`), then for every `k : ℕ`,
`p.hurwitzDet n (k + 1) = a₁ ^ (k + 1) * q.hurwitzDet (n - 1) k`. -/
public theorem hurwitzDet_succ_eq_pow_mul_frankElim {p q : ℝ[X]} (hp : p.Monic)
    (hn : 1 ≤ p.natDegree) (hp1 : p.coeff (p.natDegree - 1) ≠ 0)
    (hq_deg : q.natDegree = p.natDegree - 1)
    (hq_eq : frankElim (p.map (algebraMap ℝ ℂ)) = q.map (algebraMap ℝ ℂ)) (k : ℕ) :
    p.hurwitzDet p.natDegree (k + 1) =
      (p.coeff (p.natDegree - 1)) ^ (k + 1) * q.hurwitzDet (p.natDegree - 1) k := by
  set n := p.natDegree
  set a₁ := p.coeff (n - 1)
  have hp1' : p.coeff (p.natDegree - 1) ≠ 0 := hp1
  obtain ⟨hq_even, hq_odd⟩ := coeff_frankElim_real hp hn hp1 hq_deg hq_eq
  -- Unit lower-triangular elimination matrix L: subtracts a₁⁻¹ * row (2m) from row (2m + 1)
  let L : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun i j ↦
      if i = j then 1
      else if Odd i.val ∧ j.val + 1 = i.val then -a₁⁻¹
      else 0
  have hL_ut : Lᵀ.BlockTriangular id := by
    intro i j hij
    have hij' : j.val < i.val := hij
    have hne : j ≠ i := ne_of_lt hij
    have hnot : ¬ (Odd j.val ∧ i.val + 1 = j.val) := by
      intro ⟨_, heq⟩; omega
    simp [L, Matrix.transpose_apply, hne, hnot]
  have hL_det : L.det = 1 := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hL_ut]
    exact Finset.prod_eq_one fun i _ ↦ by simp [L]
  -- Check L * H_{k+1}(p): row-by-row action
  set H := p.hurwitzMatrixOfDeg n (k + 1)
  have hLH_apply : ∀ i j : Fin (k + 1),
      (L * H) i j =
        if h : Odd i.val then
          H i j - a₁⁻¹ * H ⟨i.val - 1, by omega⟩ j
        else H i j := by
    intro i j
    rw [Matrix.mul_apply]
    by_cases hodd : Odd i.val
    · have hi_pos : 0 < i.val := by obtain ⟨m, hm⟩ := hodd; omega
      let ip : Fin (k + 1) := ⟨i.val - 1, by omega⟩
      have hip_ne : ip ≠ i := by intro heq; have := congrArg Fin.val heq; simp [ip] at this; omega
      rw [dite_eq_left hodd, Finset.sum_eq_add ip i hip_ne]
      · simp only [L, Matrix.of_apply, ↓reduceIte, hip_ne.symm, hodd, ip,
          Nat.sub_add_cancel hi_pos, and_self, one_mul, neg_mul]
        ring
      · intro r _ ⟨hrip, hri⟩
        have hnot : ¬ (Odd i.val ∧ r.val + 1 = i.val) := by
          intro ⟨_, heq⟩
          exact hrip (Fin.ext (by simp [ip]; omega))
        simp [L, hri.symm, hnot]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single i]
      · simp [L, hodd]
      · intro r _ hri
        simp [L, hri.symm, hodd]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
  -- First column of L * H is (a₁, 0, ..., 0)
  have hcol0_zero : (L * H) 0 0 = a₁ := by
    rw [hLH_apply 0 0]
    simp [H, hurwitzMatrixOfDeg_apply, hn, a₁]
  have hcol0_succ : ∀ i : Fin k, (L * H) i.succ 0 = 0 := by
    intro i
    rw [hLH_apply i.succ 0]
    by_cases hodd : Odd i.succ.val
    · rw [dite_eq_left hodd]
      by_cases hi0 : i.val = 0
      · have hH1 : H i.succ 0 = 1 := by
          simp only [H, hurwitzMatrixOfDeg_apply, Fin.val_succ, hi0, zero_add,
            Fin.val_zero, mul_zero]
          simpa [n] using hp.coeff_natDegree
        have hH0 : H ⟨i.succ.val - 1, by omega⟩ 0 = a₁ := by
          simp only [H, hurwitzMatrixOfDeg_apply, Fin.val_succ, hi0, zero_add, Nat.sub_self,
            Fin.val_zero, mul_zero, zero_le, Nat.sub_zero, hn, and_self, ↓reduceIte, a₁]
        rw [hH1, hH0, inv_mul_cancel₀ hp1, sub_self]
      · have hH1 : H i.succ 0 = 0 := by
          simp only [H, hurwitzMatrixOfDeg_apply, Fin.val_succ, Fin.val_zero, mul_zero, zero_add]
          rw [ite_eq_right (by omega)]
        have hH0 : H ⟨i.succ.val - 1, by omega⟩ 0 = 0 := by
          simp only [H, hurwitzMatrixOfDeg_apply, Fin.val_succ, Fin.val_zero, mul_zero, zero_add]
          have : 2 ≤ i.val := by
            obtain ⟨m, hm⟩ := hodd
            have : i.val + 1 = 2 * m + 1 := hm
            omega
          rw [ite_eq_right (by omega)]
        rw [hH1, hH0, mul_zero, sub_zero]
    · rw [dite_eq_right hodd]
      simp only [H, hurwitzMatrixOfDeg_apply, Fin.val_succ, Fin.val_zero, mul_zero, zero_add]
      have : 1 ≤ i.val := by
        by_contra hlt
        have hi0 : i.val = 0 := by omega
        exact hodd ⟨0, by simp [hi0]⟩
      rw [ite_eq_right (by omega)]
  -- Lower-right k × k block of L * H equals a₁ • q.hurwitzMatrixOfDeg (n - 1) k
  have hsub_eq : (L * H).submatrix Fin.succ Fin.succ = a₁ • q.hurwitzMatrixOfDeg (n - 1) k := by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, hLH_apply i.succ j.succ]
    simp only [H, hurwitzMatrixOfDeg_apply, Fin.val_succ]
    by_cases hodd : Odd (i.val + 1)
    · rw [dite_eq_left hodd]
      -- Here i is even, so r := 2 * j + 1 - i is odd!
      have hieven : Even i.val := by
        obtain ⟨m, hm⟩ := hodd; exact ⟨m, by omega⟩
      by_cases hcond : i.val ≤ 2 * j.val + 1 ∧ 2 * j.val + 1 - i.val ≤ n - 1
      · rw [ite_eq_left hcond]
        set r := 2 * j.val + 1 - i.val
        have hrodd : Odd r := by obtain ⟨m, hm⟩ := hieven; exact ⟨j.val - m, by omega⟩
        have hqr := hq_odd r hcond.2 hrodd
        have hcond1 : i.val + 1 ≤ 2 * (j.val + 1) + 1 ∧
            2 * (j.val + 1) + 1 - (i.val + 1) ≤ n := by omega
        have hsub_r1 : 2 * (j.val + 1) + 1 - (i.val + 1) = r + 1 := by omega
        rw [ite_eq_left hcond1, hsub_r1]
        by_cases hr2 : r + 2 ≤ n
        · have hcond0' : i.val + 1 - 1 ≤ 2 * (j.val + 1) + 1 ∧
              2 * (j.val + 1) + 1 - (i.val + 1 - 1) ≤ n := by omega
          have hsub_r2 : 2 * (j.val + 1) + 1 - (i.val + 1 - 1) = r + 2 := by omega
          rw [ite_eq_left hcond0', hsub_r2, hqr, ite_eq_left hr2]
          dsimp only [n, a₁]
          field_simp [hp1']
        · have hcond0' : ¬ (i.val + 1 - 1 ≤ 2 * (j.val + 1) + 1 ∧
              2 * (j.val + 1) + 1 - (i.val + 1 - 1) ≤ n) := by omega
          rw [ite_eq_right hcond0', hqr, ite_eq_right hr2]
          dsimp only [n, a₁]
          field_simp [hp1']
      · rw [ite_eq_right hcond, mul_zero]
        by_cases heq2 : i.val = 2 * j.val + 2
        · have hcond1 : i.val + 1 ≤ 2 * (j.val + 1) + 1 ∧
              2 * (j.val + 1) + 1 - (i.val + 1) ≤ n := by omega
          have hcond0 : i.val + 1 - 1 ≤ 2 * (j.val + 1) + 1 ∧
              2 * (j.val + 1) + 1 - (i.val + 1 - 1) ≤ n := by omega
          have hs1 : 2 * (j.val + 1) + 1 - (i.val + 1) = 0 := by omega
          have hs0 : 2 * (j.val + 1) + 1 - (i.val + 1 - 1) = 1 := by omega
          rw [ite_eq_left hcond1, ite_eq_left hcond0, hs1, hs0, Nat.sub_zero]
          have hcn : p.coeff n = 1 := hp.coeff_natDegree
          rw [hcn, show p.coeff (n - 1) = a₁ from rfl, inv_mul_cancel₀ hp1, sub_self]
        · have h1 : ¬ (i.val + 1 ≤ 2 * (j.val + 1) + 1 ∧
              2 * (j.val + 1) + 1 - (i.val + 1) ≤ n) := by
            obtain ⟨m, hm⟩ := hieven
            omega
          have h2 : ¬ (i.val + 1 - 1 ≤ 2 * (j.val + 1) + 1 ∧
              2 * (j.val + 1) + 1 - (i.val + 1 - 1) ≤ n) := by
            obtain ⟨m, hm⟩ := hieven
            omega
          rw [ite_eq_right h1, ite_eq_right h2, mul_zero, sub_zero]
    · rw [dite_eq_right hodd]
      -- Here i is odd, so r := 2 * j + 1 - i is even!
      have hiodd : Odd i.val := by
        rcases Nat.even_or_odd i.val with ⟨m, hm⟩ | ho
        · exact absurd ⟨m, by omega⟩ hodd
        · exact ho
      by_cases hcond : i.val ≤ 2 * j.val + 1 ∧ 2 * j.val + 1 - i.val ≤ n - 1
      · rw [ite_eq_left hcond]
        set r := 2 * j.val + 1 - i.val
        have hreven : Even r := by obtain ⟨m, hm⟩ := hiodd; exact ⟨j.val - m, by omega⟩
        have hqr := hq_even r hcond.2 hreven
        have hcond1 : i.val + 1 ≤ 2 * (j.val + 1) + 1 ∧
            2 * (j.val + 1) + 1 - (i.val + 1) ≤ n := by omega
        have hsub_r1 : 2 * (j.val + 1) + 1 - (i.val + 1) = r + 1 := by omega
        rw [ite_eq_left hcond1, hsub_r1, hqr]
        dsimp only [n, a₁]
        field_simp [hp1']
      · rw [ite_eq_right hcond, mul_zero]
        have h1 : ¬ (i.val + 1 ≤ 2 * (j.val + 1) + 1 ∧
            2 * (j.val + 1) + 1 - (i.val + 1) ≤ n) := by
          obtain ⟨m, hm⟩ := hiodd
          omega
        rw [ite_eq_right h1]
  -- Finish via Laplace expansion along column 0 of L * H
  calc
    p.hurwitzDet n (k + 1) = H.det := rfl
    _ = (L * H).det := by rw [Matrix.det_mul, hL_det, one_mul]
    _ = ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) * (L * H) i 0 *
          ((L * H).submatrix i.succAbove Fin.succ).det := Matrix.det_succ_column_zero (L * H)
    _ = (-1 : ℝ) ^ (0 : ℕ) * (L * H) 0 0 * ((L * H).submatrix Fin.succ Fin.succ).det := by
          rw [Finset.sum_eq_single 0]
          · simp [Fin.succAbove_zero]
          · intro i _ hi
            obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hi
            simp [hcol0_succ j]
          · exact fun h ↦ absurd (Finset.mem_univ _) h
    _ = a₁ * (a₁ • q.hurwitzMatrixOfDeg (n - 1) k).det := by
          rw [pow_zero, one_mul, hcol0_zero, hsub_eq]
    _ = a₁ ^ (k + 1) * q.hurwitzDet (n - 1) k := by
          rw [Matrix.det_smul, Fintype.card_fin, hurwitzDet_def, pow_succ']; ring

end RouthReduction

/-! ### 3. General-Degree Real Routh–Hurwitz Criterion (`Polynomial` and `Matrix`) -/

section RealRouthHurwitz

/-- **General-degree Real Routh–Hurwitz Determinant Criterion**: a monic real polynomial `p : ℝ[X]`
of degree `n` is Hurwitz-stable (all complex roots have strictly negative real part) if and only if
every Hurwitz determinant `p.hurwitzDet n k` (`1 ≤ k ≤ n`) is strictly positive. -/
public theorem isHurwitzStable_iff_forall_hurwitzDet_pos {n : ℕ} {p : ℝ[X]} (hp : p.Monic)
    (hdeg : p.natDegree = n) :
    PaperLib.Polynomial.IsHurwitzStable p ↔ ∀ k : ℕ, 1 ≤ k → k ≤ n → 0 < p.hurwitzDet n k := by
  induction n generalizing p with
  | zero =>
    have hp1 : p = 1 := eq_one_of_monic_natDegree_zero hp hdeg
    subst hp1
    constructor
    · intro _ k hk1 hk0; omega
    · intro _
      rw [PaperLib.Polynomial.isHurwitzStable_iff]
      exact ⟨one_ne_zero, fun z hz ↦ by simp at hz⟩
  | succ m ih =>
    have hn : 1 ≤ p.natDegree := by omega
    rw [← isComplexHurwitzStable_map_real_iff]
    have hPmon : (p.map (algebraMap ℝ ℂ)).Monic := hp.map (algebraMap ℝ ℂ)
    have hPdeg : (p.map (algebraMap ℝ ℂ)).natDegree = m + 1 := by
      rw [natDegree_map_eq_of_injective Complex.ofReal_injective, hdeg]
    rw [isComplexHurwitzStable_iff_frankElim hPmon (by omega),
      frankLeadCoeff_map_real p hn, hdeg, Nat.add_sub_cancel]
    constructor
    · rintro ⟨ha₁_pos, helim⟩
      have hp1_ne : p.coeff (p.natDegree - 1) ≠ 0 := by rw [hdeg]; exact ha₁_pos.ne'
      obtain ⟨q, hq_mon, hq_deg, hq_eq⟩ := exists_frankElim_map_real hp hn hp1_ne
      rw [hdeg, Nat.add_sub_cancel] at hq_deg
      rw [hq_eq, isComplexHurwitzStable_map_real_iff] at helim
      have hq_dets := (ih hq_mon hq_deg).mp helim
      intro k hk1 hkm
      rcases Nat.eq_or_lt_of_le hk1 with rfl | hk2
      · rw [hurwitzDet_one p (by omega), Nat.add_sub_cancel]; exact ha₁_pos
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        have hred := hurwitzDet_succ_eq_pow_mul_frankElim hp hn hp1_ne (by omega) hq_eq j
        rw [hdeg, Nat.add_sub_cancel] at hred
        rw [hred]
        exact mul_pos (pow_pos ha₁_pos (j + 1)) (hq_dets j (by omega) (by omega))
    · intro hdets
      have ha₁_pos : 0 < p.coeff m := by
        simpa [hurwitzDet_one p (by omega)] using hdets 1 le_rfl (by omega)
      refine ⟨ha₁_pos, ?_⟩
      have hp1_ne : p.coeff (p.natDegree - 1) ≠ 0 := by rw [hdeg]; exact ha₁_pos.ne'
      obtain ⟨q, hq_mon, hq_deg, hq_eq⟩ := exists_frankElim_map_real hp hn hp1_ne
      rw [hdeg, Nat.add_sub_cancel] at hq_deg
      rw [hq_eq, isComplexHurwitzStable_map_real_iff, ih hq_mon hq_deg]
      intro j hj1 hjm
      have hred := hurwitzDet_succ_eq_pow_mul_frankElim hp hn hp1_ne (by omega) hq_eq j
      rw [hdeg, Nat.add_sub_cancel] at hred
      have hpos : 0 < p.coeff m ^ (j + 1) * q.hurwitzDet m j := by
        rw [← hred]; exact hdets (j + 1) (by omega) (by omega)
      exact pos_of_mul_pos_right hpos (pow_nonneg ha₁_pos.le (j + 1))

/-- Every Hurwitz determinant `p.hurwitzDet p.natDegree k` (`1 ≤ k ≤ p.natDegree`) of a monic
Hurwitz-stable real polynomial is strictly positive. -/
public theorem IsHurwitzStable.hurwitzDet_pos {p : ℝ[X]} (hp_mon : p.Monic)
    (hp : PaperLib.Polynomial.IsHurwitzStable p) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ p.natDegree) :
    0 < p.hurwitzDet p.natDegree k :=
  (isHurwitzStable_iff_forall_hurwitzDet_pos hp_mon rfl).mp hp k hk1 hkn

private lemma coeff_pos_of_mul_pos_coeffs {p q : ℝ[X]}
    (hp : ∀ i ≤ p.natDegree, 0 < p.coeff i) (hq : ∀ j ≤ q.natDegree, 0 < q.coeff j)
    {k : ℕ} (hk : k ≤ p.natDegree + q.natDegree) :
    0 < (p * q).coeff k := by
  rw [Polynomial.coeff_mul]
  have hex : ∃ x ∈ Finset.antidiagonal k, 0 < p.coeff x.1 * q.coeff x.2 := by
    let a := min k p.natDegree
    refine ⟨(a, k - a), Finset.mem_antidiagonal.mpr (by omega), ?_⟩
    exact mul_pos (hp a (min_le_right k p.natDegree)) (hq (k - a) (by omega))
  refine Finset.sum_pos' (fun x hx ↦ ?_) hex
  have h1 : 0 ≤ p.coeff x.1 := by
    by_cases h : x.1 ≤ p.natDegree
    · exact (hp x.1 h).le
    · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge h)]
  have h2 : 0 ≤ q.coeff x.2 := by
    by_cases h : x.2 ≤ q.natDegree
    · exact (hq x.2 h).le
    · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge h)]
  exact mul_nonneg h1 h2

/-- Every coefficient `p.coeff i` (`i ≤ p.natDegree`) of a monic Hurwitz-stable real polynomial is
strictly positive. -/
public theorem IsHurwitzStable.monic_coeff_pos {p : ℝ[X]} (hp_mon : p.Monic)
    (hp : PaperLib.Polynomial.IsHurwitzStable p) {i : ℕ} (hi : i ≤ p.natDegree) :
    0 < p.coeff i := by
  -- Strong induction on natDegree via real linear and quadratic irreducible factors
  suffices h : ∀ n : ℕ, ∀ q : ℝ[X], q.natDegree = n → q.Monic →
      PaperLib.Polynomial.IsHurwitzStable q →
      ∀ j ≤ n, 0 < q.coeff j from h p.natDegree p rfl hp_mon hp i hi
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q hdeg hmon hstab j hj
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hq1 : q = 1 := eq_one_of_monic_natDegree_zero hmon hdeg
      have hj0 : j = 0 := by omega
      subst hq1; subst hj0; simp
    · -- Pick a complex root z of q; it has z.re < 0
      have hdegC : 0 < (q.map (algebraMap ℝ ℂ)).natDegree := by
        rw [natDegree_map_eq_of_injective Complex.ofReal_injective, hdeg]; exact hn
      obtain ⟨z, hz⟩ := Complex.exists_root (by
        rw [degree_eq_natDegree (hmon.map (algebraMap ℝ ℂ)).ne_zero]; exact_mod_cast hdegC)
      have hz_aeval : aeval z q = 0 := by
        rw [aeval_def, eval₂_eq_eval_map]
        exact hz
      have hz_re : z.re < 0 := hstab.re_neg_of_aeval_eq_zero hz_aeval
      by_cases hzim : z.im = 0
      · -- Real root r = z.re < 0, so (X - C r) divides q
        let r : ℝ := z.re
        have hz_eq : z = (r : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im, hzim])
        have hr_root : q.eval r = 0 := by
          have hC : ((q.eval r : ℝ) : ℂ) = 0 := by
            have hbridge : ((q.eval r : ℝ) : ℂ) = aeval (r : ℂ) q := by
              rw [aeval_def, eval₂_eq_eval_map, ← Complex.coe_algebraMap, Polynomial.eval_map_apply]
            rw [hbridge, ← hz_eq]
            exact hz_aeval
          exact_mod_cast hC
        obtain ⟨q₁, hq_fac⟩ := Polynomial.dvd_iff_isRoot.mpr hr_root
        have hlin_mon : (X - C r : ℝ[X]).Monic := monic_X_sub_C r
        have hq₁_mon : q₁.Monic := hlin_mon.of_mul_monic_left (hq_fac ▸ hmon)
        have hq₁_deg : q₁.natDegree = n - 1 := by
          have := congrArg Polynomial.natDegree hq_fac
          rw [hdeg, hlin_mon.natDegree_mul' hq₁_mon.ne_zero, natDegree_X_sub_C] at this
          omega
        have hq₁_stab : PaperLib.Polynomial.IsHurwitzStable q₁ := by
          rw [← isComplexHurwitzStable_map_real_iff] at hstab ⊢
          have hdvd : q₁.map (algebraMap ℝ ℂ) ∣ q.map (algebraMap ℝ ℂ) :=
            ⟨(X - C r).map (algebraMap ℝ ℂ), by rw [hq_fac, Polynomial.map_mul, mul_comm]⟩
          exact hstab.of_dvd hdvd
        have hlin_pos : ∀ k ≤ (X - C r : ℝ[X]).natDegree, 0 < (X - C r : ℝ[X]).coeff k := by
          intro k hk
          rw [natDegree_X_sub_C] at hk
          interval_cases k
          · simp [r]; linarith
          · simp
        rw [hq_fac]
        exact coeff_pos_of_mul_pos_coeffs hlin_pos
          (fun k hk ↦ ih (n - 1) (by omega) q₁ hq₁_deg hq₁_mon hq₁_stab k (hq₁_deg ▸ hk))
          (by rw [natDegree_X_sub_C, hq₁_deg]; omega)
      · -- Non-real root z: monic real quadratic Q = X^2 - 2 z.re X + normSq z divides q
        let Q : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C (Complex.normSq z)
        have hQ_map : Q.map (algebraMap ℝ ℂ) = (X - C z) * (X - C (starRingEnd ℂ z)) := by
          simp only [Q, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
            Polynomial.map_pow, map_X, map_C, Complex.coe_algebraMap]
          have hsum : z + starRingEnd ℂ z = ((2 * z.re : ℝ) : ℂ) := Complex.add_conj z
          have hprod : z * starRingEnd ℂ z = ((Complex.normSq z : ℝ) : ℂ) :=
            Complex.mul_conj z
          have hpoly : (X - C z) * (X - C (starRingEnd ℂ z)) =
              X ^ 2 - C (z + starRingEnd ℂ z) * X + C (z * starRingEnd ℂ z) := by
            simp only [map_add, map_mul]; ring
          rw [hpoly, hsum, hprod]
        have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
          ext r; simp
        have hzbar : (q.map (algebraMap ℝ ℂ)).IsRoot (starRingEnd ℂ z) := by
          rw [IsRoot.def, ← eval₂_eq_eval_map, ← hcomp, ← Polynomial.hom_eval₂, ← aeval_def,
            hz_aeval, map_zero]
        have hcop : IsCoprime (X - C z) (X - C (starRingEnd ℂ z)) := by
          refine isCoprime_X_sub_C_of_isUnit_sub ?_
          refine Ne.isUnit ?_
          intro heq
          have him := congrArg Complex.im (sub_eq_zero.mp heq)
          rw [Complex.conj_im] at him
          exact hzim (by linarith)
        have hdvdC : Q.map (algebraMap ℝ ℂ) ∣ q.map (algebraMap ℝ ℂ) := by
          rw [hQ_map]
          exact hcop.mul_dvd (Polynomial.dvd_iff_isRoot.mpr hz)
            (Polynomial.dvd_iff_isRoot.mpr hzbar)
        have hdvdR : Q ∣ q :=
          (Polynomial.map_dvd_map' (algebraMap ℝ ℂ)).mp hdvdC
        obtain ⟨q₁, hq_fac⟩ := hdvdR
        have hQ_deg : Q.natDegree = 2 := by
          dsimp [Q]; compute_degree!
        have hQ_mon : Q.Monic := by
          rw [Monic.def, leadingCoeff, hQ_deg]
          simp [Q]
        have hq₁_mon : q₁.Monic := hQ_mon.of_mul_monic_left (hq_fac ▸ hmon)
        have hq₁_deg : q₁.natDegree = n - 2 := by
          have := congrArg Polynomial.natDegree hq_fac
          rw [hdeg, hQ_mon.natDegree_mul' hq₁_mon.ne_zero, hQ_deg] at this
          omega
        have h2le : 2 ≤ n := by
          have := congrArg Polynomial.natDegree hq_fac
          rw [hdeg, hQ_mon.natDegree_mul' hq₁_mon.ne_zero, hQ_deg] at this
          omega
        have hq₁_stab : PaperLib.Polynomial.IsHurwitzStable q₁ := by
          rw [← isComplexHurwitzStable_map_real_iff] at hstab ⊢
          have hdvd : q₁.map (algebraMap ℝ ℂ) ∣ q.map (algebraMap ℝ ℂ) :=
            ⟨Q.map (algebraMap ℝ ℂ), by rw [hq_fac, Polynomial.map_mul, mul_comm]⟩
          exact hstab.of_dvd hdvd
        have hQ_pos : ∀ k ≤ Q.natDegree, 0 < Q.coeff k := by
          intro k hk
          rw [hQ_deg] at hk
          interval_cases k
          · simp only [Q, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X_zero,
              coeff_C_zero, mul_zero, sub_zero]
            have : (0 : ℕ) ≠ 2 := by decide
            simp only [this, ↓reduceIte, zero_add]
            exact Complex.normSq_pos.mpr (fun h0 ↦ by simp [h0] at hzim)
          · simp only [Q, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X_one,
              coeff_C_succ, mul_one, add_zero]
            have : (1 : ℕ) ≠ 2 := by decide
            simp only [this, ↓reduceIte, zero_sub]
            linarith
          · simp [Q]
        rw [hq_fac]
        exact coeff_pos_of_mul_pos_coeffs hQ_pos
          (fun k hk ↦ ih (n - 2) (by omega) q₁ hq₁_deg hq₁_mon hq₁_stab k (hq₁_deg ▸ hk))
          (by rw [hQ_deg, hq₁_deg]; omega)

end RealRouthHurwitz

end Polynomial

namespace Matrix

section RealRouthHurwitzMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **General-degree Matrix Routh–Hurwitz Criterion**: a finite real square matrix
`M : Matrix ι ι ℝ` is Hurwitz-stable (every complex eigenvalue has strictly negative real part) if
and only if every Hurwitz determinant `M.charpoly.hurwitzDet (Fintype.card ι) k`
(`1 ≤ k ≤ Fintype.card ι`) is strictly positive. -/
public theorem isHurwitzStable_iff_forall_hurwitzDet_pos (M : Matrix ι ι ℝ) :
    M.IsHurwitzStable ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι →
        0 < M.charpoly.hurwitzDet (Fintype.card ι) k := by
  have hchar : PaperLib.Polynomial.IsHurwitzStable M.charpoly ↔ M.IsHurwitzStable := by
    rw [← Polynomial.isComplexHurwitzStable_map_real_iff, ← Matrix.charpoly_map,
      Matrix.isComplexHurwitzStable_charpoly_iff, Matrix.isComplexHurwitzStable_map_real_iff]
  rw [← hchar]
  exact Polynomial.isHurwitzStable_iff_forall_hurwitzDet_pos
    M.charpoly_monic M.charpoly_natDegree_eq_dim

/-- Every Hurwitz determinant of a Hurwitz-stable real square matrix is strictly positive. -/
public theorem IsHurwitzStable.hurwitzDet_pos {M : Matrix ι ι ℝ} (hM : M.IsHurwitzStable)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ι) :
    0 < M.charpoly.hurwitzDet (Fintype.card ι) k :=
  (isHurwitzStable_iff_forall_hurwitzDet_pos M).mp hM k hk1 hkn

/-- Every coefficient `M.charpoly.coeff i` (`i ≤ Fintype.card ι`) of the characteristic polynomial
of a Hurwitz-stable real square matrix is strictly positive. -/
public theorem IsHurwitzStable.charpoly_coeff_pos {M : Matrix ι ι ℝ} (hM : M.IsHurwitzStable)
    {i : ℕ} (hi : i ≤ Fintype.card ι) :
    0 < M.charpoly.coeff i := by
  have hchar : PaperLib.Polynomial.IsHurwitzStable M.charpoly := by
    rw [← Polynomial.isComplexHurwitzStable_map_real_iff, ← Matrix.charpoly_map,
      Matrix.isComplexHurwitzStable_charpoly_iff, Matrix.isComplexHurwitzStable_map_real_iff]
    exact hM
  exact Polynomial.IsHurwitzStable.monic_coeff_pos M.charpoly_monic hchar
    (M.charpoly_natDegree_eq_dim.symm ▸ hi)

end RealRouthHurwitzMatrix

end Matrix

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

namespace Polynomial

/- Concrete degree-5 positive and sharpness witnesses for the general Routh–Hurwitz determinant
criterion:
1. `(X + 1) ^ 5` is Hurwitz-stable and has all five Hurwitz determinants strictly positive;
2. `X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + X + 1 = (X + 1) * (X ^ 2 + 1) ^ 2` has all
   coefficients strictly positive, yet is not Hurwitz-stable (its second Hurwitz determinant
   vanishes). -/
example :
    (∃ p : ℝ[X], p.Monic ∧ p.natDegree = 5 ∧ PaperLib.Polynomial.IsHurwitzStable p ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 5 → 0 < p.hurwitzDet 5 k) ∧
    (∃ p : ℝ[X], p.Monic ∧ p.natDegree = 5 ∧ (∀ i ≤ 5, 0 < p.coeff i) ∧
      ¬ PaperLib.Polynomial.IsHurwitzStable p ∧ p.hurwitzDet 5 2 = 0) := by
  constructor
  · refine ⟨(X + 1 : ℝ[X]) ^ 5, (monic_X_add_C 1).pow 5, by compute_degree!, ?_, ?_⟩
    · have h1 : PaperLib.Polynomial.IsHurwitzStable (X + 1 : ℝ[X]) :=
        PaperLib.Polynomial.isHurwitzStable_X_add_one
      have h2 : PaperLib.Polynomial.IsHurwitzStable ((X + 1 : ℝ[X]) ^ 2) := by
        rw [pow_two]; exact PaperLib.Polynomial.isHurwitzStable_mul h1 h1
      have h4 : PaperLib.Polynomial.IsHurwitzStable ((X + 1 : ℝ[X]) ^ 4) := by
        rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
        exact PaperLib.Polynomial.isHurwitzStable_mul h2 h2
      rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, pow_one]
      exact PaperLib.Polynomial.isHurwitzStable_mul h4 h1
    · intro k hk1 hk5
      have h1 : PaperLib.Polynomial.IsHurwitzStable (X + 1 : ℝ[X]) :=
        PaperLib.Polynomial.isHurwitzStable_X_add_one
      have h2 : PaperLib.Polynomial.IsHurwitzStable ((X + 1 : ℝ[X]) ^ 2) := by
        rw [pow_two]; exact PaperLib.Polynomial.isHurwitzStable_mul h1 h1
      have h4 : PaperLib.Polynomial.IsHurwitzStable ((X + 1 : ℝ[X]) ^ 4) := by
        rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
        exact PaperLib.Polynomial.isHurwitzStable_mul h2 h2
      have h5 : PaperLib.Polynomial.IsHurwitzStable ((X + 1 : ℝ[X]) ^ 5) := by
        rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, pow_one]
        exact PaperLib.Polynomial.isHurwitzStable_mul h4 h1
      exact (isHurwitzStable_iff_forall_hurwitzDet_pos ((monic_X_add_C 1).pow 5)
        (by compute_degree!)).mp h5 k hk1 hk5
  · let p : ℝ[X] := (X + 1) * (X ^ 2 + 1) ^ 2
    have hp_exp : p = X ^ 5 + X ^ 4 + C 2 * X ^ 3 + C 2 * X ^ 2 + X + 1 := by
      dsimp [p]; simp only [map_ofNat]; ring
    have hp_deg : p.natDegree = 5 := by rw [hp_exp]; compute_degree!
    have hp_mon : p.Monic := by
      rw [Monic.def, leadingCoeff, hp_deg, hp_exp]
      simp [coeff_one, coeff_X]
    refine ⟨p, hp_mon, hp_deg, ?_, ?_, ?_⟩
    · intro i hi
      rw [hp_exp]
      interval_cases i <;> simp [coeff_one, coeff_X]
    · intro hstab
      have hroot : aeval Complex.I p = 0 := by
        simp [p, Complex.I_sq]
      have hre := hstab.re_neg_of_aeval_eq_zero hroot
      simp at hre
    · rw [hurwitzDet_two p (by decide : 2 ≤ 5), hp_exp]
      simp [coeff_one, coeff_X]

end Polynomial
