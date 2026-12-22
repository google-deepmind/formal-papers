/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.SemidefLDLT
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Algebra.Order.Star.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal

/-!
# Kac–Murdock–Szegő Matrices and Exact Bidiagonal Congruence

This module develops the algebraic and spectral theory of the finite `n × n` Kac–Murdock–Szegő
geometric Toeplitz matrices `Matrix.kacMurdockSzego n r` with `(i, j)`-entry
`r ^ Int.natAbs ((i : ℤ) - (j : ℤ))`:

1. **Kac–Murdock–Szegő matrices and lower bidiagonal factors (`Matrix.kacMurdockSzego`,
   `Matrix.kmsLowerBidiag`, `Matrix.kmsDiag`)**: entries, symmetry, zero-parameter specialization
   `kacMurdockSzego n 0 = 1`, and unit-lower-triangularity of `kmsLowerBidiag n r`.
2. **Exact bidiagonal congruence (`Matrix.kmsLowerBidiag_mul_kacMurdockSzego_mul_transpose`)**:
   over any commutative ring `R`,
   `kmsLowerBidiag n r * kacMurdockSzego n r * (kmsLowerBidiag n r)ᵀ = diagonal (kmsDiag n r)`
   where `kmsDiag n r` has `0`-th entry `1` and all subsequent entries `1 - r ^ 2`.
3. **Strict positive definiteness and boundary sharpness (`Matrix.posDef_kacMurdockSzego`)**:
   over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`), `kacMurdockSzego n (r : 𝕜)` is positive definite for every
   `n : ℕ` and `r : ℝ` with `|r| < 1`, whereas for `2 ≤ n` it is singular positive semidefinite
   at `|r| = 1` (`r = 1`) and indefinite (not positive semidefinite) at `|r| > 1` (`r = 2`).

## Main declarations

- `Matrix.kacMurdockSzego`, `Matrix.kacMurdockSzego_def`, `Matrix.kacMurdockSzego_apply`,
  `Matrix.kacMurdockSzego_diag`, `Matrix.kacMurdockSzego_zero`, `Matrix.isSymm_kacMurdockSzego`:
  Kac–Murdock–Szegő geometric Toeplitz matrices.
- `Matrix.kmsLowerBidiag`, `Matrix.kmsDiag`,
  `Matrix.isUnitLowerTriangular_kmsLowerBidiag`,
  `Matrix.kmsLowerBidiag_mul_kacMurdockSzego_mul_transpose`: exact lower bidiagonal LDL
  congruence over commutative rings.
- `Matrix.posDef_kacMurdockSzego`, `Matrix.posSemidef_kacMurdockSzego_of_abs_le_one`:
  strict positive definiteness for `|r| < 1` and positive semidefiniteness for `|r| ≤ 1`.
- `Matrix.not_posDef_kacMurdockSzego_one`, `Matrix.not_posSemidef_kacMurdockSzego_two`:
  boundary sharpness witnesses at `r = 1` and `r = 2`.

## References

* Swati Bhattacharya, K. V. S. Hari, Yonina C. Eldar, *Unfolding for Joint Channel Estimation
  and Symbol Detection in MIMO Communication Systems*, arXiv:2308.08917 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-! ### Kac–Murdock–Szegő matrices and exact bidiagonal congruence -/

section CommRing

variable {R : Type*}

/-- The `n × n` Kac–Murdock–Szegő geometric Toeplitz matrix with `(i, j)`-entry
`r ^ Int.natAbs ((i : ℤ) - (j : ℤ))`. -/
def kacMurdockSzego (n : ℕ) (r : R) [Monoid R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦ r ^ Int.natAbs ((i : ℤ) - (j : ℤ))

/-- Definitional formula for `Matrix.kacMurdockSzego`. -/
theorem kacMurdockSzego_def (n : ℕ) (r : R) [Monoid R] :
    kacMurdockSzego n r = Matrix.of fun i j : Fin n ↦ r ^ Int.natAbs ((i : ℤ) - (j : ℤ)) := rfl

@[simp, grind =]
theorem kacMurdockSzego_apply (n : ℕ) (r : R) [Monoid R] (i j : Fin n) :
    kacMurdockSzego n r i j = r ^ Int.natAbs ((i : ℤ) - (j : ℤ)) := rfl

/-- Diagonal entries of `kacMurdockSzego n r` equal `1`. -/
theorem kacMurdockSzego_diag (n : ℕ) (r : R) [Monoid R] (i : Fin n) :
    kacMurdockSzego n r i i = 1 := by
  simp [kacMurdockSzego]

@[simp, grind =]
theorem kacMurdockSzego_zero (n : ℕ) [MonoidWithZero R] [DecidableEq (Fin n)] :
    kacMurdockSzego n (0 : R) = 1 := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp
  · have hval : (i : ℕ) ≠ (j : ℕ) := Fin.val_injective.ne hij
    have hne : Int.natAbs ((i : ℤ) - (j : ℤ)) ≠ 0 :=
      Int.natAbs_ne_zero.mpr (by omega)
    simp [kacMurdockSzego_apply, hij, zero_pow hne]

/-- Over a commutative monoid, `kacMurdockSzego n r` is symmetric. -/
theorem isSymm_kacMurdockSzego (n : ℕ) (r : R) [CommMonoid R] :
    (kacMurdockSzego n r).IsSymm := by
  ext i j
  simp only [transpose_apply, kacMurdockSzego_apply]
  rw [← Int.natAbs_neg, neg_sub]

/-- Lower unit-bidiagonal congruence factor `L` with `L i i = 1`, `L (k + 1) k = -r`, and `0`
elsewhere. -/
def kmsLowerBidiag (n : ℕ) (r : R) [Ring R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦
    if i = j then 1 else if (i : ℕ) = (j : ℕ) + 1 then -r else 0

/-- Definitional formula for `Matrix.kmsLowerBidiag`. -/
theorem kmsLowerBidiag_def (n : ℕ) (r : R) [Ring R] :
    kmsLowerBidiag n r = Matrix.of fun i j : Fin n ↦
      if i = j then 1 else if (i : ℕ) = (j : ℕ) + 1 then -r else 0 := rfl

@[simp, grind =]
theorem kmsLowerBidiag_apply (n : ℕ) (r : R) [Ring R] (i j : Fin n) :
    kmsLowerBidiag n r i j =
      if i = j then 1 else if (i : ℕ) = (j : ℕ) + 1 then -r else 0 := rfl

/-- Diagonal entries `1, 1 - r ^ 2, ..., 1 - r ^ 2` appearing in the exact congruence of
`Matrix.kacMurdockSzego`. -/
def kmsDiag (n : ℕ) (r : R) [Ring R] (i : Fin n) : R :=
  if (i : ℕ) = 0 then 1 else 1 - r ^ 2

/-- Definitional formula for `Matrix.kmsDiag`. -/
theorem kmsDiag_def (n : ℕ) (r : R) [Ring R] (i : Fin n) :
    kmsDiag n r i = if (i : ℕ) = 0 then 1 else 1 - r ^ 2 := rfl

@[simp, grind =]
theorem kmsDiag_apply (n : ℕ) (r : R) [Ring R] (i : Fin n) :
    kmsDiag n r i = if (i : ℕ) = 0 then 1 else 1 - r ^ 2 := rfl

/-- `Matrix.kmsLowerBidiag n r` is unit lower triangular. -/
theorem isUnitLowerTriangular_kmsLowerBidiag (n : ℕ) (r : R) [Ring R] :
    (kmsLowerBidiag n r).IsUnitLowerTriangular := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ by simp⟩
  have hlt : (i : ℕ) < (j : ℕ) := hij
  have hne : i ≠ j := Fin.ne_of_lt hlt
  have hns : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
  simp [kmsLowerBidiag_apply, hne, hns]

private lemma kmsLowerBidiag_mul_apply [CommRing R] (n : ℕ) (r : R)
    (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (kmsLowerBidiag n r * M) i j =
      if (i : ℕ) = 0 then M i j
      else M i j - r * M ⟨(i : ℕ) - 1, by omega⟩ j := by
  rw [Matrix.mul_apply]
  rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
  · rw [ite_eq_left hi0, Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      have hne : (i : ℕ) ≠ (k : ℕ) + 1 := by omega
      simp [kmsLowerBidiag_apply, hki.symm, hne]
    · intro hi_abs
      exact (hi_abs (Finset.mem_univ i)).elim
  · rw [ite_eq_right hi0]
    let iPrev : Fin n := ⟨(i : ℕ) - 1, by omega⟩
    have hne_prev : i ≠ iPrev := Fin.ext_iff.not.mpr (by simp [iPrev]; omega)
    have hsum : (∑ k : Fin n, kmsLowerBidiag n r i k * M k j) =
        kmsLowerBidiag n r i iPrev * M iPrev j + kmsLowerBidiag n r i i * M i j := by
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ kmsLowerBidiag n r i k * M k j)
        (Finset.mem_univ iPrev),
        ← Finset.add_sum_erase (Finset.univ.erase iPrev) (fun k ↦ kmsLowerBidiag n r i k * M k j)
          (Finset.mem_erase.mpr ⟨hne_prev, Finset.mem_univ i⟩)]
      have hzero : ∑ k ∈ (Finset.univ.erase iPrev).erase i,
          kmsLowerBidiag n r i k * M k j = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hk
        have hki : i ≠ k := hk.1.symm
        have hkp : (i : ℕ) ≠ (k : ℕ) + 1 := by
          intro heq
          apply hk.2.1
          ext
          simp [iPrev]
          omega
        simp [kmsLowerBidiag_apply, hki, hkp]
      rw [hzero, add_zero]
    have hsucc : (i : ℕ) = (iPrev : ℕ) + 1 := by simp [iPrev]; omega
    rw [hsum, kmsLowerBidiag_apply, ite_eq_right hne_prev, ite_eq_left hsucc,
      kmsLowerBidiag_apply, ite_eq_left rfl]
    ring

private lemma natAbs_sub_eq_of_le {a b : ℕ} (hab : a ≤ b) :
    Int.natAbs ((a : ℤ) - (b : ℤ)) = b - a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hsub : ((a : ℤ) - ((a + k : ℕ) : ℤ)) = -((k : ℕ) : ℤ) := by push_cast; ring
  rw [hsub, Int.natAbs_neg, Int.natAbs_natCast, Nat.add_sub_cancel_left]

private lemma natAbs_sub_eq_of_ge {a b : ℕ} (hab : b ≤ a) :
    Int.natAbs ((a : ℤ) - (b : ℤ)) = a - b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hsub : (((b + k : ℕ) : ℤ) - (b : ℤ)) = ((k : ℕ) : ℤ) := by push_cast; ring
  rw [hsub, Int.natAbs_natCast, Nat.add_sub_cancel_left]

/-- **Exact bidiagonal LDL congruence for Kac–Murdock–Szegő matrices.** Over any commutative ring
`R`, `kmsLowerBidiag n r * kacMurdockSzego n r * (kmsLowerBidiag n r)ᵀ = diagonal (kmsDiag n r)`. -/
theorem kmsLowerBidiag_mul_kacMurdockSzego_mul_transpose [CommRing R] (n : ℕ) (r : R) :
    kmsLowerBidiag n r * kacMurdockSzego n r * (kmsLowerBidiag n r)ᵀ =
      Matrix.diagonal (kmsDiag n r) := by
  have hleft : ∀ a b : Fin n,
      (kmsLowerBidiag n r * kacMurdockSzego n r) a b =
        if (a : ℕ) ≤ (b : ℕ) then
          (if (a : ℕ) = 0 then r ^ ((b : ℕ) - (a : ℕ)) else (1 - r ^ 2) * r ^ ((b : ℕ) - (a : ℕ)))
        else 0 := by
    intro a b
    rw [kmsLowerBidiag_mul_apply]
    rcases eq_or_ne (a : ℕ) 0 with ha0 | ha0
    · rw [ite_eq_left ha0, ite_eq_left (ha0 ▸ Nat.zero_le _), ite_eq_left ha0,
        kacMurdockSzego_apply, natAbs_sub_eq_of_le (ha0 ▸ Nat.zero_le _)]
    · rw [ite_eq_right ha0, ite_eq_right ha0, kacMurdockSzego_apply, kacMurdockSzego_apply]
      by_cases hab : (a : ℕ) ≤ (b : ℕ)
      · have hprev_le : ((⟨(a : ℕ) - 1, by omega⟩ : Fin n) : ℕ) ≤ (b : ℕ) := by dsimp; omega
        rw [ite_eq_left hab, natAbs_sub_eq_of_le hab, natAbs_sub_eq_of_le hprev_le]
        have hexp : ((⟨(a : ℕ) - 1, by omega⟩ : Fin n) : ℕ) = (a : ℕ) - 1 := rfl
        rw [hexp, show (b : ℕ) - ((a : ℕ) - 1) = (b : ℕ) - (a : ℕ) + 1 by omega, pow_add, pow_one]
        ring
      · have hlt : (b : ℕ) ≤ (a : ℕ) := by omega
        have hprev_le : (b : ℕ) ≤ ((⟨(a : ℕ) - 1, by omega⟩ : Fin n) : ℕ) := by dsimp; omega
        rw [ite_eq_right hab, natAbs_sub_eq_of_ge hlt, natAbs_sub_eq_of_ge hprev_le]
        have hexp : ((⟨(a : ℕ) - 1, by omega⟩ : Fin n) : ℕ) = (a : ℕ) - 1 := rfl
        rw [hexp, show (a : ℕ) - (b : ℕ) = ((a : ℕ) - 1 - (b : ℕ)) + 1 by omega, pow_add, pow_one]
        ring
  ext i j
  rw [Matrix.mul_assoc]
  have hsymm : kacMurdockSzego n r * (kmsLowerBidiag n r)ᵀ =
      (kmsLowerBidiag n r * kacMurdockSzego n r)ᵀ := by
    rw [transpose_mul]
    exact congrArg (· * (kmsLowerBidiag n r)ᵀ) (isSymm_kacMurdockSzego n r).eq.symm
  rw [hsymm, kmsLowerBidiag_mul_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hlt : (i : ℕ) < (j : ℕ) := hij
    have h1 : ¬ ((j : ℕ) ≤ (i : ℕ)) := by omega
    rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
    · rw [ite_eq_left hi0, transpose_apply, hleft j i, ite_eq_right h1,
        diagonal_apply_ne _ hij.ne]
    · have h2 : ¬ ((j : ℕ) ≤ ((⟨(i : ℕ) - 1, by omega⟩ : Fin n) : ℕ)) := by dsimp; omega
      rw [ite_eq_right hi0, transpose_apply, transpose_apply, hleft j i,
        hleft j ⟨(i : ℕ) - 1, by omega⟩, ite_eq_right h1, ite_eq_right h2, mul_zero, sub_self,
        diagonal_apply_ne _ hij.ne]
  · rw [diagonal_apply_eq, kmsDiag_apply]
    rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
    · rw [ite_eq_left hi0, ite_eq_left hi0, transpose_apply, hleft i i, ite_eq_left le_rfl,
        ite_eq_left hi0, Nat.sub_self, pow_zero]
    · have hlt : ¬ ((i : ℕ) ≤ ((⟨(i : ℕ) - 1, by omega⟩ : Fin n) : ℕ)) := by dsimp; omega
      rw [ite_eq_right hi0, ite_eq_right hi0, transpose_apply, transpose_apply, hleft i i,
        hleft i ⟨(i : ℕ) - 1, by omega⟩, ite_eq_left le_rfl, ite_eq_right hi0, ite_eq_right hlt,
        Nat.sub_self, pow_zero, mul_one, mul_zero, sub_zero]
  · have hlt : (j : ℕ) < (i : ℕ) := hij
    have hi0 : (i : ℕ) ≠ 0 := by omega
    rw [ite_eq_right hi0, diagonal_apply_ne _ hij.ne.symm]
    simp only [transpose_apply]
    rw [hleft j i, hleft j ⟨(i : ℕ) - 1, by omega⟩]
    have h1 : (j : ℕ) ≤ (i : ℕ) := hlt.le
    have h2 : (j : ℕ) ≤ ((⟨(i : ℕ) - 1, by omega⟩ : Fin n) : ℕ) := by dsimp; omega
    rw [ite_eq_left h1, ite_eq_left h2]
    have hexp : (i : ℕ) - (j : ℕ) = (((⟨(i : ℕ) - 1, by omega⟩ : Fin n) : ℕ) - (j : ℕ)) + 1 := by
      dsimp; omega
    rw [hexp, pow_add, pow_one]
    rcases eq_or_ne (j : ℕ) 0 with hj0 | hj0
    · simp only [hj0, ↓reduceIte]; ring
    · simp only [hj0, ↓reduceIte]; ring

end CommRing

/-! ### Positive definiteness and boundary sharpness over `ℝ` and `ℂ` -/

section PosDef

open scoped ComplexOrder

variable {𝕜 : Type*} [RCLike 𝕜]

/-- For every `n : ℕ` and every `r : ℝ` with `|r| ≤ 1`, the `n × n` Kac–Murdock–Szegő matrix
`kacMurdockSzego n (r : 𝕜)` is Hermitian positive semidefinite. -/
theorem posSemidef_kacMurdockSzego_of_abs_le_one (n : ℕ) {r : ℝ} (hr : |r| ≤ 1) :
    (kacMurdockSzego n (r : 𝕜)).PosSemidef := by
  let L : Matrix (Fin n) (Fin n) 𝕜 := kmsLowerBidiag n (r : 𝕜)
  have hL : L.IsUnitLowerTriangular := isUnitLowerTriangular_kmsLowerBidiag n (r : 𝕜)
  have hLH : Lᴴ = Lᵀ := by
    ext i j
    simp only [L, conjTranspose_apply, transpose_apply, kmsLowerBidiag_apply]
    split_ifs <;> simp
  have hcong : L * kacMurdockSzego n (r : 𝕜) * Lᴴ = Matrix.diagonal (kmsDiag n (r : 𝕜)) := by
    rw [hLH]
    exact kmsLowerBidiag_mul_kacMurdockSzego_mul_transpose n (r : 𝕜)
  have hD : (Matrix.diagonal (kmsDiag n (r : 𝕜))).PosSemidef := by
    refine PosSemidef.diagonal fun i ↦ ?_
    rw [kmsDiag_apply]
    split_ifs
    · exact zero_le_one
    · have hr2 : 0 ≤ 1 - r ^ 2 := by nlinarith [abs_le.mp hr]
      rw [show (1 : 𝕜) - (r : 𝕜) ^ 2 = ((1 - r ^ 2 : ℝ) : 𝕜) by push_cast; rfl]
      exact RCLike.ofReal_nonneg.mpr hr2
  have hT : kacMurdockSzego n (r : 𝕜) = L⁻¹ * Matrix.diagonal (kmsDiag n (r : 𝕜)) * (L⁻¹)ᴴ := by
    have hdetL : IsUnit L.det := hL.isUnit_det
    calc kacMurdockSzego n (r : 𝕜)
        = (L⁻¹ * L) * kacMurdockSzego n (r : 𝕜) * (Lᴴ * (Lᴴ)⁻¹) := by
            rw [nonsing_inv_mul L hdetL, mul_nonsing_inv Lᴴ (by simpa using hdetL.star),
              Matrix.one_mul, Matrix.mul_one]
      _ = L⁻¹ * (L * kacMurdockSzego n (r : 𝕜) * Lᴴ) * (L⁻¹)ᴴ := by
            rw [conjTranspose_nonsing_inv]
            simp only [Matrix.mul_assoc]
      _ = L⁻¹ * Matrix.diagonal (kmsDiag n (r : 𝕜)) * (L⁻¹)ᴴ := by rw [hcong]
  rw [hT]
  exact hD.mul_mul_conjTranspose_same L⁻¹

/-- **Strict positive definiteness of Kac–Murdock–Szegő correlation matrices.** For every `n : ℕ`
and every `r : ℝ` with `|r| < 1`, the `n × n` matrix `kacMurdockSzego n (r : 𝕜)` is Hermitian
positive definite. -/
theorem posDef_kacMurdockSzego (n : ℕ) {r : ℝ} (hr : |r| < 1) :
    (kacMurdockSzego n (r : 𝕜)).PosDef := by
  have hpsd : (kacMurdockSzego n (r : 𝕜)).PosSemidef :=
    posSemidef_kacMurdockSzego_of_abs_le_one n hr.le
  refine hpsd.posDef_iff_isUnit.mpr ?_
  let L : Matrix (Fin n) (Fin n) 𝕜 := kmsLowerBidiag n (r : 𝕜)
  have hL : L.IsUnitLowerTriangular := isUnitLowerTriangular_kmsLowerBidiag n (r : 𝕜)
  have hLH : Lᴴ = Lᵀ := by
    ext i j
    simp only [L, conjTranspose_apply, transpose_apply, kmsLowerBidiag_apply]
    split_ifs <;> simp
  have hcong : L * kacMurdockSzego n (r : 𝕜) * Lᴴ = Matrix.diagonal (kmsDiag n (r : 𝕜)) := by
    rw [hLH]
    exact kmsLowerBidiag_mul_kacMurdockSzego_mul_transpose n (r : 𝕜)
  have hD : (Matrix.diagonal (kmsDiag n (r : 𝕜))).PosDef := by
    refine PosDef.diagonal fun i ↦ ?_
    rw [kmsDiag_apply]
    split_ifs
    · exact zero_lt_one
    · have hr2 : 0 < 1 - r ^ 2 := by nlinarith [abs_lt.mp hr]
      rw [show (1 : 𝕜) - (r : 𝕜) ^ 2 = ((1 - r ^ 2 : ℝ) : 𝕜) by push_cast; rfl]
      exact RCLike.ofReal_pos.mpr hr2
  have hunitProd : IsUnit (L * kacMurdockSzego n (r : 𝕜) * Lᴴ) := hcong ▸ hD.isUnit
  have hU : IsUnit L := hL.isUnit
  exact hU.mul_left_iff.mp (hU.star.mul_right_iff.mp hunitProd)

end PosDef

/-! ### Boundary sharpness witnesses (`|r| = 1` and `|r| > 1`) -/

section Witnesses

/-- **Boundary sharpness witness (`r = 1`).** For every `n ≥ 2`, the all-ones Kac–Murdock–Szegő
matrix `kacMurdockSzego n (1 : ℝ)` is positive semidefinite yet not positive definite. -/
theorem not_posDef_kacMurdockSzego_one {n : ℕ} (hn : 2 ≤ n) :
    (kacMurdockSzego n (1 : ℝ)).PosSemidef ∧ ¬ (kacMurdockSzego n (1 : ℝ)).PosDef := by
  have hr1 : |(1 : ℝ)| ≤ 1 := by norm_num
  refine ⟨posSemidef_kacMurdockSzego_of_abs_le_one n hr1, fun hpd ↦ ?_⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let v : Fin n → ℝ := fun i ↦ if i = i0 then 1 else if i = i1 then -1 else 0
  have hv : v ≠ 0 := fun h0 ↦ by
    have h := congr_fun h0 i0
    simp [v] at h
  have hpos := hpd.dotProduct_mulVec_pos hv
  have h01 : i0 ≠ i1 := Fin.ext_iff.not.mpr (by simp [i0, i1])
  have hquad : star v ⬝ᵥ kacMurdockSzego n (1 : ℝ) *ᵥ v = 0 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, kacMurdockSzego_apply, one_pow, one_mul]
    have hvsum : ∑ i : Fin n, v i = 0 := by
      rw [← Finset.add_sum_erase Finset.univ v (Finset.mem_univ i0),
        ← Finset.add_sum_erase (Finset.univ.erase i0) v
          (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, v i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hi
        simp [v, hi.1, hi.2.1]
      simp [v, h01.symm, hrest]
    simp only [hvsum, mul_zero, Finset.sum_const_zero]
  linarith

/-- **Boundary sharpness witness (`r = 2`).** For every `n ≥ 2`, `kacMurdockSzego n (2 : ℝ)` is
not positive semidefinite. -/
theorem not_posSemidef_kacMurdockSzego_two {n : ℕ} (hn : 2 ≤ n) :
    ¬ (kacMurdockSzego n (2 : ℝ)).PosSemidef := by
  intro hpsd
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let v : Fin n → ℝ := fun i ↦ if i = i0 then 2 else if i = i1 then -1 else 0
  have hnonneg := hpsd.dotProduct_mulVec_nonneg v
  have h01 : i0 ≠ i1 := Fin.ext_iff.not.mpr (by simp [i0, i1])
  have hinner : ∀ x : Fin n,
      (∑ j : Fin n, kacMurdockSzego n (2 : ℝ) x j * v j) =
        2 * kacMurdockSzego n (2 : ℝ) x i0 - kacMurdockSzego n (2 : ℝ) x i1 := by
    intro x
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ kacMurdockSzego n (2 : ℝ) x j * v j)
      (Finset.mem_univ i0),
      ← Finset.add_sum_erase (Finset.univ.erase i0)
        (fun j ↦ kacMurdockSzego n (2 : ℝ) x j * v j)
        (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase i0).erase i1,
        kacMurdockSzego n (2 : ℝ) x j * v j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hj
      simp [v, hj.1, hj.2.1]
    simp only [v, ↓reduceIte, h01.symm, hrest, add_zero]
    ring
  have hquad : star v ⬝ᵥ kacMurdockSzego n (2 : ℝ) *ᵥ v = -3 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, hinner]
    rw [← Finset.add_sum_erase Finset.univ
      (fun i ↦ v i * (2 * kacMurdockSzego n (2 : ℝ) i i0 - kacMurdockSzego n (2 : ℝ) i i1))
      (Finset.mem_univ i0),
      ← Finset.add_sum_erase (Finset.univ.erase i0)
        (fun i ↦ v i * (2 * kacMurdockSzego n (2 : ℝ) i i0 - kacMurdockSzego n (2 : ℝ) i i1))
        (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1,
        v i * (2 * kacMurdockSzego n (2 : ℝ) i i0 - kacMurdockSzego n (2 : ℝ) i i1) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hi
      simp [v, hi.1, hi.2.1]
    rw [hrest, add_zero]
    simp only [v, ↓reduceIte, h01.symm, kacMurdockSzego_apply, i0, i1]
    norm_num
  linarith

end Witnesses

end Matrix
