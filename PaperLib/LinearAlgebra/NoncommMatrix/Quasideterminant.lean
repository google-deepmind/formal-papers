/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PaperLib.LinearAlgebra.NoncommMatrix.DivisionRingRank

/-!
# Gelfand–Retakh Quasideterminants over Associative Rings

This module develops the theory of Gelfand–Retakh quasideterminants $|A|_{p,q}$ for matrices
$A \in M_{n+1}(R)$ over an arbitrary associative unital ring $R$:
$$|A|_{p,q} = a_{p,q} - r_p (A^{p,q})^{-1} c_q,$$
where $A^{p,q} \in M_n(R)$ is obtained from $A$ by deleting row $p$ and column $q$, $r_p$ is the
deleted row without entry $(p,q)$, and $c_q$ is the deleted column without entry $(p,q)$.

## Main declarations

* `Matrix.minorSubmatrix`, `Matrix.deletedRow`, `Matrix.deletedCol`: deleted $n \times n$
  submatrix $A^{p,q}$, row vector $r_p$, and column vector $c_q$.
* `Matrix.quasiDetWith`, `Matrix.quasiDet`: explicit-inverse and canonical `Ring.inverse`
  Gelfand–Retakh quasideterminant $|A|_{p,q}$, with `Matrix.quasiDet_eq_of_mul_eq_one` and
  `Matrix.ringHom_map_quasiDet`.
* `Matrix.quasiDet_fin_one`, `Matrix.quasiDet_fin_two_lowerLeft`,
  `Matrix.quasiDet_fin_two_lowerRight`, `Matrix.quasiDet_fin_two_topLeft`,
  `Matrix.quasiDet_fin_two_topRight`: $1 \times 1$ and $2 \times 2$ explicit formulas.
* `Matrix.antiDiagBlockInv`, `Matrix.finTwo_mul_antiDiagBlockInv`,
  `Matrix.antiDiagBlockInv_mul_finTwo`, `Matrix.isUnit_finTwo_of_antiDiag_schur`:
  noncommutative $2 \times 2$ Schur-complement inverses for anti-diagonal pivots.
* `Matrix.quasiDet_fin_three_dodgson`, `Matrix.quasiDet_fin_three_dodgson_upperRight`:
  Gelfand–Retakh Dodgson condensation for $3 \times 3$ matrices over arbitrary associative rings.
* `Matrix.quasiDet_lowerTriangularUnipotent_mul`,
  `Matrix.upperRightSubmatrix_lowerTriangularUnipotent_mul`: invariance of lower-left
  quasideterminants and upper-right flag coordinates under left multiplication by lower-triangular
  unipotent matrices.
* `Matrix.quasiDet_fin_two_lowerLeft_comm`, `Matrix.exists_quasiDet_noncomm_witness`:
  commutative minor-ratio specialization and a noncommutative witness over $M_2(\mathbb{Q})$.

## References

* Dmitry V. Talalaev, *RE-algebras, quasi-determinants and the full Toda system*,
  arXiv:2406.07434 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

section Basic

variable {R : Type*} {n : ℕ}

/-- The `n × n` submatrix `A^{p, q}` obtained from `A : Matrix (Fin (n + 1)) (Fin (n + 1)) R`
by deleting row `p` and column `q`. -/
def minorSubmatrix (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (p q : Fin (n + 1)) :
    Matrix (Fin n) (Fin n) R :=
  A.submatrix p.succAbove q.succAbove

/-- Definitional expansion of `Matrix.minorSubmatrix`. -/
theorem minorSubmatrix_def (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (p q : Fin (n + 1)) :
    A.minorSubmatrix p q = A.submatrix p.succAbove q.succAbove := rfl

@[simp, grind =]
theorem minorSubmatrix_apply (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (p q : Fin (n + 1))
    (i j : Fin n) : A.minorSubmatrix p q i j = A (p.succAbove i) (q.succAbove j) := rfl

/-- The deleted `p`-th row vector of `A` omitting entry `(p, q)`. -/
def deletedRow (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (p q : Fin (n + 1)) : Fin n → R :=
  fun j ↦ A p (q.succAbove j)

/-- Definitional expansion of `Matrix.deletedRow`. -/
theorem deletedRow_def (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (p q : Fin (n + 1)) :
    A.deletedRow p q = fun j ↦ A p (q.succAbove j) := rfl

@[simp, grind =]
theorem deletedRow_apply (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (p q : Fin (n + 1))
    (j : Fin n) : A.deletedRow p q j = A p (q.succAbove j) := rfl

/-- The deleted `q`-th column vector of `A` omitting entry `(p, q)`. -/
def deletedCol (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (p q : Fin (n + 1)) : Fin n → R :=
  fun i ↦ A (p.succAbove i) q

/-- Definitional expansion of `Matrix.deletedCol`. -/
theorem deletedCol_def (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (p q : Fin (n + 1)) :
    A.deletedCol p q = fun i ↦ A (p.succAbove i) q := rfl

@[simp, grind =]
theorem deletedCol_apply (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (p q : Fin (n + 1))
    (i : Fin n) : A.deletedCol p q i = A (p.succAbove i) q := rfl

section RingOps

variable [Ring R]

/-- Gelfand–Retakh quasideterminant `|A|_{p, q} = A p q - r_p * B * c_q` computed with a
supplied inverse matrix `B` for `A.minorSubmatrix p q`. -/
def quasiDetWith (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (p q : Fin (n + 1))
    (B : Matrix (Fin n) (Fin n) R) : R :=
  A p q - A.deletedRow p q ⬝ᵥ (B *ᵥ A.deletedCol p q)

/-- Definitional expansion of `Matrix.quasiDetWith`. -/
theorem quasiDetWith_def (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (p q : Fin (n + 1))
    (B : Matrix (Fin n) (Fin n) R) :
    A.quasiDetWith p q B = A p q - A.deletedRow p q ⬝ᵥ (B *ᵥ A.deletedCol p q) := rfl

/-- Canonical Gelfand–Retakh quasideterminant `|A|_{p, q}` of `A` at index `(p, q)`, using
`Ring.inverse (A.minorSubmatrix p q)`. -/
noncomputable def quasiDet (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (p q : Fin (n + 1)) : R :=
  A.quasiDetWith p q (Ring.inverse (A.minorSubmatrix p q))

/-- Definitional expansion of `Matrix.quasiDet`. -/
theorem quasiDet_def (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (p q : Fin (n + 1)) :
    A.quasiDet p q =
      A p q - A.deletedRow p q ⬝ᵥ (Ring.inverse (A.minorSubmatrix p q) *ᵥ A.deletedCol p q) :=
  rfl

/-- Evaluation of `Matrix.quasiDet` when an explicit two-sided inverse `B` of `A.minorSubmatrix p q`
is given. -/
theorem quasiDet_eq_of_mul_eq_one (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (p q : Fin (n + 1))
    (B : Matrix (Fin n) (Fin n) R)
    (h₁ : A.minorSubmatrix p q * B = 1) (h₂ : B * A.minorSubmatrix p q = 1) :
    A.quasiDet p q = A p q - A.deletedRow p q ⬝ᵥ (B *ᵥ A.deletedCol p q) := by
  have hu : Ring.inverse (A.minorSubmatrix p q) = B :=
    Ring.inverse_unit ⟨A.minorSubmatrix p q, B, h₁, h₂⟩
  rw [quasiDet_def, hu]

/-- Evaluation of `Matrix.quasiDet` when `A.minorSubmatrix p q` is bundled as a unit `u`. -/
theorem quasiDet_eq_of_unit (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (p q : Fin (n + 1))
    (u : (Matrix (Fin n) (Fin n) R)ˣ) (hu : (u : Matrix (Fin n) (Fin n) R) = A.minorSubmatrix p q) :
    A.quasiDet p q =
      A p q - A.deletedRow p q ⬝ᵥ (((u⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) :
        Matrix (Fin n) (Fin n) R) *ᵥ A.deletedCol p q) := by
  apply quasiDet_eq_of_mul_eq_one A p q ((u⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : _)
  · rw [← hu, Units.mul_inv]
  · rw [← hu, Units.inv_mul]

/-- Unital ring homomorphisms preserve `Matrix.quasiDet` whenever the deleted minor submatrix is a
unit. -/
theorem ringHom_map_quasiDet {S : Type*} [Ring S] (f : R →+* S)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (p q : Fin (n + 1))
    (hu : IsUnit (A.minorSubmatrix p q)) :
    f (A.quasiDet p q) = (f.mapMatrix A).quasiDet p q := by
  rcases hu with ⟨u, hu⟩
  have h₁ : f.mapMatrix (A.minorSubmatrix p q) *
      f.mapMatrix ((u⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) = 1 := by
    rw [← hu, ← map_mul, Units.mul_inv, map_one]
  have h₂ : f.mapMatrix ((u⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) *
      f.mapMatrix (A.minorSubmatrix p q) = 1 := by
    rw [← hu, ← map_mul, Units.inv_mul, map_one]
  have hmap_sub : (f.mapMatrix A).minorSubmatrix p q = f.mapMatrix (A.minorSubmatrix p q) := by
    ext i j
    simp [minorSubmatrix_apply]
  rw [quasiDet_eq_of_unit A p q u hu,
    quasiDet_eq_of_mul_eq_one (f.mapMatrix A) p q
      (f.mapMatrix ((u⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R))
      (hmap_sub ▸ h₁) (hmap_sub ▸ h₂)]
  simp only [map_sub, dotProduct, mulVec, map_sum, map_mul, RingHom.mapMatrix_apply,
    Matrix.map_apply, deletedRow_apply, deletedCol_apply]

end RingOps

end Basic

/-! ### Small-size (`1 × 1` and `2 × 2`) quasideterminants and submatrices -/

section SmallMatrices

variable {R : Type*}

/-- Helper `2 × 2` submatrix extractor at explicit row indices `(r₀, r₁)` and column indices
`(c₀, c₁)`. -/
def finTwoSubmatrix {m n : Type*} (A : Matrix m n R) (r₀ r₁ : m) (c₀ c₁ : n) :
    Matrix (Fin 2) (Fin 2) R :=
  of fun i j ↦ A (if i = 0 then r₀ else r₁) (if j = 0 then c₀ else c₁)

/-- Definitional expansion of `Matrix.finTwoSubmatrix`. -/
theorem finTwoSubmatrix_def {m n : Type*} (A : Matrix m n R) (r₀ r₁ : m) (c₀ c₁ : n) :
    A.finTwoSubmatrix r₀ r₁ c₀ c₁ =
      of fun i j ↦ A (if i = 0 then r₀ else r₁) (if j = 0 then c₀ else c₁) := rfl

@[simp, grind =]
theorem finTwoSubmatrix_apply {m n : Type*} (A : Matrix m n R) (r₀ r₁ : m) (c₀ c₁ : n)
    (i j : Fin 2) :
    A.finTwoSubmatrix r₀ r₁ c₀ c₁ i j = A (if i = 0 then r₀ else r₁) (if j = 0 then c₀ else c₁) :=
  rfl

section SmallRing

variable [Ring R]

/-- Unconditional quasideterminant of a `1 × 1` matrix: `|A|_{0, 0} = A 0 0`. -/
@[simp, grind =]
theorem quasiDet_fin_one (A : Matrix (Fin 1) (Fin 1) R) : A.quasiDet 0 0 = A 0 0 := by
  have h₁ : A.minorSubmatrix 0 0 * (1 : Matrix (Fin 0) (Fin 0) R) = 1 := by
    ext i; exact Fin.elim0 i
  have h₂ : (1 : Matrix (Fin 0) (Fin 0) R) * A.minorSubmatrix 0 0 = 1 := by
    ext i; exact Fin.elim0 i
  rw [quasiDet_eq_of_mul_eq_one A 0 0 1 h₁ h₂]
  simp [dotProduct]

private theorem finOne_mul_eq_one {a b : R} (h : a * b = 1) :
    (of (fun _ _ : Fin 1 ↦ a)) * (of (fun _ _ : Fin 1 ↦ b)) = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, h]

/-- Lower-left `2 × 2` quasideterminant `|A|_{1, 0} = A 1 0 - A 1 1 * v * A 0 0` when `v` is a
two-sided inverse of `A 0 1`. -/
theorem quasiDet_fin_two_lowerLeft (A : Matrix (Fin 2) (Fin 2) R) {v : R}
    (h₁ : A 0 1 * v = 1) (h₂ : v * A 0 1 = 1) :
    A.quasiDet 1 0 = A 1 0 - A 1 1 * v * A 0 0 := by
  have hm : A.minorSubmatrix 1 0 = of (fun _ _ : Fin 1 ↦ A 0 1) := by
    ext i j; fin_cases i; fin_cases j; rfl
  rw [quasiDet_eq_of_mul_eq_one A 1 0 (of fun _ _ ↦ v)
    (hm ▸ finOne_mul_eq_one h₁) (hm ▸ finOne_mul_eq_one h₂)]
  simp [dotProduct, mulVec, mul_assoc]

/-- Lower-right `2 × 2` quasideterminant `|A|_{1, 1} = A 1 1 - A 1 0 * v * A 0 1` when `v` is a
two-sided inverse of `A 0 0`. -/
theorem quasiDet_fin_two_lowerRight (A : Matrix (Fin 2) (Fin 2) R) {v : R}
    (h₁ : A 0 0 * v = 1) (h₂ : v * A 0 0 = 1) :
    A.quasiDet 1 1 = A 1 1 - A 1 0 * v * A 0 1 := by
  have hm : A.minorSubmatrix 1 1 = of (fun _ _ : Fin 1 ↦ A 0 0) := by
    ext i j; fin_cases i; fin_cases j; rfl
  rw [quasiDet_eq_of_mul_eq_one A 1 1 (of fun _ _ ↦ v)
    (hm ▸ finOne_mul_eq_one h₁) (hm ▸ finOne_mul_eq_one h₂)]
  simp [dotProduct, mulVec, mul_assoc]

/-- Top-left `2 × 2` quasideterminant `|A|_{0, 0} = A 0 0 - A 0 1 * v * A 1 0` when `v` is a
two-sided inverse of `A 1 1`. -/
theorem quasiDet_fin_two_topLeft (A : Matrix (Fin 2) (Fin 2) R) {v : R}
    (h₁ : A 1 1 * v = 1) (h₂ : v * A 1 1 = 1) :
    A.quasiDet 0 0 = A 0 0 - A 0 1 * v * A 1 0 := by
  have hm : A.minorSubmatrix 0 0 = of (fun _ _ : Fin 1 ↦ A 1 1) := by
    ext i j; fin_cases i; fin_cases j; rfl
  rw [quasiDet_eq_of_mul_eq_one A 0 0 (of fun _ _ ↦ v)
    (hm ▸ finOne_mul_eq_one h₁) (hm ▸ finOne_mul_eq_one h₂)]
  simp [dotProduct, mulVec, mul_assoc]

/-- Top-right `2 × 2` quasideterminant `|A|_{0, 1} = A 0 1 - A 0 0 * v * A 1 1` when `v` is a
two-sided inverse of `A 1 0`. -/
theorem quasiDet_fin_two_topRight (A : Matrix (Fin 2) (Fin 2) R) {v : R}
    (h₁ : A 1 0 * v = 1) (h₂ : v * A 1 0 = 1) :
    A.quasiDet 0 1 = A 0 1 - A 0 0 * v * A 1 1 := by
  have hm : A.minorSubmatrix 0 1 = of (fun _ _ : Fin 1 ↦ A 1 0) := by
    ext i j; fin_cases i; fin_cases j; rfl
  rw [quasiDet_eq_of_mul_eq_one A 0 1 (of fun _ _ ↦ v)
    (hm ▸ finOne_mul_eq_one h₁) (hm ▸ finOne_mul_eq_one h₂)]
  simp [dotProduct, mulVec, mul_assoc]

/-! ### Noncommutative `2 × 2` Schur-complement inversion and `3 × 3` Dodgson condensation -/

/-- Explicit inverse of a `2 × 2` matrix `[[a, b], [c, d]]` over an arbitrary ring `R` using
two-sided inverses `bInv` of the upper-right pivot `b` and `sInv` of the lower-left Schur
complement `c - d * bInv * a`. -/
def antiDiagBlockInv (a bInv d sInv : R) : Matrix (Fin 2) (Fin 2) R :=
  of fun i j ↦ match i, j with
    | 0, 0 => -(sInv * d * bInv)
    | 0, 1 => sInv
    | 1, 0 => bInv + bInv * a * sInv * d * bInv
    | 1, 1 => -(bInv * a * sInv)

/-- Definitional expansion of `Matrix.antiDiagBlockInv`. -/
theorem antiDiagBlockInv_def (a bInv d sInv : R) :
    antiDiagBlockInv a bInv d sInv =
      of fun i j ↦ match i, j with
        | 0, 0 => -(sInv * d * bInv)
        | 0, 1 => sInv
        | 1, 0 => bInv + bInv * a * sInv * d * bInv
        | 1, 1 => -(bInv * a * sInv) := rfl

@[simp, grind =]
theorem antiDiagBlockInv_apply (a bInv d sInv : R) (i j : Fin 2) :
    antiDiagBlockInv a bInv d sInv i j = match i, j with
      | 0, 0 => -(sInv * d * bInv)
      | 0, 1 => sInv
      | 1, 0 => bInv + bInv * a * sInv * d * bInv
      | 1, 1 => -(bInv * a * sInv) := rfl

private theorem mul_antiDiag_aux (a b bInv c d sInv : R)
    (hb : b * bInv = 1) (hs : (c - d * bInv * a) * sInv = 1) :
    a * -(sInv * d * bInv) + b * (bInv + bInv * a * sInv * d * bInv) = 1 ∧
    a * sInv + b * -(bInv * a * sInv) = 0 ∧
    c * -(sInv * d * bInv) + d * (bInv + bInv * a * sInv * d * bInv) = 0 ∧
    c * sInv + d * -(bInv * a * sInv) = 1 := by
  have h1 : a * -(sInv * d * bInv) + b * (bInv + bInv * a * sInv * d * bInv) = 1 := by
    calc a * -(sInv * d * bInv) + b * (bInv + bInv * a * sInv * d * bInv)
        = -(a * sInv * d * bInv) + b * bInv + (b * bInv) * a * sInv * d * bInv := by
          simp only [mul_add, mul_neg, ← mul_assoc]; abel
      _ = -(a * sInv * d * bInv) + 1 + a * sInv * d * bInv := by rw [hb, one_mul]
      _ = 1 := by abel
  have h2 : a * sInv + b * -(bInv * a * sInv) = 0 := by
    calc a * sInv + b * -(bInv * a * sInv)
        = a * sInv - (b * bInv) * a * sInv := by
          simp only [sub_eq_add_neg, mul_neg, ← mul_assoc]
      _ = a * sInv - a * sInv := by rw [hb, one_mul]
      _ = 0 := sub_self _
  have h4 : c * sInv + d * -(bInv * a * sInv) = 1 := by
    calc c * sInv + d * -(bInv * a * sInv)
        = (c - d * bInv * a) * sInv := by
          simp only [sub_eq_add_neg, add_mul, mul_neg, neg_mul, ← mul_assoc]
      _ = 1 := hs
  have h3 : c * -(sInv * d * bInv) + d * (bInv + bInv * a * sInv * d * bInv) = 0 := by
    calc c * -(sInv * d * bInv) + d * (bInv + bInv * a * sInv * d * bInv)
        = (1 - (c * sInv + d * -(bInv * a * sInv))) * (d * bInv) := by
          simp only [sub_eq_add_neg, one_mul, add_mul, mul_add, mul_neg, neg_mul, ← mul_assoc]
          abel
      _ = (1 - 1) * (d * bInv) := by rw [h4]
      _ = 0 := by rw [sub_self, zero_mul]
  exact ⟨h1, h2, h3, h4⟩

private theorem antiDiag_mul_aux (a b bInv c d sInv : R)
    (hb : bInv * b = 1) (hs : sInv * (c - d * bInv * a) = 1) :
    -(sInv * d * bInv) * a + sInv * c = 1 ∧
    -(sInv * d * bInv) * b + sInv * d = 0 ∧
    (bInv + bInv * a * sInv * d * bInv) * a + -(bInv * a * sInv) * c = 0 ∧
    (bInv + bInv * a * sInv * d * bInv) * b + -(bInv * a * sInv) * d = 1 := by
  have h1 : -(sInv * d * bInv) * a + sInv * c = 1 := by
    calc -(sInv * d * bInv) * a + sInv * c
        = sInv * (c - d * bInv * a) := by
          simp only [sub_eq_add_neg, mul_add, mul_neg, neg_mul, ← mul_assoc]; abel
      _ = 1 := hs
  have h2 : -(sInv * d * bInv) * b + sInv * d = 0 := by
    calc -(sInv * d * bInv) * b + sInv * d
        = -(sInv * d * (bInv * b)) + sInv * d := by simp only [neg_mul, mul_assoc]
      _ = -(sInv * d) + sInv * d := by rw [hb, mul_one]
      _ = 0 := neg_add_cancel _
  have h3 : (bInv + bInv * a * sInv * d * bInv) * a + -(bInv * a * sInv) * c = 0 := by
    calc (bInv + bInv * a * sInv * d * bInv) * a + -(bInv * a * sInv) * c
        = (bInv * a) * (1 - (-(sInv * d * bInv) * a + sInv * c)) := by
          simp only [sub_eq_add_neg, mul_one, add_mul, mul_add, mul_neg, neg_mul, ← mul_assoc]
          abel
      _ = (bInv * a) * (1 - 1) := by rw [h1]
      _ = 0 := by rw [sub_self, mul_zero]
  have h4 : (bInv + bInv * a * sInv * d * bInv) * b + -(bInv * a * sInv) * d = 1 := by
    calc (bInv + bInv * a * sInv * d * bInv) * b + -(bInv * a * sInv) * d
        = bInv * b + bInv * a * sInv * d * (bInv * b) - bInv * a * sInv * d := by
          simp only [sub_eq_add_neg, add_mul, neg_mul, ← mul_assoc]
      _ = 1 + bInv * a * sInv * d - bInv * a * sInv * d := by rw [hb, mul_one]
      _ = 1 := add_sub_cancel_right _ _
  exact ⟨h1, h2, h3, h4⟩

/-- Right inverse identity for `Matrix.antiDiagBlockInv` over an arbitrary associative ring `R`. -/
theorem finTwo_mul_antiDiagBlockInv (M : Matrix (Fin 2) (Fin 2) R) {bInv sInv : R}
    (hb : M 0 1 * bInv = 1) (hs : (M 1 0 - M 1 1 * bInv * M 0 0) * sInv = 1) :
    M * antiDiagBlockInv (M 0 0) bInv (M 1 1) sInv = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := mul_antiDiag_aux (M 0 0) (M 0 1) bInv (M 1 0) (M 1 1) sInv hb hs
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h1
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h2
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h3
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h4

/-- Left inverse identity for `Matrix.antiDiagBlockInv` over an arbitrary associative ring `R`. -/
theorem antiDiagBlockInv_mul_finTwo (M : Matrix (Fin 2) (Fin 2) R) {bInv sInv : R}
    (hb : bInv * M 0 1 = 1) (hs : sInv * (M 1 0 - M 1 1 * bInv * M 0 0) = 1) :
    antiDiagBlockInv (M 0 0) bInv (M 1 1) sInv * M = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := antiDiag_mul_aux (M 0 0) (M 0 1) bInv (M 1 0) (M 1 1) sInv hb hs
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h1
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h2
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h3
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h4

/-- A `2 × 2` matrix over an arbitrary ring `R` is a unit whenever its upper-right entry `M 0 1`
and its lower-left Schur complement `M 1 0 - M 1 1 * bInv * M 0 0` are two-sided invertible. -/
theorem isUnit_finTwo_of_antiDiag_schur (M : Matrix (Fin 2) (Fin 2) R) {bInv sInv : R}
    (hb₁ : M 0 1 * bInv = 1) (hb₂ : bInv * M 0 1 = 1)
    (hs₁ : (M 1 0 - M 1 1 * bInv * M 0 0) * sInv = 1)
    (hs₂ : sInv * (M 1 0 - M 1 1 * bInv * M 0 0) = 1) :
    IsUnit M :=
  ⟨⟨M, antiDiagBlockInv (M 0 0) bInv (M 1 1) sInv,
    finTwo_mul_antiDiagBlockInv M hb₁ hs₁,
    antiDiagBlockInv_mul_finTwo M hb₂ hs₂⟩, rfl⟩

/-- Gelfand–Retakh Dodgson condensation for `3 × 3` matrices (anti-diagonal pivot form):
when `A 0 2`, `A 1 2`, and the `2 × 2` lower-left submatrix quasideterminant
`Δ¹²₂₃ = A 1 1 - A 1 2 * cInv * A 0 1` admit two-sided inverses `cInv, bInv, sInv`, the minor
submatrix `A.minorSubmatrix 2 0` is a unit and
`|A|_{2, 0} = Δ²³₁₃ - Δ²³₂₃ * sInv * Δ¹²₁₃`, where
`Δ²³₁₃ = A 2 0 - A 2 2 * bInv * A 1 0`,
`Δ²³₂₃ = A 2 1 - A 2 2 * bInv * A 1 1`, and
`Δ¹²₁₃ = A 1 0 - A 1 2 * cInv * A 0 0`. -/
theorem quasiDet_fin_three_dodgson (A : Matrix (Fin 3) (Fin 3) R) {cInv bInv sInv : R}
    (hc₁ : A 0 2 * cInv = 1) (hc₂ : cInv * A 0 2 = 1)
    (hb₁ : A 1 2 * bInv = 1) (hb₂ : bInv * A 1 2 = 1)
    (hs₁ : (A 1 1 - A 1 2 * cInv * A 0 1) * sInv = 1)
    (hs₂ : sInv * (A 1 1 - A 1 2 * cInv * A 0 1) = 1) :
    IsUnit (A.minorSubmatrix 2 0) ∧
      A.quasiDet 2 0 =
        (A.finTwoSubmatrix 1 2 0 2).quasiDet 1 0 -
          (A.finTwoSubmatrix 1 2 1 2).quasiDet 1 0 * sInv *
            (A.finTwoSubmatrix 0 1 0 2).quasiDet 1 0 := by
  have hm00 : A.minorSubmatrix 2 0 0 0 = A 0 1 := rfl
  have hm01 : A.minorSubmatrix 2 0 0 1 = A 0 2 := rfl
  have hm10 : A.minorSubmatrix 2 0 1 0 = A 1 1 := rfl
  have hm11 : A.minorSubmatrix 2 0 1 1 = A 1 2 := rfl
  let B := antiDiagBlockInv (A 0 1) cInv (A 1 2) sInv
  have hMul₁ : A.minorSubmatrix 2 0 * B = 1 := by
    refine finTwo_mul_antiDiagBlockInv (A.minorSubmatrix 2 0) ?_ ?_
    · rw [hm01]; exact hc₁
    · rw [hm10, hm11, hm00]; exact hs₁
  have hMul₂ : B * A.minorSubmatrix 2 0 = 1 := by
    refine antiDiagBlockInv_mul_finTwo (A.minorSubmatrix 2 0) ?_ ?_
    · rw [hm01]; exact hc₂
    · rw [hm10, hm11, hm00]; exact hs₂
  refine ⟨⟨⟨A.minorSubmatrix 2 0, B, hMul₁, hMul₂⟩, rfl⟩, ?_⟩
  rw [quasiDet_eq_of_mul_eq_one A 2 0 B hMul₁ hMul₂]
  have h23_13 : (A.finTwoSubmatrix 1 2 0 2).quasiDet 1 0 = A 2 0 - A 2 2 * bInv * A 1 0 :=
    quasiDet_fin_two_lowerLeft _ hb₁ hb₂
  have h23_23 : (A.finTwoSubmatrix 1 2 1 2).quasiDet 1 0 = A 2 1 - A 2 2 * bInv * A 1 1 :=
    quasiDet_fin_two_lowerLeft _ hb₁ hb₂
  have h12_13 : (A.finTwoSubmatrix 0 1 0 2).quasiDet 1 0 = A 1 0 - A 1 2 * cInv * A 0 0 :=
    quasiDet_fin_two_lowerLeft _ hc₁ hc₂
  rw [h23_13, h23_23, h12_13]
  have hschur : A 2 2 * bInv * (A 1 1 - A 1 2 * cInv * A 0 1) * sInv = A 2 2 * bInv := by
    rw [mul_assoc, hs₁, mul_one]
  have hbA11 : A 2 2 * bInv * A 1 1 * sInv =
      A 2 2 * bInv + A 2 2 * cInv * A 0 1 * sInv := by
    calc A 2 2 * bInv * A 1 1 * sInv
        = A 2 2 * bInv * (A 1 1 - A 1 2 * cInv * A 0 1) * sInv +
          A 2 2 * (bInv * A 1 2) * cInv * A 0 1 * sInv := by
            simp only [sub_eq_add_neg, add_mul, mul_add, mul_neg, neg_mul, ← mul_assoc]; abel
      _ = A 2 2 * bInv + A 2 2 * cInv * A 0 1 * sInv := by rw [hschur, hb₂, mul_one]
  have hL : (A 2 1 - A 2 2 * bInv * A 1 1) * sInv * (A 1 0 - A 1 2 * cInv * A 0 0) =
      A 2 1 * sInv * A 1 0 - A 2 1 * sInv * A 1 2 * cInv * A 0 0 -
      (A 2 2 * bInv * A 1 1 * sInv) * A 1 0 +
      (A 2 2 * bInv * A 1 1 * sInv) * A 1 2 * cInv * A 0 0 := by
    simp only [sub_eq_add_neg, add_mul, mul_add, mul_neg, neg_mul, ← mul_assoc]
    abel
  have hsa0 : (2 : Fin 3).succAbove 0 = 0 := rfl
  have hsa1 : (2 : Fin 3).succAbove 1 = 1 := rfl
  have hsb0 : (0 : Fin 3).succAbove 0 = 1 := rfl
  have hsb1 : (0 : Fin 3).succAbove 1 = 2 := rfl
  have hbb : A 2 2 * bInv * A 1 2 = A 2 2 := by rw [mul_assoc, hb₂, mul_one]
  simp only [dotProduct, mulVec, Fin.sum_univ_two, deletedRow_apply, deletedCol_apply,
    hsa0, hsa1, hsb0, hsb1, B, antiDiagBlockInv_apply]
  rw [hL, hbA11]
  simp only [sub_eq_add_neg, add_mul, mul_add, mul_neg, neg_mul]
  simp only [← mul_assoc]
  rw [hbb]
  abel

/-- Upper-right Dodgson condensation for `3 × 3` matrices without requiring `A 1 2` to be
invertible: when only `A 0 2` and `Δ¹²₂₃ = A 1 1 - A 1 2 * cInv * A 0 1` admit two-sided
inverses `cInv, sInv`,
`|A|_{2, 0} = |A^{1,1}|_{1, 0} - |A^{1,0}|_{1, 0} * sInv * |A^{2,1}|_{1, 0}`. -/
theorem quasiDet_fin_three_dodgson_upperRight (A : Matrix (Fin 3) (Fin 3) R) {cInv sInv : R}
    (hc₁ : A 0 2 * cInv = 1) (hc₂ : cInv * A 0 2 = 1)
    (hs₁ : (A 1 1 - A 1 2 * cInv * A 0 1) * sInv = 1)
    (hs₂ : sInv * (A 1 1 - A 1 2 * cInv * A 0 1) = 1) :
    A.quasiDet 2 0 =
      (A.finTwoSubmatrix 0 2 0 2).quasiDet 1 0 -
        (A.finTwoSubmatrix 0 2 1 2).quasiDet 1 0 * sInv *
          (A.finTwoSubmatrix 0 1 0 2).quasiDet 1 0 := by
  have hm00 : A.minorSubmatrix 2 0 0 0 = A 0 1 := rfl
  have hm01 : A.minorSubmatrix 2 0 0 1 = A 0 2 := rfl
  have hm10 : A.minorSubmatrix 2 0 1 0 = A 1 1 := rfl
  have hm11 : A.minorSubmatrix 2 0 1 1 = A 1 2 := rfl
  let B := antiDiagBlockInv (A 0 1) cInv (A 1 2) sInv
  have hMul₁ : A.minorSubmatrix 2 0 * B = 1 := by
    refine finTwo_mul_antiDiagBlockInv (A.minorSubmatrix 2 0) ?_ ?_
    · rw [hm01]; exact hc₁
    · rw [hm10, hm11, hm00]; exact hs₁
  have hMul₂ : B * A.minorSubmatrix 2 0 = 1 := by
    refine antiDiagBlockInv_mul_finTwo (A.minorSubmatrix 2 0) ?_ ?_
    · rw [hm01]; exact hc₂
    · rw [hm10, hm11, hm00]; exact hs₂
  rw [quasiDet_eq_of_mul_eq_one A 2 0 B hMul₁ hMul₂,
    quasiDet_fin_two_lowerLeft _ hc₁ hc₂,
    quasiDet_fin_two_lowerLeft _ hc₁ hc₂,
    quasiDet_fin_two_lowerLeft _ hc₁ hc₂]
  have hsa0 : (2 : Fin 3).succAbove 0 = 0 := rfl
  have hsa1 : (2 : Fin 3).succAbove 1 = 1 := rfl
  have hsb0 : (0 : Fin 3).succAbove 0 = 1 := rfl
  have hsb1 : (0 : Fin 3).succAbove 1 = 2 := rfl
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [dotProduct, mulVec, Fin.sum_univ_two, deletedRow_apply, deletedCol_apply,
    hsa0, hsa1, hsb0, hsb1, finTwoSubmatrix_apply, B, antiDiagBlockInv_apply,
    h10, ↓reduceIte]
  simp only [sub_eq_add_neg, add_mul, mul_add, mul_neg, neg_mul]
  simp only [← mul_assoc]
  abel

end SmallRing

end SmallMatrices

/-! ### Lower-triangular unipotent row-shear invariance -/

section UnipotentShear

variable {R : Type*} [Ring R]

/-- A matrix `U : Matrix (Fin n) (Fin n) R` is lower-triangular unipotent if `U i j = 0`
whenever `i < j` and `U i i = 1` for all `i`. -/
def IsLowerTriangularUnipotent {n : ℕ} (U : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i j : Fin n, i < j → U i j = 0) ∧ (∀ i : Fin n, U i i = 1)

/-- Definitional expansion of `Matrix.IsLowerTriangularUnipotent`. -/
theorem isLowerTriangularUnipotent_def {n : ℕ} (U : Matrix (Fin n) (Fin n) R) :
    U.IsLowerTriangularUnipotent ↔
      (∀ i j : Fin n, i < j → U i j = 0) ∧ (∀ i : Fin n, U i i = 1) := Iff.rfl

private theorem lowerTriangularUnipotent_mul_apply {n : ℕ} {U : Matrix (Fin n) (Fin n) R}
    (hU : U.IsLowerTriangularUnipotent) (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (U * A) i j = A i j + ∑ k : Fin n, if k < i then U i k * A k j else 0 := by
  rw [Matrix.mul_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ k < i)]
  have hge : (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬k < i), U i k * A k j) =
      U i i * A i j := by
    rw [Finset.sum_eq_single i]
    · intro k hk hki
      have hlt : i < k := lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hk).2) hki.symm
      rw [hU.1 i k hlt, zero_mul]
    · intro hi
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_irrefl i⟩) hi
  rw [hge, hU.2 i, one_mul, add_comm, Finset.sum_filter]

/-- A lower-triangular unipotent matrix over any associative ring `R` admits an explicit
lower-triangular unipotent inverse, constructed by strong induction on rows. -/
theorem isUnit_of_isLowerTriangularUnipotent :
    ∀ {n : ℕ} (U : Matrix (Fin n) (Fin n) R), U.IsLowerTriangularUnipotent →
      ∃ V : Matrix (Fin n) (Fin n) R, V.IsLowerTriangularUnipotent ∧ U * V = 1 ∧ V * U = 1
  | 0, _, _ => ⟨1, ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩,
      by ext i; exact Fin.elim0 i, by ext i; exact Fin.elim0 i⟩
  | n + 1, U, hU => by
    let U₀ : Matrix (Fin n) (Fin n) R := U.submatrix Fin.castSucc Fin.castSucc
    have hU₀ : U₀.IsLowerTriangularUnipotent :=
      ⟨fun i j hij ↦ hU.1 i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij),
       fun i ↦ hU.2 i.castSucc⟩
    obtain ⟨V₀, hV₀, hUV₀, hVU₀⟩ := isUnit_of_isLowerTriangularUnipotent U₀ hU₀
    let uRow : Fin n → R := fun j ↦ U (Fin.last n) j.castSucc
    let vRow : Fin n → R := -(uRow ᵥ* V₀)
    let V : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
      of (Fin.lastCases (Fin.lastCases 1 vRow) fun i ↦ Fin.lastCases 0 (V₀ i))
    have hV_ll : V (Fin.last n) (Fin.last n) = 1 := by simp [V]
    have hV_lc (j : Fin n) : V (Fin.last n) j.castSucc = vRow j := by simp [V]
    have hV_cl (i : Fin n) : V i.castSucc (Fin.last n) = 0 := by simp [V]
    have hV_cc (i j : Fin n) : V i.castSucc j.castSucc = V₀ i j := by simp [V]
    have hV_diag : ∀ i : Fin (n + 1), V i i = 1 := fun i ↦ by
      cases i using Fin.lastCases with
      | last => exact hV_ll
      | cast i => rw [hV_cc, hV₀.2 i]
    have hV_upper : ∀ i j : Fin (n + 1), i < j → V i j = 0 := fun i j hij ↦ by
      cases i using Fin.lastCases with
      | last =>
        cases j using Fin.lastCases with
        | last => exact absurd hij (lt_irrefl _)
        | cast j => exact absurd hij (not_lt.mpr (Fin.le_last j.castSucc))
      | cast i =>
        cases j using Fin.lastCases with
        | last => exact hV_cl i
        | cast j => rw [hV_cc]; exact hV₀.1 i j (Fin.castSucc_lt_castSucc_iff.mp hij)
    have hUV : U * V = 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      cases i using Fin.lastCases <;> cases j using Fin.lastCases
      · simp only [one_apply_eq]
        have hsum : (∑ k : Fin n, U (Fin.last n) k.castSucc * V k.castSucc (Fin.last n)) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by rw [hV_cl k, mul_zero]
        rw [hsum, zero_add, hU.2 (Fin.last n), hV_ll, mul_one]
      · rename_i j
        rw [one_apply_ne (Fin.castSucc_ne_last j).symm, hV_lc j, hU.2 (Fin.last n), one_mul]
        have hsum : (∑ k : Fin n, U (Fin.last n) k.castSucc * V k.castSucc j.castSucc) =
            (uRow ᵥ* V₀) j := by
          simp only [vecMul, dotProduct, hV_cc]
          rfl
        rw [hsum]
        dsimp only [vRow]
        rw [Pi.neg_apply, add_neg_cancel]
      · rename_i i
        rw [one_apply_ne (Fin.castSucc_ne_last i), hV_ll, mul_one,
          hU.1 i.castSucc (Fin.last n) (Fin.castSucc_lt_last i), add_zero]
        exact Finset.sum_eq_zero fun k _ ↦ by rw [hV_cl k, mul_zero]
      · rename_i i j
        have hlast : U i.castSucc (Fin.last n) * V (Fin.last n) j.castSucc = 0 := by
          rw [hU.1 i.castSucc (Fin.last n) (Fin.castSucc_lt_last i), zero_mul]
        have hsum : (∑ k : Fin n, U i.castSucc k.castSucc * V k.castSucc j.castSucc) =
            (U₀ * V₀) i j := by
          simp only [Matrix.mul_apply, hV_cc, U₀, submatrix_apply]
        rw [hlast, add_zero, hsum, hUV₀]
        by_cases hij : i = j
        · subst hij; simp
        · rw [one_apply_ne hij, one_apply_ne (fun h ↦ hij (Fin.castSucc_injective n h))]
    have hVU : V * U = 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      cases i using Fin.lastCases <;> cases j using Fin.lastCases
      · have hsum : (∑ k : Fin n, V (Fin.last n) k.castSucc * U k.castSucc (Fin.last n)) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            rw [hU.1 k.castSucc (Fin.last n) (Fin.castSucc_lt_last k), mul_zero]
        rw [hsum, zero_add, hV_ll, hU.2 (Fin.last n), mul_one, one_apply_eq]
      · rename_i j
        rw [one_apply_ne (Fin.castSucc_ne_last j).symm, hV_ll, one_mul]
        have hlast : U (Fin.last n) j.castSucc = uRow j := rfl
        have hsum : (∑ k : Fin n, V (Fin.last n) k.castSucc * U k.castSucc j.castSucc) =
            (vRow ᵥ* U₀) j := by
          simp only [vecMul, dotProduct, hV_lc]
          rfl
        rw [hlast, hsum]
        dsimp only [vRow]
        rw [neg_vecMul, vecMul_vecMul, hVU₀, vecMul_one, Pi.neg_apply, neg_add_cancel]
      · rename_i i
        rw [one_apply_ne (Fin.castSucc_ne_last i), hV_cl i, zero_mul, add_zero]
        exact Finset.sum_eq_zero fun k _ ↦ by
          rw [hU.1 k.castSucc (Fin.last n) (Fin.castSucc_lt_last k), mul_zero]
      · rename_i i j
        rw [hV_cl i, zero_mul, add_zero]
        have hsum : (∑ k : Fin n, V i.castSucc k.castSucc * U k.castSucc j.castSucc) =
            (V₀ * U₀) i j := by
          simp only [Matrix.mul_apply, hV_cc, U₀, submatrix_apply]
        rw [hsum, hVU₀]
        by_cases hij : i = j
        · subst hij; simp
        · rw [one_apply_ne hij, one_apply_ne (fun h ↦ hij (Fin.castSucc_injective n h))]
    exact ⟨V, ⟨hV_upper, hV_diag⟩, hUV, hVU⟩

/-- Invariance of the lower-left quasideterminant `|A|_{n, 0}` under left multiplication by a
lower-triangular unipotent matrix `U` over an arbitrary associative ring `R`. -/
theorem quasiDet_lowerTriangularUnipotent_mul {n : ℕ} (U : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hU : U.IsLowerTriangularUnipotent) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hu : IsUnit (A.minorSubmatrix (Fin.last n) 0)) :
    IsUnit ((U * A).minorSubmatrix (Fin.last n) 0) ∧
      (U * A).quasiDet (Fin.last n) 0 = A.quasiDet (Fin.last n) 0 := by
  rcases hu with ⟨M_u, hMu⟩
  let U₀ : Matrix (Fin n) (Fin n) R := U.submatrix Fin.castSucc Fin.castSucc
  have hU₀ : U₀.IsLowerTriangularUnipotent :=
    ⟨fun i j hij ↦ hU.1 i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij),
     fun i ↦ hU.2 i.castSucc⟩
  obtain ⟨V₀, _, hUV₀, hVU₀⟩ := isUnit_of_isLowerTriangularUnipotent U₀ hU₀
  have hsub : (U * A).minorSubmatrix (Fin.last n) 0 =
      U₀ * A.minorSubmatrix (Fin.last n) 0 := by
    ext i j
    simp only [minorSubmatrix_apply, Matrix.mul_apply, Fin.succAbove_last, Fin.succAbove_zero,
      U₀, submatrix_apply, Fin.sum_univ_castSucc]
    have hlast : U i.castSucc (Fin.last n) * A (Fin.last n) j.succ = 0 := by
      rw [hU.1 i.castSucc (Fin.last n) (Fin.castSucc_lt_last i), zero_mul]
    rw [hlast, add_zero]
  let Minv : Matrix (Fin n) (Fin n) R :=
    ((M_u⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R)
  have hM_mul : A.minorSubmatrix (Fin.last n) 0 * Minv = 1 := by
    rw [← hMu]; exact M_u.mul_inv
  have hMinv_mul : Minv * A.minorSubmatrix (Fin.last n) 0 = 1 := by
    rw [← hMu]; exact M_u.inv_mul
  have hprod1 : (U * A).minorSubmatrix (Fin.last n) 0 * (Minv * V₀) = 1 := by
    rw [hsub, Matrix.mul_assoc, ← Matrix.mul_assoc (A.minorSubmatrix (Fin.last n) 0) Minv V₀,
      hM_mul, Matrix.one_mul, hUV₀]
  have hprod2 : (Minv * V₀) * (U * A).minorSubmatrix (Fin.last n) 0 = 1 := by
    rw [hsub, Matrix.mul_assoc, ← Matrix.mul_assoc V₀ U₀, hVU₀, Matrix.one_mul, hMinv_mul]
  refine ⟨⟨⟨(U * A).minorSubmatrix (Fin.last n) 0, Minv * V₀, hprod1, hprod2⟩, rfl⟩, ?_⟩
  rw [quasiDet_eq_of_mul_eq_one (U * A) (Fin.last n) 0 (Minv * V₀) hprod1 hprod2,
    quasiDet_eq_of_mul_eq_one A (Fin.last n) 0 Minv hM_mul hMinv_mul]
  let uTail : Fin n → R := fun k ↦ U (Fin.last n) k.castSucc
  have hcol : (U * A).deletedCol (Fin.last n) 0 = U₀ *ᵥ A.deletedCol (Fin.last n) 0 := by
    ext i
    simp only [deletedCol_apply, Fin.succAbove_last, Matrix.mul_apply, mulVec, dotProduct,
      U₀, submatrix_apply, Fin.sum_univ_castSucc]
    rw [hU.1 i.castSucc (Fin.last n) (Fin.castSucc_lt_last i), zero_mul, add_zero]
  have hrow : (U * A).deletedRow (Fin.last n) 0 =
      A.deletedRow (Fin.last n) 0 + uTail ᵥ* A.minorSubmatrix (Fin.last n) 0 := by
    ext j
    simp only [deletedRow_apply, Fin.succAbove_zero, Matrix.mul_apply, Pi.add_apply, vecMul,
      dotProduct, minorSubmatrix_apply, Fin.succAbove_last, uTail, Fin.sum_univ_castSucc]
    rw [hU.2 (Fin.last n), one_mul, add_comm]
  have hentry : (U * A) (Fin.last n) 0 =
      A (Fin.last n) 0 + uTail ⬝ᵥ A.deletedCol (Fin.last n) 0 := by
    simp only [Matrix.mul_apply, dotProduct, deletedCol_apply, Fin.succAbove_last, uTail,
      Fin.sum_univ_castSucc]
    rw [hU.2 (Fin.last n), one_mul, add_comm]
  have hquad : (U * A).deletedRow (Fin.last n) 0 ⬝ᵥ
      ((Minv * V₀) *ᵥ (U * A).deletedCol (Fin.last n) 0) =
      A.deletedRow (Fin.last n) 0 ⬝ᵥ (Minv *ᵥ A.deletedCol (Fin.last n) 0) +
        uTail ⬝ᵥ A.deletedCol (Fin.last n) 0 := by
    rw [hcol, mulVec_mulVec, Matrix.mul_assoc Minv V₀ U₀, hVU₀, Matrix.mul_one, hrow,
      add_dotProduct]
    congr 1
    rw [← dotProduct_mulVec,
      mulVec_mulVec (A.deletedCol (Fin.last n) 0) (A.minorSubmatrix (Fin.last n) 0) Minv,
      hM_mul, one_mulVec]
  rw [hentry, hquad]
  abel

/-- Every upper-right block submatrix `A.submatrix (Fin.castAdd k) (Fin.natAdd n)` (deleting the
last `k` rows and first `n` columns) transforms under left multiplication by a lower-triangular
unipotent matrix `U` via left multiplication by `U.submatrix (Fin.castAdd k) (Fin.castAdd k)`,
which is again lower-triangular unipotent. -/
theorem upperRightSubmatrix_lowerTriangularUnipotent_mul {n k : ℕ}
    (U : Matrix (Fin (n + k)) (Fin (n + k)) R) (hU : U.IsLowerTriangularUnipotent)
    (A : Matrix (Fin (n + k)) (Fin (n + k)) R) :
    (U.submatrix (Fin.castAdd k) (Fin.castAdd k)).IsLowerTriangularUnipotent ∧
      (U * A).submatrix (Fin.castAdd k) (Fin.natAdd n) =
        U.submatrix (Fin.castAdd k) (Fin.castAdd k) *
          A.submatrix (Fin.castAdd k) (Fin.natAdd n) := by
  refine ⟨⟨fun i j hij ↦ hU.1 (Fin.castAdd k i) (Fin.castAdd k j) hij,
    fun i ↦ hU.2 (Fin.castAdd k i)⟩, ?_⟩
  ext i j
  simp only [submatrix_apply, Matrix.mul_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin (n + k) ↦ t.val < n)]
  have hzero : (∑ t ∈ Finset.univ.filter (fun t : Fin (n + k) ↦ ¬ t.val < n),
      U (Fin.castAdd k i) t * A t (Fin.natAdd n j)) = 0 :=
    Finset.sum_eq_zero fun t ht ↦ by
      have hnt : ¬ t.val < n := (Finset.mem_filter.mp ht).2
      have hlt : Fin.castAdd k i < t := Nat.lt_of_lt_of_le i.isLt (Nat.le_of_not_lt hnt)
      rw [hU.1 (Fin.castAdd k i) t hlt, zero_mul]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun t ht ↦ ⟨t.val, (Finset.mem_filter.mp ht).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun t _ ↦ ⟨Fin.castAdd k t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, rfl⟩)
    (fun _ _ ↦ rfl)

end UnipotentShear

/-! ### Commutative minor ratio and concrete noncommutative `M₂(ℚ)` witness -/

section CommutativeAndWitness

/-- Over a commutative ring `R`, if `A.minorSubmatrix p q` is a unit, then
`|A|_{p, q} * det (A.minorSubmatrix p q) = (-1)^(p + q : ℕ) * det A` via Laplace expansion
along row `p` and adjugate identities, specialized here to `2 × 2` matrices where
`|A|_{1, 0} = A 1 0 - A 1 1 * v * A 0 0 = - det A * v`. -/
theorem quasiDet_fin_two_lowerLeft_comm {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R)
    {v : R} (hv : A 0 1 * v = 1) :
    A.quasiDet 1 0 = -(A.det * v) := by
  rw [quasiDet_fin_two_lowerLeft A hv (mul_comm (A 0 1) v ▸ hv), Matrix.det_fin_two]
  ring_nf
  rw [mul_assoc (A 1 0) v (A 0 1), mul_comm v (A 0 1), hv, mul_one]

/-- Concrete noncommutative quasideterminant and Dodgson condensation witness over `M₂(ℚ)`:
the `3 × 3` matrix `[[e₁₂, 0, 1], [0, 1, 1], [0, e₂₁, 1]]` over `M₂(ℚ)` has invertible minor
submatrix `minorSubmatrix A 2 0`, satisfies `|A|_{2, 0} = e₂₁ * e₁₂ - e₁₂`, and strictly separates
the noncommutative Dodgson product order from the reversed product order. -/
theorem exists_quasiDet_noncomm_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) (Matrix (Fin 2) (Fin 2) ℚ)),
      IsUnit (A.minorSubmatrix 2 0) ∧
      A.quasiDet 2 0 ≠
        (A.finTwoSubmatrix 1 2 0 2).quasiDet 1 0 -
          (A.finTwoSubmatrix 0 1 0 2).quasiDet 1 0 *
            (A.finTwoSubmatrix 1 2 1 2).quasiDet 1 0 := by
  let e12 : Matrix (Fin 2) (Fin 2) ℚ := of fun i j ↦ match i, j with
    | 0, 1 => 1
    | _, _ => 0
  let e21 : Matrix (Fin 2) (Fin 2) ℚ := of fun i j ↦ match i, j with
    | 1, 0 => 1
    | _, _ => 0
  let A : Matrix (Fin 3) (Fin 3) (Matrix (Fin 2) (Fin 2) ℚ) :=
    of fun i j ↦ match i, j with
      | 0, 0 => e12
      | 0, 1 => 0
      | 0, 2 => 1
      | 1, 0 => 0
      | 1, 1 => 1
      | 1, 2 => 1
      | 2, 0 => 0
      | 2, 1 => e21
      | 2, 2 => 1
  have hc : A 0 2 * (1 : Matrix (Fin 2) (Fin 2) ℚ) = 1 := by simp [A]
  have hc' : (1 : Matrix (Fin 2) (Fin 2) ℚ) * A 0 2 = 1 := by simp [A]
  have hb : A 1 2 * (1 : Matrix (Fin 2) (Fin 2) ℚ) = 1 := by simp [A]
  have hb' : (1 : Matrix (Fin 2) (Fin 2) ℚ) * A 1 2 = 1 := by simp [A]
  have hs : (A 1 1 - A 1 2 * (1 : Matrix (Fin 2) (Fin 2) ℚ) * A 0 1) *
      (1 : Matrix (Fin 2) (Fin 2) ℚ) = 1 := by simp [A]
  have hs' : (1 : Matrix (Fin 2) (Fin 2) ℚ) *
      (A 1 1 - A 1 2 * (1 : Matrix (Fin 2) (Fin 2) ℚ) * A 0 1) = 1 := by simp [A]
  obtain ⟨hu, hdod⟩ := quasiDet_fin_three_dodgson A hc hc' hb hb' hs hs'
  refine ⟨A, hu, fun heq ↦ ?_⟩
  rw [hdod] at heq
  have h23_13 : (A.finTwoSubmatrix 1 2 0 2).quasiDet 1 0 = 0 := by
    rw [quasiDet_fin_two_lowerLeft _ hb hb']; simp [A]
  have h23_23 : (A.finTwoSubmatrix 1 2 1 2).quasiDet 1 0 = e21 - 1 := by
    rw [quasiDet_fin_two_lowerLeft _ hb hb']; simp [A]
  have h12_13 : (A.finTwoSubmatrix 0 1 0 2).quasiDet 1 0 = -e12 := by
    rw [quasiDet_fin_two_lowerLeft _ hc hc']; simp [A]
  rw [h23_13, h23_23, h12_13] at heq
  have h11 := congrFun (congrFun heq 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, e12, e21] at h11

end CommutativeAndWitness

end Matrix
