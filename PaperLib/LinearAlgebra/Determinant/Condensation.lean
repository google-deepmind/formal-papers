module

public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Data.Fintype.Sort
import Mathlib.Tactic.LinearCombination
import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.LinearAlgebra.Matrix.Condensation

/-!
# Sylvester's Determinantal Identity, the Desnanot–Jacobi Formula, and Dodgson Condensation

This module develops universal determinantal condensation identities over arbitrary commutative
rings `R` without invertibility or integral-domain hypotheses: ordered and subset-indexed
bordered-minor matrices (`Matrix.borderedMinor`, `Matrix.sylvesterBordered`), the cleared
Schur-complement adjugate formula `A.det • D - C * A.adjugate * B` and Chiò corner specialization,
Sylvester's cleared and uncleared determinantal identities, the Desnanot–Jacobi four-corner
identity on `Matrix.interiorCore`, Dodgson `3 × 3` condensation (`Matrix.dodgsonCondensation`),
tridiagonal continuant recurrences (`Matrix.IsTridiagonal`), and singular-core sharpness
(`Matrix.singularCoreWitness`).

## Main declarations

* `Matrix.borderedMinor`, `Matrix.sylvesterBordered`, `Matrix.interiorCore`,
  `Matrix.dodgsonCondensation`, `Matrix.IsTridiagonal`, `Matrix.singularCoreWitness`
* `Matrix.borderedMinor_eq_smul_sub_mul_adjugate_mul`, `Matrix.det_mul_det_borderedMinor`,
  `Matrix.det_borderedMinor`, `Matrix.mul_det_sylvesterBordered`, `Matrix.det_sylvesterBordered`
* `Matrix.det_interiorCore_mul_det`, `Matrix.det_dodgsonCondensation_fin_three`,
  `Matrix.IsTridiagonal.det_interiorCore_mul_det`,
  `Matrix.exists_singularCore_corner_minors_eq_det_ne`
-/

@[expose] public section

open Equiv Finset

namespace Matrix

/-! ### 1. Bordered-minor matrices, interior cores, and Dodgson condensation -/

section InteriorCore

variable {R : Type*}

/-- The `m × m` interior core submatrix `A_core` of an `(m + 2) × (m + 2)` matrix `A`, obtained by
deleting the first (`0`) and last (`m + 1`) rows and columns so that entry `(i, j)` is
`A (i + 1) (j + 1)`. -/
def interiorCore {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R) : Matrix (Fin m) (Fin m) R :=
  of fun i j ↦ A i.castSucc.succ j.castSucc.succ

/-- Definitional equation for `Matrix.interiorCore`. -/
theorem interiorCore_def {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R) :
    interiorCore A = of fun i j ↦ A i.castSucc.succ j.castSucc.succ := rfl

/-- Entrywise evaluation of `Matrix.interiorCore`. -/
@[simp, grind =]
theorem interiorCore_apply {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R) (i j : Fin m) :
    interiorCore A i j = A i.castSucc.succ j.castSucc.succ := rfl

/-- Taking the interior core commutes with matrix transposition. -/
@[simp, grind =]
theorem interiorCore_transpose {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R) :
    interiorCore Aᵀ = (interiorCore A)ᵀ := rfl

/-- Taking the interior core commutes with entrywise maps `Matrix.map`. -/
@[simp, grind =]
theorem map_interiorCore {S : Type*} (f : R → S) {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R) :
    (interiorCore A).map f = interiorCore (A.map f) := rfl

end InteriorCore

section Definitions

variable {R : Type*} [CommRing R]

/-- The `q × q` bordered-minor matrix `BM(A, B, C, D)` associated with blocks
`A : Matrix (Fin p) (Fin p) R`, `B : Matrix (Fin p) (Fin q) R`, `C : Matrix (Fin q) (Fin p) R`, and
`D : Matrix (Fin q) (Fin q) R`: its `(i, j)`-entry is the `(p + 1) × (p + 1)` determinant obtained
by bordering `A` with column `j` of `B`, row `i` of `C`, and corner scalar `D i j`. -/
def borderedMinor {p q : ℕ} (A : Matrix (Fin p) (Fin p) R) (B : Matrix (Fin p) (Fin q) R)
    (C : Matrix (Fin q) (Fin p) R) (D : Matrix (Fin q) (Fin q) R) : Matrix (Fin q) (Fin q) R :=
  of fun i j ↦
    (fromBlocks A (of fun r (_ : Fin 1) ↦ B r j)
      (of fun (_ : Fin 1) s ↦ C i s) (of fun (_ : Fin 1) (_ : Fin 1) ↦ D i j)).det

/-- Definitional equation for `Matrix.borderedMinor`. -/
theorem borderedMinor_def {p q : ℕ} (A : Matrix (Fin p) (Fin p) R) (B : Matrix (Fin p) (Fin q) R)
    (C : Matrix (Fin q) (Fin p) R) (D : Matrix (Fin q) (Fin q) R) :
    borderedMinor A B C D = of fun i j ↦
      (fromBlocks A (of fun r (_ : Fin 1) ↦ B r j)
        (of fun (_ : Fin 1) s ↦ C i s) (of fun (_ : Fin 1) (_ : Fin 1) ↦ D i j)).det := rfl

/-- Entrywise determinant formula for `Matrix.borderedMinor`. -/
@[simp, grind =]
theorem borderedMinor_apply {p q : ℕ} (A : Matrix (Fin p) (Fin p) R) (B : Matrix (Fin p) (Fin q) R)
    (C : Matrix (Fin q) (Fin p) R) (D : Matrix (Fin q) (Fin q) R) (i j : Fin q) :
    borderedMinor A B C D i j =
      (fromBlocks A (of fun r (_ : Fin 1) ↦ B r j)
        (of fun (_ : Fin 1) s ↦ C i s) (of fun (_ : Fin 1) (_ : Fin 1) ↦ D i j)).det := rfl

/-- The `(n - k) × (n - k)` subset-indexed Sylvester bordered-minor matrix `Syl_S(A)` of
`A : Matrix (Fin n) (Fin n) R` with respect to a pivot subset `S : Finset (Fin n)` of cardinality
`k`, formed as `Matrix.borderedMinor` on the increasing enumerations `S.orderEmbOfFin hS` and
`Sᶜ.orderEmbOfFin _`. -/
def sylvesterBordered {n k : ℕ} (A : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n))
    (hS : #S = k) : Matrix (Fin (n - k)) (Fin (n - k)) R :=
  borderedMinor
    (A.submatrix (S.orderEmbOfFin hS) (S.orderEmbOfFin hS))
    (A.submatrix (S.orderEmbOfFin hS)
      (Sᶜ.orderEmbOfFin (by rw [card_compl, Fintype.card_fin, hS])))
    (A.submatrix (Sᶜ.orderEmbOfFin (by rw [card_compl, Fintype.card_fin, hS]))
      (S.orderEmbOfFin hS))
    (A.submatrix (Sᶜ.orderEmbOfFin (by rw [card_compl, Fintype.card_fin, hS]))
      (Sᶜ.orderEmbOfFin (by rw [card_compl, Fintype.card_fin, hS])))

/-- Definitional equation for `Matrix.sylvesterBordered`. -/
theorem sylvesterBordered_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n))
    (hS : #S = k) :
    sylvesterBordered A S hS = borderedMinor
      (A.submatrix (S.orderEmbOfFin hS) (S.orderEmbOfFin hS))
      (A.submatrix (S.orderEmbOfFin hS)
        (Sᶜ.orderEmbOfFin (by rw [card_compl, Fintype.card_fin, hS])))
      (A.submatrix (Sᶜ.orderEmbOfFin (by rw [card_compl, Fintype.card_fin, hS]))
        (S.orderEmbOfFin hS))
      (A.submatrix (Sᶜ.orderEmbOfFin (by rw [card_compl, Fintype.card_fin, hS]))
        (Sᶜ.orderEmbOfFin (by rw [card_compl, Fintype.card_fin, hS]))) := rfl

/-- Entrywise bordered-minor formula for `Matrix.sylvesterBordered`. -/
@[simp, grind =]
theorem sylvesterBordered_apply {n k : ℕ} (A : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n))
    (hS : #S = k) (i j : Fin (n - k)) :
    sylvesterBordered A S hS i j =
      (fromBlocks
        (A.submatrix (S.orderEmbOfFin hS) (S.orderEmbOfFin hS))
        (of fun r (_ : Fin 1) ↦ A (S.orderEmbOfFin hS r)
          (Sᶜ.orderEmbOfFin (by rw [card_compl, Fintype.card_fin, hS]) j))
        (of fun (_ : Fin 1) s ↦ A (Sᶜ.orderEmbOfFin (by rw [card_compl, Fintype.card_fin, hS]) i)
          (S.orderEmbOfFin hS s))
        (of fun (_ : Fin 1) (_ : Fin 1) ↦
          A (Sᶜ.orderEmbOfFin (by rw [card_compl, Fintype.card_fin, hS]) i)
            (Sᶜ.orderEmbOfFin (by rw [card_compl, Fintype.card_fin, hS]) j))).det := rfl

/-- The `n × n` Dodgson contiguous `2 × 2` minor condensation matrix `Dod(N)` of an
`(n + 1) × (n + 1)` matrix `N`, with `(i, j)`-entry
`N i j * N (i + 1) (j + 1) - N i (j + 1) * N (i + 1) j`. -/
def dodgsonCondensation {n : ℕ} (N : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    Matrix (Fin n) (Fin n) R :=
  of fun i j ↦
    N i.castSucc j.castSucc * N i.succ j.succ - N i.castSucc j.succ * N i.succ j.castSucc

/-- Definitional equation for `Matrix.dodgsonCondensation`. -/
theorem dodgsonCondensation_def {n : ℕ} (N : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    dodgsonCondensation N = of fun i j ↦
      N i.castSucc j.castSucc * N i.succ j.succ - N i.castSucc j.succ * N i.succ j.castSucc := rfl

/-- Entrywise evaluation of `Matrix.dodgsonCondensation`. -/
@[simp, grind =]
theorem dodgsonCondensation_apply {n : ℕ} (N : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i j : Fin n) :
    dodgsonCondensation N i j =
      N i.castSucc j.castSucc * N i.succ j.succ - N i.castSucc j.succ * N i.succ j.castSucc := rfl

/-! ### 2. Adjugate factorization, boundary cases, base change, and transpose symmetry -/

/-- Ring-homomorphism naturality of `Matrix.borderedMinor` under entrywise `Matrix.map`. -/
@[simp, grind =]
theorem map_borderedMinor {S : Type*} [CommRing S] (f : R →+* S) {p q : ℕ}
    (A : Matrix (Fin p) (Fin p) R) (B : Matrix (Fin p) (Fin q) R)
    (C : Matrix (Fin q) (Fin p) R) (D : Matrix (Fin q) (Fin q) R) :
    (borderedMinor A B C D).map f = borderedMinor (A.map f) (B.map f) (C.map f) (D.map f) := by
  ext i j
  rw [map_apply, borderedMinor_apply, borderedMinor_apply, f.map_det]
  congr 1
  ext (r | r) (s | s) <;> simp

/-- Bundled `RingHom.mapMatrix` form of ring-homomorphism naturality for `Matrix.borderedMinor`. -/
theorem mapMatrix_borderedMinor {S : Type*} [CommRing S] (f : R →+* S) {p q : ℕ}
    (A : Matrix (Fin p) (Fin p) R) (B : Matrix (Fin p) (Fin q) R)
    (C : Matrix (Fin q) (Fin p) R) (D : Matrix (Fin q) (Fin q) R) :
    f.mapMatrix (borderedMinor A B C D) =
      borderedMinor (f.mapMatrix A) (B.map f) (C.map f) (f.mapMatrix D) :=
  map_borderedMinor f A B C D

/-- Ring-homomorphism naturality of `Matrix.sylvesterBordered` under entrywise `Matrix.map`. -/
@[simp, grind =]
theorem map_sylvesterBordered {T : Type*} [CommRing T] (f : R →+* T) {n k : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n)) (hS : #S = k) :
    (sylvesterBordered M S hS).map f = sylvesterBordered (M.map f) S hS := by
  rw [sylvesterBordered_def, sylvesterBordered_def, map_borderedMinor]
  simp [submatrix_map]

/-- Bundled `RingHom.mapMatrix` form of ring-homomorphism naturality for
`Matrix.sylvesterBordered`. -/
theorem mapMatrix_sylvesterBordered {T : Type*} [CommRing T] (f : R →+* T) {n k : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n)) (hS : #S = k) :
    f.mapMatrix (sylvesterBordered M S hS) = sylvesterBordered (f.mapMatrix M) S hS :=
  map_sylvesterBordered f M S hS

/-- Ring-homomorphism naturality of `Matrix.dodgsonCondensation` under entrywise `Matrix.map`. -/
@[simp, grind =]
theorem map_dodgsonCondensation {S : Type*} [CommRing S] (f : R →+* S) {n : ℕ}
    (N : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    (dodgsonCondensation N).map f = dodgsonCondensation (N.map f) := by
  ext i j
  simp

/-- Bundled `RingHom.mapMatrix` form of ring-homomorphism naturality for
`Matrix.dodgsonCondensation`. -/
theorem mapMatrix_dodgsonCondensation {S : Type*} [CommRing S] (f : R →+* S) {n : ℕ}
    (N : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    f.mapMatrix (dodgsonCondensation N) = dodgsonCondensation (f.mapMatrix N) :=
  map_dodgsonCondensation f N

/-- Transposing `borderedMinor A B C D` transposes each block and exchanges `B` and `C`. -/
@[simp, grind =]
theorem borderedMinor_transpose {p q : ℕ} (A : Matrix (Fin p) (Fin p) R)
    (B : Matrix (Fin p) (Fin q) R) (C : Matrix (Fin q) (Fin p) R)
    (D : Matrix (Fin q) (Fin q) R) :
    (borderedMinor A B C D)ᵀ = borderedMinor Aᵀ Cᵀ Bᵀ Dᵀ := by
  ext i j
  rw [transpose_apply, borderedMinor_apply, borderedMinor_apply, ← det_transpose,
    fromBlocks_transpose]
  congr 1

/-- Dodgson contiguous condensation commutes with matrix transposition. -/
@[simp, grind =]
theorem dodgsonCondensation_transpose {n : ℕ} (N : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    dodgsonCondensation Nᵀ = (dodgsonCondensation N)ᵀ := by
  ext i j
  simp only [dodgsonCondensation_apply, transpose_apply]
  ring

private theorem det_pow_mul_det_fromBlocks_eq_det_mul_det_smul_sub {p q : ℕ}
    (A : Matrix (Fin p) (Fin p) R) (B : Matrix (Fin p) (Fin q) R)
    (C : Matrix (Fin q) (Fin p) R) (D : Matrix (Fin q) (Fin q) R) :
    A.det ^ q * (fromBlocks A B C D).det =
      A.det * (A.det • D - C * A.adjugate * B).det := by
  have hL : (fromBlocks (1 : Matrix (Fin p) (Fin p) R) (0 : Matrix (Fin p) (Fin q) R)
      (-(C * A.adjugate)) (A.det • 1)).det = A.det ^ q := by
    rw [det_fromBlocks_zero₁₂, det_one, one_mul, det_smul, Fintype.card_fin, det_one, mul_one]
  have hCA : -(C * A.adjugate) * A + (A.det • (1 : Matrix (Fin q) (Fin q) R)) * C = 0 := by
    rw [Matrix.neg_mul, Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.one_mul, neg_add_cancel]
  have hCD : -(C * A.adjugate) * B + (A.det • (1 : Matrix (Fin q) (Fin q) R)) * D =
      A.det • D - C * A.adjugate * B := by
    rw [Matrix.neg_mul, Matrix.smul_mul, Matrix.one_mul, sub_eq_add_neg, add_comm]
  have hmul :
      fromBlocks (1 : Matrix (Fin p) (Fin p) R) (0 : Matrix (Fin p) (Fin q) R)
        (-(C * A.adjugate)) (A.det • 1) * fromBlocks A B C D =
      fromBlocks A B 0 (A.det • D - C * A.adjugate * B) := by
    rw [fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, hCA, hCD]
  have hdet := congrArg det hmul
  rw [det_mul, hL, det_fromBlocks_zero₂₁] at hdet
  exact hdet

private theorem det_toBlocks₁₁_mvPolynomialX_int_ne_zero {p q : ℕ} :
    (mvPolynomialX (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℤ).toBlocks₁₁.det ≠ 0 := by
  intro h0
  set φ : MvPolynomial ((Fin p ⊕ Fin q) × (Fin p ⊕ Fin q)) ℤ →+* ℤ :=
    MvPolynomial.eval fun uv ↦ (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℤ) uv.1 uv.2
  have h1 : φ.mapMatrix (mvPolynomialX (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℤ).toBlocks₁₁ = 1 := by
    ext r s
    simp [φ, toBlocks₁₁, Matrix.one_apply]
  have hdet := congrArg det h1
  rw [← φ.map_det, h0, map_zero, det_one] at hdet
  exact zero_ne_one hdet

/-- **Cleared Schur-complement formula for bordered minors.** Over any commutative ring `R`, the
bordered-minor matrix `BM(A, B, C, D)` equals `(det A) • D - C * adj(A) * B`. -/
theorem borderedMinor_eq_smul_sub_mul_adjugate_mul {p q : ℕ}
    (A : Matrix (Fin p) (Fin p) R) (B : Matrix (Fin p) (Fin q) R)
    (C : Matrix (Fin q) (Fin p) R) (D : Matrix (Fin q) (Fin q) R) :
    borderedMinor A B C D = A.det • D - C * A.adjugate * B := by
  ext i j
  set X := mvPolynomialX (Fin p ⊕ Fin 1) (Fin p ⊕ Fin 1) ℤ
  have hmul := det_pow_mul_det_fromBlocks_eq_det_mul_det_smul_sub
    X.toBlocks₁₁ X.toBlocks₁₂ X.toBlocks₂₁ X.toBlocks₂₂
  rw [pow_one, fromBlocks_toBlocks, det_unique (X.toBlocks₁₁.det • X.toBlocks₂₂ -
    X.toBlocks₂₁ * X.toBlocks₁₁.adjugate * X.toBlocks₁₂)] at hmul
  have hXeq := mul_left_cancel₀ det_toBlocks₁₁_mvPolynomialX_int_ne_zero hmul
  set M : Matrix (Fin p ⊕ Fin 1) (Fin p ⊕ Fin 1) R :=
    fromBlocks A (of fun r _ ↦ B r j) (of fun _ s ↦ C i s) (of fun _ _ ↦ D i j)
  set ψ : MvPolynomial ((Fin p ⊕ Fin 1) × (Fin p ⊕ Fin 1)) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (fun uv ↦ M uv.1 uv.2)
  have hM : X.map ψ = M := mvPolynomialX_map_eval₂ (Int.castRingHom R) M
  have hA : X.toBlocks₁₁.map ψ = A := by
    ext r s; simpa [M, toBlocks₁₁] using congr_fun₂ hM (Sum.inl r) (Sum.inl s)
  have hB : ∀ r : Fin p, ψ (X.toBlocks₁₂ r 0) = B r j := fun r ↦ by
    simpa [M, toBlocks₁₂] using congr_fun₂ hM (Sum.inl r) (Sum.inr 0)
  have hC : ∀ s : Fin p, ψ (X.toBlocks₂₁ 0 s) = C i s := fun s ↦ by
    simpa [M, toBlocks₂₁] using congr_fun₂ hM (Sum.inr 0) (Sum.inl s)
  have hD : ψ (X.toBlocks₂₂ 0 0) = D i j := by
    simpa [M, toBlocks₂₂] using congr_fun₂ hM (Sum.inr 0) (Sum.inr 0)
  have hLHS : borderedMinor A B C D i j = ψ X.det := by
    rw [ψ.map_det, RingHom.mapMatrix_apply, hM, borderedMinor_apply]
  have hdetA : ψ X.toBlocks₁₁.det = A.det := by rw [ψ.map_det, RingHom.mapMatrix_apply, hA]
  have hadjA : ∀ r s : Fin p, ψ (X.toBlocks₁₁.adjugate r s) = A.adjugate r s := fun r s ↦ by
    have hmap := ψ.map_adjugate X.toBlocks₁₁
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hA] at hmap
    simpa using congr_fun₂ hmap r s
  have hRHS : ψ ((X.toBlocks₁₁.det • X.toBlocks₂₂ -
      X.toBlocks₂₁ * X.toBlocks₁₁.adjugate * X.toBlocks₁₂) default default) =
      (A.det • D - C * A.adjugate * B) i j := by
    change ψ (X.toBlocks₁₁.det * X.toBlocks₂₂ 0 0 -
      ∑ r : Fin p, (∑ s : Fin p, X.toBlocks₂₁ 0 s * X.toBlocks₁₁.adjugate s r) *
        X.toBlocks₁₂ r 0) =
      A.det * D i j - ∑ r : Fin p, (∑ s : Fin p, C i s * A.adjugate s r) * B r j
    simp only [map_sub, map_mul, map_sum, hdetA, hD, hC, hadjA, hB]
  rw [hLHS, congrArg ψ hXeq, hRHS]

/-- When the pivot block has size `p = 0`, `borderedMinor A B C D` equals `D`. -/
@[simp, grind =]
theorem borderedMinor_zero {q : ℕ} (A : Matrix (Fin 0) (Fin 0) R)
    (B : Matrix (Fin 0) (Fin q) R) (C : Matrix (Fin q) (Fin 0) R)
    (D : Matrix (Fin q) (Fin q) R) :
    borderedMinor A B C D = D := by
  have hCB : C * A.adjugate * B = 0 := by ext i j; simp [Matrix.mul_apply]
  rw [borderedMinor_eq_smul_sub_mul_adjugate_mul, det_isEmpty, one_smul, hCB, sub_zero]

/-- When the pivot block has size `p = 1`, the `(i, j)`-entry of `borderedMinor A B C D` is the
`2 × 2` Chiò minor `A 0 0 * D i j - C i 0 * B 0 j`. -/
@[grind =]
theorem borderedMinor_one_apply {q : ℕ} (A : Matrix (Fin 1) (Fin 1) R)
    (B : Matrix (Fin 1) (Fin q) R) (C : Matrix (Fin q) (Fin 1) R)
    (D : Matrix (Fin q) (Fin q) R) (i j : Fin q) :
    borderedMinor A B C D i j = A 0 0 * D i j - C i 0 * B 0 j := by
  rw [borderedMinor_eq_smul_sub_mul_adjugate_mul]
  simp [Matrix.sub_apply, Matrix.smul_apply, adjugate_subsingleton, Matrix.mul_apply]

/-- Connection to Chiò's pivotal condensation (`TauCeti.LinearAlgebra.Matrix.Condensation`): for
`M : Matrix (Fin (n + 1)) (Fin (n + 1)) R`, bordering the `1 × 1` upper-left pivot `(M 0 0)` gives
Chiò's `n × n` condensation matrix satisfying `M 0 0 * det(BM) = (M 0 0)^n * det M`. -/
theorem mul_det_borderedMinor_corner {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    M 0 0 *
      (borderedMinor (of fun (_ _ : Fin 1) ↦ M 0 0) (of fun (_ : Fin 1) j ↦ M 0 j.succ)
        (of fun i (_ : Fin 1) ↦ M i.succ 0) (of fun i j : Fin n ↦ M i.succ j.succ)).det =
      M 0 0 ^ n * M.det := by
  have hBM :
      borderedMinor (of fun (_ _ : Fin 1) ↦ M 0 0) (of fun (_ : Fin 1) j ↦ M 0 j.succ)
        (of fun i (_ : Fin 1) ↦ M i.succ 0) (of fun i j : Fin n ↦ M i.succ j.succ) =
      of fun i j : Fin n ↦ M 0 0 * M i.succ j.succ - M i.succ 0 * M 0 j.succ := by
    ext i j; rw [borderedMinor_one_apply]; simp
  rw [hBM, mul_det_condensation_eq_pow_mul_det]

/-! ### 3. Sylvester's determinantal identity -/

/-- **Sylvester's determinantal identity (cleared block form).** For any `p, q : ℕ` and any
block-partitioned `(p + q) × (p + q)` matrix `fromBlocks A B C D` over a commutative ring `R`,
`det A * det(BM(A, B, C, D)) = (det A)^q * det(fromBlocks A B C D)`. -/
theorem det_mul_det_borderedMinor {p q : ℕ} (A : Matrix (Fin p) (Fin p) R)
    (B : Matrix (Fin p) (Fin q) R) (C : Matrix (Fin q) (Fin p) R)
    (D : Matrix (Fin q) (Fin q) R) :
    A.det * (borderedMinor A B C D).det = A.det ^ q * (fromBlocks A B C D).det := by
  rw [borderedMinor_eq_smul_sub_mul_adjugate_mul]
  exact (det_pow_mul_det_fromBlocks_eq_det_mul_det_smul_sub A B C D).symm

/-- **Sylvester's determinantal identity (universal uncleared block form).** Whenever `1 ≤ q`,
`det(BM(A, B, C, D)) = (det A)^(q - 1) * det(fromBlocks A B C D)` holds unconditionally over every
commutative ring `R`, with no integral-domain or regularity assumption on `det A`. -/
theorem det_borderedMinor {p q : ℕ} (A : Matrix (Fin p) (Fin p) R)
    (B : Matrix (Fin p) (Fin q) R) (C : Matrix (Fin q) (Fin p) R)
    (D : Matrix (Fin q) (Fin q) R) (hq : 1 ≤ q) :
    (borderedMinor A B C D).det = A.det ^ (q - 1) * (fromBlocks A B C D).det := by
  set X := mvPolynomialX (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℤ
  have hmul := det_mul_det_borderedMinor
    X.toBlocks₁₁ X.toBlocks₁₂ X.toBlocks₂₁ X.toBlocks₂₂
  rw [fromBlocks_toBlocks] at hmul
  have hp : X.toBlocks₁₁.det ^ q = X.toBlocks₁₁.det * X.toBlocks₁₁.det ^ (q - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hq]
  rw [hp, mul_assoc] at hmul
  have hXeq := mul_left_cancel₀ det_toBlocks₁₁_mvPolynomialX_int_ne_zero hmul
  set M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R := fromBlocks A B C D
  set ψ : MvPolynomial ((Fin p ⊕ Fin q) × (Fin p ⊕ Fin q)) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (fun uv ↦ M uv.1 uv.2)
  have hM : X.map ψ = M := mvPolynomialX_map_eval₂ (Int.castRingHom R) M
  have hA : X.toBlocks₁₁.map ψ = A := by
    ext r s; simpa [M, toBlocks₁₁] using congr_fun₂ hM (Sum.inl r) (Sum.inl s)
  have hB : X.toBlocks₁₂.map ψ = B := by
    ext r s; simpa [M, toBlocks₁₂] using congr_fun₂ hM (Sum.inl r) (Sum.inr s)
  have hC : X.toBlocks₂₁.map ψ = C := by
    ext r s; simpa [M, toBlocks₂₁] using congr_fun₂ hM (Sum.inr r) (Sum.inl s)
  have hD : X.toBlocks₂₂.map ψ = D := by
    ext r s; simpa [M, toBlocks₂₂] using congr_fun₂ hM (Sum.inr r) (Sum.inr s)
  have hψ := congrArg ψ hXeq
  rw [ψ.map_det, RingHom.mapMatrix_apply, map_borderedMinor, hA, hB, hC, hD,
    map_mul, map_pow, ψ.map_det, RingHom.mapMatrix_apply, hA,
    ψ.map_det, RingHom.mapMatrix_apply, hM] at hψ
  exact hψ

private theorem det_fromBlocks_orderEmbOfFin {n k : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (S : Finset (Fin n)) (hS : #S = k) :
    (fromBlocks
      (A.submatrix (S.orderEmbOfFin hS) (S.orderEmbOfFin hS))
      (A.submatrix (S.orderEmbOfFin hS)
        (Sᶜ.orderEmbOfFin (by rw [card_compl, Fintype.card_fin, hS])))
      (A.submatrix (Sᶜ.orderEmbOfFin (by rw [card_compl, Fintype.card_fin, hS]))
        (S.orderEmbOfFin hS))
      (A.submatrix (Sᶜ.orderEmbOfFin (by rw [card_compl, Fintype.card_fin, hS]))
        (Sᶜ.orderEmbOfFin (by rw [card_compl, Fintype.card_fin, hS])))).det = A.det := by
  have hSc : #Sᶜ = n - k := by rw [card_compl, Fintype.card_fin, hS]
  set P := finSumEquivOfFinset hS hSc
  have hblk :
      fromBlocks
        (A.submatrix (S.orderEmbOfFin hS) (S.orderEmbOfFin hS))
        (A.submatrix (S.orderEmbOfFin hS) (Sᶜ.orderEmbOfFin hSc))
        (A.submatrix (Sᶜ.orderEmbOfFin hSc) (S.orderEmbOfFin hS))
        (A.submatrix (Sᶜ.orderEmbOfFin hSc) (Sᶜ.orderEmbOfFin hSc)) =
      A.submatrix P P := by
    ext (i | i) (j | j) <;> simp [P]
  rw [hblk, det_submatrix_equiv_self]

/-- **Sylvester's determinantal identity (cleared subset-indexed form).** For any `S ⊆ Fin n` with
`#S = k`, `det(A[S, S]) * det(Syl_S(A)) = det(A[S, S])^(n - k) * det A`. -/
theorem mul_det_sylvesterBordered {n k : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (S : Finset (Fin n)) (hS : #S = k) :
    (A.submatrix (S.orderEmbOfFin hS) (S.orderEmbOfFin hS)).det *
      (sylvesterBordered A S hS).det =
      (A.submatrix (S.orderEmbOfFin hS) (S.orderEmbOfFin hS)).det ^ (n - k) * A.det := by
  rw [sylvesterBordered_def, det_mul_det_borderedMinor, det_fromBlocks_orderEmbOfFin]

/-- **Sylvester's determinantal identity (universal subset-indexed form).** For any `S ⊆ Fin n`
with `#S = k` and `k < n`, `det(Syl_S(A)) = det(A[S, S])^(n - k - 1) * det A` holds over every
commutative ring `R`. -/
theorem det_sylvesterBordered {n k : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (S : Finset (Fin n)) (hS : #S = k) (hk : k < n) :
    (sylvesterBordered A S hS).det =
      (A.submatrix (S.orderEmbOfFin hS) (S.orderEmbOfFin hS)).det ^ (n - k - 1) * A.det := by
  rw [sylvesterBordered_def, det_borderedMinor _ _ _ _ (by omega), det_fromBlocks_orderEmbOfFin]

/-! ### 4. Desnanot–Jacobi identity, Dodgson `3 × 3` condensation, and tridiagonal recurrence -/

private def interiorFinset (m : ℕ) : Finset (Fin (m + 2)) :=
  Finset.univ.image fun i : Fin m ↦ i.castSucc.succ

private theorem card_interiorFinset (m : ℕ) : #(interiorFinset m) = m := by
  rw [interiorFinset, Finset.card_image_of_injective _
    (fun _ _ h ↦ Fin.castSucc_inj.mp (Fin.succ_inj.mp h)), Finset.card_fin]

private theorem orderEmbOfFin_interiorFinset (m : ℕ) (i : Fin m) :
    (interiorFinset m).orderEmbOfFin (card_interiorFinset m) i = i.castSucc.succ := by
  have hm : StrictMono (fun k : Fin m ↦ k.castSucc.succ) :=
    fun a b hab ↦ Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_castSucc_iff.mpr hab)
  have hmem : ∀ k : Fin m, k.castSucc.succ ∈ interiorFinset m := fun k ↦
    Finset.mem_image_of_mem _ (Finset.mem_univ k)
  exact (congrFun (Finset.orderEmbOfFin_unique (card_interiorFinset m) hmem hm) i).symm

private theorem orderEmbOfFin_compl_interiorFinset_apply (m : ℕ)
    (hSc : #(interiorFinset m)ᶜ = m + 2 - m) (x : Fin (m + 2 - m)) :
    (interiorFinset m)ᶜ.orderEmbOfFin hSc x = if x.val = 0 then 0 else Fin.last (m + 1) := by
  let f : Fin (m + 2 - m) → Fin (m + 2) := fun y ↦ if y.val = 0 then 0 else Fin.last (m + 1)
  have hf_mono : StrictMono f := by
    intro a b hab
    have hb1 : b.val = 1 := by omega
    have ha0 : a.val = 0 := by omega
    simp [f, ha0, hb1, Fin.pos_iff_ne_zero]
  have hf_mem : ∀ y, f y ∈ (interiorFinset m)ᶜ := by
    intro y
    rw [Finset.mem_compl, interiorFinset, Finset.mem_image]
    rintro ⟨i, -, hi⟩
    by_cases hy : y.val = 0
    · simp only [f, hy, ↓reduceIte] at hi; exact Fin.succ_ne_zero _ hi
    · simp only [f, hy, ↓reduceIte] at hi
      exact (Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_last i)).ne hi
  exact (congrFun (Finset.orderEmbOfFin_unique hSc hf_mem hf_mono) x).symm

private def shiftBorderPerm (m : ℕ) : Perm (Fin (m + 1)) :=
  finAddFlip.trans (finCongr (Nat.add_comm 1 m))

private theorem sign_shiftBorderPerm (m : ℕ) : Perm.sign (shiftBorderPerm m) = (-1) ^ m := by
  simpa [shiftBorderPerm] using TauCeti.sign_finAddFlip_trans_finCongr m 1

private theorem shiftBorderPerm_castAdd (m : ℕ) (r : Fin m) :
    shiftBorderPerm m (Fin.castAdd 1 r) = r.succ := by
  ext; simp [shiftBorderPerm, finAddFlip, Fin.val_succ]

private theorem shiftBorderPerm_natAdd (m : ℕ) (u : Fin 1) :
    shiftBorderPerm m (Fin.natAdd m u) = 0 := by
  rw [Subsingleton.elim u 0]
  ext; simp [shiftBorderPerm, finAddFlip]

private theorem det_border_zero_zero {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R) :
    (fromBlocks (interiorCore A) (of fun r (_ : Fin 1) ↦ A r.castSucc.succ 0)
      (of fun (_ : Fin 1) s ↦ A 0 s.castSucc.succ) (of fun (_ _ : Fin 1) ↦ A 0 0)).det =
      (A.submatrix (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove).det := by
  let e0 : Fin m ⊕ Fin 1 ≃ Fin (m + 1) := finSumFinEquiv.trans (shiftBorderPerm m)
  have hsub : fromBlocks (interiorCore A) (of fun r (_ : Fin 1) ↦ A r.castSucc.succ 0)
      (of fun (_ : Fin 1) s ↦ A 0 s.castSucc.succ) (of fun (_ _ : Fin 1) ↦ A 0 0) =
      (A.submatrix (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove).submatrix e0 e0 := by
    ext (r | u) (s | v)
    · simp only [fromBlocks_apply₁₁, interiorCore_apply, submatrix_apply, e0, Equiv.trans_apply,
        finSumFinEquiv_apply_left, shiftBorderPerm_castAdd, Fin.succAbove_last, Fin.succ_castSucc]
    · simp only [fromBlocks_apply₁₂, of_apply, submatrix_apply, e0, Equiv.trans_apply,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, shiftBorderPerm_castAdd,
        shiftBorderPerm_natAdd, Fin.succAbove_last, Fin.castSucc_zero, Fin.succ_castSucc]
    · simp only [fromBlocks_apply₂₁, of_apply, submatrix_apply, e0, Equiv.trans_apply,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, shiftBorderPerm_castAdd,
        shiftBorderPerm_natAdd, Fin.succAbove_last, Fin.castSucc_zero, Fin.succ_castSucc]
    · simp [e0, shiftBorderPerm_natAdd]
  rw [hsub, det_submatrix_equiv_self]

private theorem det_border_last_last {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R) :
    (fromBlocks (interiorCore A) (of fun r (_ : Fin 1) ↦ A r.castSucc.succ (Fin.last (m + 1)))
      (of fun (_ : Fin 1) s ↦ A (Fin.last (m + 1)) s.castSucc.succ)
      (of fun (_ _ : Fin 1) ↦ A (Fin.last (m + 1)) (Fin.last (m + 1)))).det =
      (A.submatrix (0 : Fin (m + 2)).succAbove (0 : Fin (m + 2)).succAbove).det := by
  let e1 : Fin m ⊕ Fin 1 ≃ Fin (m + 1) := finSumFinEquiv
  have hsub : fromBlocks (interiorCore A)
      (of fun r (_ : Fin 1) ↦ A r.castSucc.succ (Fin.last (m + 1)))
      (of fun (_ : Fin 1) s ↦ A (Fin.last (m + 1)) s.castSucc.succ)
      (of fun (_ _ : Fin 1) ↦ A (Fin.last (m + 1)) (Fin.last (m + 1))) =
      (A.submatrix (0 : Fin (m + 2)).succAbove (0 : Fin (m + 2)).succAbove).submatrix e1 e1 := by
    ext (r | u) (s | v)
    · simp only [fromBlocks_apply₁₁, interiorCore_apply, submatrix_apply, e1,
        finSumFinEquiv_apply_left, Fin.zero_succAbove]; rfl
    · rw [Subsingleton.elim v 0]; rfl
    · rw [Subsingleton.elim u 0]; rfl
    · rw [Subsingleton.elim u 0, Subsingleton.elim v 0]; rfl
  rw [hsub, det_submatrix_equiv_self]

private theorem det_border_zero_last {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R) :
    (fromBlocks (interiorCore A) (of fun r (_ : Fin 1) ↦ A r.castSucc.succ (Fin.last (m + 1)))
      (of fun (_ : Fin 1) s ↦ A 0 s.castSucc.succ)
      (of fun (_ _ : Fin 1) ↦ A 0 (Fin.last (m + 1)))).det =
      (-1 : R) ^ m *
        (A.submatrix (Fin.last (m + 1)).succAbove (0 : Fin (m + 2)).succAbove).det := by
  let e1 : Fin m ⊕ Fin 1 ≃ Fin (m + 1) := finSumFinEquiv
  have hsub : fromBlocks (interiorCore A)
      (of fun r (_ : Fin 1) ↦ A r.castSucc.succ (Fin.last (m + 1)))
      (of fun (_ : Fin 1) s ↦ A 0 s.castSucc.succ)
      (of fun (_ _ : Fin 1) ↦ A 0 (Fin.last (m + 1))) =
      ((A.submatrix (Fin.last (m + 1)).succAbove (0 : Fin (m + 2)).succAbove).submatrix
        (shiftBorderPerm m) id).submatrix e1 e1 := by
    ext (r | u) (s | v)
    · simp only [fromBlocks_apply₁₁, interiorCore_apply, submatrix_apply, e1,
        finSumFinEquiv_apply_left, shiftBorderPerm_castAdd, Fin.succAbove_last, Fin.zero_succAbove,
        id_eq, Fin.succ_castSucc]; rfl
    · rw [Subsingleton.elim v 0]
      simp only [fromBlocks_apply₁₂, of_apply, submatrix_apply, e1, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, shiftBorderPerm_castAdd, Fin.succAbove_last,
        Fin.zero_succAbove, id_eq, Fin.succ_castSucc]; rfl
    · rw [Subsingleton.elim u 0]
      simp only [fromBlocks_apply₂₁, of_apply, submatrix_apply, e1, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, shiftBorderPerm_natAdd, Fin.succAbove_last,
        Fin.castSucc_zero, Fin.zero_succAbove, id_eq]; rfl
    · rw [Subsingleton.elim u 0, Subsingleton.elim v 0]
      simp only [fromBlocks_apply₂₂, of_apply, submatrix_apply, e1, finSumFinEquiv_apply_right,
        shiftBorderPerm_natAdd, Fin.succAbove_last, Fin.castSucc_zero, Fin.zero_succAbove, id_eq]
      rfl
  rw [hsub, det_submatrix_equiv_self, det_permute, sign_shiftBorderPerm]
  simp

private theorem det_border_last_zero {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R) :
    (fromBlocks (interiorCore A) (of fun r (_ : Fin 1) ↦ A r.castSucc.succ 0)
      (of fun (_ : Fin 1) s ↦ A (Fin.last (m + 1)) s.castSucc.succ)
      (of fun (_ _ : Fin 1) ↦ A (Fin.last (m + 1)) 0)).det =
      (-1 : R) ^ m *
        (A.submatrix (0 : Fin (m + 2)).succAbove (Fin.last (m + 1)).succAbove).det := by
  rw [← det_transpose, fromBlocks_transpose, ← interiorCore_transpose]
  have htr := det_border_zero_last Aᵀ
  have hsub : (Aᵀ.submatrix (Fin.last (m + 1)).succAbove (0 : Fin (m + 2)).succAbove).det =
      (A.submatrix (0 : Fin (m + 2)).succAbove (Fin.last (m + 1)).succAbove).det := by
    rw [← det_transpose]; rfl
  rw [← hsub, ← htr]
  congr 1

/-- **Desnanot–Jacobi four-corner identity.** For every `(m + 2) × (m + 2)` matrix `A` over a
commutative ring `R`, `(det A_core) * det A` equals
`det A^{(m+1, m+1)} * det A^{(0, 0)} - det A^{(m+1, 0)} * det A^{(0, m+1)}`. -/
theorem det_interiorCore_mul_det {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R) :
    (interiorCore A).det * A.det =
      (A.submatrix (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove).det *
        (A.submatrix (0 : Fin (m + 2)).succAbove (0 : Fin (m + 2)).succAbove).det -
      (A.submatrix (Fin.last (m + 1)).succAbove (0 : Fin (m + 2)).succAbove).det *
        (A.submatrix (0 : Fin (m + 2)).succAbove (Fin.last (m + 1)).succAbove).det := by
  have hsyl := det_sylvesterBordered A (interiorFinset m) (card_interiorFinset m) (by omega)
  have hcore : A.submatrix
      ((interiorFinset m).orderEmbOfFin (card_interiorFinset m))
      ((interiorFinset m).orderEmbOfFin (card_interiorFinset m)) = interiorCore A := by
    ext i j; simp [orderEmbOfFin_interiorFinset]
  have hexp : m + 2 - m - 1 = 1 := by omega
  rw [hcore, hexp, pow_one] at hsyl
  let e2 : Fin 2 ≃ Fin (m + 2 - m) := finCongr (by omega)
  have hdet2 : (sylvesterBordered A (interiorFinset m) (card_interiorFinset m)).det =
      ((sylvesterBordered A (interiorFinset m) (card_interiorFinset m)).submatrix e2 e2).det := by
    rw [det_submatrix_equiv_self]
  rw [hdet2, det_fin_two] at hsyl
  have hSc : #(interiorFinset m)ᶜ = m + 2 - m := by
    rw [card_compl, Fintype.card_fin, card_interiorFinset]
  have hc0 : (interiorFinset m)ᶜ.orderEmbOfFin hSc (e2 0) = 0 := by
    simpa [e2] using orderEmbOfFin_compl_interiorFinset_apply m hSc (e2 0)
  have hc1 : (interiorFinset m)ᶜ.orderEmbOfFin hSc (e2 1) = Fin.last (m + 1) := by
    simpa [e2] using orderEmbOfFin_compl_interiorFinset_apply m hSc (e2 1)
  have h00 : ((sylvesterBordered A (interiorFinset m) (card_interiorFinset m)).submatrix e2 e2)
      0 0 = (A.submatrix (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove).det := by
    rw [submatrix_apply, sylvesterBordered_apply]
    simp only [hcore, orderEmbOfFin_interiorFinset, hc0]
    exact det_border_zero_zero A
  have h11 : ((sylvesterBordered A (interiorFinset m) (card_interiorFinset m)).submatrix e2 e2)
      1 1 = (A.submatrix (0 : Fin (m + 2)).succAbove (0 : Fin (m + 2)).succAbove).det := by
    rw [submatrix_apply, sylvesterBordered_apply]
    simp only [hcore, orderEmbOfFin_interiorFinset, hc1]
    exact det_border_last_last A
  have h01 : ((sylvesterBordered A (interiorFinset m) (card_interiorFinset m)).submatrix e2 e2)
      0 1 = (-1 : R) ^ m *
        (A.submatrix (Fin.last (m + 1)).succAbove (0 : Fin (m + 2)).succAbove).det := by
    rw [submatrix_apply, sylvesterBordered_apply]
    simp only [hcore, orderEmbOfFin_interiorFinset, hc0, hc1]
    exact det_border_zero_last A
  have h10 : ((sylvesterBordered A (interiorFinset m) (card_interiorFinset m)).submatrix e2 e2)
      1 0 = (-1 : R) ^ m *
        (A.submatrix (0 : Fin (m + 2)).succAbove (Fin.last (m + 1)).succAbove).det := by
    rw [submatrix_apply, sylvesterBordered_apply]
    simp only [hcore, orderEmbOfFin_interiorFinset, hc0, hc1]
    exact det_border_last_zero A
  rw [h00, h11, h01, h10] at hsyl
  set s : R := (-1 : R) ^ m
  have hsign : s * s = 1 := by
    dsimp [s]; rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  linear_combination -hsyl -
    (A.submatrix (Fin.last (m + 1)).succAbove (0 : Fin (m + 2)).succAbove).det *
      (A.submatrix (0 : Fin (m + 2)).succAbove (Fin.last (m + 1)).succAbove).det * hsign

/-- **Dodgson's `3 × 3` contiguous condensation identity.** For every `3 × 3` matrix `A` over a
commutative ring `R`, the `2 × 2` Dodgson condensation matrix satisfies
`det(Dod(A)) = A 1 1 * det A`. -/
theorem det_dodgsonCondensation_fin_three (A : Matrix (Fin 3) (Fin 3) R) :
    (dodgsonCondensation A).det = A 1 1 * A.det := by
  have hdj := det_interiorCore_mul_det (m := 1) A
  have hcore : (interiorCore A).det = A 1 1 := by rw [det_fin_one, interiorCore_apply]; rfl
  have h22 : (A.submatrix (Fin.last 2).succAbove (Fin.last 2).succAbove).det =
      dodgsonCondensation A 0 0 := by rw [det_fin_two, dodgsonCondensation_apply]; rfl
  have h00 : (A.submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove).det =
      dodgsonCondensation A 1 1 := by rw [det_fin_two, dodgsonCondensation_apply]; rfl
  have h20 : (A.submatrix (Fin.last 2).succAbove (0 : Fin 3).succAbove).det =
      dodgsonCondensation A 0 1 := by rw [det_fin_two, dodgsonCondensation_apply]; rfl
  have h02 : (A.submatrix (0 : Fin 3).succAbove (Fin.last 2).succAbove).det =
      dodgsonCondensation A 1 0 := by rw [det_fin_two, dodgsonCondensation_apply]; rfl
  rw [hcore, h22, h00, h20, h02] at hdj
  rw [det_fin_two, hdj]

end Definitions

/-! ### 5. Tridiagonal matrices, continuant recurrence, and singular-core sharpness -/

section IsTridiagonal

variable {R : Type*}

/-- A square `n × n` matrix `A : Matrix (Fin n) (Fin n) R` is *tridiagonal* when every entry more
than one step away from the main diagonal vanishes (`(i : ℕ) + 1 < j` or `(j : ℕ) + 1 < i` implies
`A i j = 0`). -/
def IsTridiagonal [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, ((i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) → A i j = 0

/-- Definitional characterization of `Matrix.IsTridiagonal`. -/
theorem isTridiagonal_def [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    A.IsTridiagonal ↔ ∀ i j : Fin n, ((i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) → A i j = 0 := Iff.rfl

/-- Pointwise criterion for `Matrix.IsTridiagonal`. -/
@[grind =]
theorem isTridiagonal_iff [Zero R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R} :
    A.IsTridiagonal ↔ ∀ i j : Fin n, ((i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) → A i j = 0 := Iff.rfl

/-- The zero matrix is tridiagonal. -/
@[simp]
theorem isTridiagonal_zero [Zero R] {n : ℕ} : (0 : Matrix (Fin n) (Fin n) R).IsTridiagonal :=
  fun _ _ _ ↦ rfl

/-- Every diagonal matrix is tridiagonal. -/
@[simp]
theorem isTridiagonal_diagonal [Zero R] {n : ℕ} (d : Fin n → R) : (diagonal d).IsTridiagonal := by
  intro i j hij; apply diagonal_apply_ne; rintro rfl; omega

/-- Every identity matrix is tridiagonal. -/
@[simp]
theorem isTridiagonal_one [Zero R] [One R] {n : ℕ} : (1 : Matrix (Fin n) (Fin n) R).IsTridiagonal :=
  by simpa using isTridiagonal_diagonal (fun _ : Fin n ↦ (1 : R))

/-- A matrix `A` is tridiagonal if and only if its transpose `Aᵀ` is tridiagonal. -/
@[simp, grind =]
theorem isTridiagonal_transpose_iff [Zero R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R} :
    Aᵀ.IsTridiagonal ↔ A.IsTridiagonal :=
  ⟨fun h i j hij ↦ h j i hij.symm, fun h i j hij ↦ h j i hij.symm⟩

/-- Transposition preserves `Matrix.IsTridiagonal`. -/
theorem IsTridiagonal.transpose [Zero R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsTridiagonal) : Aᵀ.IsTridiagonal :=
  isTridiagonal_transpose_iff.mpr hA

/-- Addition preserves `Matrix.IsTridiagonal`. -/
theorem IsTridiagonal.add [AddZeroClass R] {n : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsTridiagonal) (hB : B.IsTridiagonal) : (A + B).IsTridiagonal := by
  intro i j hij; rw [Matrix.add_apply, hA i j hij, hB i j hij, add_zero]

/-- Positive non-vacuity witness for `Matrix.IsTridiagonal` on `Fin 3` over any `[Zero R]
[Nontrivial R]`: there exists a `3 × 3` tridiagonal matrix with a nonzero superdiagonal entry. -/
theorem exists_isTridiagonal_and_ne_zero [Zero R] [Nontrivial R] :
    ∃ A : Matrix (Fin 3) (Fin 3) R, A.IsTridiagonal ∧ A 0 1 ≠ 0 := by
  obtain ⟨r, hr⟩ := exists_ne (0 : R)
  refine ⟨of fun i j ↦ if (i : ℕ) + 1 = j then r else 0, fun i j hij ↦ ?_, by simpa using hr⟩
  simp only [of_apply, ite_eq_right_iff]; intro heq; omega

/-- Negative non-tautology witness for `Matrix.IsTridiagonal` on `Fin 3` over any `[Zero R]
[Nontrivial R]`: there exists a `3 × 3` matrix that is not tridiagonal. -/
theorem exists_not_isTridiagonal [Zero R] [Nontrivial R] :
    ∃ A : Matrix (Fin 3) (Fin 3) R, ¬ A.IsTridiagonal := by
  obtain ⟨r, hr⟩ := exists_ne (0 : R)
  refine ⟨of fun i j ↦ if i = 0 ∧ j = 2 then r else 0, fun hA ↦ hr ?_⟩
  simpa using hA 0 2 (Or.inl (by decide))

end IsTridiagonal

section TridiagonalDet

variable {R : Type*} [CommRing R]

/-- For a tridiagonal `(m + 2) × (m + 2)` matrix `A`, deleting the last row (`m + 1`) and first
column (`0`) produces a lower-triangular matrix whose determinant is the superdiagonal product
`∏ k : Fin (m + 1), A k.castSucc k.succ`. -/
theorem IsTridiagonal.det_submatrix_last_zero {m : ℕ}
    {A : Matrix (Fin (m + 2)) (Fin (m + 2)) R} (hA : A.IsTridiagonal) :
    (A.submatrix (Fin.last (m + 1)).succAbove (0 : Fin (m + 2)).succAbove).det =
      ∏ k : Fin (m + 1), A k.castSucc k.succ := by
  have hlow : (A.submatrix (Fin.last (m + 1)).succAbove
      (0 : Fin (m + 2)).succAbove).IsLowerTriangular := by
    intro p q hpq
    simp only [submatrix_apply, Fin.succAbove_last, Fin.zero_succAbove]
    apply hA; left; simp only [Fin.val_castSucc, Fin.val_succ]
    have hpq' : (p : ℕ) < q := hpq
    omega
  rw [det_of_isLowerTriangular _ hlow]
  exact Finset.prod_congr rfl fun k _ ↦ by simp

/-- For a tridiagonal `(m + 2) × (m + 2)` matrix `A`, deleting the first row (`0`) and last
column (`m + 1`) produces an upper-triangular matrix whose determinant is the subdiagonal product
`∏ k : Fin (m + 1), A k.succ k.castSucc`. -/
theorem IsTridiagonal.det_submatrix_zero_last {m : ℕ}
    {A : Matrix (Fin (m + 2)) (Fin (m + 2)) R} (hA : A.IsTridiagonal) :
    (A.submatrix (0 : Fin (m + 2)).succAbove (Fin.last (m + 1)).succAbove).det =
      ∏ k : Fin (m + 1), A k.succ k.castSucc := by
  have htr := hA.transpose.det_submatrix_last_zero
  rw [← det_transpose, transpose_submatrix]
  simpa using htr

/-- **Tridiagonal Desnanot–Jacobi continuant identity.** For every tridiagonal `(m + 2) × (m + 2)`
matrix `A` over a commutative ring `R`, `(det A_core) * det A` equals
`det A^{(m+1, m+1)} * det A^{(0, 0)} - (∏ k, A k (k + 1)) * (∏ k, A (k + 1) k)`. -/
theorem IsTridiagonal.det_interiorCore_mul_det {m : ℕ}
    {A : Matrix (Fin (m + 2)) (Fin (m + 2)) R} (hA : A.IsTridiagonal) :
    (Matrix.interiorCore A).det * A.det =
      (A.submatrix (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove).det *
        (A.submatrix (0 : Fin (m + 2)).succAbove (0 : Fin (m + 2)).succAbove).det -
      (∏ k : Fin (m + 1), A k.castSucc k.succ) *
        (∏ k : Fin (m + 1), A k.succ k.castSucc) := by
  rw [Matrix.det_interiorCore_mul_det, hA.det_submatrix_last_zero, hA.det_submatrix_zero_last]

/-! ### 6. Singular-core sharpness witness `Z_c` -/

/-- The `3 × 3` singular-core sharpness family `Z_c` (`c : ℤ`) with off-diagonal swap on rows/cols
`0, 1`, zero center entry `(Z_c) 1 1 = 0`, and lower-right entry `(Z_c) 2 2 = c`:
`[[0, 1, 0], [1, 0, 0], [0, 0, c]]` defined via `Matrix.of`. -/
def singularCoreWitness (c : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else if i = 2 ∧ j = 2 then c else 0

/-- Definitional equation for `Matrix.singularCoreWitness`. -/
theorem singularCoreWitness_def (c : ℤ) :
    singularCoreWitness c = of fun i j ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else if i = 2 ∧ j = 2 then c else 0 := rfl

/-- Entrywise evaluation of `Matrix.singularCoreWitness`. -/
@[simp, grind =]
theorem singularCoreWitness_apply (c : ℤ) (i j : Fin 3) :
    singularCoreWitness c i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else if i = 2 ∧ j = 2 then c else 0 := rfl

/-- Every `Z_c` in `Matrix.singularCoreWitness` is tridiagonal. -/
theorem isTridiagonal_singularCoreWitness (c : ℤ) : (singularCoreWitness c).IsTridiagonal := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-- The central `(1, 1)` entry of `singularCoreWitness c` vanishes for every `c : ℤ`. -/
theorem singularCoreWitness_one_one (c : ℤ) : singularCoreWitness c 1 1 = 0 := by
  simp [singularCoreWitness_apply]

/-- The Dodgson condensation determinant of `singularCoreWitness c` vanishes for every `c : ℤ`. -/
@[simp]
theorem det_dodgsonCondensation_singularCoreWitness (c : ℤ) :
    (dodgsonCondensation (singularCoreWitness c)).det = 0 := by
  rw [det_dodgsonCondensation_fin_three, singularCoreWitness_one_one, zero_mul]

/-- The four `2 × 2` corner minors of `Z_c` are `(-1, 0, 0, 0)` independently of `c : ℤ`. -/
theorem corner_minors_singularCoreWitness (c : ℤ) :
    ((singularCoreWitness c).submatrix (Fin.last 2).succAbove (Fin.last 2).succAbove).det = -1 ∧
      ((singularCoreWitness c).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove).det = 0 ∧
      ((singularCoreWitness c).submatrix (Fin.last 2).succAbove (0 : Fin 3).succAbove).det = 0 ∧
      ((singularCoreWitness c).submatrix (0 : Fin 3).succAbove (Fin.last 2).succAbove).det = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [det_fin_two]; simp [singularCoreWitness_apply, Fin.succAbove]

/-- The determinant of `singularCoreWitness c` equals `-c`, taking arbitrary integer values. -/
@[simp]
theorem det_singularCoreWitness (c : ℤ) : (singularCoreWitness c).det = -c := by
  rw [det_fin_three]; simp

/-- **Singular-core non-determination of `det A`.** When `det A_core = 0`, the four `(m + 1) ×
(m + 1)` corner minors do not determine `det A`: for any two distinct integers `c₁ ≠ c₂`,
`singularCoreWitness c₁` and `singularCoreWitness c₂` have vanishing interior-core determinant and
identical `2 × 2` corner determinants `(-1, 0, 0, 0)`, yet distinct `3 × 3` determinants `-c₁ ≠
-c₂`. -/
theorem exists_singularCore_corner_minors_eq_det_ne {c₁ c₂ : ℤ} (hc : c₁ ≠ c₂) :
    (Matrix.interiorCore (singularCoreWitness c₁)).det = 0 ∧
      (Matrix.interiorCore (singularCoreWitness c₂)).det = 0 ∧
      dodgsonCondensation (singularCoreWitness c₁) =
        dodgsonCondensation (singularCoreWitness c₂) ∧
      (singularCoreWitness c₁).det ≠ (singularCoreWitness c₂).det := by
  refine ⟨by rw [det_fin_one, interiorCore_apply]; simp,
    by rw [det_fin_one, interiorCore_apply]; simp, ?_,
    by rw [det_singularCoreWitness, det_singularCoreWitness, ne_eq, neg_inj]; exact hc⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dodgsonCondensation_apply, singularCoreWitness_apply]

end TridiagonalDet

end Matrix
