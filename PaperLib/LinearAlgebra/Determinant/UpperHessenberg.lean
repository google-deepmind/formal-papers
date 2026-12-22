module

public import PaperLib.Algebra.ContinuedFractions.Continuant
public import PaperLib.Algebra.LinearRecurrence.Lucas
public import PaperLib.LinearAlgebra.Determinant.Condensation
public import Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Upper-Hessenberg Recurrences, Tridiagonal Continuants, and Linear Recurrence Matrices

This module develops determinantal formulas for upper-Hessenberg matrices parameterized by upper
triangular columns and subdiagonal entries, tridiagonal continuant matrices, and order-`m` linear
recurrence Hessenberg matrices over arbitrary commutative rings `R`:

1. **Canonical Hessenberg and tridiagonal matrix families**: `Matrix.hessenbergColMatrix`,
   `Matrix.unitHessenbergColMatrix`, `Matrix.tridiagonalMatrix`, `Matrix.subNegOneTridiag`, and
   `Matrix.linearRecurrenceHessenberg`, with defining equations, `@[simp, grind =]` entrywise
   evaluations, leading-principal-submatrix stability (`submatrix_castLE_*`),
   `Matrix.IsTridiagonal.isUpperHessenberg`, and `Matrix.map` naturality.
2. **Upper-Hessenberg column-expansion recurrences**: deriving `det_hessenbergColMatrix_succ` from
   last-column Laplace expansion, and recovering any sequence with
   `u (j + 1) = ∑ i ∈ range (j + 1), (∏ r ∈ Ico i j, d r) * p j i * u i` via
   `(hessenbergColMatrix p d n).det * u 0 = u n` (`det_hessenbergColMatrix_eq_of_rec`,
   `det_unitHessenbergColMatrix_eq_of_rec`).
3. **Three-term tridiagonal recurrences and continuant/Lucas bridges**:
   `det_tridiagonalMatrix_add_two`, `det_tridiagonalMatrix_eq_of_threeTerm`,
   `det_tridiagonalMatrix_interiorCore_mul_det`, and `subNegOneTridiag` specializations identifying
   `(-1)`-subdiagonal tridiagonal determinants with Euler continuants (`GenContFract.continuant`)
   and Lucas sequences (`LinearRecurrence.lucasU`, `LinearRecurrence.lucasV`).
4. **Order-`m` linear recurrence Hessenberg determinants**: `det_linearRecurrenceHessenberg_eq` for
   variable-coefficient recurrences of order `m` and
   `det_linearRecurrenceHessenberg_of_isSolution` for `LinearRecurrence.IsSolution`, with integer
   non-vacuity and sharpness witnesses.

## Main declarations

* `Matrix.hessenbergColMatrix`, `Matrix.unitHessenbergColMatrix`, `Matrix.tridiagonalMatrix`,
  `Matrix.subNegOneTridiag`, `Matrix.linearRecurrenceHessenberg`
* `Matrix.IsTridiagonal.isUpperHessenberg`, `Matrix.interiorCore_tridiagonalMatrix`,
  `Matrix.det_tridiagonalMatrix_interiorCore_mul_det`
* `Matrix.det_hessenbergColMatrix_succ`, `Matrix.det_hessenbergColMatrix_eq_of_rec`,
  `Matrix.det_hessenbergColMatrix_eq_of_rec_one`, `Matrix.det_unitHessenbergColMatrix_eq_of_rec`,
  `Matrix.det_unitHessenbergColMatrix_eq_of_rec_one`
* `Matrix.det_tridiagonalMatrix_add_two`, `Matrix.det_tridiagonalMatrix_eq_of_threeTerm`,
  `Matrix.det_subNegOneTridiag_add_two`, `Matrix.det_subNegOneTridiag_eq_of_threeTerm`
* `Matrix.det_subNegOneTridiag_one_eq_continuant`,
  `Matrix.det_subNegOneTridiag_const_neg_eq_lucasU`, `Matrix.det_subNegOneTridiag_lucasV`
* `Matrix.det_linearRecurrenceHessenberg_eq`, `Matrix.det_linearRecurrenceHessenberg_of_isSolution`
* `Matrix.exists_isUpperHessenberg_not_isTridiagonal`, `Matrix.det_subNegOneTridiag_lucasV_zero_ne`
-/

public section

namespace Matrix

open Finset

/-! ### 1. Tridiagonal to upper-Hessenberg bridge -/

section Bridge

variable {R : Type*}

/-- Every tridiagonal `n × n` matrix (`Matrix.IsTridiagonal`) is upper Hessenberg. -/
theorem IsTridiagonal.isUpperHessenberg [Zero R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsTridiagonal) : A.IsUpperHessenberg :=
  isUpperHessenberg_fin_iff.mpr fun i j hij ↦ isTridiagonal_iff.mp hA i j (Or.inr hij)

end Bridge

/-! ### 2. Canonical upper-Hessenberg and tridiagonal matrix constructors -/

section HessenbergCol

variable {R : Type*} [Zero R] [Neg R]

/-- The `n × n` upper-Hessenberg matrix parameterized by column upper-triangular entries `p j i`
(`i ≤ j`) and negated subdiagonal entries `-d j` at `(j + 1, j)`. -/
@[expose] def hessenbergColMatrix (p : ℕ → ℕ → R) (d : ℕ → R) (n : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  of fun i j : Fin n ↦
    if (i : ℕ) ≤ j then p j i else if (i : ℕ) = (j : ℕ) + 1 then -d j else 0

/-- Definitional equation for `Matrix.hessenbergColMatrix`. -/
theorem hessenbergColMatrix_def (p : ℕ → ℕ → R) (d : ℕ → R) (n : ℕ) :
    hessenbergColMatrix p d n =
      of fun i j : Fin n ↦
        if (i : ℕ) ≤ j then p j i else if (i : ℕ) = (j : ℕ) + 1 then -d j else 0 := rfl

/-- Entrywise evaluation of `Matrix.hessenbergColMatrix`. -/
@[simp, grind =]
theorem hessenbergColMatrix_apply (p : ℕ → ℕ → R) (d : ℕ → R) {n : ℕ} (i j : Fin n) :
    hessenbergColMatrix p d n i j =
      if (i : ℕ) ≤ j then p j i else if (i : ℕ) = (j : ℕ) + 1 then -d j else 0 := rfl

/-- Every `Matrix.hessenbergColMatrix` is upper Hessenberg. -/
@[simp]
theorem isUpperHessenberg_hessenbergColMatrix (p : ℕ → ℕ → R) (d : ℕ → R) (n : ℕ) :
    (hessenbergColMatrix p d n).IsUpperHessenberg :=
  isUpperHessenberg_fin_iff.mpr fun i j hij ↦ by
    rw [hessenbergColMatrix_apply]; split_ifs <;> first | rfl | omega

/-- Leading `k × k` principal submatrix stability for `Matrix.hessenbergColMatrix`. -/
@[simp, grind =]
theorem submatrix_castLE_hessenbergColMatrix (p : ℕ → ℕ → R) (d : ℕ → R) {k n : ℕ}
    (h : k ≤ n) :
    (hessenbergColMatrix p d n).submatrix (Fin.castLE h) (Fin.castLE h) =
      hessenbergColMatrix p d k := by ext i j; simp

end HessenbergCol

section UnitHessenbergCol

variable {R : Type*} [Zero R] [One R] [Neg R]

/-- The unit-subdiagonal specialization of `hessenbergColMatrix` with constant subdiagonal entries
`-1` at `(j + 1, j)`. -/
@[expose] def unitHessenbergColMatrix (p : ℕ → ℕ → R) (n : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  hessenbergColMatrix p (fun _ ↦ 1) n

/-- Definitional equation for `Matrix.unitHessenbergColMatrix`. -/
theorem unitHessenbergColMatrix_def (p : ℕ → ℕ → R) (n : ℕ) :
    unitHessenbergColMatrix p n = hessenbergColMatrix p (fun _ ↦ 1) n := rfl

/-- Entrywise evaluation of `Matrix.unitHessenbergColMatrix`. -/
@[simp, grind =]
theorem unitHessenbergColMatrix_apply (p : ℕ → ℕ → R) {n : ℕ} (i j : Fin n) :
    unitHessenbergColMatrix p n i j =
      if (i : ℕ) ≤ j then p j i else if (i : ℕ) = (j : ℕ) + 1 then -1 else 0 := rfl

/-- Every `Matrix.unitHessenbergColMatrix` is upper Hessenberg. -/
@[simp]
theorem isUpperHessenberg_unitHessenbergColMatrix (p : ℕ → ℕ → R) (n : ℕ) :
    (unitHessenbergColMatrix p n).IsUpperHessenberg :=
  isUpperHessenberg_hessenbergColMatrix p (fun _ ↦ 1) n

/-- Leading `k × k` principal submatrix stability for `Matrix.unitHessenbergColMatrix`. -/
@[simp, grind =]
theorem submatrix_castLE_unitHessenbergColMatrix (p : ℕ → ℕ → R) {k n : ℕ} (h : k ≤ n) :
    (unitHessenbergColMatrix p n).submatrix (Fin.castLE h) (Fin.castLE h) =
      unitHessenbergColMatrix p k :=
  submatrix_castLE_hessenbergColMatrix p (fun _ ↦ 1) h

end UnitHessenbergCol

section Tridiagonal

variable {R : Type*} [Zero R]

/-- The `n × n` tridiagonal matrix with main diagonal `b i`, subdiagonal `a j` at `(j + 1, j)`,
and superdiagonal `c i` at `(i, i + 1)`. -/
@[expose] def tridiagonalMatrix (a b c : ℕ → R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  of fun i j : Fin n ↦
    if (i : ℕ) = j then b i
    else if (i : ℕ) + 1 = j then c i
    else if (i : ℕ) = (j : ℕ) + 1 then a j
    else 0

/-- Definitional equation for `Matrix.tridiagonalMatrix`. -/
theorem tridiagonalMatrix_def (a b c : ℕ → R) (n : ℕ) :
    tridiagonalMatrix a b c n =
      of fun i j : Fin n ↦
        if (i : ℕ) = j then b i else if (i : ℕ) + 1 = j then c i
        else if (i : ℕ) = (j : ℕ) + 1 then a j else 0 := rfl

/-- Entrywise evaluation of `Matrix.tridiagonalMatrix`. -/
@[simp, grind =]
theorem tridiagonalMatrix_apply (a b c : ℕ → R) {n : ℕ} (i j : Fin n) :
    tridiagonalMatrix a b c n i j =
      if (i : ℕ) = j then b i else if (i : ℕ) + 1 = j then c i
      else if (i : ℕ) = (j : ℕ) + 1 then a j else 0 := rfl

/-- Every `Matrix.tridiagonalMatrix` satisfies `Matrix.IsTridiagonal`. -/
@[simp]
theorem isTridiagonal_tridiagonalMatrix (a b c : ℕ → R) (n : ℕ) :
    (tridiagonalMatrix a b c n).IsTridiagonal :=
  isTridiagonal_iff.mpr fun i j hij ↦ by
    rw [tridiagonalMatrix_apply]; split_ifs <;> first | rfl | omega

/-- Every `Matrix.tridiagonalMatrix` is upper Hessenberg. -/
@[simp]
theorem isUpperHessenberg_tridiagonalMatrix (a b c : ℕ → R) (n : ℕ) :
    (tridiagonalMatrix a b c n).IsUpperHessenberg :=
  (isTridiagonal_tridiagonalMatrix a b c n).isUpperHessenberg

/-- Leading `k × k` principal submatrix stability for `Matrix.tridiagonalMatrix`. -/
@[simp, grind =]
theorem submatrix_castLE_tridiagonalMatrix (a b c : ℕ → R) {k n : ℕ} (h : k ≤ n) :
    (tridiagonalMatrix a b c n).submatrix (Fin.castLE h) (Fin.castLE h) =
      tridiagonalMatrix a b c k := by ext i j; simp

/-- Transposing `tridiagonalMatrix a b c n` exchanges its subdiagonal `a` and superdiagonal `c`. -/
@[simp, grind =]
theorem tridiagonalMatrix_transpose (a b c : ℕ → R) (n : ℕ) :
    (tridiagonalMatrix a b c n)ᵀ = tridiagonalMatrix c b a n := by
  ext i j
  rw [transpose_apply, tridiagonalMatrix_apply, tridiagonalMatrix_apply]
  split_ifs <;> first | rfl | (exfalso; omega) | simp_all

/-- The interior core of an `(m + 2) × (m + 2)` `tridiagonalMatrix` shifts parameters by `+1`. -/
@[simp, grind =]
theorem interiorCore_tridiagonalMatrix (a b c : ℕ → R) (m : ℕ) :
    interiorCore (tridiagonalMatrix a b c (m + 2)) =
      tridiagonalMatrix (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) (fun k ↦ c (k + 1)) m := by
  ext i j
  rw [interiorCore_apply, tridiagonalMatrix_apply, tridiagonalMatrix_apply]
  simp [Fin.val_castSucc, Fin.val_succ]

end Tridiagonal

section TridiagonalToHessenberg

variable {R : Type*}

/-- Presentation of `tridiagonalMatrix a b c n` as a `hessenbergColMatrix`. -/
theorem tridiagonalMatrix_eq_hessenbergColMatrix [AddGroup R] (a b c : ℕ → R) (n : ℕ) :
    tridiagonalMatrix a b c n =
      hessenbergColMatrix
        (fun j i ↦ if i = j then b j else if i + 1 = j then c i else 0) (fun j ↦ -a j) n := by
  ext i j
  rw [tridiagonalMatrix_apply, hessenbergColMatrix_apply]
  split_ifs <;> first | rfl | (exfalso; omega) | simp_all

end TridiagonalToHessenberg

section SubNegOneTridiag

variable {R : Type*} [Zero R] [One R] [Neg R]

/-- The `(-1)`-subdiagonal tridiagonal continuant matrix with diagonal `b` and superdiagonal `c`.
-/
@[expose] def subNegOneTridiag (b c : ℕ → R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  tridiagonalMatrix (fun _ ↦ -1) b c n

/-- Definitional equation for `Matrix.subNegOneTridiag`. -/
theorem subNegOneTridiag_def (b c : ℕ → R) (n : ℕ) :
    subNegOneTridiag b c n = tridiagonalMatrix (fun _ ↦ -1) b c n := rfl

/-- Entrywise evaluation of `Matrix.subNegOneTridiag`. -/
@[simp, grind =]
theorem subNegOneTridiag_apply (b c : ℕ → R) {n : ℕ} (i j : Fin n) :
    subNegOneTridiag b c n i j =
      if (i : ℕ) = j then b i else if (i : ℕ) + 1 = j then c i
      else if (i : ℕ) = (j : ℕ) + 1 then -1 else 0 := rfl

/-- Every `Matrix.subNegOneTridiag` satisfies `Matrix.IsTridiagonal`. -/
@[simp]
theorem isTridiagonal_subNegOneTridiag (b c : ℕ → R) (n : ℕ) :
    (subNegOneTridiag b c n).IsTridiagonal :=
  isTridiagonal_tridiagonalMatrix (fun _ ↦ -1) b c n

/-- Every `Matrix.subNegOneTridiag` is upper Hessenberg. -/
@[simp]
theorem isUpperHessenberg_subNegOneTridiag (b c : ℕ → R) (n : ℕ) :
    (subNegOneTridiag b c n).IsUpperHessenberg :=
  isUpperHessenberg_tridiagonalMatrix (fun _ ↦ -1) b c n

/-- Leading `k × k` principal submatrix stability for `Matrix.subNegOneTridiag`. -/
@[simp, grind =]
theorem submatrix_castLE_subNegOneTridiag (b c : ℕ → R) {k n : ℕ} (h : k ≤ n) :
    (subNegOneTridiag b c n).submatrix (Fin.castLE h) (Fin.castLE h) =
      subNegOneTridiag b c k :=
  submatrix_castLE_tridiagonalMatrix (fun _ ↦ -1) b c h

/-- Presentation of `subNegOneTridiag b c n` as a `unitHessenbergColMatrix`. -/
theorem subNegOneTridiag_eq_unitHessenbergColMatrix (b c : ℕ → R) (n : ℕ) :
    subNegOneTridiag b c n =
      unitHessenbergColMatrix
        (fun j i ↦ if i = j then b j else if i + 1 = j then c i else 0) n := by
  ext i j
  rw [subNegOneTridiag_apply, unitHessenbergColMatrix_apply]
  split_ifs <;> first | rfl | (exfalso; omega) | simp_all

end SubNegOneTridiag

section LinearRecurrenceHessenberg

variable {R : Type*} [Zero R] [One R] [Neg R]

/-- The `k × k` upper-Hessenberg matrix representing an order-`m` linear recurrence with initial
values `a 0, …, a (m - 1)` in row `0` (`j < m`), weights `p j (i - (j + 1 - m))` in rows
`j + 1 - m ≤ i ≤ j` (`j ≥ m`), and subdiagonal entries `-1`. -/
@[expose] def linearRecurrenceHessenberg (m : ℕ) (a : ℕ → R)
    (p : ℕ → ℕ → R) (k : ℕ) :
    Matrix (Fin k) (Fin k) R :=
  unitHessenbergColMatrix
    (fun j i ↦
      if j < m then if i = 0 then a j else 0
      else if j + 1 - m ≤ i then p j (i - (j + 1 - m)) else 0) k

/-- Definitional equation for `Matrix.linearRecurrenceHessenberg`. -/
theorem linearRecurrenceHessenberg_def (m : ℕ) (a : ℕ → R) (p : ℕ → ℕ → R) (k : ℕ) :
    linearRecurrenceHessenberg m a p k =
      unitHessenbergColMatrix
        (fun j i ↦
          if j < m then if i = 0 then a j else 0
          else if j + 1 - m ≤ i then p j (i - (j + 1 - m)) else 0) k := rfl

/-- Entrywise evaluation of `Matrix.linearRecurrenceHessenberg`. -/
@[simp, grind =]
theorem linearRecurrenceHessenberg_apply (m : ℕ) (a : ℕ → R) (p : ℕ → ℕ → R) {k : ℕ}
    (i j : Fin k) :
    linearRecurrenceHessenberg m a p k i j =
      if (j : ℕ) < m then
        if (i : ℕ) = 0 then a j else if (i : ℕ) = (j : ℕ) + 1 then -1 else 0
      else
        if (j : ℕ) + 1 - m ≤ i ∧ (i : ℕ) ≤ j then p j (i - (j + 1 - m))
        else if (i : ℕ) = (j : ℕ) + 1 then -1 else 0 := by
  rw [linearRecurrenceHessenberg_def, unitHessenbergColMatrix_apply]
  by_cases hj : (j : ℕ) < m <;> simp only [hj, ↓reduceIte] <;> split_ifs <;> first | rfl | omega

/-- Every `Matrix.linearRecurrenceHessenberg` is upper Hessenberg. -/
@[simp]
theorem isUpperHessenberg_linearRecurrenceHessenberg (m : ℕ) (a : ℕ → R)
    (p : ℕ → ℕ → R) (k : ℕ) :
    (linearRecurrenceHessenberg m a p k).IsUpperHessenberg :=
  isUpperHessenberg_unitHessenbergColMatrix _ k

/-- Leading `r × r` principal submatrix stability for `Matrix.linearRecurrenceHessenberg`. -/
@[simp, grind =]
theorem submatrix_castLE_linearRecurrenceHessenberg (m : ℕ) (a : ℕ → R)
    (p : ℕ → ℕ → R) {r k : ℕ} (h : r ≤ k) :
    (linearRecurrenceHessenberg m a p k).submatrix (Fin.castLE h) (Fin.castLE h) =
      linearRecurrenceHessenberg m a p r :=
  submatrix_castLE_unitHessenbergColMatrix _ h

end LinearRecurrenceHessenberg

section Map

variable {R S : Type*}

/-- Ring-homomorphism naturality of `Matrix.hessenbergColMatrix` under `Matrix.map`. -/
@[simp, grind =]
theorem map_hessenbergColMatrix [Ring R] [Ring S] (f : R →+* S) (p : ℕ → ℕ → R)
    (d : ℕ → R) (n : ℕ) :
    (hessenbergColMatrix p d n).map f =
      hessenbergColMatrix (fun j i ↦ f (p j i)) (fun j ↦ f (d j)) n := by
  ext i j; rw [map_apply, hessenbergColMatrix_apply, hessenbergColMatrix_apply]; split_ifs <;> simp

theorem mapMatrix_hessenbergColMatrix [Ring R] [Ring S] (f : R →+* S) (p : ℕ → ℕ → R)
    (d : ℕ → R) (n : ℕ) :
    f.mapMatrix (hessenbergColMatrix p d n) =
      hessenbergColMatrix (fun j i ↦ f (p j i)) (fun j ↦ f (d j)) n :=
  map_hessenbergColMatrix f p d n

/-- Ring-homomorphism naturality of `Matrix.unitHessenbergColMatrix` under `Matrix.map`. -/
@[simp, grind =]
theorem map_unitHessenbergColMatrix [Ring R] [Ring S] (f : R →+* S) (p : ℕ → ℕ → R)
    (n : ℕ) :
    (unitHessenbergColMatrix p n).map f = unitHessenbergColMatrix (fun j i ↦ f (p j i)) n := by
  rw [unitHessenbergColMatrix_def, map_hessenbergColMatrix]; simp [unitHessenbergColMatrix_def]

theorem mapMatrix_unitHessenbergColMatrix [Ring R] [Ring S] (f : R →+* S) (p : ℕ → ℕ → R)
    (n : ℕ) :
    f.mapMatrix (unitHessenbergColMatrix p n) = unitHessenbergColMatrix (fun j i ↦ f (p j i)) n :=
  map_unitHessenbergColMatrix f p n

/-- Semiring-homomorphism naturality of `Matrix.tridiagonalMatrix` under `Matrix.map`. -/
@[simp, grind =]
theorem map_tridiagonalMatrix [Semiring R] [Semiring S] (f : R →+* S) (a b c : ℕ → R)
    (n : ℕ) :
    (tridiagonalMatrix a b c n).map f =
      tridiagonalMatrix (fun j ↦ f (a j)) (fun i ↦ f (b i)) (fun i ↦ f (c i)) n := by
  ext i j; rw [map_apply, tridiagonalMatrix_apply, tridiagonalMatrix_apply]; split_ifs <;> simp

theorem mapMatrix_tridiagonalMatrix [Semiring R] [Semiring S] (f : R →+* S) (a b c : ℕ → R)
    (n : ℕ) :
    f.mapMatrix (tridiagonalMatrix a b c n) =
      tridiagonalMatrix (fun j ↦ f (a j)) (fun i ↦ f (b i)) (fun i ↦ f (c i)) n :=
  map_tridiagonalMatrix f a b c n

/-- Ring-homomorphism naturality of `Matrix.subNegOneTridiag` under `Matrix.map`. -/
@[simp, grind =]
theorem map_subNegOneTridiag [Ring R] [Ring S] (f : R →+* S) (b c : ℕ → R) (n : ℕ) :
    (subNegOneTridiag b c n).map f =
      subNegOneTridiag (fun i ↦ f (b i)) (fun i ↦ f (c i)) n := by
  rw [subNegOneTridiag_def, map_tridiagonalMatrix]; simp [subNegOneTridiag_def]

theorem mapMatrix_subNegOneTridiag [Ring R] [Ring S] (f : R →+* S) (b c : ℕ → R) (n : ℕ) :
    f.mapMatrix (subNegOneTridiag b c n) =
      subNegOneTridiag (fun i ↦ f (b i)) (fun i ↦ f (c i)) n :=
  map_subNegOneTridiag f b c n

/-- Ring-homomorphism naturality of `Matrix.linearRecurrenceHessenberg` under `Matrix.map`. -/
@[simp, grind =]
theorem map_linearRecurrenceHessenberg [Ring R] [Ring S] (f : R →+* S) (m : ℕ) (a : ℕ → R)
    (p : ℕ → ℕ → R) (k : ℕ) :
    (linearRecurrenceHessenberg m a p k).map f =
      linearRecurrenceHessenberg m (fun j ↦ f (a j)) (fun j r ↦ f (p j r)) k := by
  rw [linearRecurrenceHessenberg_def, map_unitHessenbergColMatrix, linearRecurrenceHessenberg_def]
  congr 1; ext j i; split_ifs <;> simp

theorem mapMatrix_linearRecurrenceHessenberg [Ring R] [Ring S] (f : R →+* S) (m : ℕ)
    (a : ℕ → R) (p : ℕ → ℕ → R) (k : ℕ) :
    f.mapMatrix (linearRecurrenceHessenberg m a p k) =
      linearRecurrenceHessenberg m (fun j ↦ f (a j)) (fun j r ↦ f (p j r)) k :=
  map_linearRecurrenceHessenberg f m a p k

end Map

/-! ### 3. Upper-Hessenberg determinant expansion and column recurrences -/

section HessenbergDet

variable {R : Type*} [CommRing R]

/-- Determinant of the `0 × 0` upper-Hessenberg column matrix. -/
theorem det_hessenbergColMatrix_zero (p : ℕ → ℕ → R) (d : ℕ → R) :
    (hessenbergColMatrix p d 0).det = 1 := det_isEmpty

/-- Determinant of the `1 × 1` upper-Hessenberg column matrix. -/
theorem det_hessenbergColMatrix_one (p : ℕ → ℕ → R) (d : ℕ → R) :
    (hessenbergColMatrix p d 1).det = p 0 0 := by rw [det_fin_one, hessenbergColMatrix_apply]; simp

private theorem det_eq_sum_of_isUpperHessenberg {k : ℕ}
    (H : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (hH : H.IsUpperHessenberg) :
    H.det =
      H (Fin.last k) (Fin.last k) *
          (H.submatrix (Fin.castLE k.le_succ) (Fin.castLE k.le_succ)).det +
        ∑ i : Fin k,
          H i.castSucc (Fin.last k) *
            (H.submatrix (Fin.castLE (Nat.le_of_lt (Nat.lt_succ_of_lt i.isLt)))
              (Fin.castLE (Nat.le_of_lt (Nat.lt_succ_of_lt i.isLt)))).det *
            ∏ j ∈ Finset.Ici i, (-H j.succ j.castSucc) := by
  rw [Matrix.det_succ_column H (Fin.last k), Fin.sum_univ_castSucc, add_comm]
  have hlast :
      (-1 : R) ^ ((Fin.last k : ℕ) + (Fin.last k : ℕ)) * H (Fin.last k) (Fin.last k) *
          (H.submatrix (Fin.last k).succAbove (Fin.last k).succAbove).det =
        H (Fin.last k) (Fin.last k) *
          (H.submatrix (Fin.castLE k.le_succ) (Fin.castLE k.le_succ)).det := by
    have heven : (-1 : R) ^ ((Fin.last k : ℕ) + (Fin.last k : ℕ)) = 1 := by
      simp [← two_mul]
    rw [heven, one_mul, Fin.succAbove_last]
    rfl
  rw [hlast]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set M := H.submatrix i.castSucc.succAbove (Fin.last k).succAbove
  let p : Fin k → Prop := fun r ↦ (r : ℕ) < i
  have hM_block :
      M.det = (M.toBlock p p).det * (M.toBlock (fun r ↦ ¬p r) (fun r ↦ ¬p r)).det := by
    refine Matrix.twoBlockTriangular_det M p fun r hr s hs ↦ ?_
    have hle : i.castSucc ≤ r.castSucc := Fin.le_def.mpr (Nat.le_of_not_lt hr)
    have hlt : (s.castSucc : ℕ) + 1 < (r.succ : ℕ) := by
      change (s : ℕ) + 1 < (r : ℕ) + 1
      omega
    rw [show M r s = H (i.castSucc.succAbove r) ((Fin.last k).succAbove s) from rfl,
      Fin.succAbove_of_le_castSucc _ _ hle, Fin.succAbove_last]
    exact isUpperHessenberg_fin_iff.mp hH r.succ s.castSucc hlt
  have htop :
      (M.toBlock p p).det =
        (H.submatrix (Fin.castLE (Nat.le_of_lt (Nat.lt_succ_of_lt i.isLt)))
          (Fin.castLE (Nat.le_of_lt (Nat.lt_succ_of_lt i.isLt)))).det := by
    let e : {r : Fin k // p r} ≃ Fin (i : ℕ) :=
      { toFun := fun r ↦ ⟨r.val.val, r.property⟩
        invFun := fun r ↦ ⟨⟨r.val, lt_trans r.isLt i.isLt⟩, r.isLt⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Matrix.det_reindex_self e]
    congr 1
    ext r s
    have hr : (e.symm r).val.castSucc < i.castSucc := Fin.lt_def.mpr r.isLt
    change M (e.symm r).val (e.symm s).val = _
    rw [show M (e.symm r).val (e.symm s).val =
        H (i.castSucc.succAbove (e.symm r).val) ((Fin.last k).succAbove (e.symm s).val) from rfl,
      Fin.succAbove_of_castSucc_lt _ _ hr, Fin.succAbove_last]
    rfl
  have hbot_ut :
      (M.toBlock (fun r ↦ ¬p r) (fun r ↦ ¬p r)).IsUpperTriangular := by
    intro r₁ r₂ hr
    have hr1_le : i.castSucc ≤ r₁.val.castSucc := Fin.le_def.mpr (Nat.le_of_not_lt r₁.property)
    have hlt : (r₂.val.castSucc : ℕ) + 1 < (r₁.val.succ : ℕ) := by
      change (r₂.val : ℕ) + 1 < (r₁.val : ℕ) + 1
      exact Nat.succ_lt_succ hr
    rw [show (M.toBlock (fun r ↦ ¬p r) (fun r ↦ ¬p r)) r₁ r₂ =
        H (i.castSucc.succAbove r₁.val) ((Fin.last k).succAbove r₂.val) from rfl,
      Fin.succAbove_of_le_castSucc _ _ hr1_le, Fin.succAbove_last]
    exact isUpperHessenberg_fin_iff.mp hH r₁.val.succ r₂.val.castSucc hlt
  have hbot :
      (M.toBlock (fun r ↦ ¬p r) (fun r ↦ ¬p r)).det =
        (-1 : R) ^ (Finset.Ici i).card * ∏ j ∈ Finset.Ici i, (-H j.succ j.castSucc) := by
    rw [Matrix.det_of_isUpperTriangular hbot_ut]
    have hprod_neg :
        (∏ r : {r : Fin k // ¬p r},
            (M.toBlock (fun r ↦ ¬p r) (fun r ↦ ¬p r)) r r) =
          ∏ j ∈ Finset.Ici i, H j.succ j.castSucc := by
      refine Finset.prod_bij (fun r _ ↦ r.val) ?_ ?_ ?_ ?_
      · intro r _
        exact Finset.mem_Ici.mpr (Fin.le_def.mpr (Nat.le_of_not_lt r.property))
      · intro r₁ _ r₂ _ h
        exact Subtype.ext h
      · intro j hj
        have hle : ¬p j := Nat.not_lt.mpr (Fin.le_def.mp (Finset.mem_Ici.mp hj))
        exact ⟨⟨j, hle⟩, Finset.mem_univ _, rfl⟩
      · intro r _
        have hle : i.castSucc ≤ r.val.castSucc := Fin.le_def.mpr (Nat.le_of_not_lt r.property)
        rw [show (M.toBlock (fun r ↦ ¬p r) (fun r ↦ ¬p r)) r r =
            H (i.castSucc.succAbove r.val) ((Fin.last k).succAbove r.val) from rfl,
          Fin.succAbove_of_le_castSucc _ _ hle, Fin.succAbove_last]
    rw [hprod_neg, Finset.prod_neg, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
  have hcard : (Finset.Ici i).card = k - (i : ℕ) := by
    rw [Fin.card_Ici]
  have hpow :
      (-1 : R) ^ ((i.castSucc : ℕ) + (Fin.last k : ℕ)) *
          (-1 : R) ^ (Finset.Ici i).card = 1 := by
    rw [hcard, ← pow_add]
    have hsum : (i.castSucc : ℕ) + (Fin.last k : ℕ) + (k - (i : ℕ)) = 2 * k := by
      change (i : ℕ) + k + (k - (i : ℕ)) = 2 * k
      omega
    rw [hsum, pow_mul]
    simp
  rw [hM_block, htop, hbot]
  calc
    (-1 : R) ^ ((i.castSucc : ℕ) + (Fin.last k : ℕ)) * H i.castSucc (Fin.last k) *
        ((H.submatrix (Fin.castLE (Nat.le_of_lt (Nat.lt_succ_of_lt i.isLt)))
            (Fin.castLE (Nat.le_of_lt (Nat.lt_succ_of_lt i.isLt)))).det *
          ((-1 : R) ^ (Finset.Ici i).card * ∏ j ∈ Finset.Ici i, (-H j.succ j.castSucc)))
      = ((-1 : R) ^ ((i.castSucc : ℕ) + (Fin.last k : ℕ)) * (-1 : R) ^ (Finset.Ici i).card) *
          (H i.castSucc (Fin.last k) *
            (H.submatrix (Fin.castLE (Nat.le_of_lt (Nat.lt_succ_of_lt i.isLt)))
              (Fin.castLE (Nat.le_of_lt (Nat.lt_succ_of_lt i.isLt)))).det *
            ∏ j ∈ Finset.Ici i, (-H j.succ j.castSucc)) := by ring
    _ = H i.castSucc (Fin.last k) *
          (H.submatrix (Fin.castLE (Nat.le_of_lt (Nat.lt_succ_of_lt i.isLt)))
            (Fin.castLE (Nat.le_of_lt (Nat.lt_succ_of_lt i.isLt)))).det *
          ∏ j ∈ Finset.Ici i, (-H j.succ j.castSucc) := by rw [hpow, one_mul]

/-- Split last-column expansion of `(hessenbergColMatrix p d (k + 1)).det`. -/
theorem det_hessenbergColMatrix_succ_eq_add (p : ℕ → ℕ → R) (d : ℕ → R) (k : ℕ) :
    (hessenbergColMatrix p d (k + 1)).det =
      p k k * (hessenbergColMatrix p d k).det +
        ∑ i ∈ Finset.range k,
          (∏ r ∈ Finset.Ico i k, d r) * p k i * (hessenbergColMatrix p d i).det := by
  rw [det_eq_sum_of_isUpperHessenberg _ (isUpperHessenberg_hessenbergColMatrix p d (k + 1)),
    submatrix_castLE_hessenbergColMatrix]
  have hlast : hessenbergColMatrix p d (k + 1) (Fin.last k) (Fin.last k) = p k k := by simp
  rw [hlast, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hic : hessenbergColMatrix p d (k + 1) i.castSucc (Fin.last k) = p k i := by
    rw [hessenbergColMatrix_apply]; simp [Nat.le_of_lt i.isLt]
  have hprod : (∏ j ∈ Ici i, -hessenbergColMatrix p d (k + 1) j.succ j.castSucc) =
      ∏ r ∈ Finset.Ico (i : ℕ) k, d r := by
    rw [← Fin.map_valEmbedding_Ici, Finset.prod_map]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [hessenbergColMatrix_apply]; simp
  rw [hic, submatrix_castLE_hessenbergColMatrix, hprod]
  ring

/-- Unified last-column expansion of `(hessenbergColMatrix p d (k + 1)).det` over
`Finset.range (k + 1)`. -/
theorem det_hessenbergColMatrix_succ (p : ℕ → ℕ → R) (d : ℕ → R) (k : ℕ) :
    (hessenbergColMatrix p d (k + 1)).det =
      ∑ i ∈ Finset.range (k + 1),
        (∏ r ∈ Finset.Ico i k, d r) * p k i * (hessenbergColMatrix p d i).det := by
  rw [det_hessenbergColMatrix_succ_eq_add, Finset.sum_range_succ, Finset.Ico_self,
    Finset.prod_empty, one_mul, add_comm]

/-- **Column-recurrence recovery for `hessenbergColMatrix`.** Over any commutative ring `R`, if
`u (j + 1) = ∑ i ∈ range (j + 1), (∏ r ∈ Ico i j, d r) * p j i * u i` for all `j < n`, then
`(hessenbergColMatrix p d n).det * u 0 = u n`. -/
theorem det_hessenbergColMatrix_eq_of_rec {p : ℕ → ℕ → R} {d u : ℕ → R} {n : ℕ}
    (hrec : ∀ j < n,
      u (j + 1) = ∑ i ∈ Finset.range (j + 1), (∏ r ∈ Finset.Ico i j, d r) * p j i * u i) :
    (hessenbergColMatrix p d n).det * u 0 = u n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [det_hessenbergColMatrix_zero, one_mul]
    | succ k =>
      rw [det_hessenbergColMatrix_succ, Finset.sum_mul, hrec k (Nat.lt_succ_self k)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i < k + 1 := Finset.mem_range.mp hi
      rw [mul_assoc, ih i hik (fun j hj ↦ hrec j (hj.trans hik))]

/-- Normalized (`u 0 = 1`) form of `det_hessenbergColMatrix_eq_of_rec`. -/
theorem det_hessenbergColMatrix_eq_of_rec_one {p : ℕ → ℕ → R} {d u : ℕ → R} {n : ℕ}
    (h0 : u 0 = 1)
    (hrec : ∀ j < n,
      u (j + 1) = ∑ i ∈ Finset.range (j + 1), (∏ r ∈ Finset.Ico i j, d r) * p j i * u i) :
    (hessenbergColMatrix p d n).det = u n := by
  simpa [h0] using det_hessenbergColMatrix_eq_of_rec hrec

/-- Determinant of the `0 × 0` unit-subdiagonal upper-Hessenberg column matrix. -/
theorem det_unitHessenbergColMatrix_zero (p : ℕ → ℕ → R) :
    (unitHessenbergColMatrix p 0).det = 1 := det_hessenbergColMatrix_zero p (fun _ ↦ 1)

/-- Determinant of the `1 × 1` unit-subdiagonal upper-Hessenberg column matrix. -/
theorem det_unitHessenbergColMatrix_one (p : ℕ → ℕ → R) :
    (unitHessenbergColMatrix p 1).det = p 0 0 := det_hessenbergColMatrix_one p (fun _ ↦ 1)

/-- Last-column expansion of `(unitHessenbergColMatrix p (k + 1)).det`. -/
theorem det_unitHessenbergColMatrix_succ (p : ℕ → ℕ → R) (k : ℕ) :
    (unitHessenbergColMatrix p (k + 1)).det =
      ∑ i ∈ Finset.range (k + 1), p k i * (unitHessenbergColMatrix p i).det := by
  simpa [unitHessenbergColMatrix_def] using det_hessenbergColMatrix_succ p (fun _ ↦ 1) k

/-- **Column-recurrence recovery for `unitHessenbergColMatrix`.** Over any commutative ring `R`, if
`u (j + 1) = ∑ i ∈ range (j + 1), p j i * u i` for all `j < n`, then
`(unitHessenbergColMatrix p n).det * u 0 = u n`. -/
theorem det_unitHessenbergColMatrix_eq_of_rec {p : ℕ → ℕ → R} {u : ℕ → R} {n : ℕ}
    (hrec : ∀ j < n, u (j + 1) = ∑ i ∈ Finset.range (j + 1), p j i * u i) :
    (unitHessenbergColMatrix p n).det * u 0 = u n := by
  rw [unitHessenbergColMatrix_def]
  exact det_hessenbergColMatrix_eq_of_rec fun j hj ↦ by simpa using hrec j hj

/-- Normalized (`u 0 = 1`) form of `det_unitHessenbergColMatrix_eq_of_rec`. -/
theorem det_unitHessenbergColMatrix_eq_of_rec_one {p : ℕ → ℕ → R} {u : ℕ → R} {n : ℕ}
    (h0 : u 0 = 1)
    (hrec : ∀ j < n, u (j + 1) = ∑ i ∈ Finset.range (j + 1), p j i * u i) :
    (unitHessenbergColMatrix p n).det = u n := by
  simpa [h0] using det_unitHessenbergColMatrix_eq_of_rec hrec

end HessenbergDet

/-! ### 4. Tridiagonal three-term recurrences and continuant / Lucas bridges -/

section TridiagonalDet

variable {R : Type*} [CommRing R]

/-- Determinant of the `0 × 0` tridiagonal matrix. -/
theorem det_tridiagonalMatrix_zero (a b c : ℕ → R) : (tridiagonalMatrix a b c 0).det = 1 :=
  det_isEmpty

/-- Determinant of the `1 × 1` tridiagonal matrix. -/
theorem det_tridiagonalMatrix_one (a b c : ℕ → R) : (tridiagonalMatrix a b c 1).det = b 0 := by
  rw [det_fin_one, tridiagonalMatrix_apply]; simp

/-- **Three-term recurrence for tridiagonal determinants.** Over any commutative ring `R`,
`det(T_{n + 2}) = b (n + 1) * det(T_{n + 1}) - a n * c n * det(T_n)`. -/
theorem det_tridiagonalMatrix_add_two (a b c : ℕ → R) (n : ℕ) :
    (tridiagonalMatrix a b c (n + 2)).det =
      b (n + 1) * (tridiagonalMatrix a b c (n + 1)).det -
        a n * c n * (tridiagonalMatrix a b c n).det := by
  let p : ℕ → ℕ → R := fun j i ↦ if i = j then b j else if i + 1 = j then c i else 0
  have hconv : ∀ k, tridiagonalMatrix a b c k = hessenbergColMatrix p (fun j ↦ -a j) k :=
    fun k ↦ tridiagonalMatrix_eq_hessenbergColMatrix a b c k
  rw [hconv (n + 2), det_hessenbergColMatrix_succ_eq_add]
  have hdiag : p (n + 1) (n + 1) = b (n + 1) := by simp [p]
  have hsum :
      (∑ i ∈ Finset.range (n + 1),
        (∏ r ∈ Finset.Ico i (n + 1), -a r) * p (n + 1) i *
          (hessenbergColMatrix p (fun j ↦ -a j) i).det) =
        (-a n) * c n * (hessenbergColMatrix p (fun j ↦ -a j) n).det := by
    rw [Finset.sum_eq_single n]
    · simp [p, Nat.Ico_succ_singleton]
    · intro i hi hne; have hne' : i ≠ n + 1 := by have := Finset.mem_range.mp hi; omega
      simp [p, hne, hne']
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hmem
  rw [hdiag, hsum, ← hconv (n + 1), ← hconv n]; ring

/-- **Tridiagonal determinant sequence equivalence.** Over any commutative ring `R`, if
`u : ℕ → R` satisfies `u 0 = 1`, `u 1 = b 0` (when `1 ≤ n`), and
`u (k + 2) = b (k + 1) * u (k + 1) - a k * c k * u k` for `k + 2 ≤ n`, then
`(tridiagonalMatrix a b c n).det = u n`. -/
theorem det_tridiagonalMatrix_eq_of_threeTerm {a b c u : ℕ → R} {n : ℕ}
    (h0 : u 0 = 1) (h1 : 1 ≤ n → u 1 = b 0)
    (hrec : ∀ k, k + 2 ≤ n → u (k + 2) = b (k + 1) * u (k + 1) - a k * c k * u k) :
    (tridiagonalMatrix a b c n).det = u n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [det_tridiagonalMatrix_zero, h0]
  | one => rw [det_tridiagonalMatrix_one, h1 le_rfl]
  | more k ih0 ih1 =>
    have hk0 := ih0 (fun hk ↦ h1 (by omega)) (fun m hm ↦ hrec m (by omega))
    have hk1 := ih1 (fun hk ↦ h1 (by omega)) (fun m hm ↦ hrec m (by omega))
    rw [det_tridiagonalMatrix_add_two, hk0, hk1, hrec k le_rfl]

/-- **Desnanot--Jacobi specialization for `tridiagonalMatrix`**, bridging
`Matrix.IsTridiagonal.det_interiorCore_mul_det` from `Condensation`. -/
theorem det_tridiagonalMatrix_interiorCore_mul_det (a b c : ℕ → R) (m : ℕ) :
    (tridiagonalMatrix (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) (fun k ↦ c (k + 1)) m).det *
        (tridiagonalMatrix a b c (m + 2)).det =
      (tridiagonalMatrix a b c (m + 1)).det *
          (tridiagonalMatrix (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1))
            (fun k ↦ c (k + 1)) (m + 1)).det -
        (∏ k : Fin (m + 1), c k) * (∏ k : Fin (m + 1), a k) := by
  have hdj := (isTridiagonal_tridiagonalMatrix a b c (m + 2)).det_interiorCore_mul_det
  have hlast :
      (tridiagonalMatrix a b c (m + 2)).submatrix
          (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove =
        tridiagonalMatrix a b c (m + 1) := by ext i j; simp [submatrix_apply, Fin.succAbove_last]
  have hzero :
      (tridiagonalMatrix a b c (m + 2)).submatrix
          (0 : Fin (m + 2)).succAbove (0 : Fin (m + 2)).succAbove =
        tridiagonalMatrix
          (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) (fun k ↦ c (k + 1)) (m + 1) := by
    ext i j; simp [submatrix_apply]
  have hsup :
      (∏ k : Fin (m + 1), tridiagonalMatrix a b c (m + 2) k.castSucc k.succ) =
        ∏ k : Fin (m + 1), c k :=
    Finset.prod_congr rfl fun k _ ↦ by rw [tridiagonalMatrix_apply]; simp
  have hsub :
      (∏ k : Fin (m + 1), tridiagonalMatrix a b c (m + 2) k.succ k.castSucc) =
        ∏ k : Fin (m + 1), a k := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [tridiagonalMatrix_apply]; simp only [Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> first | rfl | omega
  rw [interiorCore_tridiagonalMatrix, hlast, hzero, hsup, hsub] at hdj; exact hdj

/-- Determinant of the `0 × 0` `(-1)`-subdiagonal tridiagonal matrix. -/
theorem det_subNegOneTridiag_zero (b c : ℕ → R) : (subNegOneTridiag b c 0).det = 1 :=
  det_tridiagonalMatrix_zero (fun _ ↦ -1) b c

/-- Determinant of the `1 × 1` `(-1)`-subdiagonal tridiagonal matrix. -/
theorem det_subNegOneTridiag_one (b c : ℕ → R) : (subNegOneTridiag b c 1).det = b 0 :=
  det_tridiagonalMatrix_one (fun _ ↦ -1) b c

/-- Three-term recurrence for `subNegOneTridiag`:
`det(S_{n + 2}) = b (n + 1) * det(S_{n + 1}) + c n * det(S_n)`. -/
theorem det_subNegOneTridiag_add_two (b c : ℕ → R) (n : ℕ) :
    (subNegOneTridiag b c (n + 2)).det =
      b (n + 1) * (subNegOneTridiag b c (n + 1)).det + c n * (subNegOneTridiag b c n).det := by
  rw [subNegOneTridiag_def, det_tridiagonalMatrix_add_two]; simp [subNegOneTridiag_def]

/-- Sequence equivalence for `subNegOneTridiag`: if `u 0 = 1`, `u 1 = b 0` (when `1 ≤ n`), and
`u (k + 2) = b (k + 1) * u (k + 1) + c k * u k` for `k + 2 ≤ n`, then
`(subNegOneTridiag b c n).det = u n`. -/
theorem det_subNegOneTridiag_eq_of_threeTerm {b c u : ℕ → R} {n : ℕ}
    (h0 : u 0 = 1) (h1 : 1 ≤ n → u 1 = b 0)
    (hrec : ∀ k, k + 2 ≤ n → u (k + 2) = b (k + 1) * u (k + 1) + c k * u k) :
    (subNegOneTridiag b c n).det = u n := by
  rw [subNegOneTridiag_def]
  exact det_tridiagonalMatrix_eq_of_threeTerm h0 h1 fun k hk ↦ by simpa using hrec k hk

/-- **Euler continuant determinant bridge.** Over any commutative ring `R`,
`(subNegOneTridiag p (fun _ ↦ 1) n).det =`
`GenContFract.continuant (List.ofFn fun i : Fin n ↦ p i)`. -/
theorem det_subNegOneTridiag_one_eq_continuant (p : ℕ → R) (n : ℕ) :
    (subNegOneTridiag p (fun _ ↦ 1) n).det =
      GenContFract.continuant (List.ofFn fun i : Fin n ↦ p i) := by
  refine det_subNegOneTridiag_eq_of_threeTerm
    (u := fun k ↦ GenContFract.continuant (List.ofFn fun i : Fin k ↦ p i))
    ?_ ?_ fun k _ ↦ ?_
  · rw [List.ofFn_zero, GenContFract.continuant_nil]
  · intro _; rw [List.ofFn_succ, List.ofFn_zero, GenContFract.continuant_singleton]; rfl
  · have h1 :
        List.ofFn (fun i : Fin (k + 1) ↦ p i) = (List.ofFn fun i : Fin k ↦ p i) ++ [p k] := by
      rw [List.ofFn_succ', List.concat_eq_append]; simp
    have h2 :
        List.ofFn (fun i : Fin (k + 2) ↦ p i) =
          (List.ofFn fun i : Fin k ↦ p i) ++ [p k, p (k + 1)] := by
      rw [List.ofFn_succ', List.concat_eq_append]
      have hcast :
          List.ofFn (fun i : Fin (k + 1) ↦ p (i.castSucc : Fin (k + 2))) =
            List.ofFn (fun i : Fin (k + 1) ↦ p i) := by simp
      rw [hcast, h1, List.append_assoc, List.singleton_append]; rfl
    rw [h2, GenContFract.continuant_concat_two, h1, mul_comm, one_mul]

/-- **Lucas sequence of the first kind (`lucasU`) determinant bridge.** Over any commutative
ring `R`, `(subNegOneTridiag (fun _ ↦ p) (fun _ ↦ -q) n).det =`
`LinearRecurrence.lucasU p q (n + 1)`. -/
theorem det_subNegOneTridiag_const_neg_eq_lucasU (p q : R) (n : ℕ) :
    (subNegOneTridiag (fun _ ↦ p) (fun _ ↦ -q) n).det =
      LinearRecurrence.lucasU p q (n + 1) := by
  refine det_subNegOneTridiag_eq_of_threeTerm
    (u := fun k ↦ LinearRecurrence.lucasU p q (k + 1)) ?_ ?_ fun k _ ↦ ?_
  · exact LinearRecurrence.lucasU_one p q
  · intro _
    rw [LinearRecurrence.lucasU_add_two, LinearRecurrence.lucasU_one, LinearRecurrence.lucasU_zero,
      mul_one, mul_zero, sub_zero]
  · rw [LinearRecurrence.lucasU_add_two]; ring

/-- **Lucas sequence of the second kind (`lucasV`) determinant bridge.** Over any commutative ring
`R` and for `1 ≤ n`,
`(subNegOneTridiag (fun _ ↦ p) (fun i ↦ if i = 0 then -2 * q else -q) n).det =
  LinearRecurrence.lucasV p q n`. -/
theorem det_subNegOneTridiag_lucasV (p q : R) {n : ℕ} (hn : 1 ≤ n) :
    (subNegOneTridiag (fun _ ↦ p) (fun i ↦ if i = 0 then -2 * q else -q) n).det =
      LinearRecurrence.lucasV p q n := by
  let u : ℕ → R := fun k ↦ if k = 0 then 1 else LinearRecurrence.lucasV p q k
  have hdet :
      (subNegOneTridiag (fun _ ↦ p) (fun i ↦ if i = 0 then -2 * q else -q) n).det = u n := by
    refine det_subNegOneTridiag_eq_of_threeTerm ?_ ?_ fun k _ ↦ ?_
    · simp [u]
    · intro _; simp [u, LinearRecurrence.lucasV_one]
    · cases k with
      | zero =>
        simp only [u, zero_add, OfNat.ofNat_ne_zero, ↓reduceIte, one_ne_zero,
          LinearRecurrence.lucasV_add_two, LinearRecurrence.lucasV_one,
          LinearRecurrence.lucasV_zero]; ring
      | succ m =>
        simp only [u, Nat.succ_ne_zero, ↓reduceIte, LinearRecurrence.lucasV_add_two]; ring
  rw [hdet]
  have hne : n ≠ 0 := by omega
  simp [u, hne]

/-- Fibonacci specialization of `det_subNegOneTridiag_one_eq_continuant`:
`(subNegOneTridiag (fun _ ↦ 1) (fun _ ↦ 1) n).det = (Nat.fib (n + 1) : R)`. -/
theorem det_subNegOneTridiag_one_one_eq_fib (n : ℕ) :
    (subNegOneTridiag (fun _ ↦ (1 : R)) (fun _ ↦ 1) n).det = (Nat.fib (n + 1) : R) := by
  rw [det_subNegOneTridiag_one_eq_continuant]
  have hof : (List.ofFn fun _ : Fin n ↦ (1 : R)) = List.replicate n 1 := by simp
  rw [hof, GenContFract.continuant_replicate_one]

end TridiagonalDet

/-! ### 5. Order-`m` linear recurrence Hessenberg determinants -/

section LinearRecurrenceDet

variable {R : Type*} [CommRing R]

/-- **General order-`m` linear recurrence Hessenberg determinant.** Over any commutative ring `R`,
if `1 ≤ k` and `a s = ∑ r ∈ range m, p s r * a (s - m + r)` for all `m ≤ s < k`, then
`(linearRecurrenceHessenberg m a p k).det = a (k - 1)`. -/
theorem det_linearRecurrenceHessenberg_eq {m k : ℕ} {a : ℕ → R} {p : ℕ → ℕ → R}
    (hk : 1 ≤ k)
    (hrec : ∀ s, m ≤ s → s < k → a s = ∑ r ∈ Finset.range m, p s r * a (s - m + r)) :
    (linearRecurrenceHessenberg m a p k).det = a (k - 1) := by
  let u : ℕ → R := fun i ↦ if i = 0 then 1 else a (i - 1)
  have hdet : (linearRecurrenceHessenberg m a p k).det = u k := by
    rw [linearRecurrenceHessenberg_def]
    refine det_unitHessenbergColMatrix_eq_of_rec_one (u := u) rfl fun j hj ↦ ?_
    have huj : u (j + 1) = a j := by simp [u]
    rw [huj]
    by_cases hjm : j < m
    · simp only [hjm, ↓reduceIte]
      rw [Finset.sum_eq_single 0]
      · simp [u]
      · intro i _ hi0; simp [hi0]
      · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.succ_pos j)) hmem
    · have hmj : m ≤ j := Nat.le_of_not_lt hjm
      simp only [hjm, ↓reduceIte]
      rw [hrec j hmj hj]
      have hsplit :
          (∑ i ∈ Finset.range (j + 1),
            (if j + 1 - m ≤ i then p j (i - (j + 1 - m)) else 0) * u i) =
            ∑ i ∈ Finset.Ico (j + 1 - m) (j + 1), p j (i - (j + 1 - m)) * u i := by
        simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun i _ ↦ rfl
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; tauto
      rw [hsplit]
      refine Finset.sum_bij (fun r _ ↦ j + 1 - m + r) ?_ ?_ ?_ ?_
      · intro r hr; have hr' : r < m := Finset.mem_range.mp hr; rw [Finset.mem_Ico]; omega
      · intro r₁ _ r₂ _ h; omega
      · intro i hi
        have hi' := Finset.mem_Ico.mp hi
        exact ⟨i - (j + 1 - m), Finset.mem_range.mpr (by omega), by omega⟩
      · intro r hr
        have hr' : r < m := Finset.mem_range.mp hr
        have hpos : j + 1 - m + r ≠ 0 := by omega
        have hid : j + 1 - m + r - (j + 1 - m) = r := by omega
        have hidx : j + 1 - m + r - 1 = j - m + r := by omega
        simp only [hid, u, hpos, ↓reduceIte, hidx]
  rw [hdet]
  have hk0 : k ≠ 0 := by omega
  simp [u, hk0]

/-- **Constant-coefficient specialization for `LinearRecurrence.IsSolution`.** Over any
commutative ring `R`, if `E : LinearRecurrence R` and `E.IsSolution a`, then for every `1 ≤ k`,
`(linearRecurrenceHessenberg E.order a
  (fun _ r ↦ if h : r < E.order then E.coeffs ⟨r, h⟩ else 0) k).det = a (k - 1)`. -/
theorem det_linearRecurrenceHessenberg_of_isSolution (E : LinearRecurrence R)
    {a : ℕ → R} (ha : E.IsSolution a) {k : ℕ} (hk : 1 ≤ k) :
    (linearRecurrenceHessenberg E.order a
      (fun _ r ↦ if h : r < E.order then E.coeffs ⟨r, h⟩ else 0) k).det = a (k - 1) := by
  refine det_linearRecurrenceHessenberg_eq hk fun s hms _ ↦ ?_
  have hs := ha (s - E.order)
  rw [Nat.sub_add_cancel hms] at hs
  rw [hs, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun r _ ↦ by simp [r.isLt]

end LinearRecurrenceDet

/-! ### 6. Non-vacuity and sharpness witnesses over `ℤ` -/

section Witnesses

/-- **Strict inclusion witness (`IsTridiagonal` vs `IsUpperHessenberg`).** On `Fin 3` over `ℤ`,
`unitHessenbergColMatrix (fun _ _ ↦ 1) 3` is upper Hessenberg but not tridiagonal. -/
theorem exists_isUpperHessenberg_not_isTridiagonal :
    ∃ A : Matrix (Fin 3) (Fin 3) ℤ, A.IsUpperHessenberg ∧ ¬A.IsTridiagonal := by
  refine ⟨unitHessenbergColMatrix (fun _ _ ↦ 1) 3,
    isUpperHessenberg_unitHessenbergColMatrix _ 3, fun htri ↦ ?_⟩
  have h02 := isTridiagonal_iff.mp htri 0 2 (Or.inl (by decide))
  simp at h02

/-- **Sharpness of `1 ≤ n` in `det_subNegOneTridiag_lucasV`.** At `n = 0` over `ℤ` with
`(p, q) = (3, 1)`, the `0 × 0` determinant equals `1` whereas `lucasV 3 1 0 = 2`. -/
theorem det_subNegOneTridiag_lucasV_zero_ne :
    (subNegOneTridiag (fun _ ↦ (3 : ℤ)) (fun i ↦ if i = 0 then -2 * 1 else -1) 0).det ≠
      LinearRecurrence.lucasV (3 : ℤ) 1 0 := by
  rw [det_subNegOneTridiag_zero, LinearRecurrence.lucasV_zero]; decide

/-- **Sharpness of `1 ≤ k` in `det_linearRecurrenceHessenberg_eq`.** At `k = 0` over `ℤ`, the
`0 × 0` determinant is `1 ≠ 0 = a 0` even when `a` vanishes everywhere. -/
theorem det_linearRecurrenceHessenberg_zero_ne :
    (linearRecurrenceHessenberg 2 (fun _ ↦ (0 : ℤ)) (fun _ _ ↦ 1) 0).det ≠ (0 : ℤ) := by
  rw [linearRecurrenceHessenberg_def, det_unitHessenbergColMatrix_zero]
  decide

/-- **Singular-core robustness witness.** Over `ℤ`, the `3 × 3` tridiagonal matrix with `a = 1`,
`b = ![1, 0, 2]`, and `c = 1` has `interiorCore` determinant `0` and full determinant `-3 ≠ 0`. -/
theorem tridiagonalMatrix_singularCore_det_ne_zero :
    let b : ℕ → ℤ := fun i ↦ match i with | 0 => 1 | 1 => 0 | _ => 2
    (interiorCore (tridiagonalMatrix (fun _ ↦ (1 : ℤ)) b (fun _ ↦ 1) 3)).det = 0 ∧
      (tridiagonalMatrix (fun _ ↦ (1 : ℤ)) b (fun _ ↦ 1) 3).det = -3 := by
  intro b
  refine ⟨by rw [interiorCore_tridiagonalMatrix, det_tridiagonalMatrix_one]; rfl, ?_⟩
  rw [det_tridiagonalMatrix_add_two, det_tridiagonalMatrix_add_two,
    det_tridiagonalMatrix_one, det_tridiagonalMatrix_zero]
  simp [b]

/-- Active witness for `det_hessenbergColMatrix_eq_of_rec` over `ℤ` with non-unit subdiagonal
`d r = r + 2`, verifying `(hessenbergColMatrix p d 3).det = 9`. -/
private theorem hessenbergColMatrix_nonUnit_int_witness :
    let d : ℕ → ℤ := fun r ↦ (r : ℤ) + 2
    let p : ℕ → ℕ → ℤ := fun j i ↦ if i = j then 1 else if i = 0 then 1 else 0
    let u : ℕ → ℤ := fun
      | 0 => 1
      | 1 => 1
      | 2 => 3
      | _ => 9
    (hessenbergColMatrix p d 3).det = 9 ∧ (hessenbergColMatrix p d 3).det = u 3 := by
  intro d p u
  have hrec : ∀ j < 3,
      u (j + 1) =
        ∑ i ∈ Finset.range (j + 1), (∏ r ∈ Finset.Ico i j, d r) * p j i * u i := by
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> decide
  have hdet := det_hessenbergColMatrix_eq_of_rec_one (n := 3) (p := p) (d := d) (u := u) rfl hrec
  exact ⟨by simpa [u] using hdet, hdet⟩

/-- Active integer witnesses bridging `subNegOneTridiag` to Euler continuants (`K([2, 3, 4]) = 30`)
and Lucas sequences (`U_4(3, 2) = 15`, `V_3(3, 1) = 18`). -/
private theorem subNegOneTridiag_continuant_lucas_int_witness :
    (subNegOneTridiag (fun i ↦ ([2, 3, 4] : List ℤ).getD i 0) (fun _ ↦ 1) 3).det = 30 ∧
      (subNegOneTridiag (fun _ ↦ (3 : ℤ)) (fun _ ↦ -2) 3).det =
        LinearRecurrence.lucasU (3 : ℤ) 2 4 ∧
      (subNegOneTridiag (fun _ ↦ (3 : ℤ)) (fun i ↦ if i = 0 then -2 * 1 else -1) 3).det =
        18 := by
  refine ⟨?_, det_subNegOneTridiag_const_neg_eq_lucasU 3 2 3, ?_⟩
  · rw [det_subNegOneTridiag_one_eq_continuant]
    have hlist :
        (List.ofFn fun i : Fin 3 ↦ ([2, 3, 4] : List ℤ).getD (i : ℕ) 0) = [2, 3, 4] := by
      simp [List.ofFn_succ]
    rw [hlist]; norm_num
  · rw [det_subNegOneTridiag_lucasV 3 1 (by decide)]
    simp [LinearRecurrence.lucasV_add_two]

/-- Active order-`2` integer witness for `det_linearRecurrenceHessenberg_of_isSolution` on
`LinearRecurrence.orderTwo 3 2` and `lucasU 3 2` at `k = 4` (`det = U_3(3, 2) = 7`). -/
private theorem linearRecurrenceHessenberg_lucasU_int_witness :
    (linearRecurrenceHessenberg (LinearRecurrence.orderTwo (3 : ℤ) 2).order
      (LinearRecurrence.lucasU (3 : ℤ) 2)
      (fun _ r ↦
        if h : r < (LinearRecurrence.orderTwo (3 : ℤ) 2).order then
          (LinearRecurrence.orderTwo (3 : ℤ) 2).coeffs ⟨r, h⟩
        else 0) 4).det = 7 := by
  rw [det_linearRecurrenceHessenberg_of_isSolution (LinearRecurrence.orderTwo (3 : ℤ) 2)
    (LinearRecurrence.isSolution_orderTwo_lucasU 3 2) (by decide)]
  simp [LinearRecurrence.lucasU_add_two]

end Witnesses

end Matrix
