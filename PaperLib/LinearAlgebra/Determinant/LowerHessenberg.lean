module

public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Lower-Hessenberg Matrices, Cahill Recurrences, Wronski's Formula, and Quotient Derivatives

This module develops lower-Hessenberg matrix theory over arbitrary commutative rings `R` (and
nontrivially normed fields `𝕜` for iterated quotient derivatives), dualizing
`PaperLib.LinearAlgebra.Determinant.UpperHessenberg` and establishing classical determinantal
formulas for power-series inversion and higher derivatives of quotients:

1. **Lower-Hessenberg predicate and parameterized matrix family**: `Matrix.IsLowerHessenberg` with
   transpose equivalence `Matrix.isLowerHessenberg_iff_transpose_isUpperHessenberg` to Mathlib's
   `Matrix.IsUpperHessenberg`, inclusions from `Matrix.IsLowerTriangular` and
   `Matrix.IsTridiagonal`, and the parameterized constructor `Matrix.lowerHessenbergMatrix` with
   `@[simp, grind =]` entrywise evaluations, leading-principal-submatrix stability
   (`submatrix_castLE_lowerHessenbergMatrix`), `Matrix.map` naturality, and the transpose bridge
   `Matrix.lowerHessenbergMatrix_transpose_eq_hessenbergColMatrix` to `Matrix.hessenbergColMatrix`.
2. **Cahill--D'Errico--Narayan--Narayan recurrence for lower-Hessenberg determinants**: deriving
   `Matrix.det_lowerHessenbergMatrix_succ` from `Matrix.det_hessenbergColMatrix_succ` via
   transposition, together with row-recurrence sequence recovery
   (`Matrix.det_lowerHessenbergMatrix_eq_of_rec`, `Matrix.det_lowerHessenbergMatrix_eq_of_rec_one`).
3. **Unit-superdiagonal lower Toeplitz--Hessenberg matrices and Wronski's determinant formula**:
   defining `Matrix.unitLowerToeplitzHessenberg` (with `1` on the superdiagonal), deriving its
   recurrence `Matrix.det_unitLowerToeplitzHessenberg_succ`, and proving Wronski's determinant
   formula for power-series reciprocals in full commutative-ring generality
   (`PowerSeries.det_lowerHessenbergMatrix_coeff_mul_eq_one`,
   `PowerSeries.coeff_eq_neg_one_pow_mul_det_unitLowerToeplitzHessenberg`,
   `PowerSeries.coeff_invOfUnit_eq_det_unitLowerToeplitzHessenberg`) as well as over fields
   (`PowerSeries.coeff_inv_eq_det_unitLowerToeplitzHessenberg`,
   `PowerSeries.coeff_inv_eq_det_lowerHessenbergMatrix`).
4. **Bourbaki--Sitnik determinantal formula for the `k`-th derivative of a quotient `g / h`**:
   defining `Matrix.quotientDerivMatrix` over any `NontriviallyNormedField 𝕜`, proving the
   Leibniz-rule quotient derivative recurrence `Matrix.iteratedDeriv_div_eq_sub_sum`, and deriving
   `Matrix.iteratedDeriv_div_eq_det_quotientDerivMatrix` via
   `det_lowerHessenbergMatrix_eq_of_rec_one`.
5. **Non-vacuity and sharpness witnesses**: separation of `Matrix.IsLowerHessenberg` from upper
   Hessenberg, tridiagonal, and lower-triangular matrices, non-unit superdiagonal Cahill witness,
   geometric and Fibonacci Wronski determinant witnesses over `ℤ`, `constantCoeff f ≠ 1` sharpness
   over `ℚ`, and an explicit `k = 2` quotient-derivative witness over `ℝ`.

## Main declarations

* `Matrix.IsLowerHessenberg`, `Matrix.isLowerHessenberg_def`, `Matrix.isLowerHessenberg_iff`,
  `Matrix.isLowerHessenberg_iff_transpose_isUpperHessenberg`, `Matrix.IsLowerHessenberg.transpose`,
  `Matrix.IsUpperHessenberg.transpose`, `Matrix.IsLowerTriangular.isLowerHessenberg`,
  `Matrix.IsTridiagonal.isLowerHessenberg`
* `Matrix.lowerHessenbergMatrix`, `Matrix.lowerHessenbergMatrix_def`,
  `Matrix.lowerHessenbergMatrix_apply`, `Matrix.isLowerHessenberg_lowerHessenbergMatrix`,
  `Matrix.submatrix_castLE_lowerHessenbergMatrix`, `Matrix.map_lowerHessenbergMatrix`,
  `Matrix.lowerHessenbergMatrix_transpose_eq_hessenbergColMatrix`
* `Matrix.det_lowerHessenbergMatrix_zero`, `Matrix.det_lowerHessenbergMatrix_one`,
  `Matrix.det_lowerHessenbergMatrix_succ_eq_add`, `Matrix.det_lowerHessenbergMatrix_succ`,
  `Matrix.det_lowerHessenbergMatrix_eq_of_rec`, `Matrix.det_lowerHessenbergMatrix_eq_of_rec_one`
* `Matrix.unitLowerToeplitzHessenberg`, `Matrix.unitLowerToeplitzHessenberg_def`,
  `Matrix.unitLowerToeplitzHessenberg_apply`,
  `Matrix.isLowerHessenberg_unitLowerToeplitzHessenberg`,
  `Matrix.submatrix_castLE_unitLowerToeplitzHessenberg`,
  `Matrix.map_unitLowerToeplitzHessenberg`, `Matrix.det_unitLowerToeplitzHessenberg_zero`,
  `Matrix.det_unitLowerToeplitzHessenberg_one`, `Matrix.det_unitLowerToeplitzHessenberg_succ`,
  `Matrix.det_unitLowerToeplitzHessenberg_eq_of_rec`,
  `Matrix.det_unitLowerToeplitzHessenberg_eq_of_rec_one`
* `PowerSeries.det_lowerHessenbergMatrix_coeff_mul_eq_one`,
  `PowerSeries.coeff_eq_neg_one_pow_mul_det_unitLowerToeplitzHessenberg`,
  `PowerSeries.coeff_invOfUnit_eq_det_unitLowerToeplitzHessenberg`,
  `PowerSeries.coeff_inv_eq_det_lowerHessenbergMatrix`,
  `PowerSeries.coeff_inv_eq_det_unitLowerToeplitzHessenberg`
* `Matrix.quotientDerivMatrix`, `Matrix.quotientDerivMatrix_def`,
  `Matrix.quotientDerivMatrix_apply`, `Matrix.isLowerHessenberg_quotientDerivMatrix`,
  `Matrix.submatrix_castLE_quotientDerivMatrix`, `Matrix.iteratedDeriv_div_eq_sub_sum`,
  `Matrix.iteratedDeriv_div_eq_det_quotientDerivMatrix`
* `Matrix.exists_isLowerHessenberg_not_upper_not_tridiagonal`,
  `Matrix.lowerHessenbergMatrix_nonUnit_int_witness`,
  `Matrix.det_unitLowerToeplitzHessenberg_one_sub_X_eq`,
  `Matrix.unitLowerToeplitzHessenberg_fib_int_witness`,
  `Matrix.coeff_inv_constantCoeff_ne_one_witness`, `Matrix.quotientDerivMatrix_real_witness`

## References

* Yan-Fang Li, Dongkyu Lim, Feng Qi, *Closed-form formulas, determinantal expressions, recursive
  relations, power series, and special values of several functions used in Clark--Ismail's two
  conjectures*, arXiv:2310.12697 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

open Finset

/-! ### 1. Lower-Hessenberg predicate and parameterized matrix constructor -/

section IsLowerHessenberg

variable {R : Type*}

/-- A square `n × n` matrix `A : Matrix (Fin n) (Fin n) R` is *lower Hessenberg* when every entry
strictly above the superdiagonal vanishes (`(i : ℕ) + 1 < j` implies `A i j = 0`). -/
def IsLowerHessenberg [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, (i : ℕ) + 1 < j → A i j = 0

/-- Definitional unfolding of `Matrix.IsLowerHessenberg`. -/
theorem isLowerHessenberg_def [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    A.IsLowerHessenberg ↔ ∀ i j : Fin n, (i : ℕ) + 1 < j → A i j = 0 :=
  Iff.rfl

/-- Pointwise characterization of `Matrix.IsLowerHessenberg`. -/
@[grind =]
theorem isLowerHessenberg_iff [Zero R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R} :
    A.IsLowerHessenberg ↔ ∀ i j : Fin n, (i : ℕ) + 1 < j → A i j = 0 :=
  Iff.rfl

/-- Decidability of `Matrix.IsLowerHessenberg` when entries have decidable equality. -/
instance instDecidableIsLowerHessenberg [Zero R] [DecidableEq R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : Decidable A.IsLowerHessenberg :=
  decidable_of_iff (∀ ij : Fin n × Fin n, (ij.1 : ℕ) + 1 < ij.2 → A ij.1 ij.2 = 0)
    ⟨fun h ↦ isLowerHessenberg_iff.mpr fun i j hij ↦ h (i, j) hij,
      fun h ij hij ↦ isLowerHessenberg_iff.mp h ij.1 ij.2 hij⟩

/-- A square matrix `A : Matrix (Fin n) (Fin n) R` is lower Hessenberg if and only if its
transpose `Aᵀ` is upper Hessenberg. -/
theorem isLowerHessenberg_iff_transpose_isUpperHessenberg [Zero R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    A.IsLowerHessenberg ↔ Aᵀ.IsUpperHessenberg := by
  rw [isLowerHessenberg_iff, isUpperHessenberg_fin_iff]
  exact ⟨fun h i j hij ↦ h j i hij, fun h i j hij ↦ h j i hij⟩

/-- The transpose of a lower-Hessenberg matrix is upper Hessenberg. -/
theorem IsLowerHessenberg.transpose [Zero R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsLowerHessenberg) : Aᵀ.IsUpperHessenberg :=
  (isLowerHessenberg_iff_transpose_isUpperHessenberg A).mp hA

/-- The transpose of an upper-Hessenberg `Fin n × Fin n` matrix is lower Hessenberg. -/
theorem IsUpperHessenberg.transpose [Zero R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsUpperHessenberg) : Aᵀ.IsLowerHessenberg :=
  (isLowerHessenberg_iff_transpose_isUpperHessenberg Aᵀ).mpr (by simpa using hA)

/-- The zero matrix is lower Hessenberg. -/
@[simp]
theorem isLowerHessenberg_zero [Zero R] {n : ℕ} :
    (0 : Matrix (Fin n) (Fin n) R).IsLowerHessenberg :=
  fun _ _ _ ↦ rfl

/-- Every lower-triangular `n × n` matrix (`Matrix.IsLowerTriangular`) is lower Hessenberg. -/
theorem IsLowerTriangular.isLowerHessenberg [Zero R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsLowerTriangular) : A.IsLowerHessenberg :=
  fun i j hij ↦ hA (OrderDual.toDual_lt_toDual.mpr (Fin.lt_def.mpr (by omega)))

/-- Every tridiagonal `n × n` matrix (`Matrix.IsTridiagonal`) is lower Hessenberg. -/
theorem IsTridiagonal.isLowerHessenberg [Zero R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsTridiagonal) : A.IsLowerHessenberg :=
  fun i j hij ↦ isTridiagonal_iff.mp hA i j (Or.inl hij)

/-- Leading `k × k` principal submatrices preserve `Matrix.IsLowerHessenberg`. -/
theorem IsLowerHessenberg.submatrix_castLE [Zero R] {k n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsLowerHessenberg) (hk : k ≤ n) :
    (A.submatrix (Fin.castLE hk) (Fin.castLE hk)).IsLowerHessenberg :=
  fun i j hij ↦ hA (Fin.castLE hk i) (Fin.castLE hk j) hij

/-- Mapping a lower-Hessenberg matrix by a ring homomorphism preserves `Matrix.IsLowerHessenberg`.
-/
theorem IsLowerHessenberg.map [Semiring R] {S : Type*} [Semiring S] (f : R →+* S)
    {n : ℕ} {A : Matrix (Fin n) (Fin n) R} (hA : A.IsLowerHessenberg) :
    (A.map f).IsLowerHessenberg :=
  fun i j hij ↦ by rw [map_apply, hA i j hij, map_zero]

end IsLowerHessenberg

section LowerHessenbergMatrix

variable {R : Type*} [Zero R]

/-- The `n × n` lower-Hessenberg matrix parameterized by entries `h i j` on and below the
superdiagonal (`j ≤ i + 1`), with `0` strictly above the superdiagonal (`i + 1 < j`). -/
def lowerHessenbergMatrix (h : ℕ → ℕ → R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  of fun i j : Fin n ↦ if (j : ℕ) ≤ (i : ℕ) + 1 then h i j else 0

/-- Definitional equation for `Matrix.lowerHessenbergMatrix`. -/
theorem lowerHessenbergMatrix_def (h : ℕ → ℕ → R) (n : ℕ) :
    lowerHessenbergMatrix h n =
      of fun i j : Fin n ↦ if (j : ℕ) ≤ (i : ℕ) + 1 then h i j else 0 :=
  rfl

/-- Entrywise evaluation of `Matrix.lowerHessenbergMatrix`. -/
@[simp, grind =]
theorem lowerHessenbergMatrix_apply (h : ℕ → ℕ → R) {n : ℕ} (i j : Fin n) :
    lowerHessenbergMatrix h n i j = if (j : ℕ) ≤ (i : ℕ) + 1 then h i j else 0 :=
  rfl

/-- Every `Matrix.lowerHessenbergMatrix` is lower Hessenberg. -/
@[simp]
theorem isLowerHessenberg_lowerHessenbergMatrix (h : ℕ → ℕ → R) (n : ℕ) :
    (lowerHessenbergMatrix h n).IsLowerHessenberg :=
  isLowerHessenberg_iff.mpr fun i j hij ↦ by
    rw [lowerHessenbergMatrix_apply]; split_ifs <;> first | rfl | omega

/-- Leading `k × k` principal submatrix stability for `Matrix.lowerHessenbergMatrix`. -/
@[simp, grind =]
theorem submatrix_castLE_lowerHessenbergMatrix (h : ℕ → ℕ → R) {k n : ℕ} (hk : k ≤ n) :
    (lowerHessenbergMatrix h n).submatrix (Fin.castLE hk) (Fin.castLE hk) =
      lowerHessenbergMatrix h k := by
  ext i j; simp

/-- Every `Matrix.IsLowerHessenberg` matrix equals `lowerHessenbergMatrix` built from its entries.
-/
theorem eq_lowerHessenbergMatrix_of_isLowerHessenberg {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsLowerHessenberg) :
    A = lowerHessenbergMatrix
      (fun i j ↦ if hi : i < n then if hj : j < n then A ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0) n := by
  ext i j
  rw [lowerHessenbergMatrix_apply]
  split_ifs with hij hi hj
  · rfl
  · exact absurd j.isLt hj
  · exact absurd i.isLt hi
  · exact hA i j (by omega)

end LowerHessenbergMatrix

section MapAndTranspose

variable {R S : Type*}

/-- Semiring-homomorphism naturality of `Matrix.lowerHessenbergMatrix` under `Matrix.map`. -/
@[simp, grind =]
theorem map_lowerHessenbergMatrix [Semiring R] [Semiring S] (f : R →+* S)
    (h : ℕ → ℕ → R) (n : ℕ) :
    (lowerHessenbergMatrix h n).map f =
      lowerHessenbergMatrix (fun i j ↦ f (h i j)) n := by
  ext i j
  rw [map_apply, lowerHessenbergMatrix_apply, lowerHessenbergMatrix_apply]
  split_ifs <;> simp

/-- Presentation of `(lowerHessenbergMatrix h n)ᵀ` as a `hessenbergColMatrix` with upper
triangular column entries `h j i` and negated subdiagonal entries `-(-h l (l + 1))`. -/
theorem lowerHessenbergMatrix_transpose_eq_hessenbergColMatrix [AddGroup R]
    (h : ℕ → ℕ → R) (n : ℕ) :
    (lowerHessenbergMatrix h n)ᵀ =
      hessenbergColMatrix (fun j i ↦ h j i) (fun l ↦ -h l (l + 1)) n := by
  ext i j
  rw [transpose_apply, lowerHessenbergMatrix_apply, hessenbergColMatrix_apply]
  split_ifs <;> first | rfl | (exfalso; omega) | simp_all

end MapAndTranspose

/-! ### 2. Cahill--D'Errico--Narayan--Narayan lower-Hessenberg recurrence -/

section LowerHessenbergDet

variable {R : Type*} [CommRing R]

/-- Determinant of the `0 × 0` lower-Hessenberg matrix. -/
theorem det_lowerHessenbergMatrix_zero (h : ℕ → ℕ → R) :
    (lowerHessenbergMatrix h 0).det = 1 :=
  det_isEmpty

/-- Determinant of the `1 × 1` lower-Hessenberg matrix. -/
theorem det_lowerHessenbergMatrix_one (h : ℕ → ℕ → R) :
    (lowerHessenbergMatrix h 1).det = h 0 0 := by
  rw [det_fin_one, lowerHessenbergMatrix_apply]; simp

/-- Split last-row expansion of `(lowerHessenbergMatrix h (n + 1)).det`, derived via
transposition from `Matrix.det_hessenbergColMatrix_succ_eq_add`. -/
theorem det_lowerHessenbergMatrix_succ_eq_add (h : ℕ → ℕ → R) (n : ℕ) :
    (lowerHessenbergMatrix h (n + 1)).det =
      h n n * (lowerHessenbergMatrix h n).det +
        ∑ r ∈ Finset.range n,
          (-1 : R) ^ (n - r) * h n r *
            (∏ l ∈ Finset.Ico r n, h l (l + 1)) * (lowerHessenbergMatrix h r).det := by
  rw [← det_transpose, lowerHessenbergMatrix_transpose_eq_hessenbergColMatrix,
    det_hessenbergColMatrix_succ_eq_add,
    ← lowerHessenbergMatrix_transpose_eq_hessenbergColMatrix, det_transpose]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← lowerHessenbergMatrix_transpose_eq_hessenbergColMatrix, det_transpose,
    Finset.prod_neg, Nat.card_Ico]
  ring

/-- **Cahill--D'Errico--Narayan--Narayan recurrence for lower-Hessenberg determinants.**
Over any commutative ring `R`, the `(n + 1) × (n + 1)` lower-Hessenberg determinant expands along
its last row over `Finset.range (n + 1)` as
`∑ r ∈ Finset.range (n + 1), (-1) ^ (n - r) * h n r * (∏ l ∈ Ico r n, h l (l + 1)) * det H_r`.
-/
theorem det_lowerHessenbergMatrix_succ (h : ℕ → ℕ → R) (n : ℕ) :
    (lowerHessenbergMatrix h (n + 1)).det =
      ∑ r ∈ Finset.range (n + 1),
        (-1 : R) ^ (n - r) * h n r *
          (∏ l ∈ Finset.Ico r n, h l (l + 1)) * (lowerHessenbergMatrix h r).det := by
  rw [det_lowerHessenbergMatrix_succ_eq_add, Finset.sum_range_succ, Finset.Ico_self,
    Finset.prod_empty, Nat.sub_self, pow_zero, one_mul, mul_one, add_comm]

/-- **Row-recurrence recovery for `lowerHessenbergMatrix`.** Over any commutative ring `R`, if
`u (j + 1) = ∑ r ∈ range (j + 1), (-1) ^ (j - r) * h j r * (∏ l ∈ Ico r j, h l (l + 1)) * u r`
for all `j < n`, then `(lowerHessenbergMatrix h n).det * u 0 = u n`. -/
theorem det_lowerHessenbergMatrix_eq_of_rec {h : ℕ → ℕ → R} {u : ℕ → R} {n : ℕ}
    (hrec : ∀ j < n,
      u (j + 1) =
        ∑ r ∈ Finset.range (j + 1),
          (-1 : R) ^ (j - r) * h j r * (∏ l ∈ Finset.Ico r j, h l (l + 1)) * u r) :
    (lowerHessenbergMatrix h n).det * u 0 = u n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [det_lowerHessenbergMatrix_zero, one_mul]
    | succ k =>
      rw [det_lowerHessenbergMatrix_succ, Finset.sum_mul, hrec k (Nat.lt_succ_self k)]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrk : r < k + 1 := Finset.mem_range.mp hr
      rw [mul_assoc, ih r hrk (fun j hj ↦ hrec j (hj.trans hrk))]

/-- Normalized (`u 0 = 1`) form of `Matrix.det_lowerHessenbergMatrix_eq_of_rec`. -/
theorem det_lowerHessenbergMatrix_eq_of_rec_one {h : ℕ → ℕ → R} {u : ℕ → R} {n : ℕ}
    (h0 : u 0 = 1)
    (hrec : ∀ j < n,
      u (j + 1) =
        ∑ r ∈ Finset.range (j + 1),
          (-1 : R) ^ (j - r) * h j r * (∏ l ∈ Finset.Ico r j, h l (l + 1)) * u r) :
    (lowerHessenbergMatrix h n).det = u n := by
  simpa [h0] using det_lowerHessenbergMatrix_eq_of_rec hrec

end LowerHessenbergDet

/-! ### 3. Unit-superdiagonal lower Toeplitz--Hessenberg matrices -/

section UnitLowerToeplitzHessenberg

variable {R : Type*}

/-- The `n × n` unit-superdiagonal lower Toeplitz--Hessenberg matrix generated by a sequence
`a : ℕ → R`, with `(i, j)` entry `a (i - j + 1)` when `j ≤ i`, `1` on the superdiagonal
`j = i + 1`, and `0` above. -/
def unitLowerToeplitzHessenberg [Zero R] [One R] (a : ℕ → R) (n : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  lowerHessenbergMatrix (fun i j ↦ if j ≤ i then a (i - j + 1) else 1) n

/-- Definitional equation for `Matrix.unitLowerToeplitzHessenberg`. -/
theorem unitLowerToeplitzHessenberg_def [Zero R] [One R] (a : ℕ → R) (n : ℕ) :
    unitLowerToeplitzHessenberg a n =
      lowerHessenbergMatrix (fun i j ↦ if j ≤ i then a (i - j + 1) else 1) n :=
  rfl

/-- Entrywise evaluation of `Matrix.unitLowerToeplitzHessenberg`. -/
@[simp, grind =]
theorem unitLowerToeplitzHessenberg_apply [Zero R] [One R] (a : ℕ → R) {n : ℕ} (i j : Fin n) :
    unitLowerToeplitzHessenberg a n i j =
      if (j : ℕ) ≤ i then a ((i : ℕ) - j + 1)
      else if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 := by
  rw [unitLowerToeplitzHessenberg_def, lowerHessenbergMatrix_apply]
  split_ifs <;> first | rfl | omega

/-- Every `Matrix.unitLowerToeplitzHessenberg` matrix is lower Hessenberg. -/
@[simp]
theorem isLowerHessenberg_unitLowerToeplitzHessenberg [Zero R] [One R] (a : ℕ → R) (n : ℕ) :
    (unitLowerToeplitzHessenberg a n).IsLowerHessenberg :=
  isLowerHessenberg_lowerHessenbergMatrix _ n

/-- Leading `k × k` principal submatrix stability for `Matrix.unitLowerToeplitzHessenberg`. -/
@[simp, grind =]
theorem submatrix_castLE_unitLowerToeplitzHessenberg [Zero R] [One R] (a : ℕ → R) {k n : ℕ}
    (hk : k ≤ n) :
    (unitLowerToeplitzHessenberg a n).submatrix (Fin.castLE hk) (Fin.castLE hk) =
      unitLowerToeplitzHessenberg a k :=
  submatrix_castLE_lowerHessenbergMatrix _ hk

/-- Semiring-homomorphism naturality of `Matrix.unitLowerToeplitzHessenberg` under `Matrix.map`.
-/
@[simp, grind =]
theorem map_unitLowerToeplitzHessenberg [Semiring R] {S : Type*} [Semiring S] (f : R →+* S)
    (a : ℕ → R) (n : ℕ) :
    (unitLowerToeplitzHessenberg a n).map f =
      unitLowerToeplitzHessenberg (fun k ↦ f (a k)) n := by
  rw [unitLowerToeplitzHessenberg_def, map_lowerHessenbergMatrix,
    unitLowerToeplitzHessenberg_def]
  congr 1; ext i j; split_ifs <;> simp

end UnitLowerToeplitzHessenberg

section UnitLowerToeplitzHessenbergDet

variable {R : Type*} [CommRing R]

/-- Determinant of the `0 × 0` unit-superdiagonal lower Toeplitz--Hessenberg matrix. -/
theorem det_unitLowerToeplitzHessenberg_zero (a : ℕ → R) :
    (unitLowerToeplitzHessenberg a 0).det = 1 :=
  det_lowerHessenbergMatrix_zero _

/-- Determinant of the `1 × 1` unit-superdiagonal lower Toeplitz--Hessenberg matrix. -/
theorem det_unitLowerToeplitzHessenberg_one (a : ℕ → R) :
    (unitLowerToeplitzHessenberg a 1).det = a 1 := by
  rw [unitLowerToeplitzHessenberg_def, det_lowerHessenbergMatrix_one]; simp

/-- Unit-superdiagonal Cahill recurrence for `(unitLowerToeplitzHessenberg a (n + 1)).det`. -/
theorem det_unitLowerToeplitzHessenberg_succ (a : ℕ → R) (n : ℕ) :
    (unitLowerToeplitzHessenberg a (n + 1)).det =
      ∑ r ∈ Finset.range (n + 1),
        (-1 : R) ^ (n - r) * a (n - r + 1) * (unitLowerToeplitzHessenberg a r).det := by
  rw [unitLowerToeplitzHessenberg_def, det_lowerHessenbergMatrix_succ]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hprod :
      (∏ l ∈ Finset.Ico r n, (if l + 1 ≤ l then a (l - (l + 1) + 1) else (1 : R))) = 1 :=
    Finset.prod_eq_one fun l _ ↦ by simp
  simp only [hrn, ↓reduceIte, hprod, mul_one, unitLowerToeplitzHessenberg_def]

/-- **Sequence recovery for `unitLowerToeplitzHessenberg`.** Over any commutative ring `R`, if
`u (j + 1) = ∑ r ∈ range (j + 1), (-1) ^ (j - r) * a (j - r + 1) * u r` for all `j < n`, then
`(unitLowerToeplitzHessenberg a n).det * u 0 = u n`. -/
theorem det_unitLowerToeplitzHessenberg_eq_of_rec {a u : ℕ → R} {n : ℕ}
    (hrec : ∀ j < n,
      u (j + 1) = ∑ r ∈ Finset.range (j + 1), (-1 : R) ^ (j - r) * a (j - r + 1) * u r) :
    (unitLowerToeplitzHessenberg a n).det * u 0 = u n := by
  rw [unitLowerToeplitzHessenberg_def]
  refine det_lowerHessenbergMatrix_eq_of_rec fun j hj ↦ ?_
  rw [hrec j hj]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hprod :
      (∏ l ∈ Finset.Ico r j, (if l + 1 ≤ l then a (l - (l + 1) + 1) else (1 : R))) = 1 :=
    Finset.prod_eq_one fun l _ ↦ by simp
  simp [hrj]

/-- Normalized (`u 0 = 1`) form of `Matrix.det_unitLowerToeplitzHessenberg_eq_of_rec`. -/
theorem det_unitLowerToeplitzHessenberg_eq_of_rec_one {a u : ℕ → R} {n : ℕ}
    (h0 : u 0 = 1)
    (hrec : ∀ j < n,
      u (j + 1) = ∑ r ∈ Finset.range (j + 1), (-1 : R) ^ (j - r) * a (j - r + 1) * u r) :
    (unitLowerToeplitzHessenberg a n).det = u n := by
  simpa [h0] using det_unitLowerToeplitzHessenberg_eq_of_rec hrec

end UnitLowerToeplitzHessenbergDet

/-! ### 4. Bourbaki--Sitnik quotient derivative matrix and formula -/

section QuotientDeriv

open scoped Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The `(k + 1) × (k + 1)` Bourbaki--Sitnik lower-Hessenberg matrix at `v : 𝕜` for `g / h`:
column `0` holds `iteratedDeriv i g v`, columns `1 ≤ j ≤ i + 1` hold
`(i.choose (j - 1) : 𝕜) * iteratedDeriv (i - (j - 1)) h v` (giving `h v` on the superdiagonal
`j = i + 1`), and entries with `i + 1 < j` vanish. -/
noncomputable def quotientDerivMatrix (g h : 𝕜 → 𝕜) (v : 𝕜) (k : ℕ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜 :=
  lowerHessenbergMatrix
    (fun i j ↦ if j = 0 then iteratedDeriv i g v
      else (i.choose (j - 1) : 𝕜) * iteratedDeriv (i - (j - 1)) h v)
    (k + 1)

/-- Definitional equation for `Matrix.quotientDerivMatrix`. -/
theorem quotientDerivMatrix_def (g h : 𝕜 → 𝕜) (v : 𝕜) (k : ℕ) :
    quotientDerivMatrix g h v k =
      lowerHessenbergMatrix
        (fun i j ↦ if j = 0 then iteratedDeriv i g v
          else (i.choose (j - 1) : 𝕜) * iteratedDeriv (i - (j - 1)) h v)
        (k + 1) :=
  rfl

/-- Entrywise evaluation of `Matrix.quotientDerivMatrix`. -/
@[simp, grind =]
theorem quotientDerivMatrix_apply (g h : 𝕜 → 𝕜) (v : 𝕜) {k : ℕ} (i j : Fin (k + 1)) :
    quotientDerivMatrix g h v k i j =
      if (j : ℕ) = 0 then iteratedDeriv (i : ℕ) g v
      else if (j : ℕ) ≤ (i : ℕ) + 1 then
        ((i : ℕ).choose ((j : ℕ) - 1) : 𝕜) * iteratedDeriv ((i : ℕ) - ((j : ℕ) - 1)) h v
      else 0 := by
  rw [quotientDerivMatrix_def, lowerHessenbergMatrix_apply]
  split_ifs <;> first | rfl | omega

/-- Every `Matrix.quotientDerivMatrix` is lower Hessenberg. -/
@[simp]
theorem isLowerHessenberg_quotientDerivMatrix (g h : 𝕜 → 𝕜) (v : 𝕜) (k : ℕ) :
    (quotientDerivMatrix g h v k).IsLowerHessenberg :=
  isLowerHessenberg_lowerHessenbergMatrix _ (k + 1)

/-- Leading `(r + 1) × (r + 1)` principal submatrix stability for `Matrix.quotientDerivMatrix`. -/
@[simp, grind =]
theorem submatrix_castLE_quotientDerivMatrix (g h : 𝕜 → 𝕜) (v : 𝕜) {r k : ℕ} (hr : r ≤ k) :
    (quotientDerivMatrix g h v k).submatrix
        (Fin.castLE (Nat.succ_le_succ hr)) (Fin.castLE (Nat.succ_le_succ hr)) =
      quotientDerivMatrix g h v r :=
  submatrix_castLE_lowerHessenbergMatrix _ (Nat.succ_le_succ hr)

/-- **Quotient derivative Leibniz recurrence.** Over any nontrivially normed field `𝕜`, if `g` and
`h` are `C^k` at `v` and `h v ≠ 0`, then
`iteratedDeriv k (fun t ↦ g t / h t) v =
  (h v)⁻¹ * (iteratedDeriv k g v -
    ∑ r ∈ Finset.range k, (k.choose r : 𝕜) * iteratedDeriv (k - r) h v *
      iteratedDeriv r (fun t ↦ g t / h t) v)`. -/
theorem iteratedDeriv_div_eq_sub_sum {g h : 𝕜 → 𝕜} {v : 𝕜} {k : ℕ}
    (hg : ContDiffAt 𝕜 k g v) (hh : ContDiffAt 𝕜 k h v) (hv : h v ≠ 0) :
    iteratedDeriv k (fun t ↦ g t / h t) v =
      (h v)⁻¹ * (iteratedDeriv k g v -
        ∑ r ∈ Finset.range k,
          (k.choose r : 𝕜) * iteratedDeriv (k - r) h v *
            iteratedDeriv r (fun t ↦ g t / h t) v) := by
  let q : 𝕜 → 𝕜 := fun t ↦ g t / h t
  have hq : ContDiffAt 𝕜 k q v := hg.div hh hv
  have hqh : (q * h) =ᶠ[𝓝 v] g :=
    (hh.continuousAt.eventually_ne hv).mono fun t ht ↦ div_mul_cancel₀ (g t) ht
  have hleib :
      iteratedDeriv k g v =
        h v * iteratedDeriv k q v +
          ∑ r ∈ Finset.range k,
            (k.choose r : 𝕜) * iteratedDeriv (k - r) h v * iteratedDeriv r q v := by
    rw [← Filter.EventuallyEq.iteratedDeriv_eq k hqh, iteratedDeriv_mul hq hh,
      Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, iteratedDeriv_zero, Nat.cast_one,
      one_mul, mul_comm (iteratedDeriv k q v) (h v), add_comm]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have hmul :
      h v * iteratedDeriv k q v =
        iteratedDeriv k g v -
          ∑ r ∈ Finset.range k,
            (k.choose r : 𝕜) * iteratedDeriv (k - r) h v * iteratedDeriv r q v :=
    eq_sub_of_add_eq hleib.symm
  rw [← hmul, inv_mul_cancel_left₀ hv]

/-- **Bourbaki--Sitnik determinantal formula for the `k`-th derivative of a quotient.** Over any
nontrivially normed field `𝕜`, if `g` and `h` are `C^k` at `v` and `h v ≠ 0`, then
`iteratedDeriv k (fun t ↦ g t / h t) v =
  (-1 : 𝕜) ^ k / (h v) ^ (k + 1) * (quotientDerivMatrix g h v k).det`. -/
theorem iteratedDeriv_div_eq_det_quotientDerivMatrix {g h : 𝕜 → 𝕜} {v : 𝕜} {k : ℕ}
    (hg : ContDiffAt 𝕜 k g v) (hh : ContDiffAt 𝕜 k h v) (hv : h v ≠ 0) :
    iteratedDeriv k (fun t ↦ g t / h t) v =
      (-1 : 𝕜) ^ k / (h v) ^ (k + 1) * (quotientDerivMatrix g h v k).det := by
  let q : 𝕜 → 𝕜 := fun t ↦ g t / h t
  let M : ℕ → ℕ → 𝕜 := fun i j ↦
    if j = 0 then iteratedDeriv i g v
    else (i.choose (j - 1) : 𝕜) * iteratedDeriv (i - (j - 1)) h v
  let u : ℕ → 𝕜 := fun m ↦
    if m = 0 then 1
    else (-1 : 𝕜) ^ (m - 1) * (h v) ^ m * iteratedDeriv (m - 1) q v
  have hsup : ∀ l : ℕ, M l (l + 1) = h v := fun l ↦ by
    simp [M]
  have hdet : (quotientDerivMatrix g h v k).det = u (k + 1) := by
    rw [quotientDerivMatrix_def]
    refine det_lowerHessenbergMatrix_eq_of_rec_one rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.le_of_lt_succ hj
    have hgj : ContDiffAt 𝕜 j g v := hg.of_le (by exact_mod_cast hjk)
    have hhj : ContDiffAt 𝕜 j h v := hh.of_le (by exact_mod_cast hjk)
    have hsub := iteratedDeriv_div_eq_sub_sum hgj hhj hv
    have hmul :
        h v * iteratedDeriv j q v =
          iteratedDeriv j g v -
            ∑ m ∈ Finset.range j,
              (j.choose m : 𝕜) * iteratedDeriv (j - m) h v * iteratedDeriv m q v := by
      rw [hsub, mul_inv_cancel_left₀ hv]
    have hu :
        u (j + 1) =
          (-1 : 𝕜) ^ j * (h v) ^ j * (h v * iteratedDeriv j q v) := by
      simp only [u, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      ring
    rw [hu, hmul, mul_sub, Finset.mul_sum, Finset.sum_range_succ']
    have hr0 :
        (-1 : 𝕜) ^ (j - 0) * M j 0 * (∏ l ∈ Finset.Ico 0 j, M l (l + 1)) * u 0 =
          (-1 : 𝕜) ^ j * (h v) ^ j * iteratedDeriv j g v := by
      simp only [Nat.sub_zero, M, ↓reduceIte, u]
      have hprod : (∏ l ∈ Finset.Ico 0 j, M l (l + 1)) = (h v) ^ j := by
        simp [hsup]
      rw [hprod]; ring
    have htail :
        (∑ m ∈ Finset.range j,
          (-1 : 𝕜) ^ (j - (m + 1)) * M j (m + 1) *
            (∏ l ∈ Finset.Ico (m + 1) j, M l (l + 1)) * u (m + 1)) =
          - ∑ m ∈ Finset.range j,
            (-1 : 𝕜) ^ j * (h v) ^ j *
              ((j.choose m : 𝕜) * iteratedDeriv (j - m) h v * iteratedDeriv m q v) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmj : m + 1 ≤ j := Finset.mem_range.mp hm
      have hprod : (∏ l ∈ Finset.Ico (m + 1) j, M l (l + 1)) = (h v) ^ (j - (m + 1)) := by
        simp [hsup]
      have hpow_neg : (-1 : 𝕜) ^ (j - (m + 1)) * (-1 : 𝕜) ^ m = - (-1 : 𝕜) ^ j := by
        rw [← pow_add]
        have hexp : j - (m + 1) + m + 1 = j := by omega
        calc
          (-1 : 𝕜) ^ (j - (m + 1) + m)
              = - ((-1 : 𝕜) ^ (j - (m + 1) + m) * (-1 : 𝕜)) := by ring
          _ = - (-1 : 𝕜) ^ (j - (m + 1) + m + 1) := by rw [← pow_succ]
          _ = - (-1 : 𝕜) ^ j := by rw [hexp]
      have hpow_hv : (h v) ^ (j - (m + 1)) * (h v) ^ (m + 1) = (h v) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hmj]
      rw [hprod]
      simp only [M, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, u]
      calc
        (-1 : 𝕜) ^ (j - (m + 1)) *
              ((j.choose m : 𝕜) * iteratedDeriv (j - m) h v) *
              (h v) ^ (j - (m + 1)) *
              ((-1 : 𝕜) ^ m * (h v) ^ (m + 1) * iteratedDeriv m q v)
            = ((-1 : 𝕜) ^ (j - (m + 1)) * (-1 : 𝕜) ^ m) *
                ((h v) ^ (j - (m + 1)) * (h v) ^ (m + 1)) *
                ((j.choose m : 𝕜) * iteratedDeriv (j - m) h v * iteratedDeriv m q v) := by
          ring
        _ = - ((-1 : 𝕜) ^ j * (h v) ^ j *
              ((j.choose m : 𝕜) * iteratedDeriv (j - m) h v * iteratedDeriv m q v)) := by
          rw [hpow_neg, hpow_hv]; ring
    rw [hr0, htail, sub_eq_add_neg, add_comm]
  have hu_last :
      u (k + 1) = (-1 : 𝕜) ^ k * (h v) ^ (k + 1) * iteratedDeriv k q v := by
    simp [u]
  have hpow_ne : (h v) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hv
  have hneg_sq : (-1 : 𝕜) ^ k * (-1 : 𝕜) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  rw [hdet, hu_last]
  calc
    iteratedDeriv k q v
        = 1 / (h v) ^ (k + 1) * ((h v) ^ (k + 1) * iteratedDeriv k q v) := by
          field_simp [hpow_ne]
    _ = (-1 : 𝕜) ^ k / (h v) ^ (k + 1) *
          ((-1 : 𝕜) ^ k * (h v) ^ (k + 1) * iteratedDeriv k q v) := by
          calc
            1 / (h v) ^ (k + 1) * ((h v) ^ (k + 1) * iteratedDeriv k q v)
                = ((-1 : 𝕜) ^ k * (-1 : 𝕜) ^ k) / (h v) ^ (k + 1) *
                    ((h v) ^ (k + 1) * iteratedDeriv k q v) := by rw [hneg_sq]
            _ = (-1 : 𝕜) ^ k / (h v) ^ (k + 1) *
                  ((-1 : 𝕜) ^ k * (h v) ^ (k + 1) * iteratedDeriv k q v) := by ring

end QuotientDeriv

end Matrix

/-! ### 5. Wronski's determinant formula for power-series reciprocals -/

namespace PowerSeries

open Finset
open scoped PowerSeries

section Wronski

/-- **General commutative-ring Wronski determinant identity.** Over any commutative ring `R`, if
`f g : R⟦X⟧` satisfy `f * g = 1`, then the `n × n` lower-Hessenberg determinant with diagonal and
subdiagonal entries `coeff (i - j + 1) f` (`j ≤ i`) and superdiagonal entries `constantCoeff f`
equals `(-1 : R) ^ n * (constantCoeff f) ^ (n + 1) * coeff n g`. -/
theorem det_lowerHessenbergMatrix_coeff_mul_eq_one {R : Type*} [CommRing R]
    {f g : R⟦X⟧} (hfg : f * g = 1) (n : ℕ) :
    (Matrix.lowerHessenbergMatrix
        (fun i j ↦ if j ≤ i then coeff (i - j + 1) f else constantCoeff f) n).det =
      (-1 : R) ^ n * (constantCoeff f) ^ (n + 1) * coeff n g := by
  let u : ℕ → R := fun m ↦ (-1 : R) ^ m * (constantCoeff f) ^ (m + 1) * coeff m g
  refine Matrix.det_lowerHessenbergMatrix_eq_of_rec_one (u := u) ?_ fun j _ ↦ ?_
  · have hconst := congrArg constantCoeff hfg
    rw [map_mul, map_one, ← coeff_zero_eq_constantCoeff_apply] at hconst
    simpa [u] using hconst
  · have hcoeff := congrArg (coeff (j + 1)) hfg
    simp only [coeff_one, Nat.succ_ne_zero, ↓reduceIte] at hcoeff
    have hswap :
        (∑ p ∈ antidiagonal (j + 1), coeff p.1 f * coeff p.2 g) =
          ∑ r ∈ Finset.range (j + 2), coeff (j + 1 - r) f * coeff r g := by
      rw [← Finset.Nat.sum_antidiagonal_swap (f := fun p : ℕ × ℕ ↦ coeff p.1 f * coeff p.2 g)]
      simpa using Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ coeff b f * coeff a g) (j + 1)
    rw [coeff_mul, hswap, Finset.sum_range_succ, Nat.sub_self,
      coeff_zero_eq_constantCoeff_apply] at hcoeff
    have hmul :
        constantCoeff f * coeff (j + 1) g =
          - ∑ r ∈ Finset.range (j + 1), coeff (j + 1 - r) f * coeff r g :=
      eq_neg_of_add_eq_zero_right hcoeff
    have hu :
        u (j + 1) =
          (-1 : R) ^ (j + 1) * (constantCoeff f) ^ (j + 1) *
            (constantCoeff f * coeff (j + 1) g) := by
      simp only [u]; ring
    rw [hu, hmul, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hprod :
        (∏ l ∈ Finset.Ico r j,
          (if l + 1 ≤ l then coeff (l - (l + 1) + 1) f else constantCoeff f)) =
          (constantCoeff f) ^ (j - r) := by
      have hcongr :
          (∏ l ∈ Finset.Ico r j,
            (if l + 1 ≤ l then coeff (l - (l + 1) + 1) f else constantCoeff f)) =
            ∏ _l ∈ Finset.Ico r j, constantCoeff f :=
        Finset.prod_congr rfl fun l _ ↦ by simp
      rw [hcongr, Finset.prod_const, Nat.card_Ico]
    have hpow_neg : (-1 : R) ^ (j - r) * (-1 : R) ^ r = - (-1 : R) ^ (j + 1) := by
      rw [← pow_add, Nat.sub_add_cancel hrj, pow_succ]; ring
    have hpow_c : (constantCoeff f) ^ (j - r) * (constantCoeff f) ^ (r + 1) =
        (constantCoeff f) ^ (j + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hidx : j + 1 - r = j - r + 1 := by omega
    simp only [hrj, ↓reduceIte, hprod, hidx]
    symm
    calc
      (-1 : R) ^ (j - r) * coeff (j - r + 1) f * (constantCoeff f) ^ (j - r) * u r
          = ((-1 : R) ^ (j - r) * (-1 : R) ^ r) *
              ((constantCoeff f) ^ (j - r) * (constantCoeff f) ^ (r + 1)) *
              (coeff (j - r + 1) f * coeff r g) := by
        simp only [u]; ring
      _ = - ((-1 : R) ^ (j + 1) * (constantCoeff f) ^ (j + 1) *
            (coeff (j - r + 1) f * coeff r g)) := by
        rw [hpow_neg, hpow_c]; ring

/-- **Wronski's determinant formula for power-series reciprocals.** Over any commutative ring `R`,
if `f g : PowerSeries R` satisfy `constantCoeff f = 1` and `f * g = 1`, then for every `n : ℕ`,
`coeff n g = (-1 : R) ^ n * (Matrix.unitLowerToeplitzHessenberg (fun k ↦ coeff k f) n).det`. -/
theorem coeff_eq_neg_one_pow_mul_det_unitLowerToeplitzHessenberg {R : Type*} [CommRing R]
    {f g : PowerSeries R} (hf0 : constantCoeff f = 1) (hfg : f * g = 1) (n : ℕ) :
    coeff n g =
      (-1 : R) ^ n * (Matrix.unitLowerToeplitzHessenberg (fun k ↦ coeff k f) n).det := by
  have hdet := det_lowerHessenbergMatrix_coeff_mul_eq_one hfg n
  simp only [hf0, one_pow, mul_one] at hdet
  change (Matrix.unitLowerToeplitzHessenberg (fun k ↦ coeff k f) n).det =
    (-1 : R) ^ n * coeff n g at hdet
  have hsq : (-1 : R) ^ n * (-1 : R) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  rw [hdet, ← mul_assoc, hsq, one_mul]

/-- Wronski's formula specialized to `PowerSeries.invOfUnit f 1` over an arbitrary commutative ring
`R` when `constantCoeff f = 1`. -/
theorem coeff_invOfUnit_eq_det_unitLowerToeplitzHessenberg {R : Type*} [CommRing R]
    {f : PowerSeries R} (hf0 : constantCoeff f = 1) (n : ℕ) :
    coeff n (invOfUnit f 1) =
      (-1 : R) ^ n * (Matrix.unitLowerToeplitzHessenberg (fun k ↦ coeff k f) n).det :=
  coeff_eq_neg_one_pow_mul_det_unitLowerToeplitzHessenberg hf0
    (mul_invOfUnit f 1 (by simpa using hf0)) n

/-- **General Wronski--Henrici determinant formula over a field.** Over any field `k`, for any
formal power series `f : k⟦X⟧` with `constantCoeff f ≠ 0` and every `n : ℕ`,
`coeff n f⁻¹ = (-1 : k) ^ n / (constantCoeff f) ^ (n + 1) * det H_n(f)`. -/
theorem coeff_inv_eq_det_lowerHessenbergMatrix {k : Type*} [Field k]
    {f : k⟦X⟧} (hf0 : constantCoeff f ≠ 0) (n : ℕ) :
    coeff n f⁻¹ =
      (-1 : k) ^ n / (constantCoeff f) ^ (n + 1) *
        (Matrix.lowerHessenbergMatrix
          (fun i j ↦ if j ≤ i then coeff (i - j + 1) f else constantCoeff f) n).det := by
  have hdet := det_lowerHessenbergMatrix_coeff_mul_eq_one (PowerSeries.mul_inv_cancel f hf0) n
  have hpow_ne : (constantCoeff f) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hf0
  have hneg_sq : (-1 : k) ^ n * (-1 : k) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  rw [hdet]
  calc
    coeff n f⁻¹
        = ((-1 : k) ^ n * (-1 : k) ^ n) / (constantCoeff f) ^ (n + 1) *
            ((constantCoeff f) ^ (n + 1) * coeff n f⁻¹) := by
          rw [hneg_sq]; field_simp [hpow_ne]
    _ = (-1 : k) ^ n / (constantCoeff f) ^ (n + 1) *
          ((-1 : k) ^ n * (constantCoeff f) ^ (n + 1) * coeff n f⁻¹) := by ring

/-- **Wronski's determinant formula for `f⁻¹` over a field (`constantCoeff f = 1`).** -/
theorem coeff_inv_eq_det_unitLowerToeplitzHessenberg {k : Type*} [Field k]
    {f : k⟦X⟧} (hf0 : constantCoeff f = 1) (n : ℕ) :
    coeff n f⁻¹ =
      (-1 : k) ^ n * (Matrix.unitLowerToeplitzHessenberg (fun j ↦ coeff j f) n).det :=
  coeff_eq_neg_one_pow_mul_det_unitLowerToeplitzHessenberg hf0
    (PowerSeries.mul_inv_cancel f (by rw [hf0]; exact one_ne_zero)) n

end Wronski

end PowerSeries

/-! ### 6. Non-vacuity and sharpness witnesses -/

namespace Matrix

section Witnesses

open scoped PowerSeries

/-- **Strict separation witness (`IsLowerHessenberg`).** On `Fin 3` over `ℤ`,
`unitLowerToeplitzHessenberg (fun _ ↦ 1) 3` is lower Hessenberg, yet fails to be upper
Hessenberg, tridiagonal, or lower triangular. -/
theorem exists_isLowerHessenberg_not_upper_not_tridiagonal :
    ∃ A : Matrix (Fin 3) (Fin 3) ℤ,
      A.IsLowerHessenberg ∧ ¬A.IsUpperHessenberg ∧ ¬A.IsTridiagonal ∧ ¬A.IsLowerTriangular := by
  refine ⟨unitLowerToeplitzHessenberg (fun _ ↦ 1) 3,
    isLowerHessenberg_unitLowerToeplitzHessenberg _ 3,
    fun hup ↦ ?_, fun htri ↦ ?_, fun hlo ↦ ?_⟩
  · have h20 := isUpperHessenberg_fin_iff.mp hup 2 0 (by decide)
    simp at h20
  · have h20 := isTridiagonal_iff.mp htri 2 0 (Or.inr (by decide))
    simp at h20
  · have h01 := hlo (by decide : (0 : Fin 3) < 1)
    simp at h01

/-- **Active non-unit superdiagonal Cahill witness over `ℤ`.** With `h i j = i + 2 * j + 1` (so
superdiagonal `h l (l + 1) = 3 * l + 3` is non-unit) and `(u 0, u 1, u 2, u 3) = (1, 1, -2, 10)`,
`det_lowerHessenbergMatrix_eq_of_rec_one` gives `(lowerHessenbergMatrix h 3).det = 10`. -/
theorem lowerHessenbergMatrix_nonUnit_int_witness :
    let h : ℕ → ℕ → ℤ := fun i j ↦ (i : ℤ) + 2 * (j : ℤ) + 1
    let u : ℕ → ℤ := fun
      | 0 => 1
      | 1 => 1
      | 2 => -2
      | _ => 10
    (lowerHessenbergMatrix h 3).det = 10 ∧ (lowerHessenbergMatrix h 3).det = u 3 := by
  intro h u
  have hrec : ∀ j < 3,
      u (j + 1) =
        ∑ r ∈ Finset.range (j + 1),
          (-1 : ℤ) ^ (j - r) * h j r * (∏ l ∈ Finset.Ico r j, h l (l + 1)) * u r := by
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> decide
  have hdet := det_lowerHessenbergMatrix_eq_of_rec_one (n := 3) (h := h) (u := u) rfl hrec
  exact ⟨by simpa [u] using hdet, hdet⟩

/-- **Geometric-series Wronski witness over `ℤ`.** For `f = 1 - PowerSeries.X : ℤ⟦X⟧`
(reciprocal to `1 + X + X^2 + ⋯`), the `n × n` unit-superdiagonal lower Toeplitz--Hessenberg
determinant evaluates to `(-1) ^ n` for every `n : ℕ`. -/
theorem det_unitLowerToeplitzHessenberg_one_sub_X_eq (n : ℕ) :
    (unitLowerToeplitzHessenberg
        (fun k ↦ PowerSeries.coeff k (1 - PowerSeries.X : ℤ⟦X⟧)) n).det =
      (-1 : ℤ) ^ n := by
  let f : ℤ⟦X⟧ := 1 - PowerSeries.X
  let g : ℤ⟦X⟧ := PowerSeries.mk 1
  have hf0 : PowerSeries.constantCoeff f = 1 := by simp [f]
  have hfg : f * g = 1 := by
    ext k
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
    cases k with
    | zero => simp [g]
    | succ m =>
      have hxm : PowerSeries.coeff (m + 1) (PowerSeries.X * g) = PowerSeries.coeff m g := by
        simp
      simp [g, hxm]
  have hw := PowerSeries.coeff_eq_neg_one_pow_mul_det_unitLowerToeplitzHessenberg hf0 hfg n
  have hgn : PowerSeries.coeff n g = 1 := by simp [g]
  rw [hgn] at hw
  have hsq : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  calc
    (unitLowerToeplitzHessenberg (fun k ↦ PowerSeries.coeff k f) n).det
        = ((-1 : ℤ) ^ n * (-1 : ℤ) ^ n) *
            (unitLowerToeplitzHessenberg (fun k ↦ PowerSeries.coeff k f) n).det := by
          rw [hsq, one_mul]
    _ = (-1 : ℤ) ^ n * 1 := by rw [mul_assoc, ← hw]
    _ = (-1 : ℤ) ^ n := mul_one _

/-- **Fibonacci generating-function Wronski witness over `ℤ`.** For `f = 1 - X - X^2 : ℤ⟦X⟧`
and `g = mk (fun n ↦ (Nat.fib (n + 1) : ℤ))`, we have `f * g = 1`, `coeff 3 g = 3 = Nat.fib 4`,
and `(unitLowerToeplitzHessenberg (fun k ↦ PowerSeries.coeff k f) 3).det = -3`. -/
theorem unitLowerToeplitzHessenberg_fib_int_witness :
    let f : ℤ⟦X⟧ := 1 - PowerSeries.X - PowerSeries.X ^ 2
    let g : ℤ⟦X⟧ := PowerSeries.mk fun n ↦ (Nat.fib (n + 1) : ℤ)
    f * g = 1 ∧
      PowerSeries.coeff 3 g = 3 ∧
        (unitLowerToeplitzHessenberg (fun k ↦ PowerSeries.coeff k f) 3).det = -3 := by
  intro f g
  have hf0 : PowerSeries.constantCoeff f = 1 := by simp [f]
  have hfg : f * g = 1 := by
    ext k
    rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, PowerSeries.coeff_one]
    cases k with
    | zero => simp [g]
    | succ m =>
      have hx1 : PowerSeries.coeff (m + 1) (PowerSeries.X * g) = PowerSeries.coeff m g := by
        simp
      cases m with
      | zero => simp [g, hx1, PowerSeries.coeff_X_pow_mul']
      | succ r =>
        have hx2 : PowerSeries.coeff (r + 2) (PowerSeries.X ^ 2 * g) = PowerSeries.coeff r g := by
          simp
        rw [hx1, hx2]
        simp only [PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte, g]
        rw [show r + 1 + 1 + 1 = (r + 1) + 2 by rfl, Nat.fib_add_two]
        push_cast
        ring
  have hw := PowerSeries.coeff_eq_neg_one_pow_mul_det_unitLowerToeplitzHessenberg hf0 hfg 3
  have hg3 : PowerSeries.coeff 3 g = 3 := by
    simp [g, Nat.fib_add_two]
  refine ⟨hfg, hg3, ?_⟩
  rw [hg3] at hw
  norm_num at hw
  linarith

/-- **Sharpness of `constantCoeff f = 1` in Wronski's unit-superdiagonal formula.** Over `ℚ`,
for `f = PowerSeries.C 2 - PowerSeries.X`, `constantCoeff f = 2 ≠ 1`: the normalized
`unitLowerToeplitzHessenberg` formula evaluates to `1` at `n = 1`, whereas
`PowerSeries.coeff 1 f⁻¹ = 1 / 4`, matching `PowerSeries.coeff_inv_eq_det_lowerHessenbergMatrix`.
-/
theorem coeff_inv_constantCoeff_ne_one_witness :
    let f : ℚ⟦X⟧ := PowerSeries.C 2 - PowerSeries.X
    PowerSeries.coeff 1 f⁻¹ = (1 : ℚ) / 4 ∧
      PowerSeries.coeff 1 f⁻¹ ≠
        (-1 : ℚ) ^ 1 *
          (unitLowerToeplitzHessenberg (fun k ↦ PowerSeries.coeff k f) 1).det := by
  intro f
  have hf0 : PowerSeries.constantCoeff f = 2 := by simp [f]
  have hf_ne : PowerSeries.constantCoeff f ≠ 0 := by rw [hf0]; norm_num
  have hgen := PowerSeries.coeff_inv_eq_det_lowerHessenbergMatrix hf_ne 1
  rw [hf0] at hgen
  have hdet_gen :
      (lowerHessenbergMatrix
          (fun i j ↦ if j ≤ i then PowerSeries.coeff (i - j + 1) f else (2 : ℚ))
          1).det = -1 := by
    rw [det_lowerHessenbergMatrix_one]
    simp [f]
  have hval : PowerSeries.coeff 1 f⁻¹ = (1 : ℚ) / 4 := by
    rw [hgen, hdet_gen]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval, det_unitLowerToeplitzHessenberg_one]
  simp only [f, map_sub, PowerSeries.coeff_C, PowerSeries.coeff_X]
  norm_num

/-- **Active `ℝ` quotient-derivative witness for `iteratedDeriv_div_eq_det_quotientDerivMatrix`.**
For `g t = t ^ 2` and `h t = t + 1` at `v = 0` and order `k = 2`,
`iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2 / (t + 1)) 0 = 2`. -/
theorem quotientDerivMatrix_real_witness :
    let g : ℝ → ℝ := fun t ↦ t ^ 2
    let h : ℝ → ℝ := fun t ↦ t + 1
    (quotientDerivMatrix g h 0 2).det = 2 ∧
      iteratedDeriv 2 (fun t : ℝ ↦ g t / h t) 0 = 2 := by
  intro g h
  have hg : ContDiffAt ℝ 2 g 0 := by unfold g; fun_prop
  have hh : ContDiffAt ℝ 2 h 0 := by unfold h; fun_prop
  have hv : h 0 ≠ 0 := by simp [h]
  have hdiv := iteratedDeriv_div_eq_det_quotientDerivMatrix hg hh hv
  have hg0 : iteratedDeriv 0 g 0 = 0 := by simp [g]
  have hg1 : iteratedDeriv 1 g 0 = 0 := by simp [g]
  have hg2 : iteratedDeriv 2 g 0 = 2 := by simp [g]
  have hh0 : iteratedDeriv 0 h 0 = 1 := by simp [h]
  have hh1 : iteratedDeriv 1 h 0 = 1 := by
    change iteratedDeriv 1 (fun t : ℝ ↦ (fun z : ℝ ↦ z) (t + 1)) 0 = 1
    rw [iteratedDeriv_comp_add_const 1 (fun z : ℝ ↦ z) 1]
    simp [iteratedDeriv_fun_id]
  have hh2 : iteratedDeriv 2 h 0 = 0 := by
    change iteratedDeriv 2 (fun t : ℝ ↦ (fun z : ℝ ↦ z) (t + 1)) 0 = 0
    rw [iteratedDeriv_comp_add_const 2 (fun z : ℝ ↦ z) 1]
    simp [iteratedDeriv_fun_id]
  have hdet : (quotientDerivMatrix g h 0 2).det = 2 := by
    rw [det_fin_three]
    simp [quotientDerivMatrix_apply, hg0, hg1, hg2, hh0, hh1, hh2]
  refine ⟨hdet, ?_⟩
  rw [hdiv, hdet]
  simp [h]

end Witnesses

end Matrix
