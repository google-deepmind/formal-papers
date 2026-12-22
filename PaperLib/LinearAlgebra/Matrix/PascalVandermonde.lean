/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.LinearIndependent.GeneralPosition
public import PaperLib.LinearAlgebra.Matrix.PascalMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rectangular Vandermonde, Differentiation, and Generalized Upper Pascal Matrices

Theory of rectangular Vandermonde matrices `Matrix.vandermondeMat`, monomial polynomial
differentiation matrices `Matrix.polyDerivMatrix`, and generalized upper-triangular Pascal
affine-shift matrices `Matrix.genUpperPascal`, building on the moment-curve Vandermonde vector
`TauCeti.vandermondeVec`, Mathlib's `Matrix.vandermonde` / `Matrix.rectVandermonde`, and
`Matrix.upperPascal`.

## Main definitions

- `Matrix.vandermondeMat`: the `α × Fin K` rectangular Vandermonde evaluation matrix with
  `(i, j)`-entry `x i ^ (j : ℕ)`.
- `Matrix.polyDerivMatrix`: the `K × K` monomial polynomial differentiation matrix with
  `(i, j)`-entry `j` when `i + 1 = j` and `0` otherwise.
- `Matrix.genUpperPascal`: the `K × K` generalized upper-triangular Pascal matrix with
  `(i, j)`-entry `Nat.choose j i * t₀ ^ (j - i) * t₁ ^ i` for `i ≤ j` (Call–Velleman 1993).

## Main results

- `Matrix.vandermondeMat_def`, `Matrix.vandermondeMat_apply`, `Matrix.vandermondeMat_row`,
  `Matrix.vandermondeMat_eq_vandermonde`, `Matrix.vandermondeMat_eq_rectVandermonde`,
  `Matrix.vandermondeMat_submatrix_left`: evaluation, Mathlib/TauCeti bridges, and row reindexing
  for `Matrix.vandermondeMat`.
- `Matrix.mulVec_injective_vandermondeMat_iff_card_image`,
  `Matrix.mulVec_injective_vandermondeMat_of_injective`, `Matrix.rank_vandermondeMat_of_injective`:
  column-linear injectivity and full column rank `K` over any field.
- `Matrix.polyDerivMatrix_def`, `Matrix.polyDerivMatrix_apply`,
  `Matrix.vandermondeVec_vecMul_polyDerivMatrix`, `Matrix.vandermondeMat_mul_polyDerivMatrix`:
  evaluation and differentiation action of `Matrix.polyDerivMatrix`.
- `Matrix.genUpperPascal_def`, `Matrix.genUpperPascal_apply_of_le`,
  `Matrix.genUpperPascal_apply_of_gt`, `Matrix.genUpperPascal_diag`,
  `Matrix.genUpperPascal_zero_one`, `Matrix.genUpperPascal_one_one`,
  `Matrix.genUpperPascal_injective_of_two_le`, `Matrix.vandermondeVec_vecMul_genUpperPascal`,
  `Matrix.vandermondeMat_mul_genUpperPascal`, `Matrix.genUpperPascal_mul`,
  `Matrix.det_genUpperPascal`, `Matrix.genUpperPascal_inv_mul`, `Matrix.genUpperPascal_mul_inv`,
  `Matrix.isUnit_genUpperPascal_iff`, `Matrix.inv_genUpperPascal`: specializations, binomial
  action, affine semigroup composition law, determinant, and explicit field inverse formulas for
  `Matrix.genUpperPascal`.

## References

- G. S. Call and D. J. Velleman, *Pascal's Matrices*, The American Mathematical Monthly **100**
  (1993), no. 4, 372–376, `doi:10.1080/00029890.1993.11990415`.
- R. Brawer and M. Pirovino, *The linear algebra of the Pascal matrix*, Linear Algebra and its
  Applications (1992), `doi:10.1016/0024-3795(92)90038-c`.
- R. P. Stanley, *Enumerative Combinatorics*, Cambridge University Press, 1997,
  `doi:10.1017/cbo9780511805967`, ISBN 978-0-521-55309-4.
- G. H. Golub and C. F. Van Loan, *Matrix Computations*, Johns Hopkins University Press, 2012,
  `doi:10.56021/9781421407944`, ISBN 978-1-4214-0794-4.
* Alberto Natali, Geert Leus, *Blind Polynomial Regression*, arXiv:2210.11874 (2022) (source
  licensed under CC BY 4.0).

## Tags

vandermonde matrix, pascal matrix, differentiation matrix, binomial transform
-/

public section

open Polynomial

namespace Matrix

/-! ### 1. Rectangular Vandermonde matrices and column rank -/

section VandermondeMat

/-- The rectangular Vandermonde matrix over `R` associated to node family `x : α → R` and degree
bound `K : ℕ`, whose `(i, j)`-entry is `x i ^ (j : ℕ)`. -/
@[expose]
def vandermondeMat {α R : Type*} [Semiring R] (x : α → R) (K : ℕ) : Matrix α (Fin K) R :=
  Matrix.of fun (i : α) (j : Fin K) ↦ x i ^ (j : ℕ)

/-- Definitional equality for `Matrix.vandermondeMat`. -/
theorem vandermondeMat_def {α R : Type*} [Semiring R] (x : α → R) (K : ℕ) :
    vandermondeMat x K = Matrix.of fun (i : α) (j : Fin K) ↦ x i ^ (j : ℕ) :=
  rfl

/-- Entry formula for `Matrix.vandermondeMat`. -/
@[simp]
theorem vandermondeMat_apply {α R : Type*} [Semiring R] (x : α → R) (K : ℕ)
    (i : α) (j : Fin K) :
    vandermondeMat x K i j = x i ^ (j : ℕ) :=
  rfl

/-- Each row of `vandermondeMat x K` equals `TauCeti.vandermondeVec K (x i)`. -/
theorem vandermondeMat_row {α R : Type*} [Semiring R] (x : α → R) (K : ℕ) (i : α) :
    (vandermondeMat x K).row i = TauCeti.vandermondeVec K (x i) := by
  ext j
  simp [TauCeti.vandermondeVec_apply]

/-- Over a commutative ring, the square `Fin K × Fin K` rectangular Vandermonde matrix
coincides with Mathlib's `Matrix.vandermonde`. -/
theorem vandermondeMat_eq_vandermonde {R : Type*} [CommRing R] {K : ℕ} (x : Fin K → R) :
    vandermondeMat x K = vandermonde x :=
  rfl

/-- Over a commutative ring, `vandermondeMat x K` coincides with Mathlib's
`Matrix.rectVandermonde x 1 K`. -/
theorem vandermondeMat_eq_rectVandermonde {α R : Type*} [CommRing R] (x : α → R) (K : ℕ) :
    vandermondeMat x K = rectVandermonde x 1 K := by
  ext i j
  simp [rectVandermonde_apply]

/-- Reindexing the rows of `vandermondeMat x K` along `f : β → α` yields
`vandermondeMat (x ∘ f) K`. -/
theorem vandermondeMat_submatrix_left {α β R : Type*} [Semiring R]
    (x : α → R) (K : ℕ) (f : β → α) :
    (vandermondeMat x K).submatrix f id = vandermondeMat (x ∘ f) K :=
  rfl

private lemma vandermondeMat_mulVec_eq_eval {α R : Type*} [CommSemiring R]
    (x : α → R) (K : ℕ) (v : Fin K → R) (i : α) :
    ((vandermondeMat x K).mulVec v) i =
      (∑ j : Fin K, C (v j) * X ^ (j : ℕ)).eval (x i) := by
  rw [eval_finsetSum]
  simp only [Matrix.mulVec, dotProduct, vandermondeMat_apply, eval_mul, eval_C, eval_pow, eval_X,
    mul_comm]

private lemma coeff_sum_C_mul_X_pow {R : Type*} [Semiring R] {K : ℕ}
    (v : Fin K → R) (k : Fin K) :
    (∑ j : Fin K, C (v j) * X ^ (j : ℕ)).coeff (k : ℕ) = v k := by
  rw [finsetSum_coeff, Finset.sum_eq_single k]
  · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro j _ hj
    rw [coeff_C_mul_X_pow, ite_eq_right (Fin.val_injective.ne hj.symm)]
  · simp

private lemma eq_zero_of_forall_mem_isRoot {F : Type*} [Field F] {p : F[X]}
    {s : Finset F} (hdeg : p.natDegree < s.card) (hroot : ∀ z ∈ s, p.IsRoot z) : p = 0 := by
  by_contra hp0
  have hsub : s.val ⊆ p.roots := fun z hz ↦ (mem_roots hp0).mpr (hroot z hz)
  exact absurd (card_le_degree_of_subset_roots hsub) (not_le_of_gt hdeg)

/-- Over a field `F`, `mulVec` for `vandermondeMat x K` is injective if and only if `x`
takes at least `K` distinct values. -/
theorem mulVec_injective_vandermondeMat_iff_card_image {α F : Type*} [Field F]
    [Fintype α] [DecidableEq F] (x : α → F) (K : ℕ) :
    Function.Injective (vandermondeMat x K).mulVec ↔ K ≤ (Finset.univ.image x).card := by
  constructor
  · -- Step 1: Forward direction via the vanishing polynomial on `Finset.univ.image x`.
    intro hinj
    by_contra hcard
    have hlt : (Finset.univ.image x).card < K := Nat.lt_of_not_le hcard
    let p : F[X] := ∏ z ∈ Finset.univ.image x, (X - C z)
    have hp0 : p ≠ 0 := (monic_prod_of_monic _ _ fun z _ ↦ monic_X_sub_C z).ne_zero
    have hpdeg_le : p.natDegree ≤ (Finset.univ.image x).card := by
      refine (natDegree_prod_le (Finset.univ.image x) (fun z ↦ X - C z)).trans ?_
      simp
    have hpdeg : p.natDegree < K := lt_of_le_of_lt hpdeg_le hlt
    let v : Fin K → F := fun j ↦ p.coeff (j : ℕ)
    have hpeq : p = ∑ j : Fin K, C (v j) * X ^ (j : ℕ) := by
      rw [as_sum_range' p K hpdeg, Fin.sum_univ_eq_sum_range (fun j ↦ C (p.coeff j) * X ^ j) K]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [C_mul_X_pow_eq_monomial]
    have hmul : (vandermondeMat x K).mulVec v = 0 := by
      ext i
      rw [vandermondeMat_mulVec_eq_eval, ← hpeq, Pi.zero_apply, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_image_of_mem x (Finset.mem_univ i)) (by simp)
    have hv0 : v = 0 := hinj (hmul.trans (vandermondeMat x K).mulVec_zero.symm)
    have hpzero : p = 0 := by
      rw [hpeq]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [v, hv0]
    exact hp0 hpzero
  · -- Step 2: Converse direction via root-counting for degree `< K` kernel polynomials.
    intro hK v₁ v₂ hv
    rw [← sub_eq_zero]
    set v := v₁ - v₂
    have hv_mul : (vandermondeMat x K).mulVec v = 0 := by
      rw [Matrix.mulVec_sub, hv, sub_self]
    rcases eq_or_ne K 0 with rfl | hK0
    · exact Subsingleton.elim v 0
    · let p : F[X] := ∑ j : Fin K, C (v j) * X ^ (j : ℕ)
      have hpdeg_le : p.natDegree ≤ K - 1 :=
        natDegree_sum_le_of_forall_le _ _ fun j _ ↦
          (natDegree_C_mul_X_pow_le (v j) (j : ℕ)).trans (Nat.le_sub_one_of_lt j.isLt)
      have hpdeg : p.natDegree < (Finset.univ.image x).card := by omega
      have hroot : ∀ z ∈ Finset.univ.image x, p.IsRoot z := by
        intro z hz
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
        rw [IsRoot, ← vandermondeMat_mulVec_eq_eval, hv_mul, Pi.zero_apply]
      have hp0 : p = 0 := eq_zero_of_forall_mem_isRoot hpdeg hroot
      ext k
      have hp_coeff : p.coeff (k : ℕ) = 0 := by rw [hp0, coeff_zero]
      rwa [coeff_sum_C_mul_X_pow] at hp_coeff

/-- Over a field `F`, `mulVec` for `vandermondeMat x K` is injective whenever `x` is injective
and `K ≤ Fintype.card α`. -/
theorem mulVec_injective_vandermondeMat_of_injective {α F : Type*} [Field F] [Fintype α]
    {x : α → F} {K : ℕ} (hx : Function.Injective x) (hK : K ≤ Fintype.card α) :
    Function.Injective (vandermondeMat x K).mulVec := by
  classical
  rw [mulVec_injective_vandermondeMat_iff_card_image,
    Finset.card_image_of_injective Finset.univ hx, Finset.card_univ]
  exact hK

/-- Over a field `F`, `vandermondeMat x K` has full column rank `K` whenever `x` is injective
and `K ≤ Fintype.card α`. -/
theorem rank_vandermondeMat_of_injective {α F : Type*} [Field F] [Fintype α]
    {x : α → F} {K : ℕ} (hx : Function.Injective x) (hK : K ≤ Fintype.card α) :
    (vandermondeMat x K).rank = K := by
  have hinj : Function.Injective (vandermondeMat x K).mulVecLin :=
    mulVec_injective_vandermondeMat_of_injective hx hK
  rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

end VandermondeMat

/-! ### 2. Polynomial differentiation matrices -/

section PolyDerivMatrix

/-- The `K × K` monomial polynomial differentiation matrix over `R`, with `(i, j)`-entry `j`
when `i + 1 = j` and `0` otherwise. -/
@[expose]
def polyDerivMatrix (R : Type*) [Semiring R] (K : ℕ) : Matrix (Fin K) (Fin K) R :=
  Matrix.of fun i j : Fin K ↦ if (i : ℕ) + 1 = (j : ℕ) then ((j : ℕ) : R) else 0

/-- Definitional equality for `Matrix.polyDerivMatrix`. -/
theorem polyDerivMatrix_def (R : Type*) [Semiring R] (K : ℕ) :
    polyDerivMatrix R K =
      Matrix.of fun i j : Fin K ↦ if (i : ℕ) + 1 = (j : ℕ) then ((j : ℕ) : R) else 0 :=
  rfl

/-- Entry formula for `Matrix.polyDerivMatrix`. -/
@[simp]
theorem polyDerivMatrix_apply (R : Type*) [Semiring R] (K : ℕ) (i j : Fin K) :
    polyDerivMatrix R K i j = if (i : ℕ) + 1 = (j : ℕ) then ((j : ℕ) : R) else 0 :=
  rfl

/-- Right-multiplying `TauCeti.vandermondeVec K x` by `polyDerivMatrix R K` produces the
derivative evaluation vector `j ↦ j * x ^ (j - 1)`. -/
theorem vandermondeVec_vecMul_polyDerivMatrix {R : Type*} [Semiring R] (x : R) (K : ℕ) :
    TauCeti.vandermondeVec K x ᵥ* polyDerivMatrix R K =
      fun j : Fin K ↦ ((j : ℕ) : R) * x ^ ((j : ℕ) - 1) := by
  ext j
  simp only [Matrix.vecMul, dotProduct, TauCeti.vandermondeVec_apply, polyDerivMatrix_apply]
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
  · simp [hj]
  · have hij : (j : ℕ) - 1 < K := Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt
    let i₀ : Fin K := ⟨(j : ℕ) - 1, hij⟩
    rw [Finset.sum_eq_single i₀]
    · have hsucc : (i₀ : ℕ) + 1 = (j : ℕ) := Nat.sub_add_cancel hj
      rw [ite_eq_left hsucc]
      exact (Nat.cast_commute (j : ℕ) (x ^ ((j : ℕ) - 1))).symm
    · intro i _ hi
      have hne : (i : ℕ) + 1 ≠ (j : ℕ) :=
        fun heq ↦ hi (Fin.ext (Nat.eq_sub_of_add_eq heq))
      rw [ite_eq_right hne, mul_zero]
    · simp

/-- Right-multiplying `vandermondeMat x K` by `polyDerivMatrix R K` differentiates each row
entrywise with respect to the node variable. -/
theorem vandermondeMat_mul_polyDerivMatrix {α R : Type*} [Semiring R] (x : α → R) (K : ℕ) :
    vandermondeMat x K * polyDerivMatrix R K =
      Matrix.of fun i (j : Fin K) ↦ ((j : ℕ) : R) * x i ^ ((j : ℕ) - 1) := by
  ext i j
  have hrow := congrFun (vandermondeVec_vecMul_polyDerivMatrix (x i) K) j
  simpa only [Matrix.mul_apply, vandermondeMat_apply, Matrix.vecMul, dotProduct,
    TauCeti.vandermondeVec_apply, Matrix.of_apply] using hrow

end PolyDerivMatrix

/-! ### 3. Generalized upper-triangular Pascal matrices -/

section GenUpperPascal

/-- The `K × K` generalized upper-triangular Pascal matrix over a commutative semiring `R` with
affine parameters `t₀, t₁ : R`, whose `(i, j)`-entry is `Nat.choose j i * t₀ ^ (j - i) * t₁ ^ i`
for `i ≤ j` and `0` otherwise. -/
@[expose]
def genUpperPascal {R : Type*} [CommSemiring R] (K : ℕ) (t₀ t₁ : R) :
    Matrix (Fin K) (Fin K) R :=
  Matrix.of fun i j : Fin K ↦
    if (i : ℕ) ≤ (j : ℕ) then
      (Nat.choose j i : R) * t₀ ^ ((j : ℕ) - i) * t₁ ^ (i : ℕ)
    else 0

/-- Definitional equality for `Matrix.genUpperPascal`. -/
theorem genUpperPascal_def {R : Type*} [CommSemiring R] (K : ℕ) (t₀ t₁ : R) :
    genUpperPascal K t₀ t₁ =
      Matrix.of fun i j : Fin K ↦
        if (i : ℕ) ≤ (j : ℕ) then
          (Nat.choose j i : R) * t₀ ^ ((j : ℕ) - i) * t₁ ^ (i : ℕ)
        else 0 :=
  rfl

private lemma genUpperPascal_apply {R : Type*} [CommSemiring R] (K : ℕ) (t₀ t₁ : R)
    (i j : Fin K) :
    genUpperPascal K t₀ t₁ i j =
      if (i : ℕ) ≤ (j : ℕ) then
        (Nat.choose j i : R) * t₀ ^ ((j : ℕ) - i) * t₁ ^ (i : ℕ)
      else 0 :=
  rfl

/-- Entry formula for `Matrix.genUpperPascal` on and above the main diagonal (`i ≤ j`). -/
theorem genUpperPascal_apply_of_le {R : Type*} [CommSemiring R] {K : ℕ} (t₀ t₁ : R)
    {i j : Fin K} (hij : (i : ℕ) ≤ (j : ℕ)) :
    genUpperPascal K t₀ t₁ i j = (Nat.choose j i : R) * t₀ ^ ((j : ℕ) - i) * t₁ ^ (i : ℕ) := by
  rw [genUpperPascal_apply, ite_eq_left hij]

/-- Entry formula for `Matrix.genUpperPascal` strictly below the main diagonal (`j < i`). -/
theorem genUpperPascal_apply_of_gt {R : Type*} [CommSemiring R] {K : ℕ} (t₀ t₁ : R)
    {i j : Fin K} (hij : (j : ℕ) < (i : ℕ)) :
    genUpperPascal K t₀ t₁ i j = 0 := by
  rw [genUpperPascal_apply, ite_eq_right (Nat.not_le.mpr hij)]

/-- The `i`-th diagonal entry of `genUpperPascal K t₀ t₁` is `t₁ ^ (i : ℕ)`. -/
@[simp]
theorem genUpperPascal_diag {R : Type*} [CommSemiring R] (K : ℕ) (t₀ t₁ : R) (i : Fin K) :
    genUpperPascal K t₀ t₁ i i = t₁ ^ (i : ℕ) := by
  simp [genUpperPascal_apply_of_le t₀ t₁ le_rfl]

/-- For parameters `t₀ = 0` and `t₁ = 1`, `genUpperPascal K 0 1` is the identity matrix. -/
@[simp]
theorem genUpperPascal_zero_one {R : Type*} [CommSemiring R] (K : ℕ) :
    genUpperPascal K (0 : R) 1 = 1 := by
  ext i j
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hij
  · have hne : i ≠ j := fun h ↦ hij.ne (congr_arg Fin.val h)
    have hsub : (j : ℕ) - i ≠ 0 := Nat.sub_ne_zero_iff_lt.mpr hij
    simp [genUpperPascal_apply_of_le (0 : R) 1 hij.le, Matrix.one_apply_ne hne, zero_pow hsub]
  · obtain rfl : i = j := Fin.ext hij
    simp
  · have hne : i ≠ j := fun h ↦ hij.ne' (congr_arg Fin.val h)
    simp [genUpperPascal_apply_of_gt (0 : R) 1 hij, Matrix.one_apply_ne hne]

/-- For parameters `t₀ = 1` and `t₁ = 1`, `genUpperPascal K 1 1` coincides with
`Matrix.upperPascal K R`. -/
@[simp]
theorem genUpperPascal_one_one {R : Type*} [CommSemiring R] (K : ℕ) :
    genUpperPascal K (1 : R) 1 = upperPascal K R := by
  ext i j
  by_cases hij : (i : ℕ) ≤ (j : ℕ)
  · simp [genUpperPascal_apply_of_le (1 : R) 1 hij, upperPascal_apply]
  · have hlt : (j : ℕ) < (i : ℕ) := Nat.lt_of_not_ge hij
    simp [genUpperPascal_apply_of_gt (1 : R) 1 hlt, upperPascal_apply, Nat.choose_eq_zero_of_lt hlt]

/-- For `2 ≤ K`, the map `(t₀, t₁) ↦ genUpperPascal K t₀ t₁` is injective. -/
theorem genUpperPascal_injective_of_two_le {R : Type*} [CommSemiring R] {K : ℕ} (hK : 2 ≤ K)
    {t₀ t₁ s₀ s₁ : R} (h : genUpperPascal K t₀ t₁ = genUpperPascal K s₀ s₁) :
    t₀ = s₀ ∧ t₁ = s₁ := by
  let i₀ : Fin K := ⟨0, by omega⟩
  let i₁ : Fin K := ⟨1, by omega⟩
  have h01 := congr_arg (fun M ↦ M i₀ i₁) h
  have h11 := congr_arg (fun M ↦ M i₁ i₁) h
  have hle : (i₀ : ℕ) ≤ (i₁ : ℕ) := Nat.zero_le 1
  rw [genUpperPascal_apply_of_le t₀ t₁ hle, genUpperPascal_apply_of_le s₀ s₁ hle] at h01
  simp only [i₀, i₁, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_one,
    pow_zero, mul_one] at h01
  simp only [genUpperPascal_diag, i₁, pow_one] at h11
  exact ⟨h01, h11⟩

/-- Right-multiplying `TauCeti.vandermondeVec K x` by `genUpperPascal K t₀ t₁` produces the
Vandermonde row vector at the affinely transformed node `t₀ + t₁ * x`. -/
theorem vandermondeVec_vecMul_genUpperPascal {R : Type*} [CommSemiring R]
    (x : R) (K : ℕ) (t₀ t₁ : R) :
    TauCeti.vandermondeVec K x ᵥ* genUpperPascal K t₀ t₁ =
      TauCeti.vandermondeVec K (t₀ + t₁ * x) := by
  ext j
  rw [TauCeti.vandermondeVec_apply, Matrix.vecMul, dotProduct]
  have hsum : (∑ i : Fin K, TauCeti.vandermondeVec K x i * genUpperPascal K t₀ t₁ i j) =
      ∑ i ∈ Finset.range K,
        if hi : i < K then x ^ i * genUpperPascal K t₀ t₁ ⟨i, hi⟩ j else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [TauCeti.vandermondeVec_apply]
  rw [hsum]
  have hsub : Finset.range ((j : ℕ) + 1) ⊆ Finset.range K :=
    Finset.range_mono (Nat.succ_le_of_lt j.isLt)
  rw [← Finset.sum_subset hsub]
  · rw [add_comm t₀ (t₁ * x), add_pow]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≤ (j : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hiK : i < K := lt_of_le_of_lt hij j.isLt
    have hle : ((⟨i, hiK⟩ : Fin K) : ℕ) ≤ (j : ℕ) := hij
    rw [dite_eq_left hiK, genUpperPascal_apply_of_le t₀ t₁ hle]
    simp only [mul_pow]
    ring
  · intro i hiK hi
    have hiK' : i < K := Finset.mem_range.mp hiK
    have hij : (j : ℕ) < i :=
      Nat.not_le.mp fun h ↦ hi (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    rw [dite_eq_left hiK', genUpperPascal_apply_of_gt t₀ t₁ hij, mul_zero]

/-- Right-multiplying `vandermondeMat x K` by `genUpperPascal K t₀ t₁` transforms the node family
by the affine map `x i ↦ t₀ + t₁ * x i`. -/
theorem vandermondeMat_mul_genUpperPascal {α R : Type*} [CommSemiring R]
    (x : α → R) (K : ℕ) (t₀ t₁ : R) :
    vandermondeMat x K * genUpperPascal K t₀ t₁ = vandermondeMat (fun i ↦ t₀ + t₁ * x i) K := by
  ext i j
  have hrow := congrFun (vandermondeVec_vecMul_genUpperPascal (x i) K t₀ t₁) j
  simpa only [Matrix.mul_apply, vandermondeMat_apply, Matrix.vecMul, dotProduct,
    TauCeti.vandermondeVec_apply] using hrow

private lemma genUpperPascal_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (K : ℕ) (t₀ t₁ : R) :
    (genUpperPascal K t₀ t₁).map φ = genUpperPascal K (φ t₀) (φ t₁) := by
  ext i j
  simp only [Matrix.map_apply, genUpperPascal_apply]
  split_ifs <;> simp

private lemma coeff_vandermondeVec_X_vecMul_map_C {R : Type*} [CommSemiring R] {K : ℕ}
    (M : Matrix (Fin K) (Fin K) R) (i j : Fin K) :
    ((TauCeti.vandermondeVec K (X : R[X]) ᵥ* M.map C) j).coeff (i : ℕ) = M i j := by
  rw [Matrix.vecMul, dotProduct]
  have hsum : (∑ k : Fin K, TauCeti.vandermondeVec K (X : R[X]) k * (M.map C) k j) =
      ∑ k : Fin K, C (M k j) * X ^ (k : ℕ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [TauCeti.vandermondeVec_apply, Matrix.map_apply, mul_comm]
  rw [hsum, coeff_sum_C_mul_X_pow (fun k ↦ M k j) i]

/-- Composition law for generalized upper-triangular Pascal matrices, corresponding to composition
of affine node maps `x ↦ s₀ + s₁ * (t₀ + t₁ * x)`. -/
theorem genUpperPascal_mul {R : Type*} [CommSemiring R] (K : ℕ) (t₀ t₁ s₀ s₁ : R) :
    genUpperPascal K t₀ t₁ * genUpperPascal K s₀ s₁ =
      genUpperPascal K (s₀ + s₁ * t₀) (s₁ * t₁) := by
  -- Step 1: Compare right actions on the formal polynomial Vandermonde vector over `R[X]`.
  have hvec : TauCeti.vandermondeVec K (X : R[X]) ᵥ*
        (genUpperPascal K t₀ t₁ * genUpperPascal K s₀ s₁).map C =
      TauCeti.vandermondeVec K (X : R[X]) ᵥ*
        (genUpperPascal K (s₀ + s₁ * t₀) (s₁ * t₁)).map C := by
    change TauCeti.vandermondeVec K (X : R[X]) ᵥ*
        C.mapMatrix (genUpperPascal K t₀ t₁ * genUpperPascal K s₀ s₁) =
      TauCeti.vandermondeVec K (X : R[X]) ᵥ*
        C.mapMatrix (genUpperPascal K (s₀ + s₁ * t₀) (s₁ * t₁))
    rw [map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      genUpperPascal_map, genUpperPascal_map, genUpperPascal_map, ← Matrix.vecMul_vecMul,
      vandermondeVec_vecMul_genUpperPascal, vandermondeVec_vecMul_genUpperPascal,
      vandermondeVec_vecMul_genUpperPascal]
    have hpoly : (C s₀ + C s₁ * (C t₀ + C t₁ * (X : R[X]))) =
        C (s₀ + s₁ * t₀) + C (s₁ * t₁) * X := by
      simp only [map_add, map_mul]
      ring
    rw [hpoly]
  -- Step 2: Recover each `(i, j)`-entry as the `X^i` coefficient in column `j`.
  ext i j
  rw [← coeff_vandermondeVec_X_vecMul_map_C
      (genUpperPascal K t₀ t₁ * genUpperPascal K s₀ s₁) i j,
    ← coeff_vandermondeVec_X_vecMul_map_C
      (genUpperPascal K (s₀ + s₁ * t₀) (s₁ * t₁)) i j, hvec]

/-- Over a commutative ring, the determinant of `genUpperPascal K t₀ t₁` is the product of its
diagonal entries `∏ i : Fin K, t₁ ^ (i : ℕ)`. -/
theorem det_genUpperPascal {R : Type*} [CommRing R] (K : ℕ) (t₀ t₁ : R) :
    (genUpperPascal K t₀ t₁).det = ∏ i : Fin K, t₁ ^ (i : ℕ) := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp
  · intro i j hij
    exact genUpperPascal_apply_of_gt t₀ t₁ hij

section FieldInverse

variable {F : Type*} [Field F]

/-- Left inverse identity for `genUpperPascal K t₀ t₁` over a field when `t₁ ≠ 0`. -/
theorem genUpperPascal_inv_mul (K : ℕ) {t₀ t₁ : F} (ht₁ : t₁ ≠ 0) :
    genUpperPascal K (-t₀ / t₁) t₁⁻¹ * genUpperPascal K t₀ t₁ = 1 := by
  rw [genUpperPascal_mul]
  have h0 : t₀ + t₁ * (-t₀ / t₁) = 0 := by
    rw [mul_div_cancel₀ _ ht₁, add_neg_cancel]
  rw [h0, mul_inv_cancel₀ ht₁, genUpperPascal_zero_one]

/-- Right inverse identity for `genUpperPascal K t₀ t₁` over a field when `t₁ ≠ 0`. -/
theorem genUpperPascal_mul_inv (K : ℕ) {t₀ t₁ : F} (ht₁ : t₁ ≠ 0) :
    genUpperPascal K t₀ t₁ * genUpperPascal K (-t₀ / t₁) t₁⁻¹ = 1 := by
  rw [genUpperPascal_mul]
  have h0 : -t₀ / t₁ + t₁⁻¹ * t₀ = 0 := by
    rw [div_eq_mul_inv, neg_mul, mul_comm t₁⁻¹ t₀, neg_add_cancel]
  rw [h0, inv_mul_cancel₀ ht₁, genUpperPascal_zero_one]

/-- Over a field `F`, `genUpperPascal K t₀ t₁` is invertible if and only if `K ≤ 1` or `t₁ ≠ 0`. -/
theorem isUnit_genUpperPascal_iff (K : ℕ) (t₀ t₁ : F) :
    IsUnit (genUpperPascal K t₀ t₁) ↔ K ≤ 1 ∨ t₁ ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_genUpperPascal,
    Finset.prod_ne_zero_iff]
  constructor
  · intro h
    by_cases hK : K ≤ 1
    · exact .inl hK
    · refine .inr ?_
      have h1 : 1 < K := Nat.lt_of_not_le hK
      simpa using h ⟨1, h1⟩ (Finset.mem_univ _)
  · rintro (hK | ht₁) i _
    · have hi0 : (i : ℕ) = 0 := by omega
      simp [hi0]
    · exact pow_ne_zero _ ht₁

/-- Closed-form matrix inverse of `genUpperPascal K t₀ t₁` over a field when `t₁ ≠ 0`. -/
theorem inv_genUpperPascal (K : ℕ) {t₀ t₁ : F} (ht₁ : t₁ ≠ 0) :
    (genUpperPascal K t₀ t₁)⁻¹ = genUpperPascal K (-t₀ / t₁) t₁⁻¹ :=
  Matrix.inv_eq_right_inv (genUpperPascal_mul_inv K ht₁)

end FieldInverse

end GenUpperPascal

end Matrix
