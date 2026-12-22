/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Spectral Theory, Ingleton Rank Formula, and Polynomial Criteria for Circulant Matrices

This module develops the row-circulant matrix API, the circulant representer polynomial,
Ingleton's rank formula over an arbitrary field, the Vandermonde eigenvector and determinant
product formulas over integral domains with primitive roots of unity, and general field
corollaries (complement rank invariance, characteristic-`p` prime-power singularity, and the
cyclotomic irreducible-factor singularity criterion).

## Main declarations

1. **Row-circulant matrices and representer polynomials**:
   - `Matrix.rowCirculant`: the `n × n` circulant matrix with first row `a : Fin n → R`,
     defined as `(Matrix.circulant a)ᵀ` so that `(rowCirculant a) i j = a (j - i)`.
   - `Matrix.circulantPoly`: the representer polynomial `∑ j : Fin n, C (a j) * X ^ (j : ℕ)`.
2. **Ingleton's rank formula and polynomial gcd singularity criteria**:
   - `Matrix.rank_rowCirculant_eq_sub_natDegree_gcd` and
     `Matrix.rank_circulant_eq_sub_natDegree_gcd`: over any field `K` and `[NeZero n]`,
     `(rowCirculant a).rank = n - (EuclideanDomain.gcd (circulantPoly a) (X ^ n - 1)).natDegree`.
   - `Matrix.isUnit_rowCirculant_iff_isCoprime`,
     `Matrix.isUnit_rowCirculant_iff_normalize_gcd_eq_one`,
     `Matrix.det_rowCirculant_eq_zero_iff_not_isCoprime`,
     `Matrix.det_rowCirculant_eq_zero_iff_normalize_gcd_ne_one`.
3. **Eigenvectors and determinant product formulas**:
   - `Matrix.rowCirculant_mulVec_pow`: eigenvector formula for `r ^ n = 1` on
     `fun k ↦ r ^ (k : ℕ)`.
   - `Matrix.det_rowCirculant_eq_prod_eval`: determinant product formula over an integral domain
     with a primitive `n`-th root of unity.
   - `Matrix.algebraMap_det_rowCirculant_eq_prod_aeval`,
     `Matrix.det_rowCirculant_eq_zero_iff_exists_aeval_pow_eq_zero`,
     `Matrix.det_rowCirculant_eq_zero_iff_exists_isPrimitiveRoot`,
     `Matrix.det_rowCirculant_eq_zero_iff_exists_isPrimitiveRoot_algebraicClosure`.
4. **General field corollaries and concrete witnesses**:
   - `Matrix.rank_rowCirculant_eq_rank_allOnes_sub`: complement rank invariance when `X - 1`
     divides neither `circulantPoly a` nor `circulantPoly (fun j ↦ 1 - a j)` (and sum form
     `Matrix.rank_rowCirculant_eq_rank_allOnes_sub_of_sum_ne_zero`).
   - `Matrix.det_rowCirculant_eq_zero_iff_sum_eq_zero_of_charP_prime_pow` and
     `Matrix.isUnit_rowCirculant_iff_sum_ne_zero_of_charP_prime_pow`: prime-power size in
     characteristic `p`.
   - `Matrix.det_rowCirculant_eq_zero_iff_exists_irreducible_dvd_cyclotomic`: cyclotomic
     irreducible-factor singularity criterion.
   - Non-vacuity and sharpness witnesses over `ℚ` and `ZMod 3`.

## References

* Ahmed Drissi, Ahmed Asimi, *A New Approach to Decoding of Rational Irreducible Goppa code*,
  arXiv:1305.1022 (2013) (source licensed under CC BY 3.0).
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace Matrix

/-! ### Row-circulant matrices and basic algebraic API -/

section RowCirculantBasic

/-- The `n × n` row-circulant matrix with first row `a : Fin n → R`, defined as
`(Matrix.circulant a)ᵀ` so that its `(i, j)`-entry is `a (j - i)`. -/
def rowCirculant {R : Type*} {n : ℕ} (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  (Matrix.circulant a)ᵀ

theorem rowCirculant_def {R : Type*} {n : ℕ} (a : Fin n → R) :
    rowCirculant a = (Matrix.circulant a)ᵀ := rfl

@[simp, grind =]
theorem rowCirculant_apply {R : Type*} {n : ℕ} (a : Fin n → R) (i j : Fin n) :
    rowCirculant a i j = a (j - i) := rfl

@[grind =]
theorem rowCirculant_row_zero {R : Type*} {n : ℕ} [NeZero n] (a : Fin n → R) (j : Fin n) :
    rowCirculant a 0 j = a j := by simp [rowCirculant_apply]

@[simp, grind =]
theorem transpose_rowCirculant {R : Type*} {n : ℕ} (a : Fin n → R) :
    (rowCirculant a)ᵀ = Matrix.circulant a :=
  transpose_transpose _

theorem rowCirculant_eq_circulant_neg {R : Type*} {n : ℕ} (a : Fin n → R) :
    rowCirculant a = Matrix.circulant (fun k ↦ a (-k)) :=
  Matrix.Fin.transpose_circulant a

theorem rowCirculant_injective {R : Type*} {n : ℕ} :
    Function.Injective (rowCirculant : (Fin n → R) → Matrix (Fin n) (Fin n) R) :=
  fun _ _ h ↦ Matrix.Fin.circulant_injective n (transpose_injective h)

@[simp]
theorem rowCirculant_inj {R : Type*} {n : ℕ} {a b : Fin n → R} :
    rowCirculant a = rowCirculant b ↔ a = b :=
  rowCirculant_injective.eq_iff

@[simp, grind =]
theorem det_rowCirculant {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) :
    (rowCirculant a).det = (Matrix.circulant a).det :=
  det_transpose _

@[simp, grind =]
theorem rank_rowCirculant {K : Type*} [Field K] {n : ℕ} (a : Fin n → K) :
    (rowCirculant a).rank = (Matrix.circulant a).rank :=
  rank_transpose _

theorem isUnit_rowCirculant_iff {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) :
    IsUnit (rowCirculant a) ↔ IsUnit (Matrix.circulant a) := by
  rw [isUnit_iff_isUnit_det, det_rowCirculant, ← isUnit_iff_isUnit_det]

theorem rowCirculant_add {R : Type*} [Add R] {n : ℕ} (a b : Fin n → R) :
    rowCirculant (a + b) = rowCirculant a + rowCirculant b := ext fun _ _ ↦ rfl

theorem rowCirculant_sub {R : Type*} [Sub R] {n : ℕ} (a b : Fin n → R) :
    rowCirculant (a - b) = rowCirculant a - rowCirculant b := ext fun _ _ ↦ rfl

theorem rowCirculant_neg {R : Type*} [Neg R] {n : ℕ} (a : Fin n → R) :
    rowCirculant (-a) = -rowCirculant a := ext fun _ _ ↦ rfl

@[simp, grind =]
theorem rowCirculant_zero {R : Type*} [Zero R] {n : ℕ} :
    rowCirculant (0 : Fin n → R) = 0 := ext fun _ _ ↦ rfl

theorem rowCirculant_smul {S R : Type*} [SMul S R] {n : ℕ} (c : S) (a : Fin n → R) :
    rowCirculant (c • a) = c • rowCirculant a := ext fun _ _ ↦ rfl

@[simp, grind =]
theorem rowCirculant_single_one {R : Type*} [Zero R] [One R] {n : ℕ} [NeZero n] :
    rowCirculant (Pi.single 0 (1 : R) : Fin n → R) = (1 : Matrix (Fin n) (Fin n) R) := by
  ext i j; simp [Matrix.one_apply, Pi.single_apply, sub_eq_zero, eq_comm]

@[simp, grind =]
theorem rowCirculant_const_one {R : Type*} [One R] {n : ℕ} :
    rowCirculant (fun _ : Fin n ↦ (1 : R)) = Matrix.of (fun _ _ ↦ (1 : R)) :=
  ext fun _ _ ↦ rfl

theorem map_rowCirculant {R S : Type*} {n : ℕ} (a : Fin n → R) (f : R → S) :
    (rowCirculant a).map f = rowCirculant (fun k ↦ f (a k)) := ext fun _ _ ↦ rfl

/-- Multiplication of row-circulant matrices commutes over any commutative semiring. -/
theorem rowCirculant_mul_comm {R : Type*} [CommMagma R] [AddCommMonoid R] {n : ℕ}
    (a b : Fin n → R) :
    rowCirculant a * rowCirculant b = rowCirculant b * rowCirculant a := by
  rw [rowCirculant_eq_circulant_neg, rowCirculant_eq_circulant_neg]
  exact Matrix.Fin.circulant_mul_comm _ _

end RowCirculantBasic

/-! ### Circulant representer polynomial -/

section CirculantPoly

/-- The representer polynomial `∑ j : Fin n, C (a j) * X ^ (j : ℕ)` associated to a vector
`a : Fin n → R` over a semiring `R`. -/
noncomputable def circulantPoly {R : Type*} [Semiring R] {n : ℕ} (a : Fin n → R) : R[X] :=
  ∑ j : Fin n, Polynomial.C (a j) * Polynomial.X ^ (j : ℕ)

theorem circulantPoly_def {R : Type*} [Semiring R] {n : ℕ} (a : Fin n → R) :
    circulantPoly a = ∑ j : Fin n, Polynomial.C (a j) * Polynomial.X ^ (j : ℕ) := rfl

@[simp, grind =]
theorem coeff_circulantPoly {R : Type*} [Semiring R] {n : ℕ} (a : Fin n → R) (k : ℕ) :
    (circulantPoly a).coeff k = if h : k < n then a ⟨k, h⟩ else 0 := by
  rw [circulantPoly_def, Polynomial.finsetSum_coeff]
  by_cases h : k < n
  · rw [dite_eq_left h, Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro j _ hj; simp [show k ≠ (j : ℕ) from fun heq ↦ hj (Fin.ext heq.symm)]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  · rw [dite_eq_right h]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [show k ≠ (j : ℕ) by omega]

/-- The natural degree of `circulantPoly a` is strictly less than `n` whenever `0 < n`. -/
theorem natDegree_circulantPoly_lt {R : Type*} [Semiring R] {n : ℕ} (hn : 0 < n)
    (a : Fin n → R) :
    (circulantPoly a).natDegree < n := by
  by_cases h0 : circulantPoly a = 0
  · simpa [h0] using hn
  · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
      ((Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun m hm ↦ by
        rw [coeff_circulantPoly, dite_eq_right (not_lt.mpr hm)])

@[simp, grind =]
theorem eval_circulantPoly {R : Type*} [Semiring R] {n : ℕ} (a : Fin n → R) (x : R) :
    (circulantPoly a).eval x = ∑ j : Fin n, a j * x ^ (j : ℕ) := by
  rw [circulantPoly_def, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

@[simp, grind =]
theorem aeval_circulantPoly {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {n : ℕ} (a : Fin n → R) (x : S) :
    Polynomial.aeval x (circulantPoly a) = ∑ j : Fin n, algebraMap R S (a j) * x ^ (j : ℕ) := by
  rw [circulantPoly_def, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

theorem map_circulantPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    {n : ℕ} (a : Fin n → R) :
    (circulantPoly a).map f = circulantPoly (fun j ↦ f (a j)) := by
  ext k; rw [Polynomial.coeff_map, coeff_circulantPoly, coeff_circulantPoly]; split_ifs <;> simp

@[simp, grind =]
theorem circulantPoly_zero {R : Type*} [Semiring R] {n : ℕ} :
    circulantPoly (0 : Fin n → R) = 0 := by ext k; simp

theorem circulantPoly_add {R : Type*} [Semiring R] {n : ℕ} (a b : Fin n → R) :
    circulantPoly (a + b) = circulantPoly a + circulantPoly b := by
  ext k; simp only [coeff_circulantPoly, Polynomial.coeff_add, Pi.add_apply]; split_ifs <;> simp

theorem circulantPoly_sub {R : Type*} [Ring R] {n : ℕ} (a b : Fin n → R) :
    circulantPoly (a - b) = circulantPoly a - circulantPoly b := by
  ext k; simp only [coeff_circulantPoly, Polynomial.coeff_sub, Pi.sub_apply]; split_ifs <;> simp

theorem circulantPoly_neg {R : Type*} [Ring R] {n : ℕ} (a : Fin n → R) :
    circulantPoly (-a) = -circulantPoly a := by
  ext k; simp only [coeff_circulantPoly, Polynomial.coeff_neg, Pi.neg_apply]; split_ifs <;> simp

theorem circulantPoly_smul {S R : Type*} [Semiring S] [Semiring R] [Module S R]
    {n : ℕ} (c : S) (a : Fin n → R) :
    circulantPoly (c • a) = c • circulantPoly a := by
  ext k; simp only [coeff_circulantPoly, AddMonoidAlgebra.coeff_smul_apply,
    Pi.smul_apply]; split_ifs <;> simp

/-- `circulantPoly a = 0` if and only if `a = 0`. -/
@[simp, grind =]
theorem circulantPoly_eq_zero_iff {R : Type*} [Semiring R] {n : ℕ} {a : Fin n → R} :
    circulantPoly a = 0 ↔ a = 0 := by
  constructor
  · intro h
    ext j
    have hj := congrArg (fun p : R[X] ↦ p.coeff (j : ℕ)) h
    simpa [coeff_circulantPoly, j.isLt] using hj
  · rintro rfl
    exact circulantPoly_zero

@[grind =]
theorem circulantPoly_eval_one {R : Type*} [Semiring R] {n : ℕ} (a : Fin n → R) :
    (circulantPoly a).eval 1 = ∑ j : Fin n, a j := by
  simp

theorem circulantPoly_const_one {R : Type*} [Semiring R] {n : ℕ} :
    circulantPoly (fun _ : Fin n ↦ (1 : R)) = ∑ j ∈ Finset.range n, Polynomial.X ^ j := by
  rw [circulantPoly_def, ← Fin.sum_univ_eq_sum_range (fun j ↦ (Polynomial.X : R[X]) ^ j)]
  simp

/-- Geometric sum identity `(X - 1) * circulantPoly (fun _ ↦ 1) = X ^ n - 1` over any commutative
ring. -/
theorem X_sub_one_mul_circulantPoly_const_one {R : Type*} [CommRing R] (n : ℕ) :
    (Polynomial.X - 1) * circulantPoly (fun _ : Fin n ↦ (1 : R)) = Polynomial.X ^ n - 1 := by
  rw [circulantPoly_const_one, mul_comm, geom_sum_mul]

end CirculantPoly

/-! ### Ingleton's rank formula and polynomial gcd singularity criteria -/

section IngletonRank

private lemma natDegree_X_pow_sub_one {K : Type*} [Field K] {n : ℕ} :
    (Polynomial.X ^ n - 1 : K[X]).natDegree = n := by
  simpa [map_one] using (Polynomial.natDegree_X_pow_sub_C (n := n) (a := (1 : K)))

private lemma mk_X_pow_mod {K : Type*} [Field K] {n : ℕ} (m : ℕ) :
    AdjoinRoot.mk (Polynomial.X ^ n - 1 : K[X]) (Polynomial.X ^ m) =
      AdjoinRoot.mk (Polynomial.X ^ n - 1 : K[X]) (Polynomial.X ^ (m % n)) := by
  have hroot : AdjoinRoot.root (Polynomial.X ^ n - 1 : K[X]) ^ n = 1 := by
    have h0 : AdjoinRoot.mk (Polynomial.X ^ n - 1 : K[X]) (Polynomial.X ^ n - 1) = 0 :=
      AdjoinRoot.mk_self
    rw [map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero] at h0
    exact h0
  rw [map_pow, map_pow, AdjoinRoot.mk_X]
  conv_lhs => rw [← Nat.div_add_mod m n]
  rw [pow_add, pow_mul, hroot, one_pow, one_mul]

private lemma mul_circulantPoly_powerBasis {K : Type*} [Field K] {n : ℕ} [NeZero n]
    (a : Fin n → K) :
    let P : K[X] := Polynomial.X ^ n - 1
    have hP : P.Monic := Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n)
    have hdeg : P.natDegree = n := natDegree_X_pow_sub_one
    let b : Module.Basis (Fin n) K (AdjoinRoot P) :=
      (AdjoinRoot.powerBasis' hP).basis.reindex (finCongr hdeg)
    let T : AdjoinRoot P →ₗ[K] AdjoinRoot P :=
      LinearMap.mulLeft K (AdjoinRoot.mk P (circulantPoly a))
    LinearMap.toMatrix b b T = Matrix.circulant a := by
  intro P hP hdeg b T
  have hb_apply : ∀ k : Fin n, b k = AdjoinRoot.mk P (Polynomial.X ^ (k : ℕ)) := by
    intro k
    rw [Module.Basis.reindex_apply, (AdjoinRoot.powerBasis' hP).basis_eq_pow]
    change (AdjoinRoot.root P) ^ (k : ℕ) = _
    rw [← AdjoinRoot.mk_X, ← map_pow]
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.circulant_apply]
  have hmul : T (b j) = ∑ k : Fin n, a (k - j) • b k := by
    change AdjoinRoot.mk P (circulantPoly a) * b j = _
    rw [hb_apply j, circulantPoly_def, map_sum, Finset.sum_mul]
    have hterm : ∀ m : Fin n,
        AdjoinRoot.mk P (Polynomial.C (a m) * Polynomial.X ^ (m : ℕ)) *
          AdjoinRoot.mk P (Polynomial.X ^ (j : ℕ)) =
          a m • b (m + j) := by
      intro m
      rw [map_mul, AdjoinRoot.mk_C, mul_assoc, ← map_mul, ← pow_add, mk_X_pow_mod,
        ← Fin.val_add, ← hb_apply (m + j), Algebra.smul_def]
      rfl
    simp_rw [hterm]
    refine Fintype.sum_equiv (Equiv.addRight j) _ _ fun m ↦ ?_
    simp
  rw [hmul, map_sum, ← FunLike.evalAddMonoidHom_apply, map_sum]
  simp only [FunLike.evalAddMonoidHom_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
    Module.Basis.repr_self, smul_eq_mul, Finsupp.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    simp [hki.symm]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma finrank_ker_mulLeft_adjoinRoot {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    [NeZero n] (f : K[X]) :
    Module.finrank K
        (LinearMap.ker (LinearMap.mulLeft K
          (AdjoinRoot.mk (Polynomial.X ^ n - 1 : K[X]) f))) =
      (EuclideanDomain.gcd f (Polynomial.X ^ n - 1 : K[X])).natDegree := by
  set P : K[X] := Polynomial.X ^ n - 1
  have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n)
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  set u : K[X] := EuclideanDomain.gcd f P
  have hu_dvd_f : u ∣ f := EuclideanDomain.gcd_dvd_left f P
  have hu_dvd_P : u ∣ P := EuclideanDomain.gcd_dvd_right f P
  have hu_ne : u ≠ 0 := fun h0 ↦ hP_ne (zero_dvd_iff.mp (h0 ▸ hu_dvd_P))
  obtain ⟨f₁, hf₁⟩ := hu_dvd_f
  obtain ⟨h₁, hh₁⟩ := hu_dvd_P
  have hh₁_ne : h₁ ≠ 0 := fun h0 ↦ hP_ne (by simp [hh₁, h0])
  have hcop : IsCoprime f₁ h₁ := by
    refine ⟨EuclideanDomain.gcdA f P, EuclideanDomain.gcdB f P, ?_⟩
    have hbez : u = f * EuclideanDomain.gcdA f P + P * EuclideanDomain.gcdB f P :=
      EuclideanDomain.gcd_eq_gcd_ab f P
    have hmul :
        u * 1 = u * (EuclideanDomain.gcdA f P * f₁ + EuclideanDomain.gcdB f P * h₁) := by
      calc u * 1 = u := mul_one u
        _ = f * EuclideanDomain.gcdA f P + P * EuclideanDomain.gcdB f P := hbez
        _ = (u * f₁) * EuclideanDomain.gcdA f P + (u * h₁) * EuclideanDomain.gcdB f P := by
          rw [hf₁, hh₁]
        _ = u * (EuclideanDomain.gcdA f P * f₁ + EuclideanDomain.gcdB f P * h₁) := by ring
    exact (mul_left_cancel₀ hu_ne hmul).symm
  have hker_mem : ∀ q : K[X],
      AdjoinRoot.mk P q ∈ LinearMap.ker (LinearMap.mulLeft K (AdjoinRoot.mk P f)) ↔
        h₁ ∣ q := by
    intro q
    simp only [LinearMap.mem_ker, LinearMap.mulLeft_apply, ← map_mul, AdjoinRoot.mk_eq_zero]
    constructor
    · intro hdvd
      obtain ⟨c, hc⟩ := hdvd
      have hmul : u * (f₁ * q) = u * (h₁ * c) := by
        calc u * (f₁ * q) = (u * f₁) * q := by ring
          _ = f * q := by rw [← hf₁]
          _ = P * c := hc
          _ = (u * h₁) * c := by rw [hh₁]
          _ = u * (h₁ * c) := by ring
      have h1 : h₁ ∣ f₁ * q := ⟨c, mul_left_cancel₀ hu_ne hmul⟩
      exact (IsCoprime.symm hcop).dvd_of_dvd_mul_left h1
    · rintro ⟨c, rfl⟩
      refine ⟨f₁ * c, ?_⟩
      calc f * (h₁ * c) = (u * f₁) * (h₁ * c) := by rw [hf₁]
        _ = (u * h₁) * (f₁ * c) := by ring
        _ = P * (f₁ * c) := by rw [← hh₁]
  set T : AdjoinRoot P →ₗ[K] AdjoinRoot P := LinearMap.mulLeft K (AdjoinRoot.mk P f)
  let v : Fin u.natDegree → LinearMap.ker T := fun k ↦
    ⟨AdjoinRoot.mk P (h₁ * Polynomial.X ^ (k : ℕ)), (hker_mem _).mpr (dvd_mul_right _ _)⟩
  have hsum_v : ∀ c : Fin u.natDegree → K,
      (∑ k : Fin u.natDegree, c k • v k : LinearMap.ker T).val =
        AdjoinRoot.mk P (h₁ * circulantPoly c) := by
    intro c
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, v, circulantPoly_def, Finset.mul_sum, map_sum, map_mul,
      AdjoinRoot.mk_C, Algebra.smul_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change AdjoinRoot.of P (c k) *
        (AdjoinRoot.mk P h₁ * AdjoinRoot.mk P (Polynomial.X ^ (k : ℕ))) =
      AdjoinRoot.mk P h₁ *
        (AdjoinRoot.of P (c k) * AdjoinRoot.mk P (Polynomial.X ^ (k : ℕ)))
    ring
  have hv_linind : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmk : AdjoinRoot.mk P (h₁ * circulantPoly c) = 0 := by
      rw [← hsum_v c]
      exact congrArg Subtype.val hc
    have hdvd : P ∣ h₁ * circulantPoly c := AdjoinRoot.mk_eq_zero.mp hmk
    have hu_dvd : u ∣ circulantPoly c := by
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨q, ?_⟩
      have hmul : h₁ * circulantPoly c = h₁ * (u * q) := by
        calc h₁ * circulantPoly c = P * q := hq
          _ = (u * h₁) * q := by rw [hh₁]
          _ = h₁ * (u * q) := by ring
      exact mul_left_cancel₀ hh₁_ne hmul
    have hpoly0 : circulantPoly c = 0 := by
      by_contra hne
      have hle : u.natDegree ≤ (circulantPoly c).natDegree :=
        Polynomial.natDegree_le_of_dvd hu_dvd hne
      have hpos : 0 < u.natDegree := by
        by_contra h0
        have hu0 : u.natDegree = 0 := Nat.eq_zero_of_not_pos h0
        have hc0 : c = 0 := by ext i; exact Fin.elim0 (hu0 ▸ i)
        exact hne (circulantPoly_eq_zero_iff.mpr hc0)
      exact absurd hle (not_le.mpr (natDegree_circulantPoly_lt hpos c))
    have hc0 : c = 0 := circulantPoly_eq_zero_iff.mp hpoly0
    intro i
    simp [hc0]
  have hv_span : ⊤ ≤ Submodule.span K (Set.range v) := by
    rintro ⟨x, hx⟩ -
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨r, hr⟩ := (hker_mem q).mp hx
    let r' : K[X] := r % u
    have hmod_deg : r'.degree < u.degree := Polynomial.degree_mod_lt r hu_ne
    have hq_eq : AdjoinRoot.mk P q = AdjoinRoot.mk P (h₁ * r') := by
      rw [AdjoinRoot.mk_eq_mk, hr]
      have hdiv : u ∣ r - r' := by
        refine ⟨r / u, ?_⟩
        have h := EuclideanDomain.div_add_mod r u
        exact (eq_sub_of_add_eq h).symm
      obtain ⟨t, ht⟩ := hdiv
      refine ⟨t, ?_⟩
      calc h₁ * r - h₁ * r' = h₁ * (r - r') := by ring
        _ = h₁ * (u * t) := by rw [ht]
        _ = (u * h₁) * t := by ring
        _ = P * t := by rw [← hh₁]
    let c : Fin u.natDegree → K := fun k ↦ r'.coeff (k : ℕ)
    have hr'_eq : r' = circulantPoly c := by
      ext k
      rw [coeff_circulantPoly]
      by_cases hk : k < u.natDegree
      · simp [c, hk]
      · rw [dite_eq_right hk]
        by_cases hr'0 : r' = 0
        · simp [hr'0]
        · apply Polynomial.coeff_eq_zero_of_natDegree_lt
          have hlt : r'.natDegree < u.natDegree := by
            rw [Polynomial.degree_eq_natDegree hr'0,
              Polynomial.degree_eq_natDegree hu_ne] at hmod_deg
            exact WithBot.coe_lt_coe.mp hmod_deg
          omega
    have hmem_sum : (⟨AdjoinRoot.mk P q, hx⟩ : LinearMap.ker T) =
        ∑ k : Fin u.natDegree, c k • v k := by
      apply Subtype.ext
      change AdjoinRoot.mk P q = (∑ k : Fin u.natDegree, c k • v k : LinearMap.ker T).val
      rw [hsum_v c, hq_eq, hr'_eq]
    rw [hmem_sum]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  let bker : Module.Basis (Fin u.natDegree) K (LinearMap.ker T) :=
    Module.Basis.mk hv_linind hv_span
  rw [Module.finrank_eq_card_basis bker, Fintype.card_fin]

/-- **Ingleton's Rank Formula** for column-circulant matrices: over any field `K` and any `n > 0`,
the rank of `Matrix.circulant a` equals
`n - (EuclideanDomain.gcd (circulantPoly a) (Polynomial.X ^ n - 1)).natDegree`. -/
theorem rank_circulant_eq_sub_natDegree_gcd {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    [NeZero n] (a : Fin n → K) :
    (Matrix.circulant a).rank =
      n - (EuclideanDomain.gcd (circulantPoly a) (Polynomial.X ^ n - 1)).natDegree := by
  set P : K[X] := Polynomial.X ^ n - 1
  have hP : P.Monic := Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n)
  have hdeg : P.natDegree = n := natDegree_X_pow_sub_one
  let b : Module.Basis (Fin n) K (AdjoinRoot P) :=
    (AdjoinRoot.powerBasis' hP).basis.reindex (finCongr hdeg)
  let T : AdjoinRoot P →ₗ[K] AdjoinRoot P :=
    LinearMap.mulLeft K (AdjoinRoot.mk P (circulantPoly a))
  have hmat : LinearMap.toMatrix b b T = Matrix.circulant a := mul_circulantPoly_powerBasis a
  have hrank_T : (Matrix.circulant a).rank = Module.finrank K (LinearMap.range T) := by
    rw [Matrix.rank_eq_finrank_range_toLin (Matrix.circulant a) b b, ← hmat,
      Matrix.toLin_toMatrix]
  have : Module.Finite K (AdjoinRoot P) := hP.finite_adjoinRoot
  have hdim : Module.finrank K (AdjoinRoot P) = n := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  rw [hdim, finrank_ker_mulLeft_adjoinRoot] at hrn
  rw [hrank_T]
  exact Nat.eq_sub_of_add_eq hrn

/-- **Ingleton's Rank Formula** for row-circulant matrices: over any field `K` and any `n > 0`,
the rank of `Matrix.rowCirculant a` equals
`n - (EuclideanDomain.gcd (circulantPoly a) (Polynomial.X ^ n - 1)).natDegree`. -/
theorem rank_rowCirculant_eq_sub_natDegree_gcd {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    [NeZero n] (a : Fin n → K) :
    (rowCirculant a).rank =
      n - (EuclideanDomain.gcd (circulantPoly a) (Polynomial.X ^ n - 1)).natDegree := by
  rw [rank_rowCirculant, rank_circulant_eq_sub_natDegree_gcd]

/-- The degree of `gcd(circulantPoly a, X ^ n - 1)` is at most `n`. -/
theorem natDegree_gcd_circulantPoly_le {K : Type*} [Field K] [DecidableEq K] {n : ℕ} [NeZero n]
    (a : Fin n → K) :
    (EuclideanDomain.gcd (circulantPoly a) (Polynomial.X ^ n - 1)).natDegree ≤ n := by
  have hP_ne : (Polynomial.X ^ n - 1 : K[X]) ≠ 0 :=
    (Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n)).ne_zero
  have hle := Polynomial.natDegree_le_of_dvd
    (EuclideanDomain.gcd_dvd_right (circulantPoly a) (Polynomial.X ^ n - 1)) hP_ne
  rwa [natDegree_X_pow_sub_one] at hle

/-- Over any field `K`, a row-circulant matrix is invertible if and only if its representer
polynomial is coprime to `X ^ n - 1`. -/
theorem isUnit_rowCirculant_iff_isCoprime {K : Type*} [Field K] {n : ℕ} [NeZero n]
    (a : Fin n → K) :
    IsUnit (rowCirculant a) ↔ IsCoprime (circulantPoly a) (Polynomial.X ^ n - 1) := by
  classical
  have hP_ne : (Polynomial.X ^ n - 1 : K[X]) ≠ 0 :=
    (Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n)).ne_zero
  set u := EuclideanDomain.gcd (circulantPoly a) (Polynomial.X ^ n - 1)
  have hu_ne : u ≠ 0 := fun h0 ↦
    hP_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right (circulantPoly a) _))
  have hunit_rank : IsUnit (rowCirculant a) ↔ (rowCirculant a).rank = n := by
    constructor
    · intro h
      simpa [Fintype.card_fin] using Matrix.rank_of_isUnit (rowCirculant a) h
    · intro h
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      intro hdet
      have hker_ne : LinearMap.ker (rowCirculant a).mulVecLin ≠ ⊥ := by
        intro hbot
        have hinj : Function.Injective (rowCirculant a).mulVecLin :=
          LinearMap.ker_eq_bot.mp hbot
        have hsurj := LinearMap.injective_iff_surjective.mp hinj
        let e : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
          LinearEquiv.ofBijective (rowCirculant a).mulVecLin ⟨hinj, hsurj⟩
        let B : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' e.symm.toLinearMap
        have hAB : rowCirculant a * B = 1 := by
          apply Matrix.toLin'.injective
          ext v i
          have h1 : (rowCirculant a).mulVecLin (e.symm (Pi.single v 1)) = Pi.single v 1 :=
            e.apply_symm_apply (Pi.single v 1)
          simpa [B] using congrFun h1 i
        have hdet_mul : (rowCirculant a).det * B.det = 1 := by
          rw [← Matrix.det_mul, hAB, Matrix.det_one]
        rw [hdet, zero_mul] at hdet_mul
        exact zero_ne_one hdet_mul
      have hker_pos : 0 < Module.finrank K (LinearMap.ker (rowCirculant a).mulVecLin) := by
        by_contra h0
        have hzero : Module.finrank K (LinearMap.ker (rowCirculant a).mulVecLin) = 0 :=
          Nat.eq_zero_of_not_pos h0
        exact hker_ne (Submodule.finrank_eq_zero.mp hzero)
      have hrn := LinearMap.finrank_range_add_finrank_ker (rowCirculant a).mulVecLin
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
        Matrix.finrank_range_mulVecLin] at hrn
      omega
  have hcop_deg : IsCoprime (circulantPoly a) (Polynomial.X ^ n - 1) ↔ u.natDegree = 0 := by
    rw [← EuclideanDomain.gcd_isUnit_iff]
    change IsUnit u ↔ u.natDegree = 0
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hu_ne]
    exact Nat.cast_eq_zero
  have hrank : (rowCirculant a).rank = n - u.natDegree :=
    rank_rowCirculant_eq_sub_natDegree_gcd a
  have hle : u.natDegree ≤ n := natDegree_gcd_circulantPoly_le a
  rw [hunit_rank, hrank, hcop_deg]
  omega

/-- Over any field `K`, a row-circulant matrix is invertible if and only if the normalized gcd of
its representer polynomial with `X ^ n - 1` equals `1`. -/
theorem isUnit_rowCirculant_iff_normalize_gcd_eq_one {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    [NeZero n] (a : Fin n → K) :
    IsUnit (rowCirculant a) ↔
      normalize (EuclideanDomain.gcd (circulantPoly a) (Polynomial.X ^ n - 1)) = 1 := by
  rw [isUnit_rowCirculant_iff_isCoprime, ← EuclideanDomain.gcd_isUnit_iff, normalize_eq_one]

/-- Over any field `K`, a row-circulant matrix is singular if and only if its representer
polynomial is not coprime to `X ^ n - 1`. -/
theorem det_rowCirculant_eq_zero_iff_not_isCoprime {K : Type*} [Field K] {n : ℕ} [NeZero n]
    (a : Fin n → K) :
    (rowCirculant a).det = 0 ↔ ¬ IsCoprime (circulantPoly a) (Polynomial.X ^ n - 1) := by
  rw [← isUnit_rowCirculant_iff_isCoprime, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    not_not]

/-- Over any field `K`, a row-circulant matrix is singular if and only if the normalized gcd of
its representer polynomial with `X ^ n - 1` is not `1`. -/
theorem det_rowCirculant_eq_zero_iff_normalize_gcd_ne_one {K : Type*} [Field K] [DecidableEq K]
    {n : ℕ} [NeZero n] (a : Fin n → K) :
    (rowCirculant a).det = 0 ↔
      normalize (EuclideanDomain.gcd (circulantPoly a) (Polynomial.X ^ n - 1)) ≠ 1 := by
  rw [ne_eq, ← isUnit_rowCirculant_iff_normalize_gcd_eq_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]

end IngletonRank

/-! ### Eigenvector and determinant product formulas -/

section SpectralProduct

private lemma pow_add_of_pow_eq_one {R : Type*} [CommRing R] {n : ℕ} {r : R} (hr : r ^ n = 1)
    (i k : Fin n) :
    r ^ ((i + k : Fin n) : ℕ) = r ^ (i : ℕ) * r ^ (k : ℕ) := by
  rw [Fin.val_add, ← pow_add]
  have hmod : ∀ m : ℕ, r ^ (m % n) = r ^ m := by
    intro m
    conv_rhs => rw [← Nat.div_add_mod m n]
    rw [pow_add, pow_mul, hr, one_pow, one_mul]
  exact hmod ((i : ℕ) + (k : ℕ))

/-- **Circulant eigenvector theorem**: over any commutative ring `R`, if `r ^ n = 1`, then the
Vandermonde vector `(1, r, r ^ 2, ..., r ^ (n - 1))` is an eigenvector of `rowCirculant a` with
eigenvalue `(circulantPoly a).eval r`. -/
theorem rowCirculant_mulVec_pow {R : Type*} [CommRing R] {n : ℕ} {r : R} (hr : r ^ n = 1)
    (a : Fin n → R) :
    rowCirculant a *ᵥ (fun k : Fin n ↦ r ^ (k : ℕ)) =
      (circulantPoly a).eval r • (fun k : Fin n ↦ r ^ (k : ℕ)) := by
  cases n with
  | zero =>
    ext i
    exact Fin.elim0 i
  | succ m =>
    ext i
    simp only [mulVec, dotProduct, rowCirculant_apply, Pi.smul_apply, smul_eq_mul,
      eval_circulantPoly, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun j ↦ ?_
    simp only [Equiv.subRight_apply]
    have hpow : r ^ (j : ℕ) = r ^ ((j - i : Fin (m + 1)) : ℕ) * r ^ (i : ℕ) := by
      have heq : j = (j - i) + i := (sub_add_cancel j i).symm
      conv_lhs => rw [heq]
      exact pow_add_of_pow_eq_one hr (j - i) i
    rw [hpow]
    ring

/-- **Determinant product formula** for row-circulant matrices: over any integral domain `L`
containing a primitive `n`-th root of unity `ε`,
`(rowCirculant a).det = ∏ j : Fin n, (circulantPoly a).eval (ε ^ (j : ℕ))`. -/
theorem det_rowCirculant_eq_prod_eval {L : Type*} [CommRing L] [IsDomain L] {n : ℕ}
    {ε : L} (hε : IsPrimitiveRoot ε n) (a : Fin n → L) :
    (rowCirculant a).det = ∏ j : Fin n, (circulantPoly a).eval (ε ^ (j : ℕ)) := by
  let v : Fin n → L := fun j ↦ ε ^ (j : ℕ)
  let V : Matrix (Fin n) (Fin n) L := (Matrix.vandermonde v)ᵀ
  have hmul : rowCirculant a * V =
      V * Matrix.diagonal (fun j : Fin n ↦ (circulantPoly a).eval (v j)) := by
    ext i j
    have hpow_n : (v j) ^ n = 1 := by
      dsimp only [v]
      rw [← pow_mul, mul_comm (j : ℕ) n, pow_mul, hε.pow_eq_one, one_pow]
    have heig := congrFun (rowCirculant_mulVec_pow hpow_n a) i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at heig
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, V, Matrix.transpose_apply, Matrix.vandermonde_apply]
    rw [heig, mul_comm]
  have hv_inj : Function.Injective v := by
    intro i j hij
    exact Fin.ext (hε.pow_inj i.isLt j.isLt hij)
  have hV_det : V.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hdet
  exact mul_right_cancel₀ hV_det (by simpa [mul_comm] using hdet)

/-- **Algebra-extension determinant product formula**: for a commutative ring `K` and an integral
domain `L` with an algebra structure `[Algebra K L]` and a primitive `n`-th root of unity `ε : L`,
`algebraMap K L (rowCirculant a).det = ∏ j : Fin n, aeval (ε ^ (j : ℕ)) (circulantPoly a)`. -/
theorem algebraMap_det_rowCirculant_eq_prod_aeval {K L : Type*} [CommRing K] [CommRing L]
    [IsDomain L] [Algebra K L] {n : ℕ} {ε : L} (hε : IsPrimitiveRoot ε n) (a : Fin n → K) :
    algebraMap K L (rowCirculant a).det =
      ∏ j : Fin n, Polynomial.aeval (ε ^ (j : ℕ)) (circulantPoly a) := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_rowCirculant,
    det_rowCirculant_eq_prod_eval hε]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [eval_circulantPoly, aeval_circulantPoly]

/-- Over a field extension `L / K` containing a primitive `n`-th root of unity `ε`,
`rowCirculant a` is singular if and only if some `ε ^ j` is a root of `circulantPoly a`. -/
theorem det_rowCirculant_eq_zero_iff_exists_aeval_pow_eq_zero {K L : Type*} [Field K] [Field L]
    [Algebra K L] {n : ℕ} {ε : L} (hε : IsPrimitiveRoot ε n) (a : Fin n → K) :
    (rowCirculant a).det = 0 ↔
      ∃ j : Fin n, Polynomial.aeval (ε ^ (j : ℕ)) (circulantPoly a) = 0 := by
  have hinj := (algebraMap K L).injective
  rw [← map_eq_zero_iff (algebraMap K L) hinj, algebraMap_det_rowCirculant_eq_prod_aeval hε,
    Finset.prod_eq_zero_iff]
  simp

/-- Over a field extension `L / K` containing a primitive `n`-th root of unity `ε`,
`rowCirculant a` is singular if and only if some primitive `d`-th root of unity in `L` (`d ∣ n`)
is a root of `circulantPoly a`. -/
theorem det_rowCirculant_eq_zero_iff_exists_isPrimitiveRoot {K L : Type*} [Field K] [Field L]
    [Algebra K L] {n : ℕ} [NeZero n] {ε : L} (hε : IsPrimitiveRoot ε n) (a : Fin n → K) :
    (rowCirculant a).det = 0 ↔
      ∃ d ∈ n.divisors, ∃ ζ : L, IsPrimitiveRoot ζ d ∧
        Polynomial.aeval ζ (circulantPoly a) = 0 := by
  rw [det_rowCirculant_eq_zero_iff_exists_aeval_pow_eq_zero hε]
  constructor
  · rintro ⟨j, hj⟩
    set ζ : L := ε ^ (j : ℕ)
    have hζ_pow : ζ ^ n = 1 := by
      dsimp only [ζ]
      rw [← pow_mul, mul_comm (j : ℕ) n, pow_mul, hε.pow_eq_one, one_pow]
    have hdvd : orderOf ζ ∣ n := orderOf_dvd_iff_pow_eq_one.mpr hζ_pow
    exact ⟨orderOf ζ, Nat.mem_divisors.mpr ⟨hdvd, NeZero.ne n⟩, ζ,
      IsPrimitiveRoot.orderOf ζ, hj⟩
  · rintro ⟨d, hd, ζ, hζ, hzero⟩
    have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    obtain ⟨m, hm⟩ := hdvd
    have hζ_pow : ζ ^ n = 1 := by
      rw [hm, pow_mul, hζ.pow_eq_one, one_pow]
    obtain ⟨k, hk_lt, rfl⟩ := hε.eq_pow_of_pow_eq_one hζ_pow
    exact ⟨⟨k, hk_lt⟩, hzero⟩

/-- Over any field `K` with `NeZero (n : K)`, `rowCirculant a` is singular if and only if some
primitive `d`-th root of unity in `AlgebraicClosure K` (`d ∣ n`) is a root of
`circulantPoly a`. -/
theorem det_rowCirculant_eq_zero_iff_exists_isPrimitiveRoot_algebraicClosure
    {K : Type*} [Field K] {n : ℕ} [NeZero n] [NeZero (n : K)] (a : Fin n → K) :
    (rowCirculant a).det = 0 ↔
      ∃ d ∈ n.divisors, ∃ ζ : AlgebraicClosure K, IsPrimitiveRoot ζ d ∧
        Polynomial.aeval ζ (circulantPoly a) = 0 := by
  obtain ⟨ε, hε⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure K) n
  exact det_rowCirculant_eq_zero_iff_exists_isPrimitiveRoot hε a

end SpectralProduct

/-! ### General field corollaries -/

section FieldCorollaries

private lemma X_sub_one_dvd_circulantPoly_iff {K : Type*} [Field K] {n : ℕ} (a : Fin n → K) :
    (Polynomial.X - 1 : K[X]) ∣ circulantPoly a ↔ ∑ j : Fin n, a j = 0 := by
  rw [← map_one Polynomial.C, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def,
    circulantPoly_eval_one]

/-- **Complement rank invariance**: over any field `K` and `[NeZero n]`, if neither
`circulantPoly a` nor `circulantPoly (fun j ↦ 1 - a j)` is divisible by `X - 1`, then
`rowCirculant a` and its all-ones complement `J - rowCirculant a` have the exact same rank. -/
theorem rank_rowCirculant_eq_rank_allOnes_sub {K : Type*} [Field K] {n : ℕ} [NeZero n]
    (a : Fin n → K)
    (ha : ¬ (Polynomial.X - 1 : K[X]) ∣ circulantPoly a)
    (hb : ¬ (Polynomial.X - 1 : K[X]) ∣ circulantPoly (fun j ↦ 1 - a j)) :
    (rowCirculant a).rank = (Matrix.of (fun _ _ ↦ (1 : K)) - rowCirculant a).rank := by
  classical
  let b : Fin n → K := fun j ↦ 1 - a j
  have hcomp : Matrix.of (fun _ _ ↦ (1 : K)) - rowCirculant a = rowCirculant b := by
    rw [← rowCirculant_const_one, ← rowCirculant_sub]; rfl
  rw [hcomp, rank_rowCirculant_eq_sub_natDegree_gcd, rank_rowCirculant_eq_sub_natDegree_gcd]
  set P : K[X] := Polynomial.X ^ n - 1
  set s : K[X] := circulantPoly (fun _ : Fin n ↦ (1 : K))
  have hs_mul : (Polynomial.X - 1 : K[X]) * s = P := X_sub_one_mul_circulantPoly_const_one n
  have hba : circulantPoly b = s - circulantPoly a :=
    circulantPoly_sub (fun _ : Fin n ↦ (1 : K)) a
  have hX1_irr : Irreducible (Polynomial.X - 1 : K[X]) := by
    simpa [map_one] using Polynomial.irreducible_X_sub_C (1 : K)
  have hdvd_s_of_dvd_P :
      ∀ {d : K[X]}, d ∣ P → ¬ (Polynomial.X - 1 : K[X]) ∣ d → d ∣ s := by
    intro d hdP hdX1
    rw [← hs_mul] at hdP
    exact (hX1_irr.coprime_iff_not_dvd.mpr hdX1).symm.dvd_of_dvd_mul_left hdP
  set u := EuclideanDomain.gcd (circulantPoly a) P
  set v := EuclideanDomain.gcd (circulantPoly b) P
  have hu_dvd_v : u ∣ v := by
    refine EuclideanDomain.dvd_gcd ?_ (EuclideanDomain.gcd_dvd_right _ _)
    have hu_dvd_s : u ∣ s := hdvd_s_of_dvd_P (EuclideanDomain.gcd_dvd_right _ _)
      fun h ↦ ha (h.trans (EuclideanDomain.gcd_dvd_left _ _))
    rw [hba]
    exact dvd_sub hu_dvd_s (EuclideanDomain.gcd_dvd_left _ _)
  have hv_dvd_u : v ∣ u := by
    refine EuclideanDomain.dvd_gcd ?_ (EuclideanDomain.gcd_dvd_right _ _)
    have hv_dvd_s : v ∣ s := hdvd_s_of_dvd_P (EuclideanDomain.gcd_dvd_right _ _)
      fun h ↦ hb (h.trans (EuclideanDomain.gcd_dvd_left _ _))
    rw [show circulantPoly a = s - circulantPoly b by rw [hba]; ring]
    exact dvd_sub hv_dvd_s (EuclideanDomain.gcd_dvd_left _ _)
  have hP_ne : P ≠ 0 := (Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n)).ne_zero
  have hu_ne : u ≠ 0 :=
    fun h0 ↦ hP_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right _ _))
  have hv_ne : v ≠ 0 :=
    fun h0 ↦ hP_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right _ _))
  have hdeg_eq : u.natDegree = v.natDegree :=
    le_antisymm (Polynomial.natDegree_le_of_dvd hu_dvd_v hv_ne)
      (Polynomial.natDegree_le_of_dvd hv_dvd_u hu_ne)
  rw [hdeg_eq]

/-- **Complement rank invariance (row-sum form)**: over any field `K` and `[NeZero n]`, if
`∑ j, a j ≠ 0` and `∑ j, (1 - a j) ≠ 0`, then `rowCirculant a` and `J - rowCirculant a` have
the exact same rank. -/
theorem rank_rowCirculant_eq_rank_allOnes_sub_of_sum_ne_zero {K : Type*} [Field K] {n : ℕ}
    [NeZero n] (a : Fin n → K) (ha : ∑ j : Fin n, a j ≠ 0)
    (hb : ∑ j : Fin n, (1 - a j) ≠ 0) :
    (rowCirculant a).rank = (Matrix.of (fun _ _ ↦ (1 : K)) - rowCirculant a).rank :=
  rank_rowCirculant_eq_rank_allOnes_sub a
    ((X_sub_one_dvd_circulantPoly_iff a).not.mpr ha)
    ((X_sub_one_dvd_circulantPoly_iff (fun j ↦ 1 - a j)).not.mpr hb)

/-- **Characteristic-`p` prime-power singularity theorem**: over a field `K` of prime
characteristic `p`, a `p ^ s × p ^ s` row-circulant matrix is singular if and only if its
row sum vanishes (for any `s : ℕ`, with `s = 0` giving the `1 × 1` case `[a 0]`). -/
theorem det_rowCirculant_eq_zero_iff_sum_eq_zero_of_charP_prime_pow
    {K : Type*} [Field K] {p : ℕ} [CharP K p] (hp : p.Prime) {s : ℕ}
    (a : Fin (p ^ s) → K) :
    (rowCirculant a).det = 0 ↔ ∑ j : Fin (p ^ s), a j = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  have hchar : (Polynomial.X : K[X]) ^ (p ^ s) - 1 = (Polynomial.X - 1 : K[X]) ^ (p ^ s) := by
    rw [sub_pow_char_pow (R := K[X]) (p := p) (n := s), one_pow]
  have hX1_irr : Irreducible (Polynomial.X - 1 : K[X]) := by
    simpa [map_one] using Polynomial.irreducible_X_sub_C (1 : K)
  rw [det_rowCirculant_eq_zero_iff_not_isCoprime, hchar, ← X_sub_one_dvd_circulantPoly_iff a]
  constructor
  · intro hnotcop
    by_contra hnotdvd
    exact hnotcop (IsCoprime.pow_right (n := p ^ s)
      (hX1_irr.coprime_iff_not_dvd.mpr hnotdvd).symm)
  · intro hdvd hcop
    have hpow_dvd : (Polynomial.X - 1 : K[X]) ∣ (Polynomial.X - 1 : K[X]) ^ (p ^ s) :=
      dvd_pow_self _ (Nat.ne_of_gt (pow_pos hp.pos s))
    exact hX1_irr.not_isUnit (hcop.isUnit_of_dvd' hdvd hpow_dvd)

/-- **Characteristic-`p` prime-power invertibility theorem**: over a field `K` of prime
characteristic `p`, a `p ^ s × p ^ s` row-circulant matrix is invertible if and only if
its row sum is nonzero. -/
theorem isUnit_rowCirculant_iff_sum_ne_zero_of_charP_prime_pow
    {K : Type*} [Field K] {p : ℕ} [CharP K p] (hp : p.Prime) {s : ℕ}
    (a : Fin (p ^ s) → K) :
    IsUnit (rowCirculant a) ↔ ∑ j : Fin (p ^ s), a j ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_iff_not,
    det_rowCirculant_eq_zero_iff_sum_eq_zero_of_charP_prime_pow hp]

/-- **Cyclotomic irreducible-factor singularity criterion**: over any field `K` and `[NeZero n]`,
`rowCirculant a` is singular if and only if `circulantPoly a` shares an irreducible factor with
`Polynomial.cyclotomic d K` for some `d ∈ n.divisors`. -/
theorem det_rowCirculant_eq_zero_iff_exists_irreducible_dvd_cyclotomic
    {K : Type*} [Field K] {n : ℕ} [NeZero n] (a : Fin n → K) :
    (rowCirculant a).det = 0 ↔
      ∃ d ∈ n.divisors, ∃ g : K[X], Irreducible g ∧
        g ∣ Polynomial.cyclotomic d K ∧ g ∣ circulantPoly a := by
  classical
  rw [det_rowCirculant_eq_zero_iff_not_isCoprime]
  have hprod : ∏ d ∈ n.divisors, Polynomial.cyclotomic d K = Polynomial.X ^ n - 1 :=
    Polynomial.prod_cyclotomic_eq_X_pow_sub_one (NeZero.pos n) K
  have hP_ne : (Polynomial.X ^ n - 1 : K[X]) ≠ 0 :=
    (Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n)).ne_zero
  constructor
  · intro hnotcop
    set u : K[X] := EuclideanDomain.gcd (circulantPoly a) (Polynomial.X ^ n - 1)
    have hu_not_unit : ¬ IsUnit u := by rwa [EuclideanDomain.gcd_isUnit_iff]
    have hu_ne : u ≠ 0 := fun h0 ↦
      hP_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right (circulantPoly a) _))
    obtain ⟨g, hg_irr, hg_dvd_u⟩ := WfDvdMonoid.exists_irreducible_factor hu_not_unit hu_ne
    have hg_prime : Prime g := UniqueFactorizationMonoid.irreducible_iff_prime.mp hg_irr
    have hg_dvd_P : g ∣ ∏ d ∈ n.divisors, Polynomial.cyclotomic d K := by
      rw [hprod]
      exact hg_dvd_u.trans (EuclideanDomain.gcd_dvd_right _ _)
    obtain ⟨d, hd, hg_dvd_cyc⟩ := (hg_prime.dvd_finsetProd_iff _).mp hg_dvd_P
    exact ⟨d, hd, g, hg_irr, hg_dvd_cyc, hg_dvd_u.trans (EuclideanDomain.gcd_dvd_left _ _)⟩
  · rintro ⟨d, hd, g, hg_irr, hg_dvd_cyc, hg_dvd_a⟩ hcop
    have hg_dvd_P : g ∣ Polynomial.X ^ n - 1 := by
      rw [← hprod]
      exact hg_dvd_cyc.trans (Finset.dvd_prod_of_mem _ hd)
    exact hg_irr.not_isUnit (hcop.isUnit_of_dvd' hg_dvd_a hg_dvd_P)

end FieldCorollaries

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma natDegree_gcd_eq_of_dvd {K : Type*} [Field K] [DecidableEq K] {f g : K[X]}
    (hf : f ≠ 0) (hfg : f ∣ g) :
    (EuclideanDomain.gcd f g).natDegree = f.natDegree := by
  have h1 : EuclideanDomain.gcd f g ∣ f := EuclideanDomain.gcd_dvd_left f g
  have h2 : f ∣ EuclideanDomain.gcd f g := EuclideanDomain.dvd_gcd dvd_rfl hfg
  have hne : EuclideanDomain.gcd f g ≠ 0 := fun h0 ↦ hf (zero_dvd_iff.mp (h0 ▸ h1))
  exact le_antisymm (Polynomial.natDegree_le_of_dvd h1 hf)
    (Polynomial.natDegree_le_of_dvd h2 hne)

/-- Non-vacuity witness over `ℚ`: for `n = 3`, the identity generator `(1, 0, 0)` gives a
nonsingular row-circulant matrix of rank `3`, while the all-ones generator `(1, 1, 1)` gives a
singular row-circulant matrix of rank `1`, and `(1, -1, 0)` gives a singular row-circulant matrix
of rank `2`. -/
theorem rowCirculant_fin3_rat_rank_witness :
    let e0 : Fin 3 → ℚ := Pi.single 0 1
    let ones : Fin 3 → ℚ := fun _ ↦ 1
    let diff : Fin 3 → ℚ := ![1, -1, 0]
    (rowCirculant e0).rank = 3 ∧ IsUnit (rowCirculant e0) ∧
    (rowCirculant ones).rank = 1 ∧ (rowCirculant ones).det = 0 ∧
    (rowCirculant diff).rank = 2 ∧ (rowCirculant diff).det = 0 := by
  intro e0 ones diff
  have he0_unit : IsUnit (rowCirculant e0) := by
    rw [rowCirculant_single_one]; exact isUnit_one
  have he0_rank : (rowCirculant e0).rank = 3 := by
    rw [rowCirculant_single_one, Matrix.rank_one, Fintype.card_fin]
  have hones_deg2 : (circulantPoly ones).natDegree = 2 := by
    rw [circulantPoly_const_one, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    have h2 : (Polynomial.X ^ 2 + Polynomial.X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
    simpa [add_comm, add_left_comm, add_assoc] using h2
  have hones_ne : circulantPoly ones ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.natDegree_zero] at hones_deg2; omega
  have hones_dvd : circulantPoly ones ∣ (Polynomial.X ^ 3 - 1 : ℚ[X]) :=
    ⟨Polynomial.X - 1, by rw [← X_sub_one_mul_circulantPoly_const_one 3]; ring⟩
  have hones_det : (rowCirculant ones).det = 0 := by
    rw [det_rowCirculant_eq_zero_iff_not_isCoprime]
    intro hcop
    have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit (hcop.isUnit_of_dvd' dvd_rfl hones_dvd)
    omega
  have hones_rank : (rowCirculant ones).rank = 1 := by
    rw [rank_rowCirculant_eq_sub_natDegree_gcd, natDegree_gcd_eq_of_dvd hones_ne hones_dvd,
      hones_deg2]
  have hdiff_poly : circulantPoly diff = -(Polynomial.X - 1 : ℚ[X]) := by
    ext k
    rw [coeff_circulantPoly]
    match k with
    | 0 => simp [diff]
    | 1 => simp [diff, Polynomial.coeff_one]
    | 2 => simp [diff, Polynomial.coeff_one, Polynomial.coeff_X]
    | k + 3 =>
      have hk : ¬ k + 3 < 3 := by omega
      simp [hk, Polynomial.coeff_one, Polynomial.coeff_X]
  have hdiff_dvd : -(Polynomial.X - 1 : ℚ[X]) ∣ Polynomial.X ^ 3 - 1 := by
    rw [neg_dvd]
    exact ⟨circulantPoly ones, (X_sub_one_mul_circulantPoly_const_one 3).symm⟩
  have hdiff_deg1 : (-(Polynomial.X - 1 : ℚ[X])).natDegree = 1 := by
    rw [Polynomial.natDegree_neg]; compute_degree!
  have hdiff_ne : -(Polynomial.X - 1 : ℚ[X]) ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.natDegree_zero] at hdiff_deg1; omega
  have hdiff_det : (rowCirculant diff).det = 0 := by
    rw [det_rowCirculant_eq_zero_iff_not_isCoprime, hdiff_poly]
    intro hcop
    have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit (hcop.isUnit_of_dvd' dvd_rfl hdiff_dvd)
    omega
  have hdiff_rank : (rowCirculant diff).rank = 2 := by
    rw [rank_rowCirculant_eq_sub_natDegree_gcd, hdiff_poly,
      natDegree_gcd_eq_of_dvd hdiff_ne hdiff_dvd, hdiff_deg1]
  exact ⟨he0_rank, he0_unit, hones_rank, hones_det, hdiff_rank, hdiff_det⟩

/-- Non-vacuity and sharpness witness in characteristic `3`: over `ZMod 3`, the `3 × 3`
row-circulant matrix with first row `(1, 1, 1)` is singular (row sum `0`), whereas `(1, 1, 0)` is
invertible (row sum `2 ≠ 0`). -/
theorem rowCirculant_fin3_zmod3_witness :
    let ones : Fin 3 → ZMod 3 := fun _ ↦ 1
    let two : Fin 3 → ZMod 3 := ![1, 1, 0]
    (rowCirculant ones).det = 0 ∧ IsUnit (rowCirculant two) := by
  intro ones two
  have hprime : Nat.Prime 3 := by decide
  have hones : (rowCirculant ones).det = 0 :=
    (det_rowCirculant_eq_zero_iff_sum_eq_zero_of_charP_prime_pow
      (K := ZMod 3) (p := 3) hprime (s := 1) (ones : Fin (3 ^ 1) → ZMod 3)).mpr
      (by decide)
  have htwo : IsUnit (rowCirculant two) :=
    (isUnit_rowCirculant_iff_sum_ne_zero_of_charP_prime_pow
      (K := ZMod 3) (p := 3) hprime (s := 1) (two : Fin (3 ^ 1) → ZMod 3)).mpr
      (by decide)
  exact ⟨hones, htwo⟩

end Witnesses

end Matrix
