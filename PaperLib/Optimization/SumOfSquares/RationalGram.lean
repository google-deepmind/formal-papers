module

public import PaperLib.Optimization.SumOfSquares.GramMatrix
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.SumFourSquares
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Rational Gram Matrices, Hillar's Theorem, and Rational Sum-of-Squares Extraction

This module develops Hillar's Rational Gram Matrix Theorem (Hillar 2009) and rational
sum-of-squares extraction from positive definite Gram matrices, extending
`PaperLib.Optimization.SumOfSquares.GramMatrix` over arbitrary commutative semirings and `ℚ`:

1. **Generalized and homogeneous Gram polynomials**: `gramPolyOver R Q` on `BoundedDegreeIndex σ d`
   (matching `gramPoly Q` definitionally over `ℝ`), `map_gramPolyOver`, the exact-degree index
   `HomogeneousIndex σ d` with embedding `homogeneousIndexEmbedding`, `homGramPolyOver R Q`,
   zero-padded extension `extendHomGramMatrix`, and homogeneity `homGramPolyOver_isHomogeneous`.
2. **Openness of `Matrix.PosDef`**: `exists_pos_forall_posDef_of_abs_sub_lt` gives an entrywise
   `|B i j - A i j| < ε` neighborhood of positive definite symmetric real matrices.
3. **Hillar's Theorem**: `exists_rat_posDef_of_real_posDef_linear` produces rational positive
   definite solutions to rational linear matrix systems from real positive definite solutions,
   yielding `exists_rat_posDef_gramPolyOver_of_real_posDef` and
   `exists_rat_posDef_homGramPolyOver_of_real_posDef`.
4. **Rational Schur-complement $U^\top D U$ factorization and rational SOS extraction**:
   strong-induction Schur complements over any linearly ordered field `K` yield
   `exists_unitUpperTriangular_mul_diagonal_of_posDef`, `exists_pos_sum_smul_vecMulVec_of_posDef`,
   positive diagonal-weighted SOS decompositions, and (via Lagrange's four-squares theorem)
   rational `IsSumSq` extraction for bounded-degree and homogeneous polynomials admitting positive
   definite Gram matrices.
5. **Nontrivial `Fin 2` witnesses**: rational positive definite Gram-matrix and `IsSumSq` witnesses
   for `X 0 ^ 2 + X 1 ^ 2`, and the sharpness check that `X 0 ^ 2` admits no positive definite
   homogeneous degree-`1` Gram matrix in `Fin 2`.

## Main declarations

- `Optimization.SumOfSquares.gramPolyOver`,
  `Optimization.SumOfSquares.gramPolyOver_real_eq_gramPoly`,
  `Optimization.SumOfSquares.map_gramPolyOver`, `Optimization.SumOfSquares.HomogeneousIndex`,
  `Optimization.SumOfSquares.homogeneousIndexEmbedding`,
  `Optimization.SumOfSquares.homGramPolyOver`, `Optimization.SumOfSquares.extendHomGramMatrix`,
  `Optimization.SumOfSquares.gramPolyOver_extendHomGramMatrix`,
  `Optimization.SumOfSquares.homGramPolyOver_isHomogeneous`.
- `Optimization.SumOfSquares.exists_pos_forall_posDef_of_abs_sub_lt`,
  `Optimization.SumOfSquares.exists_rat_posDef_of_real_posDef_linear`,
  `Optimization.SumOfSquares.exists_rat_posDef_gramPolyOver_of_real_posDef`,
  `Optimization.SumOfSquares.exists_rat_posDef_homGramPolyOver_of_real_posDef`.
- `Optimization.SumOfSquares.exists_unitUpperTriangular_mul_diagonal_of_posDef`,
  `Optimization.SumOfSquares.exists_pos_sum_smul_vecMulVec_of_posDef`,
  `Optimization.SumOfSquares.rat_exists_sum_four_squares_of_nonneg`,
  `Optimization.SumOfSquares.rat_isSumSq_of_nonneg`,
  `Optimization.SumOfSquares.exists_pos_weighted_sq_gramPolyOver_of_posDef`,
  `Optimization.SumOfSquares.exists_pos_weighted_sq_homGramPolyOver_of_posDef`,
  `Optimization.SumOfSquares.isSumSq_gramPolyOver_of_posDef`,
  `Optimization.SumOfSquares.isSumSq_homGramPolyOver_of_posDef`,
  `Optimization.SumOfSquares.isSumSq_of_exists_rat_posDef_gramPolyOver`,
  `Optimization.SumOfSquares.isSumSq_of_exists_real_posDef_gramPolyOver`,
  `Optimization.SumOfSquares.isSumSq_of_exists_rat_posDef_homGramPolyOver`,
  `Optimization.SumOfSquares.isSumSq_of_exists_real_posDef_homGramPolyOver`,
  `Optimization.SumOfSquares.exists_hom_sq_sum_of_exists_real_posDef_homGramPolyOver`.
- `Optimization.SumOfSquares.exists_rat_posDef_homGramPolyOver_X_zero_sq_add_X_one_sq`,
  `Optimization.SumOfSquares.isSumSq_rat_X_zero_sq_add_X_one_sq`,
  `Optimization.SumOfSquares.not_exists_posDef_homGramPolyOver_X_zero_sq`.

## References

* Santiago Laplagne, *Sum of squares decomposition of positive polynomials with rational
  coefficients*, arXiv:2312.16801 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MvPolynomial
open scoped Matrix

namespace Optimization.SumOfSquares

/-! ### Generalized bounded-degree and homogeneous Gram polynomials -/

private noncomputable def indexedGramPoly (R : Type*) [CommSemiring R] {σ ι : Type*} [Fintype ι]
    (e : ι → σ →₀ ℕ) (Q : Matrix ι ι R) : MvPolynomial σ R :=
  ∑ α, ∑ β, C (Q α β) * monomial (e α + e β) 1

private lemma indexedGramPoly_add {R : Type*} [CommSemiring R] {σ ι : Type*} [Fintype ι]
    (e : ι → σ →₀ ℕ) (Q₁ Q₂ : Matrix ι ι R) :
    indexedGramPoly R e (Q₁ + Q₂) = indexedGramPoly R e Q₁ + indexedGramPoly R e Q₂ := by
  simp only [indexedGramPoly, Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]

private lemma indexedGramPoly_smul {R : Type*} [CommSemiring R] {σ ι : Type*} [Fintype ι]
    (e : ι → σ →₀ ℕ) (c : R) (Q : Matrix ι ι R) :
    indexedGramPoly R e (c • Q) = c • indexedGramPoly R e Q := by
  simp only [indexedGramPoly, Matrix.smul_apply, smul_eq_mul, map_mul, Finset.smul_sum,
    smul_eq_C_mul, mul_assoc]

private lemma indexedGramPoly_sum {R : Type*} [CommSemiring R] {σ ι κ : Type*} [Fintype ι]
    (e : ι → σ →₀ ℕ) (s : Finset κ) (Q : κ → Matrix ι ι R) :
    indexedGramPoly R e (∑ i ∈ s, Q i) = ∑ i ∈ s, indexedGramPoly R e (Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [indexedGramPoly]
  | insert a s ha ih => rw [Finset.sum_insert ha, indexedGramPoly_add, ih, Finset.sum_insert ha]

private lemma indexedGramPoly_vecMulVec {R : Type*} [CommSemiring R] {σ ι : Type*} [Fintype ι]
    (e : ι → σ →₀ ℕ) (c : ι → R) :
    indexedGramPoly R e (Matrix.vecMulVec c c) = (∑ α, C (c α) * monomial (e α) 1) ^ 2 := by
  rw [indexedGramPoly, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Matrix.vecMulVec_apply, map_mul, ← one_mul (1 : R), ← monomial_mul_monomial]; ac_rfl

private lemma coeff_indexedGramPoly {R : Type*} [CommSemiring R] {σ ι : Type*} [DecidableEq σ]
    [Fintype ι] (e : ι → σ →₀ ℕ) (Q : Matrix ι ι R) (γ : σ →₀ ℕ) :
    (indexedGramPoly R e Q).coeff γ = ∑ α, ∑ β, if e α + e β = γ then Q α β else 0 := by
  simp only [indexedGramPoly, coeff_sum, C_mul_monomial, mul_one, coeff_monomial]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ if_congr eq_comm rfl rfl

private lemma map_indexedGramPoly {R S : Type*} [CommSemiring R] [CommSemiring S] {σ ι : Type*}
    [Fintype ι] (e : ι → σ →₀ ℕ) (f : R →+* S) (Q : Matrix ι ι R) :
    (indexedGramPoly R e Q).map f = indexedGramPoly S e (Q.map f) := by
  simp only [indexedGramPoly, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_monomial,
    map_one, Matrix.map_apply]

/-- The Gram polynomial `∑ α, ∑ β, C (Q α β) * monomial (α + β) 1` over a commutative semiring `R`
associated to `Q : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) R`. -/
noncomputable def gramPolyOver (R : Type*) [CommSemiring R] {σ : Type*} [Fintype σ] {d : ℕ}
    (Q : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) R) : MvPolynomial σ R :=
  ∑ α, ∑ β, C (Q α β) * monomial (α.val + β.val) 1

/-- Definitional formula for `Optimization.SumOfSquares.gramPolyOver`. -/
theorem gramPolyOver_def (R : Type*) [CommSemiring R] {σ : Type*} [Fintype σ] {d : ℕ}
    (Q : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) R) :
    gramPolyOver R Q = ∑ α, ∑ β, C (Q α β) * monomial (α.val + β.val) 1 := rfl

/-- Over `ℝ`, `gramPolyOver ℝ Q` coincides definitionally with `gramPoly Q`. -/
theorem gramPolyOver_real_eq_gramPoly {σ : Type*} [Fintype σ] {d : ℕ}
    (Q : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) ℝ) :
    gramPolyOver ℝ Q = gramPoly Q := rfl

/-- The Gram polynomial of the zero matrix over `R` is `0`. -/
@[simp] theorem gramPolyOver_zero (R : Type*) [CommSemiring R] {σ : Type*} [Fintype σ] (d : ℕ) :
    gramPolyOver R (0 : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) R) = 0 := by
  simp [gramPolyOver_def]

section GramPolyOverAPI
variable {R S : Type*} [CommSemiring R] [CommSemiring S] {σ : Type*} [Fintype σ] {d : ℕ}

/-- `gramPolyOver` is additive in the Gram matrix. -/
@[simp] theorem gramPolyOver_add
    (Q₁ Q₂ : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) R) :
    gramPolyOver R (Q₁ + Q₂) = gramPolyOver R Q₁ + gramPolyOver R Q₂ :=
  indexedGramPoly_add Subtype.val Q₁ Q₂

/-- `gramPolyOver` is homogeneous under `R`-scalar multiplication. -/
@[simp] theorem gramPolyOver_smul (c : R)
    (Q : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) R) :
    gramPolyOver R (c • Q) = c • gramPolyOver R Q :=
  indexedGramPoly_smul Subtype.val c Q

/-- `gramPolyOver` commutes with finite sums of matrices. -/
theorem gramPolyOver_sum {ι : Type*} (s : Finset ι)
    (Q : ι → Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) R) :
    gramPolyOver R (∑ i ∈ s, Q i) = ∑ i ∈ s, gramPolyOver R (Q i) :=
  indexedGramPoly_sum Subtype.val s Q

/-- The Gram polynomial of `vecMulVec c c` equals the square of the degree-`≤ d` polynomial. -/
theorem gramPolyOver_vecMulVec (c : BoundedDegreeIndex σ d → R) :
    gramPolyOver R (Matrix.vecMulVec c c) = (∑ α, C (c α) * monomial α.val 1) ^ 2 :=
  indexedGramPoly_vecMulVec Subtype.val c

/-- Monomial coefficient formula for `gramPolyOver R Q`. -/
theorem coeff_gramPolyOver [DecidableEq σ]
    (Q : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) R) (γ : σ →₀ ℕ) :
    (gramPolyOver R Q).coeff γ = ∑ α, ∑ β, if α.val + β.val = γ then Q α β else 0 :=
  coeff_indexedGramPoly Subtype.val Q γ

/-- Ring-homomorphism functoriality for `gramPolyOver`. -/
theorem map_gramPolyOver (f : R →+* S)
    (Q : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) R) :
    (gramPolyOver R Q).map f = gramPolyOver S (Q.map f) :=
  map_indexedGramPoly Subtype.val f Q

/-- Specialization of `map_gramPolyOver` to `algebraMap ℚ ℝ`. -/
theorem map_algebraMap_gramPolyOver
    (Q : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) ℚ) :
    (gramPolyOver ℚ Q).map (algebraMap ℚ ℝ) = gramPolyOver ℝ (Q.map (algebraMap ℚ ℝ)) :=
  map_gramPolyOver (algebraMap ℚ ℝ) Q

end GramPolyOverAPI

/-- Canonical subtype of exponent multi-indices `α : σ →₀ ℕ` of exact total degree `d`. -/
abbrev HomogeneousIndex (σ : Type*) (d : ℕ) := {α : σ →₀ ℕ // α.degree = d}

/-- For a finite variable set `[Fintype σ]`, `HomogeneousIndex σ d` is finite. -/
noncomputable instance instFintypeHomogeneousIndex {σ : Type*} [Fintype σ] (d : ℕ) :
    Fintype (HomogeneousIndex σ d) :=
  Set.Finite.fintype (s := {α : σ →₀ ℕ | α.degree = d}) <|
    (Finsupp.finite_of_degree_le d).subset fun _ h ↦ le_of_eq h

/-- Canonical embedding `HomogeneousIndex σ d ↪ BoundedDegreeIndex σ d`. -/
def homogeneousIndexEmbedding (σ : Type*) (d : ℕ) :
    HomogeneousIndex σ d ↪ BoundedDegreeIndex σ d where
  toFun α := ⟨α.val, α.property.le⟩
  inj' _ _ h := Subtype.ext (congrArg (Subtype.val : BoundedDegreeIndex σ d → σ →₀ ℕ) h)

/-- Definitional formula for `Optimization.SumOfSquares.homogeneousIndexEmbedding`. -/
theorem homogeneousIndexEmbedding_def (σ : Type*) (d : ℕ) (α : HomogeneousIndex σ d) :
    homogeneousIndexEmbedding σ d α = ⟨α.val, α.property.le⟩ := rfl

/-- Evaluation formula for `Optimization.SumOfSquares.homogeneousIndexEmbedding`. -/
@[simp, grind =] lemma homogeneousIndexEmbedding_apply (σ : Type*) (d : ℕ)
    (α : HomogeneousIndex σ d) : (homogeneousIndexEmbedding σ d α).val = α.val := rfl

/-- The homogeneous Gram polynomial `∑ α, ∑ β, C (Q α β) * monomial (α + β) 1` over `R`. -/
noncomputable def homGramPolyOver (R : Type*) [CommSemiring R] {σ : Type*} [Fintype σ] {d : ℕ}
    (Q : Matrix (HomogeneousIndex σ d) (HomogeneousIndex σ d) R) : MvPolynomial σ R :=
  ∑ α, ∑ β, C (Q α β) * monomial (α.val + β.val) 1

/-- Definitional formula for `Optimization.SumOfSquares.homGramPolyOver`. -/
theorem homGramPolyOver_def (R : Type*) [CommSemiring R] {σ : Type*} [Fintype σ] {d : ℕ}
    (Q : Matrix (HomogeneousIndex σ d) (HomogeneousIndex σ d) R) :
    homGramPolyOver R Q = ∑ α, ∑ β, C (Q α β) * monomial (α.val + β.val) 1 := rfl

/-- The homogeneous Gram polynomial of the zero matrix over `R` is `0`. -/
@[simp] theorem homGramPolyOver_zero (R : Type*) [CommSemiring R] {σ : Type*} [Fintype σ]
    (d : ℕ) :
    homGramPolyOver R (0 : Matrix (HomogeneousIndex σ d) (HomogeneousIndex σ d) R) = 0 := by
  simp [homGramPolyOver_def]

section HomGramPolyOverAPI
variable {R S : Type*} [CommSemiring R] [CommSemiring S] {σ : Type*} [Fintype σ] {d : ℕ}

/-- `homGramPolyOver` is additive in the Gram matrix. -/
@[simp] theorem homGramPolyOver_add
    (Q₁ Q₂ : Matrix (HomogeneousIndex σ d) (HomogeneousIndex σ d) R) :
    homGramPolyOver R (Q₁ + Q₂) = homGramPolyOver R Q₁ + homGramPolyOver R Q₂ :=
  indexedGramPoly_add Subtype.val Q₁ Q₂

/-- `homGramPolyOver` is homogeneous under `R`-scalar multiplication. -/
@[simp] theorem homGramPolyOver_smul (c : R)
    (Q : Matrix (HomogeneousIndex σ d) (HomogeneousIndex σ d) R) :
    homGramPolyOver R (c • Q) = c • homGramPolyOver R Q :=
  indexedGramPoly_smul Subtype.val c Q

/-- `homGramPolyOver` commutes with finite sums of matrices. -/
theorem homGramPolyOver_sum {ι : Type*} (s : Finset ι)
    (Q : ι → Matrix (HomogeneousIndex σ d) (HomogeneousIndex σ d) R) :
    homGramPolyOver R (∑ i ∈ s, Q i) = ∑ i ∈ s, homGramPolyOver R (Q i) :=
  indexedGramPoly_sum Subtype.val s Q

/-- The homogeneous Gram polynomial of `vecMulVec c c` equals the square of the degree-`d` form. -/
theorem homGramPolyOver_vecMulVec (c : HomogeneousIndex σ d → R) :
    homGramPolyOver R (Matrix.vecMulVec c c) = (∑ α, C (c α) * monomial α.val 1) ^ 2 :=
  indexedGramPoly_vecMulVec Subtype.val c

/-- Monomial coefficient formula for `homGramPolyOver R Q`. -/
theorem coeff_homGramPolyOver [DecidableEq σ]
    (Q : Matrix (HomogeneousIndex σ d) (HomogeneousIndex σ d) R) (γ : σ →₀ ℕ) :
    (homGramPolyOver R Q).coeff γ = ∑ α, ∑ β, if α.val + β.val = γ then Q α β else 0 :=
  coeff_indexedGramPoly Subtype.val Q γ

/-- Ring-homomorphism functoriality for `homGramPolyOver`. -/
theorem map_homGramPolyOver (f : R →+* S)
    (Q : Matrix (HomogeneousIndex σ d) (HomogeneousIndex σ d) R) :
    (homGramPolyOver R Q).map f = homGramPolyOver S (Q.map f) :=
  map_indexedGramPoly Subtype.val f Q

/-- Every homogeneous Gram polynomial `homGramPolyOver R Q` is homogeneous of degree `2 * d`. -/
theorem homGramPolyOver_isHomogeneous
    (Q : Matrix (HomogeneousIndex σ d) (HomogeneousIndex σ d) R) :
    (homGramPolyOver R Q).IsHomogeneous (2 * d) := by
  rw [homGramPolyOver_def]
  refine IsHomogeneous.sum _ _ _ fun α _ ↦ IsHomogeneous.sum _ _ _ fun β _ ↦ ?_
  rw [C_mul_monomial, mul_one]
  exact isHomogeneous_monomial (Q α β) (by rw [map_add, α.property, β.property, two_mul])

end HomGramPolyOverAPI

/-- Zero-padded extension of a homogeneous Gram matrix to `BoundedDegreeIndex σ d`. -/
def extendHomGramMatrix {R : Type*} [Zero R] {σ : Type*} {d : ℕ}
    (Q : Matrix (HomogeneousIndex σ d) (HomogeneousIndex σ d) R) :
    Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) R :=
  Matrix.of fun α β ↦
    if h : α.val.degree = d ∧ β.val.degree = d then Q ⟨α.val, h.1⟩ ⟨β.val, h.2⟩ else 0

/-- Definitional formula for `Optimization.SumOfSquares.extendHomGramMatrix`. -/
theorem extendHomGramMatrix_def {R : Type*} [Zero R] {σ : Type*} {d : ℕ}
    (Q : Matrix (HomogeneousIndex σ d) (HomogeneousIndex σ d) R) :
    extendHomGramMatrix Q = Matrix.of fun α β ↦
      if h : α.val.degree = d ∧ β.val.degree = d then Q ⟨α.val, h.1⟩ ⟨β.val, h.2⟩ else 0 := rfl

/-- Restricting `extendHomGramMatrix Q` along `homogeneousIndexEmbedding σ d` recovers `Q`. -/
@[simp] theorem submatrix_extendHomGramMatrix {R : Type*} [Zero R] {σ : Type*} {d : ℕ}
    (Q : Matrix (HomogeneousIndex σ d) (HomogeneousIndex σ d) R) :
    (extendHomGramMatrix Q).submatrix
        (homogeneousIndexEmbedding σ d) (homogeneousIndexEmbedding σ d) = Q := by
  ext α β; simp [extendHomGramMatrix_def, α.property, β.property]

/-- A bounded-degree Gram matrix supported on exact degree `d` has Gram polynomial equal to the
homogeneous Gram polynomial of its restriction along `homogeneousIndexEmbedding σ d`. -/
theorem gramPolyOver_eq_homGramPolyOver_submatrix {R : Type*} [CommSemiring R] {σ : Type*}
    [Fintype σ] {d : ℕ}
    (Q : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) R)
    (hQ : ∀ α β, α.val.degree ≠ d ∨ β.val.degree ≠ d → Q α β = 0) :
    gramPolyOver R Q =
      homGramPolyOver R
        (Q.submatrix (homogeneousIndexEmbedding σ d) (homogeneousIndexEmbedding σ d)) := by
  classical
  let e := homogeneousIndexEmbedding σ d
  have hsum : ∀ (g : BoundedDegreeIndex σ d → MvPolynomial σ R),
      (∀ α, α.val.degree ≠ d → g α = 0) → ∑ α, g α = ∑ α, g (e α) := fun g hg ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map]
    exact fun α _ hα ↦ hg α fun hd ↦ hα (Finset.mem_map.mpr ⟨⟨α.val, hd⟩, Finset.mem_univ _, rfl⟩)
  rw [gramPolyOver_def, homGramPolyOver_def,
    hsum (fun α ↦ ∑ β, C (Q α β) * monomial (α.val + β.val) 1) fun α hα ↦
      Finset.sum_eq_zero fun β _ ↦ by simp [hQ α β (.inl hα)]]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [hsum (fun β ↦ C (Q (e α) β) * monomial ((e α).val + β.val) 1) fun β hβ ↦ by
    simp [hQ (e α) β (.inr hβ)]]
  rfl

/-- Zero-padding a homogeneous Gram matrix preserves its Gram polynomial. -/
@[simp] theorem gramPolyOver_extendHomGramMatrix {R : Type*} [CommSemiring R] {σ : Type*}
    [Fintype σ] {d : ℕ}
    (Q : Matrix (HomogeneousIndex σ d) (HomogeneousIndex σ d) R) :
    gramPolyOver R (extendHomGramMatrix Q) = homGramPolyOver R Q := by
  rw [gramPolyOver_eq_homGramPolyOver_submatrix, submatrix_extendHomGramMatrix]
  intro α β h; simp only [extendHomGramMatrix_def, Matrix.of_apply]
  split_ifs with h'
  · exact h.elim (absurd h'.1) (absurd h'.2)
  · rfl

/-! ### Openness of `Matrix.PosDef` in symmetric real matrices -/

/-- **Openness of `Matrix.PosDef` in symmetric real matrices**: for any finite index type `ι` and
positive definite `A : Matrix ι ι ℝ`, there exists `ε > 0` such that every symmetric real matrix
`B` satisfying `∀ i j, |B i j - A i j| < ε` is positive definite. -/
theorem exists_pos_forall_posDef_of_abs_sub_lt {ι : Type*} [Finite ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∃ ε > 0, ∀ B : Matrix ι ι ℝ, B.IsSymm → (∀ i j, |B i j - A i j| < ε) → B.PosDef := by
  cases nonempty_fintype ι
  let As := Matrix.SymmFrobenius.ofIsSymm A (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian)
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.mp isOpen_interior As (ProperCone.mem_interior_psdCone_iff.mpr hA)
  let c : ℝ := (Fintype.card ι : ℝ) + 1
  have hc_pos : 0 < c := by dsimp [c]; positivity
  refine ⟨δ / c, div_pos hδ hc_pos, fun B hB hclose ↦ ?_⟩
  let Bs := Matrix.SymmFrobenius.ofIsSymm B hB
  have hdist : dist Bs As < δ := by
    rw [dist_eq_norm]
    have hsq : ‖Bs - As‖ ^ 2 < δ ^ 2 := by
      rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq]
      calc ∑ i : ι, ∑ j : ι, (Bs - As).toMatrix i j ^ 2
        _ ≤ ∑ _i : ι, ∑ _j : ι, (δ / c) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              have hsub : (Bs - As).toMatrix i j = B i j - A i j := rfl
              rw [hsub, ← sq_abs]
              exact sq_le_sq' (by linarith [abs_nonneg (B i j - A i j), hclose i j]) (hclose i j).le
        _ = ((Fintype.card ι : ℝ) * (δ / c)) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        _ < (c * (δ / c)) ^ 2 :=
            pow_lt_pow_left₀ (mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hδ hc_pos))
              (by positivity) two_ne_zero
        _ = δ ^ 2 := by rw [mul_div_cancel₀ _ hc_pos.ne']
    nlinarith [norm_nonneg (Bs - As)]
  exact ProperCone.mem_interior_psdCone_iff.mp (hball hdist)

/-! ### Hillar's Rational Gram Matrix Theorem -/

private lemma linear_sum_map_rat_linear {ι : Type*} [Fintype ι] (φ : ℝ →ₗ[ℚ] ℚ)
    (c : ι → ι → ℚ) (M : Matrix ι ι ℝ) :
    ∑ i, ∑ j, c i j * M.map φ i j = φ (∑ i, ∑ j, (c i j : ℝ) * M i j) := by
  simp only [Matrix.map_apply, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [← Rat.smul_def, map_smul, smul_eq_mul]

private lemma basis_repr_matrix_entry {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ) :
    let B := Module.Basis.ofVectorSpace ℚ ℝ
    let s := Finset.univ.biUnion fun p : ι × ι ↦ (B.repr (D p.1 p.2)).support
    ∀ i j, D i j = ∑ t ∈ s, (D.map (fun x ↦ B.coord t x) i j : ℝ) * B t := by
  classical
  intro B s i j
  have hsub := Finset.subset_biUnion_of_mem (fun p : ι × ι ↦ (B.repr (D p.1 p.2)).support)
    (Finset.mem_univ (i, j))
  have hsum : ∑ t ∈ (B.repr (D i j)).support, (B.repr (D i j) t : ℝ) * B t = D i j := by
    have hlc := B.linearCombination_repr (D i j)
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlc; simpa [Rat.smul_def] using hlc
  rw [← hsum]
  exact Finset.sum_subset hsub fun t _ ht ↦ by simp [Finsupp.notMem_support_iff.mp ht]

/-- **Hillar's Rational Density Theorem for Symmetric Linear Systems**: if a family of rational
linear equations `∑ i, ∑ j, c k i j * X i j = b k` on `ι × ι` matrices admits a positive definite
real solution `A : Matrix ι ι ℝ`, then it admits a positive definite rational solution `Q`. -/
theorem exists_rat_posDef_of_real_posDef_linear {ι κ : Type*} [Fintype ι]
    (c : κ → ι → ι → ℚ) (b : κ → ℚ) {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (hlin : ∀ k, ∑ i, ∑ j, (c k i j : ℝ) * A i j = (b k : ℝ)) :
    ∃ Q : Matrix ι ι ℚ, Q.PosDef ∧ ∀ k, ∑ i, ∑ j, c k i j * Q i j = b k := by
  classical
  have hA_symm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  obtain ⟨π, hπ⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℝ).injective)
  have hπ_rat : ∀ q : ℚ, π (q : ℝ) = q := LinearMap.ext_iff.mp hπ
  set A₀ : Matrix ι ι ℚ := A.map π
  have hA₀_symm : A₀.IsSymm := Matrix.ext fun i j ↦ by
    simpa [A₀] using congrArg π (congrFun (congrFun hA_symm i) j)
  have hA₀_lin : ∀ k, ∑ i, ∑ j, c k i j * A₀ i j = b k := fun k ↦ by
    rw [linear_sum_map_rat_linear π (c k) A, hlin k, hπ_rat]
  set D : Matrix ι ι ℝ := A - A₀.map (algebraMap ℚ ℝ)
  have hD_symm : D.IsSymm := hA_symm.sub <| Matrix.ext fun i j ↦ by
    simpa using congrArg (algebraMap ℚ ℝ) (congrFun (congrFun hA₀_symm i) j)
  have hD_lin : ∀ k, ∑ i, ∑ j, (c k i j : ℝ) * D i j = 0 := fun k ↦ by
    have hA₀r : ∑ i, ∑ j, (c k i j : ℝ) * (A₀ i j : ℝ) = (b k : ℝ) := by
      rw [← hA₀_lin k]; simp [Rat.cast_sum, Rat.cast_mul]
    calc ∑ i, ∑ j, (c k i j : ℝ) * D i j
      _ = (∑ i, ∑ j, (c k i j : ℝ) * A i j) - ∑ i, ∑ j, (c k i j : ℝ) * (A₀ i j : ℝ) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
            change (c k i j : ℝ) * (A i j - (A₀ i j : ℝ)) = _; ring
      _ = 0 := by rw [hlin k, hA₀r, sub_self]
  set B := Module.Basis.ofVectorSpace ℚ ℝ
  set s := Finset.univ.biUnion fun p : ι × ι ↦ (B.repr (D p.1 p.2)).support
  set E : Module.Basis.ofVectorSpaceIndex ℚ ℝ → Matrix ι ι ℚ := fun t ↦ D.map (B.coord t)
  have hE_symm : ∀ t, (E t).IsSymm := fun t ↦ Matrix.ext fun i j ↦ by
    simpa [E] using congrArg (B.coord t) (congrFun (congrFun hD_symm i) j)
  have hE_lin : ∀ t k, ∑ i, ∑ j, c k i j * E t i j = 0 := fun t k ↦ by
    rw [linear_sum_map_rat_linear (B.coord t) (c k) D, hD_lin k, map_zero]
  have hD_repr : ∀ i j, D i j = ∑ t ∈ s, (E t i j : ℝ) * B t := basis_repr_matrix_entry D
  obtain ⟨ε, hε, hopen⟩ := exists_pos_forall_posDef_of_abs_sub_lt hA
  let m : Module.Basis.ofVectorSpaceIndex ℚ ℝ → ℝ :=
    fun t ↦ 1 + ∑ i : ι, ∑ j : ι, |(E t i j : ℝ)|
  have hm_pos : ∀ t, 0 < m t := fun t ↦ add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hm_ge : ∀ t i j, |(E t i j : ℝ)| ≤ m t := fun t i j ↦ by
    have h1 := Finset.single_le_sum (f := fun j' ↦ |(E t i j' : ℝ)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun i' ↦ ∑ j', |(E t i' j' : ℝ)|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    dsimp [m]; linarith
  let N : ℝ := (s.card : ℝ) + 1
  have hN_pos : 0 < N := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have hq_exists : ∀ t, ∃ q : ℚ, |(q : ℝ) - B t| < ε / (N * m t) := fun t ↦ by
    have hδ : 0 < ε / (N * m t) := div_pos hε (mul_pos hN_pos (hm_pos t))
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show B t - ε / (N * m t) < B t + ε / (N * m t) by
      linarith)
    exact ⟨q, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hq_exists
  set Q : Matrix ι ι ℚ := A₀ + ∑ t ∈ s, q t • E t
  have hQ_symm : Q.IsSymm := hA₀_symm.add <| Matrix.ext fun i j ↦ by
    simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hEij : E t j i = E t i j := congrFun (congrFun (hE_symm t) i) j; rw [hEij]
  have hQ_lin : ∀ k, ∑ i, ∑ j, c k i j * Q i j = b k := fun k ↦ by
    have hpart : ∑ i, ∑ j, c k i j * (∑ t ∈ s, q t • E t) i j = 0 := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      calc ∑ i, ∑ j, ∑ t ∈ s, c k i j * (q t * E t i j)
        _ = ∑ i, ∑ t ∈ s, ∑ j, c k i j * (q t * E t i j) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ t ∈ s, q t * (∑ i, ∑ j, c k i j * E t i j) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := Finset.sum_eq_zero fun t _ ↦ by rw [hE_lin t k, mul_zero]
    simp only [Q, Matrix.add_apply, mul_add, Finset.sum_add_distrib, hA₀_lin k, hpart, add_zero]
  have hQ_real_symm : (Q.map (algebraMap ℚ ℝ)).IsSymm := Matrix.ext fun i j ↦ by
    simpa using congrArg (algebraMap ℚ ℝ) (congrFun (congrFun hQ_symm i) j)
  have hQ_close : ∀ i j, |(Q.map (algebraMap ℚ ℝ)) i j - A i j| < ε := fun i j ↦ by
    have hdiff : (Q.map (algebraMap ℚ ℝ)) i j - A i j =
        ∑ t ∈ s, ((q t : ℝ) - B t) * (E t i j : ℝ) := by
      have hA_eq : A i j = (A₀ i j : ℝ) + D i j := by
        change A i j = (A₀ i j : ℝ) + (A i j - (A₀ i j : ℝ)); ring
      have hQ_ij : (Q.map (algebraMap ℚ ℝ)) i j =
          (A₀ i j : ℝ) + ∑ t ∈ s, (q t : ℝ) * (E t i j : ℝ) := by
        rw [Matrix.map_apply]
        simp only [Q, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          map_add, map_sum, map_mul]; rfl
      rw [hA_eq, hD_repr i j, hQ_ij, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdiff]
    calc |∑ t ∈ s, ((q t : ℝ) - B t) * (E t i j : ℝ)|
      _ ≤ ∑ t ∈ s, |((q t : ℝ) - B t) * (E t i j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ s, (ε / N) := Finset.sum_le_sum fun t _ ↦ by
          rw [abs_mul]
          calc |(q t : ℝ) - B t| * |(E t i j : ℝ)|
            _ ≤ (ε / (N * m t)) * m t := mul_le_mul (hq t).le (hm_ge t i j) (abs_nonneg _)
                (div_nonneg hε.le (mul_pos hN_pos (hm_pos t)).le)
            _ = ε / N := by rw [div_mul_eq_div_div, div_mul_cancel₀ _ (hm_pos t).ne']
      _ = (s.card : ℝ) * (ε / N) := by simp
      _ < N * (ε / N) := mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε hN_pos)
      _ = ε := mul_div_cancel₀ _ hN_pos.ne'
  exact ⟨Q, (TauCeti.Matrix.posDef_map_ratCast_iff (K := ℝ)).mp (hopen _ hQ_real_symm hQ_close),
    hQ_lin⟩

private lemma exists_rat_posDef_indexedGramPoly_of_real_posDef {σ ι : Type*} [Fintype ι]
    (e : ι → σ →₀ ℕ) {f : MvPolynomial σ ℚ} {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (hAf : indexedGramPoly ℝ e A = f.map (algebraMap ℚ ℝ)) :
    ∃ Q : Matrix ι ι ℚ, Q.PosDef ∧ indexedGramPoly ℚ e Q = f := by
  classical
  let c : (σ →₀ ℕ) → ι → ι → ℚ := fun γ α β ↦ if e α + e β = γ then 1 else 0
  have hlin : ∀ γ, ∑ α, ∑ β, (c γ α β : ℝ) * A α β = (f.coeff γ : ℝ) := fun γ ↦ by
    have hcoeff := congrArg (fun p ↦ p.coeff γ) hAf
    rw [coeff_indexedGramPoly, MvPolynomial.coeff_map] at hcoeff
    rw [show (f.coeff γ : ℝ) = algebraMap ℚ ℝ (f.coeff γ) from rfl, ← hcoeff]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      dsimp [c]; split_ifs <;> simp
  obtain ⟨Q, hQ, hQlin⟩ := exists_rat_posDef_of_real_posDef_linear c f.coeff hA hlin
  refine ⟨Q, hQ, MvPolynomial.ext _ _ fun γ ↦ ?_⟩
  rw [coeff_indexedGramPoly, ← hQlin γ]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    dsimp [c]; split_ifs <;> simp

/-- **Hillar's Rational Gram Matrix Theorem (Bounded-Degree Form)**: if `f : MvPolynomial σ ℚ`
admits a positive definite real Gram matrix on `BoundedDegreeIndex σ d`, then `f` admits a positive
definite rational Gram matrix on `BoundedDegreeIndex σ d`. -/
theorem exists_rat_posDef_gramPolyOver_of_real_posDef {σ : Type*} [Fintype σ] {d : ℕ}
    {f : MvPolynomial σ ℚ}
    {A : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) ℝ}
    (hA : A.PosDef) (hAf : gramPolyOver ℝ A = f.map (algebraMap ℚ ℝ)) :
    ∃ Q : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) ℚ,
      Q.PosDef ∧ gramPolyOver ℚ Q = f :=
  exists_rat_posDef_indexedGramPoly_of_real_posDef Subtype.val hA hAf

/-- **Hillar's Rational Gram Matrix Theorem (Homogeneous Form)**: if `f : MvPolynomial σ ℚ` admits
a positive definite real homogeneous Gram matrix on `HomogeneousIndex σ d`, then `f` admits a
positive definite rational homogeneous Gram matrix on `HomogeneousIndex σ d`. -/
theorem exists_rat_posDef_homGramPolyOver_of_real_posDef {σ : Type*} [Fintype σ] {d : ℕ}
    {f : MvPolynomial σ ℚ}
    {A : Matrix (HomogeneousIndex σ d) (HomogeneousIndex σ d) ℝ}
    (hA : A.PosDef) (hAf : homGramPolyOver ℝ A = f.map (algebraMap ℚ ℝ)) :
    ∃ Q : Matrix (HomogeneousIndex σ d) (HomogeneousIndex σ d) ℚ,
      Q.PosDef ∧ homGramPolyOver ℚ Q = f :=
  exists_rat_posDef_indexedGramPoly_of_real_posDef Subtype.val hA hAf

/-! ### Rational Schur-complement $U^\top D U$ factorization and SOS extraction -/

private lemma totalDegree_finset_sum_over_le {R : Type*} [CommSemiring R] {σ ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ R) {n : ℕ} (hf : ∀ i ∈ s, (f i).totalDegree ≤ n) :
    (∑ i ∈ s, f i).totalDegree ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans <|
      max_le (hf a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section OrderedFieldSchur
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [StarRing K] [TrivialStar K]

/-- **Schur-Complement $U^\top D U$ Factorization over Linearly Ordered Fields**: every positive
definite `Q : Matrix (Fin n) (Fin n) K` factors as `Q = Uᵀ * diagonal d * U` where `U` is unit
upper triangular (`U.IsUpperTriangular`, `U i i = 1`) and `0 < d i` for every `i`. -/
theorem exists_unitUpperTriangular_mul_diagonal_of_posDef :
    ∀ {n : ℕ} {Q : Matrix (Fin n) (Fin n) K}, Q.PosDef →
      ∃ (U : Matrix (Fin n) (Fin n) K) (d : Fin n → K),
        U.IsUpperTriangular ∧ (∀ i, U i i = 1) ∧ (∀ i, 0 < d i) ∧
        Q = Uᵀ * Matrix.diagonal d * U
  | 0, _, _ =>
    ⟨1, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, Matrix.ext fun i ↦ i.elim0⟩
  | n + 1, Q, hQ => by
    have hQ_symm : ∀ i j, Q i j = Q j i := fun i j ↦
      congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian) j) i
    let a : K := Q 0 0; have ha : 0 < a := hQ.diag_pos
    let S : Matrix (Fin n) (Fin n) K :=
      Matrix.of fun i j ↦ Q i.succ j.succ - Q i.succ 0 * Q 0 j.succ / a
    have hS_symm : S.IsSymm := Matrix.ext fun i j ↦ by
      simp only [Matrix.transpose_apply, S, Matrix.of_apply]
      rw [hQ_symm j.succ i.succ, hQ_symm j.succ 0, hQ_symm 0 i.succ, mul_comm (Q 0 j.succ)]
    have hS_posDef : S.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hS_symm)
        fun y hy ↦ ?_
      let L : K := ∑ j : Fin n, Q 0 j.succ * y j; let x₀ : K := -L / a
      let x : Fin (n + 1) → K := Fin.cons x₀ y
      have hx : x ≠ 0 := fun h0 ↦ hy <| funext fun j ↦ by simpa [x] using congrFun h0 j.succ
      have hpos := hQ.dotProduct_mulVec_pos hx
      have hquad : star x ⬝ᵥ Q.mulVec x = star y ⬝ᵥ S.mulVec y := by
        have hLsym : ∑ i : Fin n, y i * (Q i.succ 0 * x₀) = x₀ * L := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hQ_symm i.succ 0]; ring
        have hLsq : ∑ i : Fin n, ∑ j : Fin n, y i * (Q i.succ 0 * Q 0 j.succ / a) * y j =
            L * L / a := by
          calc ∑ i : Fin n, ∑ j : Fin n, y i * (Q i.succ 0 * Q 0 j.succ / a) * y j
            _ = ∑ i : Fin n, (Q 0 i.succ * y i) * L / a :=
                Finset.sum_congr rfl fun i _ ↦ by
                  rw [Finset.mul_sum, Finset.sum_div]
                  exact Finset.sum_congr rfl fun j _ ↦ by rw [hQ_symm i.succ 0]; ring
            _ = L * L / a := by rw [← Finset.sum_div, ← Finset.sum_mul]
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, x,
          Fin.cons_zero, Fin.cons_succ]
        have hfirst : x₀ * (a * x₀ + ∑ j : Fin n, Q 0 j.succ * y j) = 0 := by
          change x₀ * (a * x₀ + L) = 0; rw [mul_div_cancel₀ (-L) ha.ne', neg_add_cancel, mul_zero]
        have hinner : ∑ i : Fin n, y i * (Q i.succ 0 * x₀ + ∑ j : Fin n, Q i.succ j.succ * y j) =
            x₀ * L + ∑ i : Fin n, ∑ j : Fin n, y i * Q i.succ j.succ * y j := by
          simp only [mul_add, Finset.sum_add_distrib, hLsym, Finset.mul_sum, mul_assoc]
        have hrhs : ∑ i : Fin n, y i * ∑ j : Fin n, S i j * y j =
            (∑ i : Fin n, ∑ j : Fin n, y i * Q i.succ j.succ * y j) - L * L / a := by
          rw [← hLsq, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by simp only [S, Matrix.of_apply]; ring
        rw [hfirst, zero_add, hinner, hrhs]; dsimp [x₀]; ring
      rwa [hquad] at hpos
    obtain ⟨U', d', hU'_tri, hU'_diag, hd'_pos, hS_eq⟩ :=
      exists_unitUpperTriangular_mul_diagonal_of_posDef hS_posDef
    let u : Fin (n + 1) → K := fun j ↦ Q j 0 / a
    let row : Fin n → Fin (n + 1) → K := fun r ↦ Fin.cons (0 : K) (U' r)
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of (Fin.cons u row)
    let d : Fin (n + 1) → K := Fin.cons a d'
    have hU_tri : U.IsUpperTriangular := fun i j hij ↦ by
      refine Fin.cases (fun hlt ↦ (Fin.not_lt_zero j hlt).elim) (fun i' ↦ ?_) i hij
      refine Fin.cases (fun _ ↦ by simp [U, row]) (fun j' hlt ↦ ?_) j
      simpa [U, row] using hU'_tri (Fin.succ_lt_succ_iff.mp hlt)
    have hU_diag : ∀ i, U i i = 1 := fun i ↦
      Fin.cases (by simp [U, u, a, div_self ha.ne'])
        (fun i' ↦ by simpa [U, row] using hU'_diag i') i
    have hQ_eq : Q = Uᵀ * Matrix.diagonal d * U := Matrix.ext fun i j ↦ by
      have hentry : (Uᵀ * Matrix.diagonal d * U) i j =
          a * (u i * u j) + ∑ r : Fin n, d' r * (row r i * row r j) := by
        rw [Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal]
        simp only [Matrix.transpose_apply, Fin.sum_univ_succ, d, U, Matrix.of_apply,
          Fin.cons_zero, Fin.cons_succ]
        exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)
      rw [hentry]
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [u, row, a, div_self ha.ne']
      · simp only [row, Fin.cons_zero, Fin.cons_succ, zero_mul, mul_zero, Finset.sum_const_zero,
          add_zero, u]
        rw [div_self ha.ne', one_mul, mul_div_cancel₀ _ ha.ne', hQ_symm j'.succ 0]
      · simp only [row, Fin.cons_zero, Fin.cons_succ, mul_zero, Finset.sum_const_zero, add_zero, u]
        rw [div_self ha.ne', mul_one, mul_div_cancel₀ _ ha.ne']
      · have hS_ij := congrFun (congrFun hS_eq i') j'
        rw [Matrix.mul_apply] at hS_ij; simp_rw [Matrix.mul_diagonal] at hS_ij
        simp only [S, Matrix.of_apply, Matrix.transpose_apply] at hS_ij
        have hsum_eq : ∑ r : Fin n, d' r * (U' r i' * U' r j') =
            Q i'.succ j'.succ - Q i'.succ 0 * Q 0 j'.succ / a := by
          rw [hS_ij]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        simp only [row, Fin.cons_succ]; rw [hsum_eq]; dsimp [u]; rw [hQ_symm j'.succ 0]
        field_simp [ha.ne']; ring
    exact ⟨U, d, hU_tri, hU_diag, Fin.cases ha hd'_pos, hQ_eq⟩

/-- **Positive Diagonal-Weighted Rank-One Decomposition**: every positive definite matrix
`Q : Matrix ι ι K` decomposes as `∑ k, w k • vecMulVec (v k) (v k)` with `0 < w k`. -/
theorem exists_pos_sum_smul_vecMulVec_of_posDef {ι : Type*} [Fintype ι]
    {Q : Matrix ι ι K} (hQ : Q.PosDef) :
    ∃ (w : Fin (Fintype.card ι) → K) (v : Fin (Fintype.card ι) → ι → K),
      (∀ k, 0 < w k) ∧ Q = ∑ k, w k • Matrix.vecMulVec (v k) (v k) := by
  let e := Fintype.equivFin ι
  obtain ⟨U, d, -, -, hd_pos, hU_eq⟩ :=
    exists_unitUpperTriangular_mul_diagonal_of_posDef (hQ.submatrix e.symm.injective)
  refine ⟨d, fun k i ↦ U k (e i), hd_pos, Matrix.ext fun i j ↦ ?_⟩
  have h1 := congrFun (congrFun hU_eq (e i)) (e j)
  rw [Matrix.mul_apply] at h1; simp_rw [Matrix.mul_diagonal] at h1
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.transpose_apply] at h1
  rw [h1]; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Every positive definite bounded-degree Gram matrix over a linearly ordered field `K` yields a
strictly positively weighted sum of squares of degree-`≤ d` polynomials over `K`. -/
theorem exists_pos_weighted_sq_gramPolyOver_of_posDef {σ : Type*} [Fintype σ] {d : ℕ}
    {Q : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) K} (hQ : Q.PosDef) :
    ∃ (w : Fin (Fintype.card (BoundedDegreeIndex σ d)) → K)
      (p : Fin (Fintype.card (BoundedDegreeIndex σ d)) → MvPolynomial σ K),
      (∀ k, 0 < w k) ∧ (∀ k, (p k).totalDegree ≤ d) ∧
      gramPolyOver K Q = ∑ k, C (w k) * p k ^ 2 := by
  obtain ⟨w, v, hw, hQ_eq⟩ := exists_pos_sum_smul_vecMulVec_of_posDef hQ
  refine ⟨w, fun k ↦ ∑ α, C (v k α) * monomial α.val 1, hw, fun k ↦ ?_, ?_⟩
  · refine totalDegree_finset_sum_over_le Finset.univ _ fun α _ ↦ ?_
    rw [C_mul_monomial, mul_one]; exact (MvPolynomial.totalDegree_monomial_le α.val
        (v k α)).trans α.property
  · rw [hQ_eq, gramPolyOver_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [gramPolyOver_smul, gramPolyOver_vecMulVec, smul_eq_C_mul]

/-- Every positive definite homogeneous Gram matrix over a linearly ordered field `K` yields a
strictly positively weighted sum of squares of homogeneous degree-`d` polynomials over `K`. -/
theorem exists_pos_weighted_sq_homGramPolyOver_of_posDef {σ : Type*} [Fintype σ] {d : ℕ}
    {Q : Matrix (HomogeneousIndex σ d) (HomogeneousIndex σ d) K} (hQ : Q.PosDef) :
    ∃ (w : Fin (Fintype.card (HomogeneousIndex σ d)) → K)
      (p : Fin (Fintype.card (HomogeneousIndex σ d)) → MvPolynomial σ K),
      (∀ k, 0 < w k) ∧ (∀ k, (p k).IsHomogeneous d) ∧
      homGramPolyOver K Q = ∑ k, C (w k) * p k ^ 2 := by
  obtain ⟨w, v, hw, hQ_eq⟩ := exists_pos_sum_smul_vecMulVec_of_posDef hQ
  refine ⟨w, fun k ↦ ∑ α, C (v k α) * monomial α.val 1, hw, fun k ↦ ?_, ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun α _ ↦ ?_
    rw [C_mul_monomial, mul_one]; exact isHomogeneous_monomial (v k α) α.property
  · rw [hQ_eq, homGramPolyOver_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [homGramPolyOver_smul, homGramPolyOver_vecMulVec, smul_eq_C_mul]

end OrderedFieldSchur

/-- **Lagrange's Four-Squares Theorem for Nonnegative Rationals**: every `0 ≤ q : ℚ` is a sum of
four rational squares. -/
theorem rat_exists_sum_four_squares_of_nonneg {q : ℚ} (hq : 0 ≤ q) :
    ∃ a b c d : ℚ, q = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  obtain ⟨a, b, c, d, h4⟩ := Nat.sum_four_squares (q.num.toNat * q.den)
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  refine ⟨(a : ℚ) / q.den, (b : ℚ) / q.den, (c : ℚ) / q.den, (d : ℚ) / q.den, ?_⟩
  have h4q : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 + (d : ℚ) ^ 2 = (q.num : ℚ) * q.den := by
    have h4' : ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℕ) : ℚ) = ((q.num.toNat * q.den : ℕ) : ℚ) :=
      congrArg (Nat.cast : ℕ → ℚ) h4
    push_cast at h4'
    rw [h4', show ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)]
  calc q = (q.num : ℚ) / q.den := (Rat.num_div_den q).symm
    _ = ((q.num : ℚ) * q.den) / (q.den : ℚ) ^ 2 := by field_simp [hden_ne]
    _ = ((a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 + (d : ℚ) ^ 2) / (q.den : ℚ) ^ 2 := by rw [h4q]
    _ = ((a : ℚ) / q.den) ^ 2 + ((b : ℚ) / q.den) ^ 2 +
          ((c : ℚ) / q.den) ^ 2 + ((d : ℚ) / q.den) ^ 2 := by field_simp [hden_ne]

/-- Every nonnegative rational number is a sum of squares in `ℚ`. -/
theorem rat_isSumSq_of_nonneg {q : ℚ} (hq : 0 ≤ q) : IsSumSq q := by
  obtain ⟨a, b, c, d, rfl⟩ := rat_exists_sum_four_squares_of_nonneg hq
  exact (((IsSquare.sq a).isSumSq.add (IsSquare.sq b).isSumSq).add
    (IsSquare.sq c).isSumSq).add (IsSquare.sq d).isSumSq

private lemma isSumSq_C_mul_sq_of_nonneg {σ : Type*} {q : ℚ} (hq : 0 ≤ q)
    (p : MvPolynomial σ ℚ) : IsSumSq (C q * p ^ 2) := by
  obtain ⟨a, b, c, d, rfl⟩ := rat_exists_sum_four_squares_of_nonneg hq
  have hrew : C (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * p ^ 2 =
      (C a * p) ^ 2 + (C b * p) ^ 2 + (C c * p) ^ 2 + (C d * p) ^ 2 := by
    simp only [map_add, map_pow]; ring
  rw [hrew]
  exact (((IsSquare.sq _).isSumSq.add (IsSquare.sq _).isSumSq).add
    (IsSquare.sq _).isSumSq).add (IsSquare.sq _).isSumSq

/-- The Gram polynomial of every rational positive definite bounded-degree Gram matrix is `IsSumSq`.
-/
theorem isSumSq_gramPolyOver_of_posDef {σ : Type*} [Fintype σ] {d : ℕ}
    {Q : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) ℚ} (hQ : Q.PosDef) :
    IsSumSq (gramPolyOver ℚ Q) := by
  obtain ⟨w, p, hw, -, hrew⟩ := exists_pos_weighted_sq_gramPolyOver_of_posDef hQ
  rw [hrew]; exact IsSumSq.sum fun k _ ↦ isSumSq_C_mul_sq_of_nonneg (hw k).le (p k)

/-- The homogeneous Gram polynomial of every rational positive definite Gram matrix is `IsSumSq`. -/
theorem isSumSq_homGramPolyOver_of_posDef {σ : Type*} [Fintype σ] {d : ℕ}
    {Q : Matrix (HomogeneousIndex σ d) (HomogeneousIndex σ d) ℚ} (hQ : Q.PosDef) :
    IsSumSq (homGramPolyOver ℚ Q) := by
  obtain ⟨w, p, hw, -, hrew⟩ := exists_pos_weighted_sq_homGramPolyOver_of_posDef hQ
  rw [hrew]; exact IsSumSq.sum fun k _ ↦ isSumSq_C_mul_sq_of_nonneg (hw k).le (p k)

/-- Any rational polynomial admitting a rational positive definite bounded-degree Gram matrix is
`IsSumSq` in `MvPolynomial σ ℚ`. -/
theorem isSumSq_of_exists_rat_posDef_gramPolyOver {σ : Type*} [Fintype σ] {d : ℕ}
    {f : MvPolynomial σ ℚ}
    (hf : ∃ Q : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) ℚ,
      Q.PosDef ∧ gramPolyOver ℚ Q = f) : IsSumSq f := by
  obtain ⟨Q, hQ, rfl⟩ := hf; exact isSumSq_gramPolyOver_of_posDef hQ

/-- **Rational SOS Extraction (Bounded-Degree Form)**: if `f : MvPolynomial σ ℚ` admits a positive
definite real Gram matrix on `BoundedDegreeIndex σ d`, then `IsSumSq f`. -/
theorem isSumSq_of_exists_real_posDef_gramPolyOver {σ : Type*} [Fintype σ] {d : ℕ}
    {f : MvPolynomial σ ℚ}
    (hf : ∃ A : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) ℝ,
      A.PosDef ∧ gramPolyOver ℝ A = f.map (algebraMap ℚ ℝ)) : IsSumSq f := by
  obtain ⟨A, hA, hAf⟩ := hf
  exact isSumSq_of_exists_rat_posDef_gramPolyOver
    (exists_rat_posDef_gramPolyOver_of_real_posDef hA hAf)

/-- Any rational polynomial admitting a rational positive definite homogeneous Gram matrix is
`IsSumSq` in `MvPolynomial σ ℚ`. -/
theorem isSumSq_of_exists_rat_posDef_homGramPolyOver {σ : Type*} [Fintype σ] {d : ℕ}
    {f : MvPolynomial σ ℚ}
    (hf : ∃ Q : Matrix (HomogeneousIndex σ d) (HomogeneousIndex σ d) ℚ,
      Q.PosDef ∧ homGramPolyOver ℚ Q = f) : IsSumSq f := by
  obtain ⟨Q, hQ, rfl⟩ := hf; exact isSumSq_homGramPolyOver_of_posDef hQ

/-- **Rational SOS Extraction (Homogeneous Form)**: if `f : MvPolynomial σ ℚ` admits a positive
definite real homogeneous Gram matrix on `HomogeneousIndex σ d`, then `IsSumSq f`. -/
theorem isSumSq_of_exists_real_posDef_homGramPolyOver {σ : Type*} [Fintype σ] {d : ℕ}
    {f : MvPolynomial σ ℚ}
    (hf : ∃ A : Matrix (HomogeneousIndex σ d) (HomogeneousIndex σ d) ℝ,
      A.PosDef ∧ homGramPolyOver ℝ A = f.map (algebraMap ℚ ℝ)) : IsSumSq f := by
  obtain ⟨A, hA, hAf⟩ := hf
  exact isSumSq_of_exists_rat_posDef_homGramPolyOver
    (exists_rat_posDef_homGramPolyOver_of_real_posDef hA hAf)

/-- **Homogeneous Rational SOS Decomposition**: if `f : MvPolynomial σ ℚ` admits a positive
definite real homogeneous Gram matrix on `HomogeneousIndex σ d`, then `f` is a finite sum of
squares of homogeneous degree-`d` rational polynomials. -/
theorem exists_hom_sq_sum_of_exists_real_posDef_homGramPolyOver {σ : Type*} [Fintype σ] {d : ℕ}
    {f : MvPolynomial σ ℚ}
    (hf : ∃ A : Matrix (HomogeneousIndex σ d) (HomogeneousIndex σ d) ℝ,
      A.PosDef ∧ homGramPolyOver ℝ A = f.map (algebraMap ℚ ℝ)) :
    ∃ (k : ℕ) (h : Fin k → MvPolynomial σ ℚ),
      (∀ j, (h j).IsHomogeneous d) ∧ f = ∑ j, h j ^ 2 := by
  obtain ⟨A, hA, hAf⟩ := hf
  obtain ⟨Q, hQ, rfl⟩ := exists_rat_posDef_homGramPolyOver_of_real_posDef hA hAf
  obtain ⟨w, p, hw, hp_hom, hrew⟩ := exists_pos_weighted_sq_homGramPolyOver_of_posDef hQ
  have h4 : ∀ r, ∃ a : Fin 4 → ℚ, w r = ∑ t : Fin 4, a t ^ 2 := fun r ↦ by
    obtain ⟨a₀, a₁, a₂, a₃, h⟩ := rat_exists_sum_four_squares_of_nonneg (hw r).le
    exact ⟨![a₀, a₁, a₂, a₃], by simpa [Fin.sum_univ_four, add_assoc] using h⟩
  choose a ha using h4
  let m := Fintype.card (HomogeneousIndex σ d)
  let e : Fin m × Fin 4 ≃ Fin (m * 4) := finProdFinEquiv
  refine ⟨m * 4, fun j ↦ C (a (e.symm j).1 (e.symm j).2) * p (e.symm j).1,
    fun j ↦ (hp_hom (e.symm j).1).C_mul _, ?_⟩
  rw [hrew]; symm
  rw [Fintype.sum_equiv e.symm _ (fun q : Fin m × Fin 4 ↦ (C (a q.1 q.2) * p q.1) ^ 2)
    (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [ha r, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_pow, mul_pow]

/-! ### Nontrivial `Fin 2` witnesses -/

private lemma fin_two_homIndex_one_cases (α : HomogeneousIndex (Fin 2) 1) :
    α.val = Finsupp.single 0 1 ∨ α.val = Finsupp.single 1 1 := by
  have hdeg : α.val 0 + α.val 1 = 1 := by
    have h := α.property
    rwa [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _) fun _ _ ht ↦
      Finsupp.notMem_support_iff.mp ht, Fin.sum_univ_two] at h
  rcases (show (α.val 0 = 1 ∧ α.val 1 = 0) ∨ (α.val 0 = 0 ∧ α.val 1 = 1) by omega) with
    ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact .inl (Finsupp.ext fun i ↦ by fin_cases i <;> simp [h0, h1])
  · exact .inr (Finsupp.ext fun i ↦ by fin_cases i <;> simp [h0, h1])

/-- Positive non-vacuity witness on `Fin 2`: `X 0 ^ 2 + X 1 ^ 2` admits the identity matrix as a
rational positive definite homogeneous degree-`1` Gram matrix. -/
theorem exists_rat_posDef_homGramPolyOver_X_zero_sq_add_X_one_sq :
    ∃ Q : Matrix (HomogeneousIndex (Fin 2) 1) (HomogeneousIndex (Fin 2) 1) ℚ,
      Q.PosDef ∧
      homGramPolyOver ℚ Q = (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2 + X 1 ^ 2 := by
  classical
  refine ⟨1, Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_, ?_⟩
  · obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
    have hsum : star x ⬝ᵥ (1 : Matrix _ _ ℚ).mulVec x = ∑ i, x i ^ 2 := by simp [dotProduct, sq]
    rw [hsum]
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (x i))
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  · let α₀ : HomogeneousIndex (Fin 2) 1 := ⟨Finsupp.single 0 1, by simp⟩
    let α₁ : HomogeneousIndex (Fin 2) 1 := ⟨Finsupp.single 1 1, by simp⟩
    have hne : α₀ ≠ α₁ := fun h ↦ by
      simpa [α₀, α₁] using congrArg (fun a : HomogeneousIndex (Fin 2) 1 ↦ a.val 0) h
    have huniv : (Finset.univ : Finset (HomogeneousIndex (Fin 2) 1)) = {α₀, α₁} := by
      ext α; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact (fin_two_homIndex_one_cases α).imp Subtype.ext Subtype.ext
    have hdiag : homGramPolyOver ℚ
        (1 : Matrix (HomogeneousIndex (Fin 2) 1) (HomogeneousIndex (Fin 2) 1) ℚ) =
        ∑ α : HomogeneousIndex (Fin 2) 1, monomial (α.val + α.val) 1 := by
      rw [homGramPolyOver_def]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.one_apply]
    rw [hdiag, huniv, Finset.sum_pair hne]; simp [α₀, α₁, ← Finsupp.single_add, X_pow_eq_monomial]

/-- Rational SOS witness on `Fin 2`: `X 0 ^ 2 + X 1 ^ 2` satisfies `IsSumSq` in
`MvPolynomial (Fin 2) ℚ`, extracted from its rational positive definite homogeneous Gram matrix.
-/
theorem isSumSq_rat_X_zero_sq_add_X_one_sq :
    IsSumSq ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2 + X 1 ^ 2) :=
  isSumSq_of_exists_rat_posDef_homGramPolyOver
    exists_rat_posDef_homGramPolyOver_X_zero_sq_add_X_one_sq

/-- Negative sharpness witness on `Fin 2`: over any nontrivial partially ordered commutative
⋆-ring `R` (in particular `ℚ` and `ℝ`), `X 0 ^ 2` admits no positive definite homogeneous
degree-`1` Gram matrix. -/
theorem not_exists_posDef_homGramPolyOver_X_zero_sq
    (R : Type*) [CommRing R] [Nontrivial R] [PartialOrder R] [StarRing R] :
    ¬ ∃ Q : Matrix (HomogeneousIndex (Fin 2) 1) (HomogeneousIndex (Fin 2) 1) R,
        Q.PosDef ∧ homGramPolyOver R Q = (X (0 : Fin 2) : MvPolynomial (Fin 2) R) ^ 2 := by
  classical
  rintro ⟨Q, hQ, hQeq⟩
  let α₁ : HomogeneousIndex (Fin 2) 1 := ⟨Finsupp.single 1 1, by simp⟩
  have hcoeff := congrArg (fun p ↦ p.coeff (Finsupp.single (1 : Fin 2) 2)) hQeq
  rw [coeff_homGramPolyOver] at hcoeff
  have huniq : ∀ α β : HomogeneousIndex (Fin 2) 1,
      α.val + β.val = Finsupp.single (1 : Fin 2) 2 ↔ α = α₁ ∧ β = α₁ := fun α β ↦ by
    refine ⟨fun h ↦ ?_, fun ⟨hα, hβ⟩ ↦ by rw [hα, hβ]; simp [α₁, ← Finsupp.single_add]⟩
    have h0 : α.val 0 + β.val 0 = 0 := by simpa using congrArg (fun s : Fin 2 →₀ ℕ ↦ s 0) h
    have hα : α = α₁ := (fin_two_homIndex_one_cases α).elim
      (fun hα' ↦ by have := congrArg (fun s : Fin 2 →₀ ℕ ↦ s 0) hα'; simp at this; omega)
      (fun hα' ↦ Subtype.ext hα')
    have hβ : β = α₁ := (fin_two_homIndex_one_cases β).elim
      (fun hβ' ↦ by have := congrArg (fun s : Fin 2 →₀ ℕ ↦ s 0) hβ'; simp at this; omega)
      (fun hβ' ↦ Subtype.ext hβ')
    exact ⟨hα, hβ⟩
  have hlhs : ∑ α : HomogeneousIndex (Fin 2) 1, ∑ β : HomogeneousIndex (Fin 2) 1,
      (if α.val + β.val = Finsupp.single (1 : Fin 2) 2 then Q α β else 0) = Q α₁ α₁ := by
    simp_rw [huniq]
    rw [Finset.sum_eq_single α₁ (fun _ _ hα ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hα])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single α₁ (fun _ _ hβ ↦ by simp [hβ]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  have hrhs : ((X (0 : Fin 2) : MvPolynomial (Fin 2) R) ^ 2).coeff (Finsupp.single 1 2) = 0 := by
    rw [X_pow_eq_monomial, coeff_monomial]
    refine ite_eq_right_iff.mpr fun h ↦ ?_
    exfalso; have := congrArg (fun s : Fin 2 →₀ ℕ ↦ s 0) h; simp at this
  rw [hlhs, hrhs] at hcoeff
  exact (hQ.diag_pos (i := α₁)).ne' hcoeff

end Optimization.SumOfSquares
