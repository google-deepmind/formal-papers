module

public import PaperLib.Combinatorics.SpectralGraph.SignedSpectrum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Matrix Coronal Evaluation, Schur Complements, and Graph Coronal Bridges

This module bridges the rational-function matrix coronal `Matrix.coronal` in `RatFunc F` (from
`PaperLib.Combinatorics.SpectralGraph.SignedSpectrum`) with scalar evaluation
`Matrix.coronalAt` over a commutative ring or field, together with Schur-complement determinant
formulas, Kronecker invertibility, explicit graph coronal evaluations (McLeman and McNicholas
2011; Cui and Tian 2012; Cvetković, Rowlinson, and Simić 2009), and finite-pole polynomial
helpers:

1. **Schur complements and Kronecker units**: `Matrix.det_fromBlocks_of_isUnit_bottomRight`,
   `Matrix.det_fromBlocks_of_isUnit_topLeft`, and `Matrix.isUnit_one_kronecker`.
2. **Scalar coronal evaluation and `RatFunc` bridge**: `Matrix.coronalAt`, its polynomial
   numerator `Matrix.coronalNumeratorPoly`, the rational-function identity
   `Matrix.coronal_const_one_eq_div`, evaluation `Matrix.coronalAt_eq_eval_div`, rational-identity
   transfer `Matrix.coronalAt_eq_eval_of_coronal_eq`, constant-row-sum formulas
   `Matrix.coronal_const_one_of_rowSum_eq`, `Matrix.ne_of_rowSum_eq_of_isUnit`,
   `Matrix.coronalAt_of_rowSum_eq`, and finiteness of singular scalars
   `Matrix.finite_not_isUnit_charmatrix_eval`.
3. **Graph coronal evaluations**: regular adjacency coronals, combinatorial Laplacian coronals,
   and complete bipartite graph $K_{p,q}$ adjacency coronals in both `RatFunc ℝ` and `ℝ`.
4. **Polynomial identity and splitting helpers**: `Polynomial.eq_of_eval_eq_outside_finite` and
   `Polynomial.card_roots_eq_natDegree_of_dvd`.

## Main declarations

* `Matrix.det_fromBlocks_of_isUnit_bottomRight`, `Matrix.det_fromBlocks_of_isUnit_topLeft`,
  `Matrix.isUnit_one_kronecker`
* `Matrix.coronalAt`, `Matrix.coronalAt_def`, `Matrix.coronalAt_eq_sum_mulVec_one`,
  `Matrix.coronalAt_eq_dotProduct`
* `Matrix.coronalNumeratorPoly`, `Matrix.coronalNumeratorPoly_def`,
  `Matrix.coronal_const_one_eq_div`, `Matrix.coronalAt_eq_eval_div`,
  `Matrix.coronalAt_eq_eval_of_coronal_eq`
* `Matrix.coronal_const_one_of_rowSum_eq`, `Matrix.ne_of_rowSum_eq_of_isUnit`,
  `Matrix.coronalAt_of_rowSum_eq`, `Matrix.finite_not_isUnit_charmatrix_eval`
* `SimpleGraph.IsRegularOfDegree.coronal_const_one_adjMatrix`,
  `SimpleGraph.IsRegularOfDegree.coronalAt_adjMatrix`,
  `SimpleGraph.ne_zero_of_isUnit_sub_lapMatrix`, `SimpleGraph.coronal_const_one_lapMatrix`,
  `SimpleGraph.coronalAt_lapMatrix`,
  `SimpleGraph.coronal_const_one_adjMatrix_completeBipartiteGraph`,
  `SimpleGraph.coronalAt_adjMatrix_completeBipartiteGraph`
* `Polynomial.eq_of_eval_eq_outside_finite`, `Polynomial.card_roots_eq_natDegree_of_dvd`

## References

* Indranil Mukherjee, Suvra Kanti Chakraborty, Arpita Das, *Spectra of T-vertex and T-edge
  neighbourhood corona of Two Graphs*, arXiv:2509.12342 (2025) (source licensed under CC BY
  4.0).
-/

public section

open scoped Matrix Polynomial

/-! ### 1. Schur Complement Determinant Formulas and Kronecker Units -/

namespace Matrix

section SchurAndKronecker

/-- **Schur complement determinant formula (invertible bottom-right block)**: over any commutative
ring `R`, if `Q` is a unit matrix, then
`det (fromBlocks M N P Q) = det Q * det (M - N * Q⁻¹ * P)`. -/
theorem det_fromBlocks_of_isUnit_bottomRight {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R] (M : Matrix m m R) (N : Matrix m n R)
    (P : Matrix n m R) {Q : Matrix n n R} (hQ : IsUnit Q) :
    (Matrix.fromBlocks M N P Q).det = Q.det * (M - N * Q⁻¹ * P).det := by
  let _ := hQ.invertible
  rw [Matrix.det_fromBlocks₂₂ M N P Q, invOf_eq_nonsing_inv]

/-- **Schur complement determinant formula (invertible top-left block)**: over any commutative
ring `R`, if `M` is a unit matrix, then
`det (fromBlocks M N P Q) = det M * det (Q - P * M⁻¹ * N)`. -/
theorem det_fromBlocks_of_isUnit_topLeft {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R] {M : Matrix m m R} (N : Matrix m n R)
    (P : Matrix n m R) (Q : Matrix n n R) (hM : IsUnit M) :
    (Matrix.fromBlocks M N P Q).det = M.det * (Q - P * M⁻¹ * N).det := by
  let _ := hM.invertible
  rw [Matrix.det_fromBlocks₁₁ M N P Q, invOf_eq_nonsing_inv]

open scoped Kronecker in
/-- If `Q` is a unit matrix over a commutative semiring `R`, then `(1 : Matrix k k R) ⊗ₖ Q` is
also a unit matrix. -/
theorem isUnit_one_kronecker {k W R : Type*} [Fintype k] [DecidableEq k] [Fintype W]
    [DecidableEq W] [CommSemiring R] {Q : Matrix W W R} (hQ : IsUnit Q) :
    IsUnit ((1 : Matrix k k R) ⊗ₖ Q) :=
  Matrix.IsUnit.kronecker isUnit_one hQ

end SchurAndKronecker

/-! ### 2. Scalar Coronal Evaluation and `RatFunc` Bridge -/

section CoronalEvaluation

private lemma eval_charpoly_eq_det_sub {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (M : Matrix V V R) (x : R) :
    M.charpoly.eval x = (x • (1 : Matrix V V R) - M).det := by
  rw [Matrix.eval_charpoly]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij]

private lemma charmatrix_map_algebraMap_ratFunc {V F : Type*} [Fintype V] [DecidableEq V]
    [Field F] (M : Matrix V V F) :
    M.charmatrix.map (algebraMap F[X] (RatFunc F)) =
      (RatFunc.X : RatFunc F) • (1 : Matrix V V (RatFunc F)) - M.map (RatFunc.C (K := F)) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.charmatrix_apply_eq]
  · simp [hij]

private lemma charmatrix_map_evalRingHom {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (M : Matrix V V R) (x : R) :
    M.charmatrix.map (Polynomial.evalRingHom x) = x • (1 : Matrix V V R) - M := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.charmatrix_apply_eq]
  · simp [hij]

private lemma det_smul_inv_eq_adjugate {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    {A : Matrix V V R} (hA : IsUnit A.det) :
    A.det • A⁻¹ = A.adjugate := by
  calc
    A.det • A⁻¹ = A⁻¹ * (A.det • (1 : Matrix V V R)) := by rw [Matrix.mul_smul, Matrix.mul_one]
    _ = A⁻¹ * (A * A.adjugate) := by rw [Matrix.mul_adjugate]
    _ = (A⁻¹ * A) * A.adjugate := (Matrix.mul_assoc _ _ _).symm
    _ = A.adjugate := by rw [Matrix.nonsing_inv_mul A hA, Matrix.one_mul]

/-- The scalar **$M$-coronal** $\Gamma_M(x) = \sum_{i,j} ((x I - M)^{-1})_{i,j}$ of a square
matrix `M` over a commutative ring `R` evaluated at `x : R`. -/
noncomputable def coronalAt {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix n n R) (x : R) : R :=
  ∑ i : n, ∑ j : n, (x • (1 : Matrix n n R) - M)⁻¹ i j

/-- Definitional expansion of `Matrix.coronalAt`. -/
theorem coronalAt_def {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix n n R) (x : R) :
    M.coronalAt x = ∑ i : n, ∑ j : n, (x • (1 : Matrix n n R) - M)⁻¹ i j := by
  rfl

/-- Row-sum vector form of `Matrix.coronalAt`:
`M.coronalAt x = ∑ i, ((x • 1 - M)⁻¹ *ᵥ 1) i`. -/
theorem coronalAt_eq_sum_mulVec_one {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix n n R) (x : R) :
    M.coronalAt x = ∑ i : n, ((x • (1 : Matrix n n R) - M)⁻¹ *ᵥ (1 : n → R)) i := by
  simp only [coronalAt_def, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]

/-- Dot-product form of `Matrix.coronalAt`:
`M.coronalAt x = 1 ⬝ᵥ ((x • 1 - M)⁻¹ *ᵥ 1)`. -/
theorem coronalAt_eq_dotProduct {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix n n R) (x : R) :
    M.coronalAt x = (1 : n → R) ⬝ᵥ ((x • (1 : Matrix n n R) - M)⁻¹ *ᵥ (1 : n → R)) := by
  simp only [coronalAt_eq_sum_mulVec_one, dotProduct, Pi.one_apply, one_mul]

/-- Polynomial numerator of the all-ones coronal: sum of all entries of the adjugate of the
characteristic matrix `M.charmatrix`. -/
noncomputable def coronalNumeratorPoly {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (M : Matrix V V R) : R[X] :=
  ∑ i : V, ∑ j : V, M.charmatrix.adjugate i j

/-- Definitional expansion of `Matrix.coronalNumeratorPoly`. -/
theorem coronalNumeratorPoly_def {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (M : Matrix V V R) :
    M.coronalNumeratorPoly = ∑ i : V, ∑ j : V, M.charmatrix.adjugate i j := by
  rfl

/-- Explicit rational-function formula for `Matrix.coronal M 1` as the ratio of
`M.coronalNumeratorPoly` to `M.charpoly` in `RatFunc F`. -/
theorem coronal_const_one_eq_div {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    (M : Matrix V V F) :
    M.coronal (1 : V → F) =
      algebraMap F[X] (RatFunc F) M.coronalNumeratorPoly /
        algebraMap F[X] (RatFunc F) M.charpoly := by
  let f : F[X] →+* RatFunc F := algebraMap F[X] (RatFunc F)
  let A : Matrix V V (RatFunc F) :=
    (RatFunc.X : RatFunc F) • (1 : Matrix V V (RatFunc F)) - M.map (RatFunc.C (K := F))
  have hdet : A.det = f M.charpoly := det_X_smul_one_sub_ratFunc M
  have hunit : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_X_smul_one_sub_ratFunc M)
  have hdet_ne : f M.charpoly ≠ 0 := hdet ▸ isUnit_iff_ne_zero.mp hunit
  have hadj : A.adjugate = M.charmatrix.adjugate.map f := by
    dsimp only [A]
    rw [← charmatrix_map_algebraMap_ratFunc M, ← RingHom.mapMatrix_apply,
      ← RingHom.map_adjugate, RingHom.mapMatrix_apply]
  have hones : (fun i : V ↦ RatFunc.C ((1 : V → F) i)) = (1 : V → RatFunc F) := by
    ext i; simp
  rw [eq_div_iff hdet_ne, Matrix.coronal_def, hones]
  change ((1 : V → RatFunc F) ⬝ᵥ (A⁻¹ *ᵥ (1 : V → RatFunc F))) * f M.charpoly =
    f M.coronalNumeratorPoly
  have hmul :
      ((1 : V → RatFunc F) ⬝ᵥ (A⁻¹ *ᵥ (1 : V → RatFunc F))) * A.det =
        ∑ i : V, ∑ j : V, (A.det • A⁻¹) i j := by
    rw [mul_comm]
    simp only [dotProduct, Matrix.mulVec, Pi.one_apply, one_mul, mul_one, Finset.mul_sum,
      Matrix.smul_apply, smul_eq_mul]
  rw [← hdet, hmul, det_smul_inv_eq_adjugate hunit, hadj]
  simp only [Matrix.map_apply, coronalNumeratorPoly_def, map_sum]

/-- Whenever `x • 1 - M` is a unit, the scalar coronal `M.coronalAt x` equals the quotient
`M.coronalNumeratorPoly.eval x / M.charpoly.eval x`. -/
theorem coronalAt_eq_eval_div {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    {M : Matrix V V F} {x : F} (hU : IsUnit (x • (1 : Matrix V V F) - M)) :
    M.coronalAt x = M.coronalNumeratorPoly.eval x / M.charpoly.eval x := by
  let A : Matrix V V F := x • (1 : Matrix V V F) - M
  have hdet : A.det = M.charpoly.eval x := (eval_charpoly_eq_det_sub M x).symm
  have hunit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hU
  have hdet_ne : M.charpoly.eval x ≠ 0 := hdet ▸ isUnit_iff_ne_zero.mp hunit
  have hadj : A.adjugate = M.charmatrix.adjugate.map (Polynomial.evalRingHom x) := by
    dsimp only [A]
    rw [← charmatrix_map_evalRingHom M x, ← RingHom.mapMatrix_apply,
      ← RingHom.map_adjugate, RingHom.mapMatrix_apply]
  rw [eq_div_iff hdet_ne, coronalAt_def]
  change (∑ i : V, ∑ j : V, A⁻¹ i j) * M.charpoly.eval x = M.coronalNumeratorPoly.eval x
  have hmul : (∑ i : V, ∑ j : V, A⁻¹ i j) * A.det = ∑ i : V, ∑ j : V, (A.det • A⁻¹) i j := by
    rw [mul_comm]
    simp only [Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
  rw [← hdet, hmul, det_smul_inv_eq_adjugate hunit, hadj]
  simp only [Matrix.map_apply, Polynomial.coe_evalRingHom, coronalNumeratorPoly_def,
    Polynomial.eval_finsetSum]

/-- **Evaluation bridge from `Matrix.coronal` (`RatFunc F`) to `Matrix.coronalAt` (`F`)**: if
`M.coronal 1 = p / q` in `RatFunc F` with `q ≠ 0`, `x • 1 - M` is a unit, and `q.eval x ≠ 0`, then
`M.coronalAt x = p.eval x / q.eval x`. -/
theorem coronalAt_eq_eval_of_coronal_eq {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    {M : Matrix V V F} {p q : F[X]} {x : F}
    (hcor : M.coronal (1 : V → F) =
      algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q)
    (hq0 : q ≠ 0) (hU : IsUnit (x • (1 : Matrix V V F) - M)) (hqx : q.eval x ≠ 0) :
    M.coronalAt x = p.eval x / q.eval x := by
  have hrat := (coronal_const_one_eq_div M).symm.trans hcor
  have hχ0 : algebraMap F[X] (RatFunc F) M.charpoly ≠ 0 := by
    intro h0
    exact (Matrix.charpoly_monic M).ne_zero (RatFunc.algebraMap_injective F (by simpa using h0))
  have hq0' : algebraMap F[X] (RatFunc F) q ≠ 0 := by
    intro h0
    exact hq0 (RatFunc.algebraMap_injective F (by simpa using h0))
  rw [div_eq_div_iff hχ0 hq0', ← map_mul, ← map_mul] at hrat
  have hpoly : M.coronalNumeratorPoly * q = p * M.charpoly := RatFunc.algebraMap_injective F hrat
  have heval : M.coronalNumeratorPoly.eval x * q.eval x = p.eval x * M.charpoly.eval x := by
    simpa only [Polynomial.eval_mul] using congrArg (Polynomial.eval x) hpoly
  have hχx : M.charpoly.eval x ≠ 0 := by
    rw [eval_charpoly_eq_det_sub]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  rw [coronalAt_eq_eval_div hU, div_eq_div_iff hχx hqx]
  exact heval

/-- **Constant-row-sum coronal in `RatFunc F`**: if every row of `M : Matrix V V F` sums to `t`,
then `M.coronal 1 = (Fintype.card V : RatFunc F) / (RatFunc.X - RatFunc.C t)`. -/
theorem coronal_const_one_of_rowSum_eq {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    {M : Matrix V V F} {t : F} (hrow : ∀ i : V, ∑ j : V, M i j = t) :
    M.coronal (1 : V → F) = (Fintype.card V : RatFunc F) / (RatFunc.X - RatFunc.C t) := by
  have hmul : M *ᵥ (1 : V → F) = t • (1 : V → F) := by
    ext i
    simp [Matrix.mulVec, dotProduct, hrow i]
  have hdot : (1 : V → F) ⬝ᵥ (1 : V → F) = (Fintype.card V : F) := by
    simp [dotProduct]
  rw [Matrix.coronal_eq_div_of_mulVec hmul, hdot, map_natCast]

/-- Over any nontrivial commutative ring `R`, if `M` has constant row sum `t` on a nonempty index
type `n` and `x • 1 - M` is a unit, then `x ≠ t`. -/
theorem ne_of_rowSum_eq_of_isUnit {n R : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [CommRing R] [Nontrivial R] {M : Matrix n n R} {t x : R}
    (hrow : ∀ i : n, ∑ j : n, M i j = t) (hU : IsUnit (x • (1 : Matrix n n R) - M)) :
    x ≠ t := by
  rintro rfl
  let D : Matrix n n R := x • (1 : Matrix n n R) - M
  have hD1 : D *ᵥ (1 : n → R) = 0 := by
    ext i
    simp [D, Matrix.mulVec, dotProduct, Matrix.one_apply, hrow i]
  have hinv : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D ((Matrix.isUnit_iff_isUnit_det D).mp hU)
  have hone : (1 : n → R) = 0 := by
    calc
      (1 : n → R) = (D⁻¹ * D) *ᵥ (1 : n → R) := by rw [hinv, Matrix.one_mulVec]
      _ = D⁻¹ *ᵥ (D *ᵥ (1 : n → R)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hD1, Matrix.mulVec_zero]
  obtain ⟨i₀⟩ := ‹Nonempty n›
  exact one_ne_zero (congrFun hone i₀)

/-- **Scalar coronal of a constant-row-sum matrix**: over a field `K`, if every row of `M` sums to
`t`, `x • 1 - M` is invertible, and `x ≠ t`, then `M.coronalAt x = (card n) / (x - t)`. -/
theorem coronalAt_of_rowSum_eq {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {M : Matrix n n K} {t x : K} (hrow : ∀ i : n, ∑ j : n, M i j = t)
    (hU : IsUnit (x • (1 : Matrix n n K) - M)) (hxt : x ≠ t) :
    M.coronalAt x = (Fintype.card n : K) / (x - t) := by
  have hcor : M.coronal (1 : n → K) =
      algebraMap K[X] (RatFunc K) (Polynomial.C (Fintype.card n : K)) /
        algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C t) := by
    rw [coronal_const_one_of_rowSum_eq hrow, map_sub, RatFunc.algebraMap_X,
      RatFunc.algebraMap_C, RatFunc.algebraMap_C, map_natCast]
  have heval := coronalAt_eq_eval_of_coronal_eq hcor (Polynomial.X_sub_C_ne_zero t) hU
    (by simpa [sub_ne_zero] using hxt)
  simpa using heval

/-- For any finite matrix `M` over a field `F`, the set of scalars `x : F` where `x • 1 - M`
fails to be a unit is finite. -/
theorem finite_not_isUnit_charmatrix_eval {n F : Type*} [Fintype n] [DecidableEq n] [Field F]
    (M : Matrix n n F) :
    { x : F | ¬ IsUnit (x • (1 : Matrix n n F) - M) }.Finite := by
  classical
  refine (M.charpoly.roots.toFinset.finite_toSet).subset fun x hx ↦ ?_
  rw [Set.mem_ofPred_eq, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← eval_charpoly_eq_det_sub] at hx
  exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).mpr hx))

end CoronalEvaluation

end Matrix

/-! ### 3. Simple Graph Coronal Evaluations -/

namespace SimpleGraph

section GraphCoronals

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Rational-function adjacency coronal of an `r`-regular finite simple graph `G`:
`(G.adjMatrix ℝ).coronal 1 = |V| / (X - r)`. -/
theorem IsRegularOfDegree.coronal_const_one_adjMatrix {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hG : G.IsRegularOfDegree r) :
    (G.adjMatrix ℝ).coronal (1 : V → ℝ) =
      (Fintype.card V : RatFunc ℝ) / (RatFunc.X - RatFunc.C (r : ℝ)) := by
  refine Matrix.coronal_const_one_of_rowSum_eq fun v ↦ ?_
  rw [← hG v, G.degree_eq_sum_if_adj]
  rfl

/-- Scalar adjacency coronal of an `r`-regular finite simple graph `G`: whenever `x • 1 - A(G)` is
a unit and `x ≠ r`, `(G.adjMatrix ℝ).coronalAt x = |V| / (x - r)`. -/
theorem IsRegularOfDegree.coronalAt_adjMatrix {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) {x : ℝ}
    (hU : IsUnit (x • (1 : Matrix V V ℝ) - G.adjMatrix ℝ)) (hxr : x ≠ (r : ℝ)) :
    (G.adjMatrix ℝ).coronalAt x = (Fintype.card V : ℝ) / (x - (r : ℝ)) := by
  refine Matrix.coronalAt_of_rowSum_eq (fun v ↦ ?_) hU hxr
  rw [← hG v, G.degree_eq_sum_if_adj]
  rfl

/-- On a nonempty finite vertex type, if `y • 1 - L(G)` is a unit, then `y ≠ 0`. -/
theorem ne_zero_of_isUnit_sub_lapMatrix [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {y : ℝ} (hU : IsUnit (y • (1 : Matrix V V ℝ) - G.lapMatrix ℝ)) :
    y ≠ 0 := by
  refine Matrix.ne_of_rowSum_eq_of_isUnit (fun v ↦ ?_) hU
  simpa [Matrix.mulVec, dotProduct] using congrFun (G.lapMatrix_mulVec_one_eq_zero ℝ) v

/-- Rational-function Laplacian coronal of any finite simple graph `G`:
`(G.lapMatrix ℝ).coronal 1 = |V| / X`. -/
theorem coronal_const_one_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).coronal (1 : V → ℝ) = (Fintype.card V : RatFunc ℝ) / RatFunc.X := by
  have hrow : ∀ v : V, ∑ u : V, G.lapMatrix ℝ v u = 0 := fun v ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrFun (G.lapMatrix_mulVec_one_eq_zero ℝ) v
  simpa using Matrix.coronal_const_one_of_rowSum_eq hrow

/-- Scalar Laplacian coronal of any finite simple graph `G`: whenever `y • 1 - L(G)` is a unit and
`y ≠ 0`, `(G.lapMatrix ℝ).coronalAt y = |V| / y`. -/
theorem coronalAt_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] {y : ℝ}
    (hU : IsUnit (y • (1 : Matrix V V ℝ) - G.lapMatrix ℝ)) (hy : y ≠ 0) :
    (G.lapMatrix ℝ).coronalAt y = (Fintype.card V : ℝ) / y := by
  have hrow : ∀ v : V, ∑ u : V, G.lapMatrix ℝ v u = 0 := fun v ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrFun (G.lapMatrix_mulVec_one_eq_zero ℝ) v
  simpa using Matrix.coronalAt_of_rowSum_eq hrow hU hy

end GraphCoronals

private lemma coronal_const_one_of_mulVec_sol {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    (M : Matrix V V F) (y : V → RatFunc F)
    (hy : ((RatFunc.X : RatFunc F) • (1 : Matrix V V (RatFunc F)) -
        M.map (RatFunc.C (K := F))) *ᵥ y = (1 : V → RatFunc F)) :
    M.coronal (1 : V → F) = ∑ u : V, y u := by
  let A : Matrix V V (RatFunc F) :=
    (RatFunc.X : RatFunc F) • (1 : Matrix V V (RatFunc F)) - M.map (RatFunc.C (K := F))
  have hunit : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.isUnit_X_smul_one_sub_ratFunc M)
  have hinv : A⁻¹ *ᵥ (1 : V → RatFunc F) = y := by
    rw [← hy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hunit, Matrix.one_mulVec]
  have hones : (fun i : V ↦ RatFunc.C ((1 : V → F) i)) = (1 : V → RatFunc F) := by
    ext i; simp
  rw [Matrix.coronal_def, hones]
  change (1 : V → RatFunc F) ⬝ᵥ (A⁻¹ *ᵥ (1 : V → RatFunc F)) = _
  rw [hinv]
  simp [dotProduct]

private lemma X_sq_sub_C_ne_zero {F : Type*} [Field F] (a : F) :
    (Polynomial.X ^ 2 - Polynomial.C a : F[X]) ≠ 0 := by
  intro h0
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C a : F[X]).natDegree = 2 := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
    omega
  rw [h0, Polynomial.natDegree_zero] at hdeg
  omega

local instance instDecidableRelCompleteBipartiteGraphAdjCoronal (V W : Type*) :
    DecidableRel (completeBipartiteGraph V W).Adj
  | .inl _, .inl _ => isFalse (by simp)
  | .inl _, .inr _ => isTrue (by simp)
  | .inr _, .inl _ => isTrue (by simp)
  | .inr _, .inr _ => isFalse (by simp)

/-- Rational-function adjacency coronal of the complete bipartite graph $K_{p,q}$ on
`Fin p ⊕ Fin q`:
`Γ_{A(K_{p,q})}(1) = ((p + q) X + 2 p q) / (X ^ 2 - p q)`. -/
theorem coronal_const_one_adjMatrix_completeBipartiteGraph (p q : ℕ) :
    ((completeBipartiteGraph (Fin p) (Fin q)).adjMatrix ℝ).coronal (1 : Fin p ⊕ Fin q → ℝ) =
      (((p : RatFunc ℝ) + (q : RatFunc ℝ)) * RatFunc.X +
        2 * (p : RatFunc ℝ) * (q : RatFunc ℝ)) /
        (RatFunc.X ^ 2 - (p : RatFunc ℝ) * (q : RatFunc ℝ)) := by
  let den : RatFunc ℝ := RatFunc.X ^ 2 - (p : RatFunc ℝ) * (q : RatFunc ℝ)
  have hden : den ≠ 0 := by
    intro h0
    apply X_sq_sub_C_ne_zero ((p : ℝ) * (q : ℝ))
    apply RatFunc.algebraMap_injective ℝ
    simpa [den, RatFunc.algebraMap_eq_C] using h0
  let c₁ : RatFunc ℝ := (RatFunc.X + (q : RatFunc ℝ)) / den
  let c₂ : RatFunc ℝ := (RatFunc.X + (p : RatFunc ℝ)) / den
  let y : Fin p ⊕ Fin q → RatFunc ℝ := Sum.elim (fun _ ↦ c₁) (fun _ ↦ c₂)
  let D : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) (RatFunc ℝ) :=
    (RatFunc.X : RatFunc ℝ) • 1 -
      ((completeBipartiteGraph (Fin p) (Fin q)).adjMatrix ℝ).map (RatFunc.C (K := ℝ))
  have hDy : D *ᵥ y = (1 : Fin p ⊕ Fin q → RatFunc ℝ) := by
    have h11 (i a : Fin p) : D (.inl i) (.inl a) = if i = a then RatFunc.X else 0 := by
      simp [D, Matrix.one_apply, adjMatrix_apply]
    have h12 (i : Fin p) (b : Fin q) : D (.inl i) (.inr b) = -1 := by
      simp [D, adjMatrix_apply]
    have h21 (j : Fin q) (a : Fin p) : D (.inr j) (.inl a) = -1 := by
      simp [D, adjMatrix_apply]
    have h22 (j b : Fin q) : D (.inr j) (.inr b) = if j = b then RatFunc.X else 0 := by
      simp [D, Matrix.one_apply, adjMatrix_apply]
    ext (i | j)
    · have hrow : (D *ᵥ y) (.inl i) = RatFunc.X * c₁ - (q : RatFunc ℝ) * c₂ := by
        simp [y, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, h11, h12, sub_eq_add_neg]
      rw [hrow, Pi.one_apply]
      dsimp only [c₁, c₂]
      field_simp [hden]
      dsimp only [den]
      ring
    · have hrow : (D *ᵥ y) (.inr j) = -(p : RatFunc ℝ) * c₁ + RatFunc.X * c₂ := by
        simp [y, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, h21, h22]
      rw [hrow, Pi.one_apply]
      dsimp only [c₁, c₂]
      field_simp [hden]
      dsimp only [den]
      ring
  rw [coronal_const_one_of_mulVec_sol _ y hDy, Fintype.sum_sum_type]
  simp only [y, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, c₁, c₂]
  change _ = _ / den
  field_simp [hden]
  ring

/-- Scalar adjacency coronal of the complete bipartite graph $K_{p,q}$ on `Fin p ⊕ Fin q`:
whenever `x • 1 - A(K_{p,q})` is a unit and `x ^ 2 ≠ p * q`,
`Γ_{A(K_{p,q})}(x) = ((p + q) * x + 2 * p * q) / (x ^ 2 - p * q)`. -/
theorem coronalAt_adjMatrix_completeBipartiteGraph (p q : ℕ) {x : ℝ}
    (hU : IsUnit (x • (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) -
      (completeBipartiteGraph (Fin p) (Fin q)).adjMatrix ℝ))
    (hx : x ^ 2 ≠ (p : ℝ) * (q : ℝ)) :
    ((completeBipartiteGraph (Fin p) (Fin q)).adjMatrix ℝ).coronalAt x =
      (((p : ℝ) + (q : ℝ)) * x + 2 * (p : ℝ) * (q : ℝ)) / (x ^ 2 - (p : ℝ) * (q : ℝ)) := by
  let numP : ℝ[X] :=
    Polynomial.C ((p : ℝ) + (q : ℝ)) * Polynomial.X + Polynomial.C (2 * (p : ℝ) * (q : ℝ))
  let denP : ℝ[X] := Polynomial.X ^ 2 - Polynomial.C ((p : ℝ) * (q : ℝ))
  have hcor :
      ((completeBipartiteGraph (Fin p) (Fin q)).adjMatrix ℝ).coronal (1 : Fin p ⊕ Fin q → ℝ) =
        algebraMap ℝ[X] (RatFunc ℝ) numP / algebraMap ℝ[X] (RatFunc ℝ) denP := by
    rw [coronal_const_one_adjMatrix_completeBipartiteGraph]
    simp [numP, denP, map_ofNat]
  have hden0 : denP ≠ 0 := X_sq_sub_C_ne_zero ((p : ℝ) * (q : ℝ))
  have hdenx : denP.eval x ≠ 0 := by
    simpa [denP, sub_ne_zero] using hx
  have heval := Matrix.coronalAt_eq_eval_of_coronal_eq hcor hden0 hU hdenx
  simpa [numP, denP, mul_assoc] using heval

end SimpleGraph

/-! ### 4. Finite-Pole Polynomial Helpers -/

namespace Polynomial

/-- Two polynomials over an infinite integral domain `R` that evaluate to the same value outside
a finite set `S ⊆ R` are equal. -/
theorem eq_of_eval_eq_outside_finite {R : Type*} [CommRing R] [IsDomain R] [Infinite R]
    {P Q : R[X]} {S : Set R} (hS : S.Finite)
    (heq : ∀ x : R, x ∉ S → P.eval x = Q.eval x) :
    P = Q :=
  Polynomial.eq_of_infinite_eval_eq P Q (hS.infinite_compl.mono fun x hx ↦ heq x hx)

/-- If a polynomial `P` divides a nonzero polynomial `F` over an integral domain `R` that splits
completely into roots in `R` (`F.roots.card = F.natDegree`), then `P` also splits completely into
roots in `R` (`P.roots.card = P.natDegree`). -/
theorem card_roots_eq_natDegree_of_dvd {R : Type*} [CommRing R] [IsDomain R] {P F : R[X]}
    (hF : F ≠ 0) (hdvd : P ∣ F) (hroots : F.roots.card = F.natDegree) :
    P.roots.card = P.natDegree := by
  obtain ⟨Q, rfl⟩ := hdvd
  have hP0 : P ≠ 0 := left_ne_zero_of_mul hF
  have hQ0 : Q ≠ 0 := right_ne_zero_of_mul hF
  have hdeg : (P * Q).natDegree = P.natDegree + Q.natDegree := Polynomial.natDegree_mul hP0 hQ0
  have hrcard : (P * Q).roots.card = P.roots.card + Q.roots.card := by
    rw [Polynomial.roots_mul hF, Multiset.card_add]
  have hleP : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  have hleQ : Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
  omega

end Polynomial
