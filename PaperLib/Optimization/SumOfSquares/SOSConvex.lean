module

public import PaperLib.Optimization.SumOfSquares.GramMatrix
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Convex.Function

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# SOS-Convex Polynomials, Helton–Nie Remainders, and Moment Jensen Inequalities

This module develops the Layer 3 theory of sum-of-squares-convex (SOS-convex) multivariate real
polynomials following Helton–Nie (2010), Ahmadi–Parrilo (2013), and Lasserre (2009):

1. **Polynomial Hessians and SOS polynomial matrices**: `hessianMatrix p` (symmetric matrix of
   second formal partial derivatives `pderiv i (pderiv j p)`), `IsSOSMatrix M` (factorization
   `M = Vᵀ * V` for a polynomial matrix `V`), closure properties, pointwise positive
   semidefiniteness, and lifting constant real PSD matrices via `CFC.sqrt`.
2. **SOS-convex polynomials**: `IsSOSConvex p := IsSOSMatrix (hessianMatrix p)`, convex cone
   structure, and construction rules for even coordinate powers `(X i) ^ (2 * k)` and positive
   semidefinite quadratic forms.
3. **Helton–Nie first-order SOS remainder and convexity**: for every SOS-convex polynomial `p` and
   basepoint `z : σ → ℝ`, the first-order Taylor remainder
   `firstOrderRemainder p z = p - C (eval z p) - ∑ i, C (eval z (pderiv i p)) * (X i - C (z i))`
   is a sum of squares (`IsSOSConvex.isSumSq_firstOrderRemainder`). Immediate consequences include
   exact SOS membership at a stationary zero
   (`IsSOSConvex.isSumSq_of_eval_eq_zero_of_pderiv_eq_zero`) or global zero minimizer
   (`IsSOSConvex.isSumSq_of_forall_eval_nonneg_of_eval_eq_zero`), the first-order supporting
   hyperplane inequality, and global convexity `IsSOSConvex.convexOn`.
4. **Degree-exact SOS membership over `ℝ`**: every real sum-of-squares polynomial `p` with
   `p.totalDegree ≤ 2 * d` automatically satisfies `IsBoundedDegreeSOS d p`
   (`isBoundedDegreeSOS_of_isSumSq_of_totalDegree_le`), giving the exact equivalence
   `isBoundedDegreeSOS_iff_isSumSq_and_totalDegree_le` and degree-`d` SOS membership for
   `firstOrderRemainder p z`.
5. **SOS-convex Jensen inequality for Riesz functionals and truncated moment sequences**: for every
   SOS-convex `p` of total degree at most `2 * d` and every Riesz functional `L` with `L 1 = 1`
   and `(momentMatrix d L).PosSemidef`, `eval (fun i ↦ L (X i)) p ≤ L p`
   (`IsSOSConvex.eval_firstMoment_le`), together with the truncated moment sequence specialization
   `truncatedRieszMap` and `IsSOSConvex.eval_firstMoment_le_truncatedRieszMap`.
6. **Nontrivial `Fin 2` witnesses**: positive witness `X 0 ^ 2 + X 1 ^ 4` and negative witness
   `-(X 0 ^ 2)`.

## Main declarations

- `Optimization.SumOfSquares.hessianMatrix`,
  `Optimization.SumOfSquares.hessianMatrix_isSymm`,
  `Optimization.SumOfSquares.IsSOSMatrix`,
  `Optimization.SumOfSquares.IsSOSMatrix.posSemidef_eval`,
  `Optimization.SumOfSquares.isSOSMatrix_map_C_of_posSemidef`.
- `Optimization.SumOfSquares.IsSOSConvex`,
  `Optimization.SumOfSquares.convex_setOf_isSOSConvex`,
  `Optimization.SumOfSquares.isSOSConvex_of_hessianMatrix_eq_map_C`,
  `Optimization.SumOfSquares.isSOSConvex_quadForm`,
  `Optimization.SumOfSquares.isSOSConvex_X_pow_even`.
- `Optimization.SumOfSquares.firstOrderRemainder`,
  `Optimization.SumOfSquares.IsSOSConvex.isSumSq_firstOrderRemainder`,
  `Optimization.SumOfSquares.IsSOSConvex.isSumSq_of_eval_eq_zero_of_pderiv_eq_zero`,
  `Optimization.SumOfSquares.IsSOSConvex.isSumSq_of_forall_eval_nonneg_of_eval_eq_zero`,
  `Optimization.SumOfSquares.IsSOSConvex.firstOrder_ineq`,
  `Optimization.SumOfSquares.IsSOSConvex.convexOn`.
- `Optimization.SumOfSquares.isBoundedDegreeSOS_of_isSumSq_of_totalDegree_le`,
  `Optimization.SumOfSquares.isBoundedDegreeSOS_iff_isSumSq_and_totalDegree_le`,
  `Optimization.SumOfSquares.IsSOSConvex.isBoundedDegreeSOS_firstOrderRemainder`.
- `Optimization.SumOfSquares.IsSOSConvex.eval_firstMoment_le`,
  `Optimization.SumOfSquares.truncatedRieszMap`,
  `Optimization.SumOfSquares.IsSOSConvex.eval_firstMoment_le_truncatedRieszMap`.
- `Optimization.SumOfSquares.isSOSConvex_X_zero_sq_add_X_one_pow_four`,
  `Optimization.SumOfSquares.not_isSOSConvex_neg_X_zero_sq`.
-/

@[expose] public section

open MvPolynomial
open scoped Matrix

namespace Optimization.SumOfSquares

/-! ### Polynomial Hessian matrices and SOS polynomial matrices -/

section HessianAndSOSMatrix

variable {σ ι : Type*}

/-- The formal Hessian matrix `∇² p` of a multivariate real polynomial `p : MvPolynomial σ ℝ`,
with `(i, j)`-entry `pderiv i (pderiv j p)`. -/
noncomputable def hessianMatrix (p : MvPolynomial σ ℝ) : Matrix σ σ (MvPolynomial σ ℝ) :=
  Matrix.of fun i j ↦ pderiv i (pderiv j p)

/-- Definitional formula for `Optimization.SumOfSquares.hessianMatrix`. -/
theorem hessianMatrix_def (p : MvPolynomial σ ℝ) :
    hessianMatrix p = Matrix.of fun i j ↦ pderiv i (pderiv j p) := rfl

/-- Entry `(i, j)` of `Optimization.SumOfSquares.hessianMatrix p`. -/
@[simp, grind =] lemma hessianMatrix_apply (p : MvPolynomial σ ℝ) (i j : σ) :
    hessianMatrix p i j = pderiv i (pderiv j p) := rfl

/-- The formal Hessian matrix of any multivariate polynomial is symmetric. -/
theorem hessianMatrix_isSymm (p : MvPolynomial σ ℝ) : (hessianMatrix p).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, hessianMatrix_apply, pderiv_comm]

/-- The Hessian matrix of the zero polynomial is `0`. -/
@[simp] theorem hessianMatrix_zero : hessianMatrix (0 : MvPolynomial σ ℝ) = 0 := by
  ext i j; simp

/-- The Hessian matrix of a constant polynomial is `0`. -/
@[simp] theorem hessianMatrix_C (c : ℝ) : hessianMatrix (C c : MvPolynomial σ ℝ) = 0 := by
  ext i j; simp

/-- The Hessian matrix of a coordinate polynomial `X k` is `0`. -/
@[simp] theorem hessianMatrix_X (k : σ) : hessianMatrix (X k : MvPolynomial σ ℝ) = 0 := by
  classical
  refine Matrix.ext fun i j ↦ ?_
  simp only [hessianMatrix_apply, Matrix.zero_apply]
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [pderiv_X_of_ne hkj]

/-- `Optimization.SumOfSquares.hessianMatrix` is additive. -/
@[simp] theorem hessianMatrix_add (p q : MvPolynomial σ ℝ) :
    hessianMatrix (p + q) = hessianMatrix p + hessianMatrix q := by
  ext i j; simp

/-- `Optimization.SumOfSquares.hessianMatrix` preserves subtraction. -/
@[simp] theorem hessianMatrix_sub (p q : MvPolynomial σ ℝ) :
    hessianMatrix (p - q) = hessianMatrix p - hessianMatrix q := by
  ext i j; simp

/-- `Optimization.SumOfSquares.hessianMatrix` preserves negation. -/
@[simp] theorem hessianMatrix_neg (p : MvPolynomial σ ℝ) :
    hessianMatrix (-p) = -hessianMatrix p := by
  ext i j; simp

/-- `Optimization.SumOfSquares.hessianMatrix` is homogeneous with respect to real scaling. -/
@[simp] theorem hessianMatrix_smul (c : ℝ) (p : MvPolynomial σ ℝ) :
    hessianMatrix (c • p) = c • hessianMatrix p := by
  ext i j; simp

/-- `Optimization.SumOfSquares.hessianMatrix` commutes with finite sums. -/
theorem hessianMatrix_sum {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial σ ℝ) :
    hessianMatrix (∑ k ∈ s, f k) = ∑ k ∈ s, hessianMatrix (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, hessianMatrix_add, ih, Finset.sum_insert ha]

/-- A square matrix `M : Matrix ι ι (MvPolynomial σ ℝ)` of multivariate real polynomials is a
*sum-of-squares (SOS) matrix* if it factors as `M = Vᵀ * V` for some `s : ℕ` and polynomial matrix
`V : Matrix (Fin s) ι (MvPolynomial σ ℝ)`. -/
def IsSOSMatrix (M : Matrix ι ι (MvPolynomial σ ℝ)) : Prop :=
  ∃ (s : ℕ) (V : Matrix (Fin s) ι (MvPolynomial σ ℝ)), M = Vᵀ * V

/-- Definitional formula for `Optimization.SumOfSquares.IsSOSMatrix`. -/
theorem isSOSMatrix_def (M : Matrix ι ι (MvPolynomial σ ℝ)) :
    IsSOSMatrix M = (∃ (s : ℕ) (V : Matrix (Fin s) ι (MvPolynomial σ ℝ)), M = Vᵀ * V) := rfl

/-- Characterization of `Optimization.SumOfSquares.IsSOSMatrix`. -/
@[simp, grind =] theorem isSOSMatrix_iff {M : Matrix ι ι (MvPolynomial σ ℝ)} :
    IsSOSMatrix M ↔ ∃ (s : ℕ) (V : Matrix (Fin s) ι (MvPolynomial σ ℝ)), M = Vᵀ * V := Iff.rfl

/-- The zero polynomial matrix is an SOS matrix. -/
theorem isSOSMatrix_zero : IsSOSMatrix (0 : Matrix ι ι (MvPolynomial σ ℝ)) :=
  ⟨0, Matrix.of fun k _ ↦ k.elim0, Matrix.ext fun _ _ ↦ by simp [Matrix.mul_apply]⟩

/-- Every SOS polynomial matrix is symmetric. -/
theorem IsSOSMatrix.isSymm {M : Matrix ι ι (MvPolynomial σ ℝ)} (hM : IsSOSMatrix M) :
    M.IsSymm := by
  obtain ⟨_, V, rfl⟩ := hM
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.transpose_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm (V k j) (V k i)

/-- SOS polynomial matrices are closed under addition. -/
theorem IsSOSMatrix.add {M N : Matrix ι ι (MvPolynomial σ ℝ)}
    (hM : IsSOSMatrix M) (hN : IsSOSMatrix N) : IsSOSMatrix (M + N) := by
  obtain ⟨s₁, V₁, rfl⟩ := hM
  obtain ⟨s₂, V₂, rfl⟩ := hN
  refine ⟨s₁ + s₂, Matrix.of fun k i ↦ Fin.addCases (fun a ↦ V₁ a i) (fun b ↦ V₂ b i) k, ?_⟩
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  rw [Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl fun a _ ↦ by simp
  · exact Finset.sum_congr rfl fun b _ ↦ by simp

/-- SOS polynomial matrices are closed under nonnegative real scalar multiplication. -/
theorem IsSOSMatrix.smul {c : ℝ} (hc : 0 ≤ c) {M : Matrix ι ι (MvPolynomial σ ℝ)}
    (hM : IsSOSMatrix M) : IsSOSMatrix (c • M) := by
  obtain ⟨s, V, rfl⟩ := hM
  refine ⟨s, Real.sqrt c • V, ?_⟩
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_mul_smul_comm, ← sq, Real.sq_sqrt hc]

/-- Finite sums of SOS polynomial matrices are SOS matrices. -/
theorem IsSOSMatrix.sum {κ : Type*} {s : Finset κ}
    {f : κ → Matrix ι ι (MvPolynomial σ ℝ)} (hf : ∀ k ∈ s, IsSOSMatrix (f k)) :
    IsSOSMatrix (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isSOSMatrix_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- Pointwise evaluation of an SOS polynomial matrix is Hermitian (real symmetric). -/
theorem IsSOSMatrix.isHermitian_eval {M : Matrix ι ι (MvPolynomial σ ℝ)}
    (hM : IsSOSMatrix M) (x : σ → ℝ) : (M.map (eval x)).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.transpose_apply, Matrix.map_apply]
  have hsym := congrFun (congrFun hM.isSymm i) j
  simp only [Matrix.transpose_apply] at hsym
  rw [hsym]

/-- Pointwise evaluation of an SOS polynomial matrix is positive semidefinite at every point. -/
theorem IsSOSMatrix.posSemidef_eval [Finite ι] {M : Matrix ι ι (MvPolynomial σ ℝ)}
    (hM : IsSOSMatrix M) (x : σ → ℝ) : (M.map (eval x)).PosSemidef := by
  cases nonempty_fintype ι
  obtain ⟨s, V, rfl⟩ := hM
  have hmap : (Vᵀ * V).map (eval x) = (V.map (eval x))ᴴ * V.map (eval x) := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.conjTranspose_apply, star_trivial, map_sum, map_mul]
  rw [hmap]
  exact Matrix.posSemidef_conjTranspose_mul_self (V.map (eval x))

/-- Every constant real positive semidefinite matrix lifts to an SOS polynomial matrix. -/
theorem isSOSMatrix_map_C_of_posSemidef [Finite ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) :
    IsSOSMatrix (Q.map (C : ℝ →+* MvPolynomial σ ℝ)) := by
  cases nonempty_fintype ι
  classical
  open scoped MatrixOrder in
  let R := CFC.sqrt Q
  have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q)
  have hR_symm : ∀ a b, R a b = R b a := fun a b ↦ by
    have := congrFun (congrFun hR_psd.isHermitian b) a
    simpa only [Matrix.conjTranspose_apply, star_trivial] using this
  have hRR : R * R = Q := CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, Matrix.of fun k i ↦ C (R (e.symm k) i), ?_⟩
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    ← map_mul, ← map_sum]
  congr 1
  rw [← hRR, Matrix.mul_apply]
  refine (Fintype.sum_equiv e.symm _ _ fun k ↦ ?_).symm
  rw [hR_symm i (e.symm k)]

end HessianAndSOSMatrix

/-! ### SOS-convex polynomials and construction rules -/

section SOSConvexBasic

variable {σ : Type*}

/-- A real multivariate polynomial `p : MvPolynomial σ ℝ` is *SOS-convex* if its formal Hessian
matrix `hessianMatrix p` is an SOS polynomial matrix (`IsSOSMatrix (hessianMatrix p)`). -/
def IsSOSConvex (p : MvPolynomial σ ℝ) : Prop :=
  IsSOSMatrix (hessianMatrix p)

/-- Definitional formula for `Optimization.SumOfSquares.IsSOSConvex`. -/
theorem isSOSConvex_def (p : MvPolynomial σ ℝ) :
    IsSOSConvex p = IsSOSMatrix (hessianMatrix p) := rfl

/-- Characterization of `Optimization.SumOfSquares.IsSOSConvex`. -/
@[simp, grind =] theorem isSOSConvex_iff {p : MvPolynomial σ ℝ} :
    IsSOSConvex p ↔ IsSOSMatrix (hessianMatrix p) := Iff.rfl

/-- The zero polynomial is SOS-convex. -/
theorem isSOSConvex_zero : IsSOSConvex (0 : MvPolynomial σ ℝ) := by
  rw [isSOSConvex_iff, hessianMatrix_zero]
  exact isSOSMatrix_zero

/-- Every constant polynomial is SOS-convex. -/
theorem isSOSConvex_C (c : ℝ) : IsSOSConvex (C c : MvPolynomial σ ℝ) := by
  rw [isSOSConvex_iff, hessianMatrix_C]
  exact isSOSMatrix_zero

/-- Every linear coordinate polynomial `X i` is SOS-convex. -/
theorem isSOSConvex_X (i : σ) : IsSOSConvex (X i : MvPolynomial σ ℝ) := by
  rw [isSOSConvex_iff, hessianMatrix_X]
  exact isSOSMatrix_zero

/-- SOS-convex polynomials are closed under addition. -/
theorem IsSOSConvex.add {p q : MvPolynomial σ ℝ} (hp : IsSOSConvex p) (hq : IsSOSConvex q) :
    IsSOSConvex (p + q) := by
  rw [isSOSConvex_iff, hessianMatrix_add]
  exact IsSOSMatrix.add hp hq

/-- SOS-convex polynomials are closed under nonnegative real scalar multiplication. -/
theorem IsSOSConvex.smul {c : ℝ} (hc : 0 ≤ c) {p : MvPolynomial σ ℝ} (hp : IsSOSConvex p) :
    IsSOSConvex (c • p) := by
  rw [isSOSConvex_iff, hessianMatrix_smul]
  exact IsSOSMatrix.smul hc hp

/-- Finite sums of SOS-convex polynomials are SOS-convex. -/
theorem IsSOSConvex.sum {κ : Type*} {s : Finset κ} {f : κ → MvPolynomial σ ℝ}
    (hf : ∀ k ∈ s, IsSOSConvex (f k)) : IsSOSConvex (∑ k ∈ s, f k) := by
  rw [isSOSConvex_iff, hessianMatrix_sum]
  exact IsSOSMatrix.sum hf

/-- The cone `{p : MvPolynomial σ ℝ | IsSOSConvex p}` of SOS-convex polynomials is convex. -/
theorem convex_setOf_isSOSConvex (σ : Type*) :
    Convex ℝ {p : MvPolynomial σ ℝ | IsSOSConvex p} :=
  fun _ hp _ hq _ _ ha hb _ ↦ (hp.smul ha).add (hq.smul hb)

/-- The Hessian of an SOS-convex polynomial evaluates to a positive semidefinite matrix at every
real point. -/
theorem IsSOSConvex.posSemidef_hessianMatrix_eval [Finite σ] {p : MvPolynomial σ ℝ}
    (hp : IsSOSConvex p) (x : σ → ℝ) : ((hessianMatrix p).map (eval x)).PosSemidef :=
  IsSOSMatrix.posSemidef_eval hp x

/-- Any polynomial whose Hessian matrix is a constant real positive semidefinite matrix is
SOS-convex. -/
theorem isSOSConvex_of_hessianMatrix_eq_map_C [Finite σ] {p : MvPolynomial σ ℝ}
    {Q : Matrix σ σ ℝ} (hH : hessianMatrix p = Q.map C) (hQ : Q.PosSemidef) :
    IsSOSConvex p := by
  rw [isSOSConvex_iff, hH]
  exact isSOSMatrix_map_C_of_posSemidef hQ

private lemma pderiv_X_eq_ite [DecidableEq σ] (a i : σ) :
    pderiv a (X i : MvPolynomial σ ℝ) = if i = a then 1 else 0 := by
  by_cases h : i = a
  · subst h; simp
  · simp [pderiv_X_of_ne h, h]

/-- Every quadratic form `∑ i, ∑ j, C (Q i j) * X i * X j` associated to a positive semidefinite
matrix `Q : Matrix σ σ ℝ` is SOS-convex. -/
theorem isSOSConvex_quadForm [Fintype σ] {Q : Matrix σ σ ℝ} (hQ : Q.PosSemidef) :
    IsSOSConvex (∑ i : σ, ∑ j : σ, C (Q i j) * (X i : MvPolynomial σ ℝ) * X j) := by
  classical
  have hQ_symm : ∀ i j, Q i j = Q j i := fun i j ↦ by
    have := congrFun (congrFun hQ.isHermitian j) i
    simpa only [Matrix.conjTranspose_apply, star_trivial] using this
  have hH : hessianMatrix (∑ i : σ, ∑ j : σ, C (Q i j) * (X i : MvPolynomial σ ℝ) * X j) =
      ((2 : ℝ) • Q).map C := by
    refine Matrix.ext fun a b ↦ ?_
    simp only [hessianMatrix_apply, map_sum, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    have hinner : ∀ i j : σ,
        pderiv a (pderiv b (C (Q i j) * (X i : MvPolynomial σ ℝ) * X j)) =
          C (Q i j) * ((if i = b then 1 else 0) * (if j = a then 1 else 0) +
            (if i = a then 1 else 0) * (if j = b then 1 else 0)) := fun i j ↦ by
      rw [mul_assoc, pderiv_C_mul, pderiv_C_mul, pderiv_mul, pderiv_X_eq_ite, pderiv_X_eq_ite,
        map_add, pderiv_mul, pderiv_mul, pderiv_X_eq_ite, pderiv_X_eq_ite]
      have h1 : pderiv a (if i = b then (1 : MvPolynomial σ ℝ) else 0) = 0 := by
        split_ifs <;> simp
      have h2 : pderiv a (if j = b then (1 : MvPolynomial σ ℝ) else 0) = 0 := by
        split_ifs <;> simp
      rw [h1, h2]
      ring
    simp_rw [hinner]
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hQ_symm b a, ← map_add, two_mul]
  exact isSOSConvex_of_hessianMatrix_eq_map_C hH (hQ.smul (by norm_num : (0 : ℝ) ≤ 2))

/-- Every even power `(X i) ^ (2 * k)` of a coordinate variable is SOS-convex. -/
theorem isSOSConvex_X_pow_even (i : σ) (k : ℕ) :
    IsSOSConvex ((X i : MvPolynomial σ ℝ) ^ (2 * k)) := by
  classical
  cases k with
  | zero =>
    simpa only [Nat.mul_zero, pow_zero, map_one] using isSOSConvex_C (σ := σ) 1
  | succ m =>
    let coeff : ℝ := (2 * (m + 1) : ℝ) * (2 * m + 1 : ℝ)
    have hcoeff : 0 ≤ coeff := by positivity
    refine ⟨1, Matrix.of fun _ j ↦
      if j = i then C (Real.sqrt coeff) * (X i : MvPolynomial σ ℝ) ^ m else 0, ?_⟩
    refine Matrix.ext fun a b ↦ ?_
    have hp1 : ∀ c : σ, pderiv c ((X i : MvPolynomial σ ℝ) ^ (2 * (m + 1))) =
        if i = c then C (2 * (m + 1) : ℝ) * (X i : MvPolynomial σ ℝ) ^ (2 * m + 1) else 0 :=
      fun c ↦ by
        rw [pderiv_pow, pderiv_X_eq_ite]
        split_ifs
        · have hexp : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
          rw [hexp, mul_one, ← C_eq_natCast]
          push_cast
          ring
        · simp
    simp only [hessianMatrix_apply, hp1, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.transpose_apply, Matrix.of_apply]
    by_cases hbi : b = i
    · subst hbi
      simp only [↓reduceIte, pderiv_C_mul, pderiv_pow, pderiv_X_eq_ite]
      by_cases hai : a = b
      · subst hai
        simp only [↓reduceIte, mul_one]
        have hsq : C (σ := σ) (Real.sqrt coeff) * C (Real.sqrt coeff) = C coeff := by
          rw [← map_mul, Real.mul_self_sqrt hcoeff]
        have hexp : (X a : MvPolynomial σ ℝ) ^ m * (X a : MvPolynomial σ ℝ) ^ m =
            (X a : MvPolynomial σ ℝ) ^ (2 * m) := by
          rw [← pow_add, two_mul]
        calc C (2 * (m + 1 : ℝ)) * (((2 * m + 1 : ℕ) : MvPolynomial σ ℝ) *
              (X a : MvPolynomial σ ℝ) ^ (2 * m + 1 - 1))
            = C coeff * (X a : MvPolynomial σ ℝ) ^ (2 * m) := by
              rw [Nat.add_sub_cancel, ← C_eq_natCast, ← mul_assoc, ← map_mul]
              congr 2
              dsimp [coeff]
              push_cast
              ring
          _ = C (Real.sqrt coeff) * (X a : MvPolynomial σ ℝ) ^ m *
                (C (Real.sqrt coeff) * (X a : MvPolynomial σ ℝ) ^ m) := by
              rw [← hsq, ← hexp]
              ring
      · simp [hai, Ne.symm hai]
    · simp [hbi, Ne.symm hbi]

end SOSConvexBasic

/-! ### Helton–Nie first-order SOS remainder and global convexity -/

section BetaIntegral

variable {σ : Type*}

/-- Algebraic beta-weight linear functional `f ↦ ∫₀¹ (1 - t) f(t) dt` on univariate polynomials
with coefficients in `MvPolynomial σ ℝ`. -/
private noncomputable def betaIntegral (f : Polynomial (MvPolynomial σ ℝ)) : MvPolynomial σ ℝ :=
  f.sum fun k a ↦ C (1 / ((k + 1 : ℝ) * (k + 2 : ℝ))) * a

private lemma betaIntegral_zero : betaIntegral (σ := σ) 0 = 0 := by
  simp [betaIntegral]

private lemma betaIntegral_add (f g : Polynomial (MvPolynomial σ ℝ)) :
    betaIntegral (f + g) = betaIntegral f + betaIntegral g :=
  Polynomial.sum_add_index _ _ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)

private lemma betaIntegral_sum {κ : Type*} (s : Finset κ)
    (f : κ → Polynomial (MvPolynomial σ ℝ)) :
    betaIntegral (∑ k ∈ s, f k) = ∑ k ∈ s, betaIntegral (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [betaIntegral_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, betaIntegral_add, ih, Finset.sum_insert ha]

private lemma betaIntegral_monomial (k : ℕ) (a : MvPolynomial σ ℝ) :
    betaIntegral (Polynomial.monomial k a) = C (1 / ((k + 1 : ℝ) * (k + 2 : ℝ))) * a := by
  simp [betaIntegral, Polynomial.sum_monomial_index]

/-- Algebraic second-order Taylor formula with beta-integral remainder: for every univariate
polynomial `g : Polynomial (MvPolynomial σ ℝ)`,
`g(1) - g(0) - g'(0) = ∫₀¹ (1 - t) g''(t) dt`. -/
private lemma betaIntegral_derivative_derivative (g : Polynomial (MvPolynomial σ ℝ)) :
    betaIntegral (Polynomial.derivative (Polynomial.derivative g)) =
      g.eval 1 - g.eval 0 - (Polynomial.derivative g).eval 0 := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, betaIntegral_add, Polynomial.eval_add, hp, hq]
    ring
  | monomial n a =>
    match n with
    | 0 =>
      simp [betaIntegral_zero]
    | 1 =>
      simp [betaIntegral_zero]
    | k + 2 =>
      have hderiv : Polynomial.derivative (Polynomial.derivative (Polynomial.monomial (k + 2) a)) =
          Polynomial.monomial k (C (((k + 1 : ℝ) * (k + 2 : ℝ))) * a) := by
        rw [Polynomial.derivative_monomial, Polynomial.derivative_monomial]
        have hsub1 : k + 2 - 1 = k + 1 := by omega
        have hsub2 : k + 1 - 1 = k := by omega
        rw [hsub1, hsub2]
        congr 1
        rw [← C_eq_natCast, ← C_eq_natCast]
        push_cast
        rw [RingHom.map_mul]
        ring
      rw [hderiv, betaIntegral_monomial]
      have hne : ((k + 1 : ℝ) * (k + 2 : ℝ)) ≠ 0 := by positivity
      have hmul : C (1 / ((k + 1 : ℝ) * (k + 2 : ℝ))) *
          (C ((k + 1 : ℝ) * (k + 2 : ℝ)) * a) = a := by
        rw [← mul_assoc, ← map_mul, one_div_mul_cancel hne, map_one, one_mul]
      have hsub1 : k + 2 - 1 = k + 1 := by omega
      rw [hmul, Polynomial.eval_monomial, one_pow, mul_one, Polynomial.eval_monomial,
        zero_pow (by omega), mul_zero, Polynomial.derivative_monomial, hsub1,
        Polynomial.eval_monomial, zero_pow (by omega), mul_zero, sub_zero, sub_zero]

/-- The real Hankel matrix `M_{a, b} = ∫₀¹ (1 - t) t^(a + b) dt = 1 / ((a + b + 1)(a + b + 2))`
is positive semidefinite for every dimension `N : ℕ`. -/
private lemma posSemidef_betaHankel (N : ℕ) :
    (Matrix.of fun a b : Fin N ↦
      1 / ((a.val + b.val + 1 : ℝ) * (a.val + b.val + 2 : ℝ))).PosSemidef := by
  let M : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun a b ↦ 1 / ((a.val + b.val + 1 : ℝ) * (a.val + b.val + 2 : ℝ))
  have hH : M.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    refine Matrix.ext fun a b ↦ ?_
    simp only [M, Matrix.transpose_apply, Matrix.of_apply]
    ring
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ ?_
  have hint_pow : ∀ k : ℕ,
      ∫ t in (0 : ℝ)..1, (1 - t) * t ^ k = 1 / ((k + 1 : ℝ) * (k + 2 : ℝ)) := fun k ↦ by
    have heq : (fun t : ℝ ↦ (1 - t) * t ^ k) = fun t : ℝ ↦ t ^ k - t ^ (k + 1) := by
      ext t; ring
    rw [heq, intervalIntegral.integral_sub ((continuous_pow k).intervalIntegrable 0 1)
      ((continuous_pow (k + 1)).intervalIntegrable 0 1), integral_pow, integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp [h1, h2]
    ring
  have hquad : star v ⬝ᵥ (M *ᵥ v) =
      ∫ t in (0 : ℝ)..1, (1 - t) * (∑ a : Fin N, v a * t ^ a.val) ^ 2 := by
    have hexpand : (fun t : ℝ ↦ (1 - t) * (∑ a : Fin N, v a * t ^ a.val) ^ 2) =
        fun t : ℝ ↦ ∑ a : Fin N, ∑ b : Fin N, (v a * v b) * ((1 - t) * t ^ (a.val + b.val)) := by
      ext t
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [pow_add]
      ring
    rw [hexpand, intervalIntegral.integral_finsetSum]
    · simp only [star_trivial, dotProduct, Matrix.mulVec, M, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, hint_pow (a.val + b.val)]
        push_cast
        ring
      · intro b _
        exact ((continuous_const.mul ((continuous_const.sub continuous_id).mul
          (continuous_pow (a.val + b.val)))).intervalIntegrable 0 1)
    · intro a _
      exact (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [hquad]
  exact intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
    mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg _)

/-- For any polynomial `w : Polynomial (MvPolynomial σ ℝ)`, the algebraic beta-integral
`betaIntegral (w ^ 2)` is a sum of squares in `MvPolynomial σ ℝ`. -/
private lemma isSumSq_betaIntegral_sq (w : Polynomial (MvPolynomial σ ℝ)) :
    IsSumSq (betaIntegral (w ^ 2)) := by
  classical
  let N : ℕ := w.natDegree + 1
  have hw_eq : w = ∑ a : Fin N, Polynomial.monomial a.val (w.coeff a.val) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ Polynomial.monomial k (w.coeff k))]
    exact w.as_sum_range
  have hsq : w ^ 2 = ∑ a : Fin N, ∑ b : Fin N,
      Polynomial.monomial (a.val + b.val) (w.coeff a.val * w.coeff b.val) := by
    conv_lhs => rw [sq, hw_eq]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Polynomial.monomial_mul_monomial]
  let M : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun a b ↦ 1 / ((a.val + b.val + 1 : ℝ) * (a.val + b.val + 2 : ℝ))
  have hM : M.PosSemidef := posSemidef_betaHankel N
  open scoped MatrixOrder in
  let R := CFC.sqrt M
  have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)
  have hR_symm : ∀ a b, R a b = R b a := fun a b ↦ by
    have := congrFun (congrFun hR_psd.isHermitian b) a
    simpa only [Matrix.conjTranspose_apply, star_trivial] using this
  have hRR : R * R = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  have hM_entry : ∀ a b : Fin N,
      1 / (((a.val + b.val : ℕ) + 1 : ℝ) * ((a.val + b.val : ℕ) + 2 : ℝ)) =
        ∑ l : Fin N, R l a * R l b :=
    fun a b ↦ by
      have h := congrFun (congrFun hRR a) b
      simp only [M, Matrix.mul_apply, Matrix.of_apply] at h
      push_cast
      rw [← h]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hR_symm a l]
  have hcalc : betaIntegral (w ^ 2) =
      ∑ l : Fin N, (∑ a : Fin N, C (R l a) * w.coeff a.val) ^ 2 := by
    rw [hsq, betaIntegral_sum]
    have h1 : ∑ a : Fin N, betaIntegral (∑ b : Fin N,
          Polynomial.monomial (a.val + b.val) (w.coeff a.val * w.coeff b.val)) =
        ∑ a : Fin N, ∑ b : Fin N, ∑ l : Fin N,
          C (R l a * R l b) * (w.coeff a.val * w.coeff b.val) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [betaIntegral_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [betaIntegral_monomial, hM_entry a b, map_sum, Finset.sum_mul]
    rw [h1]
    have h2 : ∑ a : Fin N, ∑ b : Fin N, ∑ l : Fin N,
          C (R l a * R l b) * (w.coeff a.val * w.coeff b.val) =
        ∑ l : Fin N, ∑ a : Fin N, ∑ b : Fin N,
          C (R l a * R l b) * (w.coeff a.val * w.coeff b.val) := by
      calc ∑ a : Fin N, ∑ b : Fin N, ∑ l : Fin N,
            C (R l a * R l b) * (w.coeff a.val * w.coeff b.val)
          = ∑ a : Fin N, ∑ l : Fin N, ∑ b : Fin N,
              C (R l a * R l b) * (w.coeff a.val * w.coeff b.val) :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
        _ = ∑ l : Fin N, ∑ a : Fin N, ∑ b : Fin N,
              C (R l a * R l b) * (w.coeff a.val * w.coeff b.val) := Finset.sum_comm
    rw [h2]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_mul]
    ring
  rw [hcalc]
  exact IsSumSq.sum_sq Finset.univ _

/-- Univariate line substitution `q ↦ q(z + t (X - z))` as an `ℝ`-algebra homomorphism
`MvPolynomial σ ℝ →ₐ[ℝ] Polynomial (MvPolynomial σ ℝ)`. -/
private noncomputable def lineSub (z : σ → ℝ) :
    MvPolynomial σ ℝ →ₐ[ℝ] Polynomial (MvPolynomial σ ℝ) :=
  aeval fun i : σ ↦ Polynomial.C (C (z i)) + Polynomial.X * Polynomial.C (X i - C (z i))

private lemma eval_zero_lineSub (z : σ → ℝ) (q : MvPolynomial σ ℝ) :
    (lineSub z q).eval 0 = C (eval z q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp [lineSub]
  | add p q hp hq =>
    simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul, eval_X, map_mul]
    simp [lineSub]

private lemma eval_one_lineSub (z : σ → ℝ) (q : MvPolynomial σ ℝ) :
    (lineSub z q).eval 1 = q := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp [lineSub]
  | add p q hp hq =>
    simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp]
    simp [lineSub]

private lemma isSumSq_finset_sum {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial σ ℝ)
    (hf : ∀ k ∈ s, IsSumSq (f k)) : IsSumSq (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsSumSq.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma eval_pderiv_eq_zero_of_forall_eval_ge {p : MvPolynomial σ ℝ} {z : σ → ℝ}
    (hmin : ∀ x : σ → ℝ, eval z p ≤ eval x p) (i : σ) : eval z (pderiv i p) = 0 := by
  classical
  let φ : MvPolynomial σ ℝ →ₐ[ℝ] Polynomial ℝ :=
    aeval fun j : σ ↦ if j = i then Polynomial.C (z j) + Polynomial.X else Polynomial.C (z j)
  have heval : ∀ (q : MvPolynomial σ ℝ) (t : ℝ),
      (φ q).eval t = eval (Function.update z i (z i + t)) q := by
    intro q t
    induction q using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add p₁ p₂ h₁ h₂ => simp [map_add, Polynomial.eval_add, h₁, h₂]
    | mul_X p₁ j h₁ =>
      simp only [φ, map_mul, Polynomial.eval_mul, aeval_X, eval_X, h₁]
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
  have hz0 : Function.update z i (z i + 0) = z := by
    ext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  have h0 : ∀ r : MvPolynomial σ ℝ, (φ r).eval 0 = eval z r := fun r ↦ by
    rw [heval r 0, hz0]
  have hderiv : ∀ q : MvPolynomial σ ℝ,
      (Polynomial.derivative (φ q)).eval 0 = eval z (pderiv i q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add p₁ p₂ h₁ h₂ => simp [map_add, Polynomial.eval_add, h₁, h₂]
    | mul_X p₁ j h₁ =>
      rw [map_mul, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_mul, h₁, h0, h0, pderiv_mul, map_add, map_mul, map_mul, pderiv_X_eq_ite]
      by_cases hj : j = i
      · subst hj
        simp [φ]
      · simp [φ, hj]
  have hmin0 : IsLocalMin (fun t : ℝ ↦ (φ p).eval t) 0 := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    change (φ p).eval 0 ≤ (φ p).eval t
    rw [h0 p, heval p t]
    exact hmin _
  have hzero := hmin0.hasDerivAt_eq_zero ((φ p).hasDerivAt 0)
  rwa [hderiv p] at hzero

private lemma totalDegree_sub_le {p q : MvPolynomial σ ℝ} :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  have hneg : (-q).totalDegree ≤ q.totalDegree := by
    have hq : -q = C (-1) * q := by simp
    rw [hq]
    calc (C (-1) * q).totalDegree ≤ (C (-1) : MvPolynomial σ ℝ).totalDegree + q.totalDegree :=
          totalDegree_mul _ _
      _ = q.totalDegree := by rw [totalDegree_C, zero_add]
  rw [sub_eq_add_neg]
  exact (totalDegree_add p (-q)).trans (max_le_max_left p.totalDegree hneg)

private lemma totalDegree_finset_sum_le {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial σ ℝ)
    {n : ℕ} (hf : ∀ k ∈ s, (f k).totalDegree ≤ n) : (∑ k ∈ s, f k).totalDegree ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (totalDegree_add _ _).trans <|
      max_le (hf a (Finset.mem_insert_self a s))
        (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

end BetaIntegral

section FirstOrderRemainder

variable {σ : Type*} [Fintype σ]

/-- The first-order Taylor remainder polynomial of `p : MvPolynomial σ ℝ` at basepoint `z : σ → ℝ`,
given by `p - C (eval z p) - ∑ i, C (eval z (pderiv i p)) * (X i - C (z i))`. -/
noncomputable def firstOrderRemainder (p : MvPolynomial σ ℝ) (z : σ → ℝ) : MvPolynomial σ ℝ :=
  p - C (eval z p) - ∑ i : σ, C (eval z (pderiv i p)) * (X i - C (z i))

/-- Definitional formula for `Optimization.SumOfSquares.firstOrderRemainder`. -/
theorem firstOrderRemainder_def (p : MvPolynomial σ ℝ) (z : σ → ℝ) :
    firstOrderRemainder p z =
      p - C (eval z p) - ∑ i : σ, C (eval z (pderiv i p)) * (X i - C (z i)) := rfl

/-- Pointwise evaluation formula for `Optimization.SumOfSquares.firstOrderRemainder`. -/
@[simp, grind =] theorem eval_firstOrderRemainder (p : MvPolynomial σ ℝ) (z x : σ → ℝ) :
    eval x (firstOrderRemainder p z) =
      eval x p - eval z p - ∑ i : σ, eval z (pderiv i p) * (x i - z i) := by
  simp [firstOrderRemainder_def]

/-- If `p.totalDegree ≤ 2 * d`, then `(firstOrderRemainder p z).totalDegree ≤ 2 * d` for every
`z : σ → ℝ`. -/
theorem firstOrderRemainder_totalDegree_le {d : ℕ} {p : MvPolynomial σ ℝ}
    (hdeg : p.totalDegree ≤ 2 * d) (z : σ → ℝ) :
    (firstOrderRemainder p z).totalDegree ≤ 2 * d := by
  cases d with
  | zero =>
    have hpC : p = C (p.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdeg)
    have hrem : firstOrderRemainder p z = 0 := by
      rw [firstOrderRemainder_def, hpC]
      simp
    simp [hrem]
  | succ m =>
    rw [firstOrderRemainder_def]
    refine totalDegree_sub_le.trans (max_le (totalDegree_sub_le.trans
      (max_le hdeg (by simp))) ?_)
    refine totalDegree_finset_sum_le Finset.univ _ fun i _ ↦ ?_
    calc (C (eval z (pderiv i p)) * (X i - C (z i))).totalDegree
        ≤ (C (eval z (pderiv i p)) : MvPolynomial σ ℝ).totalDegree +
            (X i - C (z i) : MvPolynomial σ ℝ).totalDegree := totalDegree_mul _ _
      _ ≤ 0 + max (X i : MvPolynomial σ ℝ).totalDegree (C (z i) : MvPolynomial σ ℝ).totalDegree :=
          Nat.add_le_add (by simp) totalDegree_sub_le
      _ ≤ 1 := by simp [totalDegree_X]
      _ ≤ 2 * (m + 1) := by omega

private lemma derivative_lineSub (z : σ → ℝ) (q : MvPolynomial σ ℝ) :
    Polynomial.derivative (lineSub z q) =
      ∑ i : σ, lineSub z (pderiv i q) * Polynomial.C (X i - C (z i)) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp [lineSub]
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hX : Polynomial.derivative (lineSub z (X j)) = Polynomial.C (X j - C (z j)) := by
      simp [lineSub]
    rw [map_mul, Polynomial.derivative_mul, hp, hX, Finset.sum_mul]
    have hrhs : ∑ i : σ, lineSub z (pderiv i (p * X j)) * Polynomial.C (X i - C (z i)) =
        (∑ i : σ, lineSub z (pderiv i p) * Polynomial.C (X i - C (z i)) * lineSub z (X j)) +
          lineSub z p * Polynomial.C (X j - C (z j)) := by
      have hterm : ∀ i : σ,
          lineSub z (pderiv i (p * X j)) * Polynomial.C (X i - C (z i)) =
            lineSub z (pderiv i p) * Polynomial.C (X i - C (z i)) * lineSub z (X j) +
              (if j = i then lineSub z p * Polynomial.C (X i - C (z i)) else 0) := fun i ↦ by
        rw [pderiv_mul, pderiv_X_eq_ite]
        split_ifs
        · simp only [mul_one, map_add, map_mul]
          ring
        · simp only [mul_zero, add_zero, map_mul]
          ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      congr 1
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact hrhs.symm

/-- **Helton–Nie First-Order SOS Remainder Theorem**: if `p : MvPolynomial σ ℝ` is SOS-convex, then
for every basepoint `z : σ → ℝ`, the first-order Taylor remainder
`firstOrderRemainder p z` is a sum of squares in `MvPolynomial σ ℝ`. -/
theorem IsSOSConvex.isSumSq_firstOrderRemainder {p : MvPolynomial σ ℝ}
    (hp : IsSOSConvex p) (z : σ → ℝ) : IsSumSq (firstOrderRemainder p z) := by
  obtain ⟨s, V, hV⟩ := hp
  have h1 : (Polynomial.derivative (lineSub z p)).eval 0 =
      ∑ i : σ, C (eval z (pderiv i p)) * (X i - C (z i)) := by
    rw [derivative_lineSub]
    change Polynomial.evalRingHom 0 _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (lineSub z (pderiv i p) * Polynomial.C (X i - C (z i))).eval 0 = _
    rw [Polynomial.eval_mul, eval_zero_lineSub, Polynomial.eval_C]
  have hrem_eq : firstOrderRemainder p z =
      betaIntegral (Polynomial.derivative (Polynomial.derivative (lineSub z p))) := by
    rw [betaIntegral_derivative_derivative, eval_one_lineSub, eval_zero_lineSub, h1,
      firstOrderRemainder_def]
  have h2 : Polynomial.derivative (Polynomial.derivative (lineSub z p)) =
      ∑ r : Fin s, (∑ j : σ, lineSub z (V r j) * Polynomial.C (X j - C (z j))) ^ 2 := by
    rw [derivative_lineSub, map_sum]
    have hstep : ∑ i : σ, Polynomial.derivative (lineSub z (pderiv i p) *
          Polynomial.C (X i - C (z i))) =
        ∑ i : σ, ∑ j : σ, lineSub z (hessianMatrix p j i) *
          Polynomial.C (X j - C (z j)) * Polynomial.C (X i - C (z i)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero,
        derivative_lineSub, Finset.sum_mul]
      rfl
    rw [hstep]
    have hsub : ∀ i j : σ, lineSub z (hessianMatrix p j i) =
        ∑ r : Fin s, lineSub z (V r j) * lineSub z (V r i) := fun i j ↦ by
      have hentry := congrFun (congrFun hV j) i
      simp only [Matrix.mul_apply, Matrix.transpose_apply] at hentry
      rw [hentry, map_sum]
      exact Finset.sum_congr rfl fun r _ ↦ map_mul _ _ _
    simp_rw [hsub, Finset.sum_mul]
    have hswap : ∑ i : σ, ∑ j : σ, ∑ r : Fin s,
          lineSub z (V r j) * lineSub z (V r i) *
            Polynomial.C (X j - C (z j)) * Polynomial.C (X i - C (z i)) =
        ∑ r : Fin s, ∑ j : σ, ∑ i : σ,
          lineSub z (V r j) * lineSub z (V r i) *
            Polynomial.C (X j - C (z j)) * Polynomial.C (X i - C (z i)) := by
      calc ∑ i : σ, ∑ j : σ, ∑ r : Fin s,
            lineSub z (V r j) * lineSub z (V r i) *
              Polynomial.C (X j - C (z j)) * Polynomial.C (X i - C (z i))
          = ∑ j : σ, ∑ i : σ, ∑ r : Fin s,
              lineSub z (V r j) * lineSub z (V r i) *
                Polynomial.C (X j - C (z j)) * Polynomial.C (X i - C (z i)) := Finset.sum_comm
        _ = ∑ j : σ, ∑ r : Fin s, ∑ i : σ,
              lineSub z (V r j) * lineSub z (V r i) *
                Polynomial.C (X j - C (z j)) * Polynomial.C (X i - C (z i)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ r : Fin s, ∑ j : σ, ∑ i : σ,
              lineSub z (V r j) * lineSub z (V r i) *
                Polynomial.C (X j - C (z j)) * Polynomial.C (X i - C (z i)) := Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hrem_eq, h2, betaIntegral_sum]
  exact isSumSq_finset_sum Finset.univ _ fun r _ ↦ isSumSq_betaIntegral_sq _

/-- **First-order supporting hyperplane inequality**: every SOS-convex polynomial satisfies
`eval z p + ∑ i, eval z (pderiv i p) * (x i - z i) ≤ eval x p` for all `z, x : σ → ℝ`. -/
theorem IsSOSConvex.firstOrder_ineq {p : MvPolynomial σ ℝ} (hp : IsSOSConvex p) (z x : σ → ℝ) :
    eval z p + ∑ i : σ, eval z (pderiv i p) * (x i - z i) ≤ eval x p := by
  have h := MvPolynomial.isSumSq_eval_nonneg (hp.isSumSq_firstOrderRemainder z) x
  rw [eval_firstOrderRemainder] at h
  linarith

end FirstOrderRemainder

section FirstOrderConsequences

variable {σ : Type*} [Finite σ]

/-- An SOS-convex polynomial vanishing together with all its first partial derivatives at some
point `z : σ → ℝ` is a sum of squares. -/
theorem IsSOSConvex.isSumSq_of_eval_eq_zero_of_pderiv_eq_zero {p : MvPolynomial σ ℝ}
    (hp : IsSOSConvex p) {z : σ → ℝ} (hz : eval z p = 0)
    (hgrad : ∀ i : σ, eval z (pderiv i p) = 0) : IsSumSq p := by
  cases nonempty_fintype σ
  have hrem : firstOrderRemainder p z = p := by
    simp [firstOrderRemainder_def, hz, hgrad]
  exact hrem ▸ hp.isSumSq_firstOrderRemainder z

/-- Every globally nonnegative SOS-convex polynomial that attains zero at some point `z : σ → ℝ`
is a sum of squares. -/
theorem IsSOSConvex.isSumSq_of_forall_eval_nonneg_of_eval_eq_zero {p : MvPolynomial σ ℝ}
    (hp : IsSOSConvex p) (hnonneg : ∀ x : σ → ℝ, 0 ≤ eval x p) {z : σ → ℝ}
    (hz : eval z p = 0) : IsSumSq p :=
  hp.isSumSq_of_eval_eq_zero_of_pderiv_eq_zero hz fun i ↦
    eval_pderiv_eq_zero_of_forall_eval_ge (fun x ↦ hz.symm ▸ hnonneg x) i

/-- Every SOS-convex polynomial defines a globally convex real-valued function on `σ → ℝ`. -/
theorem IsSOSConvex.convexOn {p : MvPolynomial σ ℝ} (hp : IsSOSConvex p) :
    ConvexOn ℝ Set.univ (fun x : σ → ℝ ↦ eval x p) := by
  cases nonempty_fintype σ
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let z : σ → ℝ := a • x + b • y
  have hx := hp.firstOrder_ineq z x
  have hy := hp.firstOrder_ineq z y
  have hmulx := mul_le_mul_of_nonneg_left hx ha
  have hmuly := mul_le_mul_of_nonneg_left hy hb
  have hcancel :
      a * (∑ i : σ, eval z (pderiv i p) * (x i - z i)) +
        b * (∑ i : σ, eval z (pderiv i p) * (y i - z i)) = 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hzi : z i = a * x i + b * y i := rfl
    have hlin : a * (x i - z i) + b * (y i - z i) = 0 := by
      calc a * (x i - z i) + b * (y i - z i)
          = (a * x i + b * y i) - (a + b) * z i := by ring
        _ = z i - 1 * z i := by rw [← hzi, hab]
        _ = 0 := by ring
    calc a * (eval z (pderiv i p) * (x i - z i)) + b * (eval z (pderiv i p) * (y i - z i))
        = eval z (pderiv i p) * (a * (x i - z i) + b * (y i - z i)) := by ring
      _ = 0 := by rw [hlin, mul_zero]
  have hsum : (a + b) * eval z p ≤ a * eval x p + b * eval y p := by linarith
  rw [hab, one_mul] at hsum
  simpa only [smul_eq_mul] using hsum

end FirstOrderConsequences

/-! ### Degree-exact SOS membership over `ℝ` -/

section DegreeExactSOS

variable {σ : Type*}

private lemma homogeneousComponent_sq_of_totalDegree_le {M : ℕ} {q : MvPolynomial σ ℝ}
    (hq : q.totalDegree ≤ M) :
    homogeneousComponent (2 * M) (q ^ 2) = homogeneousComponent M q ^ 2 := by
  classical
  ext d
  rw [coeff_homogeneousComponent, sq, sq, coeff_mul, coeff_mul]
  by_cases hd : d.degree = 2 * M
  · simp only [hd, ↓reduceIte]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hdeg_sum : x.1.degree + x.2.degree = 2 * M := by
      rw [← map_add, Finset.mem_antidiagonal.mp hx, hd]
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases h1 : x.1.degree = M
    · have h2 : x.2.degree = M := by omega
      simp [h1, h2]
    · by_cases h1lt : M < x.1.degree
      · have hc1 : q.coeff x.1 = 0 := coeff_eq_zero_of_totalDegree_lt (hq.trans_lt h1lt)
        simp [h1, hc1]
      · have h2lt : M < x.2.degree := by omega
        have hc2 : q.coeff x.2 = 0 := coeff_eq_zero_of_totalDegree_lt (hq.trans_lt h2lt)
        have h2ne : x.2.degree ≠ M := ne_of_gt h2lt
        simp [h1, h2ne, hc2]
  · simp only [hd, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases h1 : x.1.degree = M
    · have h2 : x.2.degree ≠ M := by
        intro h2
        apply hd
        rw [← Finset.mem_antidiagonal.mp hx, map_add, h1, h2, two_mul]
      simp [h2]
    · simp [h1]

/-- **Degree-Exact SOS Theorem over `ℝ`**: if a real multivariate polynomial `p` is a sum of squares
and satisfies `p.totalDegree ≤ 2 * d`, then every summand in any SOS representation of `p` has
total degree at most `d`, so `IsBoundedDegreeSOS d p` holds. -/
theorem isBoundedDegreeSOS_of_isSumSq_of_totalDegree_le {d : ℕ} {p : MvPolynomial σ ℝ}
    (hp : IsSumSq p) (hdeg : p.totalDegree ≤ 2 * d) : IsBoundedDegreeSOS d p := by
  classical
  obtain ⟨_, k, h, -, rfl⟩ := isSumSq_iff_exists_isBoundedDegreeSOS.mp hp
  let M : ℕ := Finset.univ.sup fun j : Fin k ↦ (h j).totalDegree
  have hM_le : M ≤ d := by
    by_contra hlt
    push Not at hlt
    have hM_pos : 0 < M := lt_of_le_of_lt (Nat.zero_le d) hlt
    have hsum_hom : ∑ j : Fin k, homogeneousComponent M (h j) ^ 2 = 0 := by
      have hcomp : ∀ j : Fin k,
          homogeneousComponent (2 * M) (h j ^ 2) = homogeneousComponent M (h j) ^ 2 := fun j ↦
        homogeneousComponent_sq_of_totalDegree_le (Finset.le_sup (f := fun j ↦ (h j).totalDegree)
          (Finset.mem_univ j))
      rw [← Finset.sum_congr rfl (fun j _ ↦ hcomp j), ← map_sum]
      exact homogeneousComponent_eq_zero (2 * M) _ (hdeg.trans_lt (by omega))
    have hhom_zero : ∀ j : Fin k, homogeneousComponent M (h j) = 0 := fun j ↦ by
      refine MvPolynomial.funext fun x ↦ ?_
      have hev := congrArg (eval x) hsum_hom
      simp only [map_sum, map_pow, map_zero] at hev
      have hsq0 : eval x (homogeneousComponent M (h j)) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hev j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hsq0
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hM0 : M = 0 := by simp [M, hempty]
      omega
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne fun j ↦ (h j).totalDegree
    have hsupp_ne : (h j₀).support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, support_eq_empty] at hempty
      rw [hempty, totalDegree_zero] at hj₀
      omega
    obtain ⟨s, hs, hsdeg⟩ := Finset.exists_mem_eq_sup (h j₀).support hsupp_ne Finsupp.degree
    have hdeg_s : s.degree = M := by
      calc s.degree = (h j₀).support.sup Finsupp.degree := hsdeg.symm
        _ = (h j₀).totalDegree := rfl
        _ = M := hj₀.symm
    have hcoeff_ne : (homogeneousComponent M (h j₀)).coeff s ≠ 0 := by
      rw [coeff_homogeneousComponent]
      simp only [hdeg_s, ↓reduceIte]
      exact mem_support_iff.mp hs
    exact hcoeff_ne (by simp [hhom_zero j₀])
  exact ⟨k, h, fun j ↦ (Finset.le_sup (f := fun j ↦ (h j).totalDegree) (Finset.mem_univ j)).trans
    hM_le, rfl⟩

/-- Over `ℝ`, a multivariate polynomial is a bounded-degree sum of squares of half-degree at most
`d` if and only if it is a sum of squares of total degree at most `2 * d`. -/
theorem isBoundedDegreeSOS_iff_isSumSq_and_totalDegree_le {d : ℕ} {p : MvPolynomial σ ℝ} :
    IsBoundedDegreeSOS d p ↔ IsSumSq p ∧ p.totalDegree ≤ 2 * d :=
  ⟨fun hp ↦ ⟨hp.isSumSq, hp.totalDegree_le⟩,
    fun ⟨hp, hdeg⟩ ↦ isBoundedDegreeSOS_of_isSumSq_of_totalDegree_le hp hdeg⟩

/-- For an SOS-convex polynomial `p` with `p.totalDegree ≤ 2 * d`, the first-order Taylor remainder
`firstOrderRemainder p z` is a bounded-degree sum of squares of half-degree at most `d`. -/
theorem IsSOSConvex.isBoundedDegreeSOS_firstOrderRemainder [Fintype σ] {d : ℕ}
    {p : MvPolynomial σ ℝ} (hp : IsSOSConvex p) (hdeg : p.totalDegree ≤ 2 * d) (z : σ → ℝ) :
    IsBoundedDegreeSOS d (firstOrderRemainder p z) :=
  isBoundedDegreeSOS_of_isSumSq_of_totalDegree_le (hp.isSumSq_firstOrderRemainder z)
    (firstOrderRemainder_totalDegree_le hdeg z)

end DegreeExactSOS

/-! ### SOS-convex Jensen inequality for Riesz functionals and truncated moments -/

section MomentJensenFinite

variable {σ : Type*} [Finite σ]

/-- **SOS-Convex Jensen Inequality for Riesz Functionals**: if `p : MvPolynomial σ ℝ` is SOS-convex
with `p.totalDegree ≤ 2 * d`, and `L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ` satisfies `L 1 = 1` and
`(momentMatrix d L).PosSemidef`, then `eval (fun i ↦ L (X i)) p ≤ L p`. -/
theorem IsSOSConvex.eval_firstMoment_le {d : ℕ} {p : MvPolynomial σ ℝ}
    (hp : IsSOSConvex p) (hdeg : p.totalDegree ≤ 2 * d)
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hL1 : L 1 = 1) (hM : (momentMatrix d L).PosSemidef) :
    eval (fun i ↦ L (X i)) p ≤ L p := by
  cases nonempty_fintype σ
  let z : σ → ℝ := fun i ↦ L (X i)
  have hnonneg : 0 ≤ L (firstOrderRemainder p z) :=
    (posSemidef_momentMatrix_iff.mp hM) _ (hp.isBoundedDegreeSOS_firstOrderRemainder hdeg z)
  have hLC : ∀ r : ℝ, L (C r) = r := fun r ↦ by
    rw [C_eq_smul_one, map_smul, hL1, smul_eq_mul, mul_one]
  have hLrem : L (firstOrderRemainder p z) = L p - eval z p := by
    rw [firstOrderRemainder_def, map_sub, map_sub, hLC, map_sum]
    have hsum0 : ∑ i : σ, L (C (eval z (pderiv i p)) * (X i - C (z i))) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← smul_eq_C_mul, map_smul, map_sub, hLC]
      simp [z]
    rw [hsum0, sub_zero]
  linarith

end MomentJensenFinite

section MomentJensenFintype

variable {σ : Type*} [Fintype σ]

/-- The Riesz linear functional `L_y : MvPolynomial σ ℝ →ₗ[ℝ] ℝ` associated to a truncated moment
sequence `y : BoundedDegreeIndex σ (2 * d) → ℝ`, defined by
`L_y(p) = ∑ α : BoundedDegreeIndex σ (2 * d), p.coeff α.val * y α`. -/
noncomputable def truncatedRieszMap (d : ℕ) (y : BoundedDegreeIndex σ (2 * d) → ℝ) :
    MvPolynomial σ ℝ →ₗ[ℝ] ℝ where
  toFun p := ∑ α : BoundedDegreeIndex σ (2 * d), p.coeff α.val * y α
  map_add' p q := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c p := by simp [Finset.mul_sum, mul_assoc]

/-- Definitional formula for `Optimization.SumOfSquares.truncatedRieszMap`. -/
theorem truncatedRieszMap_def (d : ℕ) (y : BoundedDegreeIndex σ (2 * d) → ℝ)
    (p : MvPolynomial σ ℝ) :
    truncatedRieszMap d y p = ∑ α : BoundedDegreeIndex σ (2 * d), p.coeff α.val * y α := rfl

/-- Evaluation formula for `Optimization.SumOfSquares.truncatedRieszMap`. -/
lemma truncatedRieszMap_apply (d : ℕ) (y : BoundedDegreeIndex σ (2 * d) → ℝ)
    (p : MvPolynomial σ ℝ) :
    truncatedRieszMap d y p = ∑ α : BoundedDegreeIndex σ (2 * d), p.coeff α.val * y α := rfl

/-- Evaluating `truncatedRieszMap d y` on a monomial `X^α` with `α.degree ≤ 2 * d` recovers
`y α`. -/
@[simp] theorem truncatedRieszMap_monomial (d : ℕ) (y : BoundedDegreeIndex σ (2 * d) → ℝ)
    (α : BoundedDegreeIndex σ (2 * d)) :
    truncatedRieszMap d y (monomial α.val 1) = y α := by
  classical
  rw [truncatedRieszMap_apply]
  trans ∑ β : BoundedDegreeIndex σ (2 * d), if α = β then y β else 0
  · refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [coeff_monomial]
    by_cases h : α = β
    · subst h; simp
    · have hval : β.val ≠ α.val := fun heq ↦ h (Subtype.ext heq.symm)
      simp [h, hval]
  · simp

/-- Evaluating `truncatedRieszMap d y` at `1` yields the zeroth moment `y ⟨0, _⟩`. -/
@[simp] theorem truncatedRieszMap_one (d : ℕ) (y : BoundedDegreeIndex σ (2 * d) → ℝ) :
    truncatedRieszMap d y 1 = y ⟨0, by simp⟩ := by
  have h1 : (1 : MvPolynomial σ ℝ) = monomial (0 : σ →₀ ℕ) 1 := by simp
  rw [h1]
  exact truncatedRieszMap_monomial d y ⟨0, by simp⟩

/-- When `1 ≤ d`, evaluating `truncatedRieszMap d y` at `X i` recovers the first-order moment
`y ⟨Finsupp.single i 1, _⟩`. -/
theorem truncatedRieszMap_X {d : ℕ} (hd : 1 ≤ d) (y : BoundedDegreeIndex σ (2 * d) → ℝ) (i : σ) :
    truncatedRieszMap d y (X i) = y ⟨Finsupp.single i 1, by simp; omega⟩ := by
  simpa only [X] using truncatedRieszMap_monomial d y ⟨Finsupp.single i 1, by simp; omega⟩

/-- The `(α, β)`-entry of `momentMatrix d (truncatedRieszMap d y)` equals `y ⟨α + β, _⟩`. -/
theorem momentMatrix_truncatedRieszMap_apply (d : ℕ) (y : BoundedDegreeIndex σ (2 * d) → ℝ)
    (α β : BoundedDegreeIndex σ d) :
    momentMatrix d (truncatedRieszMap d y) α β =
      y ⟨α.val + β.val, by rw [map_add]; have := α.property; have := β.property; omega⟩ := by
  rw [momentMatrix_apply]
  exact truncatedRieszMap_monomial d y
    ⟨α.val + β.val, by rw [map_add]; have := α.property; have := β.property; omega⟩

/-- **SOS-Convex Jensen Inequality for Truncated Moment Sequences**: if `p : MvPolynomial σ ℝ` is
SOS-convex with `p.totalDegree ≤ 2 * d`, and `y : BoundedDegreeIndex σ (2 * d) → ℝ` satisfies
`y ⟨0, _⟩ = 1` and `(momentMatrix d (truncatedRieszMap d y)).PosSemidef`, then
`eval (fun i ↦ truncatedRieszMap d y (X i)) p ≤ truncatedRieszMap d y p`. -/
theorem IsSOSConvex.eval_firstMoment_le_truncatedRieszMap {d : ℕ} {p : MvPolynomial σ ℝ}
    (hp : IsSOSConvex p) (hdeg : p.totalDegree ≤ 2 * d)
    {y : BoundedDegreeIndex σ (2 * d) → ℝ} (hy0 : y ⟨0, by simp⟩ = 1)
    (hM : (momentMatrix d (truncatedRieszMap d y)).PosSemidef) :
    eval (fun i ↦ truncatedRieszMap d y (X i)) p ≤ truncatedRieszMap d y p :=
  hp.eval_firstMoment_le hdeg (by rw [truncatedRieszMap_one, hy0]) hM

end MomentJensenFintype

/-! ### Nontrivial `Fin 2` witnesses -/

section Witnesses

/-- Positive non-vacuity witness on `Fin 2`: `X 0 ^ 2 + X 1 ^ 4` is SOS-convex. -/
theorem isSOSConvex_X_zero_sq_add_X_one_pow_four :
    IsSOSConvex ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 4) :=
  (isSOSConvex_X_pow_even (0 : Fin 2) 1).add (isSOSConvex_X_pow_even (1 : Fin 2) 2)

/-- Negative non-tautology witness on `Fin 2`: `-(X 0 ^ 2)` is not SOS-convex. -/
theorem not_isSOSConvex_neg_X_zero_sq :
    ¬ IsSOSConvex (-(X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2) := by
  intro h
  have hineq := h.firstOrder_ineq (fun _ ↦ 0) ![1, 0]
  have hp0 : eval (fun _ : Fin 2 ↦ (0 : ℝ))
      (-(X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2) = 0 := by simp
  have hp1 : eval (![1, 0] : Fin 2 → ℝ)
      (-(X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2) = -1 := by simp
  have hgrad : ∀ i : Fin 2, eval (fun _ : Fin 2 ↦ (0 : ℝ))
      (pderiv i (-(X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2)) = 0 := fun i ↦ by
    rw [map_neg, pderiv_pow, pderiv_X_eq_ite]
    split_ifs <;> simp
  simp only [hp0, hp1, hgrad, zero_mul, Finset.sum_const_zero, add_zero] at hineq
  linarith

end Witnesses

end Optimization.SumOfSquares
