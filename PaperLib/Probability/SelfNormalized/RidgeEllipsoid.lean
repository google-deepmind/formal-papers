module

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Probability.SelfNormalized.EllipticalPotential
public import PaperLib.Probability.SelfNormalized.PredictableDesign

import PaperLib.Probability.Martingale.Transform.Isometry
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Ridge Regression Design Matrices and Self-Normalized Confidence Ellipsoids

This module develops matrix-induced quadratic norms, regularized ridge regression design matrices,
the ridge least-squares estimator, and the time-uniform ridge confidence ellipsoid inequality on
`EuclideanSpace ℝ ι` under standard Lean axioms:

1. **Matrix quadratic forms and induced norms**: `Matrix.quadNormSq` and `Matrix.quadNorm`,
   connection to `ProbabilityTheory.selfNormDesignNormSq`, triangle inequalities, Cauchy–Schwarz
   `Matrix.inner_le_quadNorm_mul_quadNorm_inv`, and Loewner order bounds.
2. **Regularized ridge design matrices and ridge estimator**: `Matrix.ridgeDesign`, bridge to
   `ProbabilityTheory.selfNormDesignMatrix`, bounded-covariate log-determinant bound
   `Matrix.log_det_ridgeDesign_div_pow_le_of_norm_le`, unsquared elliptical potential bound
   `Matrix.sum_min_one_quadNorm_inv_le`, `Matrix.ridgeEstimator`, and the deterministic ridge
   estimation error decomposition `Matrix.quadNorm_sub_ridgeEstimator_le`.
3. **Time-uniform ridge confidence ellipsoid**:
   `ProbabilityTheory.measureReal_exists_quadNorm_sub_ridgeEstimator_gt_le` (Abbasi-Yadkori–Pál–
   Szepesvári, 2011, Theorem 2; Lattimore–Szepesvári, Theorem 20.5) together with internal
   non-vacuity and sharpness checks.

## Main declarations

- `Matrix.quadNormSq`, `Matrix.quadNormSq_def`, `Matrix.quadNormSq_inv_eq_selfNormDesignNormSq`,
  `Matrix.quadNormSq_nonneg_of_posSemidef`, `Matrix.quadNormSq_pos_of_posDef`.
- `Matrix.quadNorm`, `Matrix.quadNorm_def`, `Matrix.quadNorm_nonneg`,
  `Matrix.sq_quadNorm_of_posSemidef`, `Matrix.quadNorm_one`, `Matrix.quadNorm_smul_right`,
  `Matrix.abs_dotProduct_mulVec_le_of_posSemidef`, `Matrix.inner_le_quadNorm_mul_quadNorm_inv`,
  `Matrix.quadNorm_add_le_of_posSemidef`, `Matrix.quadNorm_sub_le_of_posSemidef`,
  `Matrix.quadNorm_add_le_of_posDef`, `Matrix.quadNorm_sub_le_of_posDef`,
  `Matrix.quadNorm_inv_le_of_posDef_le`, `Matrix.sqrt_lam_mul_norm_le_quadNorm_of_smul_one_le`.
- `Matrix.ridgeDesign`, `Matrix.ridgeDesign_def`, `Matrix.ridgeDesign_zero`,
  `Matrix.ridgeDesign_succ`, `Matrix.ridgeDesign_eq_selfNormDesignMatrix`,
  `Matrix.posDef_ridgeDesign`, `Matrix.sqrt_lam_mul_norm_le_quadNorm_ridgeDesign`,
  `Matrix.log_det_ridgeDesign_div_pow_le_of_norm_le`, `Matrix.sum_min_one_quadNorm_inv_le`.
- `Matrix.ridgeEstimator`, `Matrix.ridgeEstimator_def`, `Matrix.ridgeEstimator_zero`,
  `Matrix.quadNorm_sub_ridgeEstimator_le`.
- `ProbabilityTheory.measureReal_exists_quadNorm_sub_ridgeEstimator_gt_le`,
  `ProbabilityTheory.measureReal_exists_le_quadNorm_sub_ridgeEstimator_gt_le`.

## References

* Kyra Gan, Esmaeil Keyvanshokooh, Xueqing Liu, Susan Murphy, *Contextual Bandits with Budgeted
  Information Reveal*, arXiv:2305.18511 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Matrix MatrixOrder InnerProductSpace

namespace Matrix

/-! ### 1. Matrix quadratic forms and induced norms -/

section QuadraticNorms

variable {ι : Type*}

/-- The matrix-induced quadratic form `v ↦ v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)` on `EuclideanSpace ℝ ι`. -/
@[expose] def quadNormSq [Fintype ι] (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) : ℝ :=
  v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)

/-- Definitional expansion of `Matrix.quadNormSq`. -/
theorem quadNormSq_def [Fintype ι] (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    quadNormSq A v = v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := rfl

/-- The matrix-induced seminorm/norm `Real.sqrt (quadNormSq A v)` on `EuclideanSpace ℝ ι`. -/
@[expose] noncomputable def quadNorm [Fintype ι] (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) : ℝ :=
  Real.sqrt (quadNormSq A v)

/-- Definitional expansion of `Matrix.quadNorm`. -/
theorem quadNorm_def [Fintype ι] (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    quadNorm A v = Real.sqrt (quadNormSq A v) := rfl

/-- `quadNormSq V⁻¹ v` agrees with `ProbabilityTheory.selfNormDesignNormSq V v`. -/
theorem quadNormSq_inv_eq_selfNormDesignNormSq [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    quadNormSq V⁻¹ v = ProbabilityTheory.selfNormDesignNormSq V v :=
  (ProbabilityTheory.selfNormDesignNormSq_eq_dotProduct V v).symm

/-- The quadratic form induced by the zero matrix vanishes identically. -/
@[simp, grind =] theorem quadNormSq_zero_left [Fintype ι] (v : EuclideanSpace ℝ ι) :
    quadNormSq 0 v = 0 := by simp [quadNormSq]

/-- Every matrix quadratic form vanishes at `0`. -/
@[simp, grind =] theorem quadNormSq_zero_right [Fintype ι] (A : Matrix ι ι ℝ) :
    quadNormSq A 0 = 0 := by simp [quadNormSq]

/-- The matrix norm induced by the zero matrix vanishes identically. -/
@[simp, grind =] theorem quadNorm_zero_left [Fintype ι] (v : EuclideanSpace ℝ ι) :
    quadNorm 0 v = 0 := by simp [quadNorm]

/-- Every matrix norm vanishes at `0`. -/
@[simp, grind =] theorem quadNorm_zero_right [Fintype ι] (A : Matrix ι ι ℝ) :
    quadNorm A 0 = 0 := by simp [quadNorm]

/-- Scaling the vector argument scales `quadNormSq A` by `c ^ 2`. -/
@[simp, grind =] theorem quadNormSq_smul_right [Fintype ι] (A : Matrix ι ι ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ ι) : quadNormSq A (c • v) = c ^ 2 * quadNormSq A v := by
  simp only [quadNormSq, dotProduct, mulVec, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Scaling the vector argument scales `quadNorm A` by `|c|`. -/
@[simp, grind =] theorem quadNorm_smul_right [Fintype ι] (A : Matrix ι ι ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ ι) : quadNorm A (c • v) = |c| * quadNorm A v := by
  rw [quadNorm, quadNormSq_smul_right, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, quadNorm]

/-- Scaling the matrix argument scales `quadNormSq` linearly. -/
@[simp, grind =] theorem quadNormSq_smul_left [Fintype ι] (c : ℝ) (A : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) : quadNormSq (c • A) v = c * quadNormSq A v := by
  simp [quadNormSq, smul_mulVec]

/-- The quadratic form of the identity matrix equals `‖v‖ ^ 2`. -/
@[simp, grind =] theorem quadNormSq_one [Fintype ι] [DecidableEq ι] (v : EuclideanSpace ℝ ι) :
    quadNormSq (1 : Matrix ι ι ℝ) v = ‖v‖ ^ 2 := by
  rw [quadNormSq_def, Matrix.one_mulVec, EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]

/-- The norm induced by the identity matrix equals the Euclidean norm `‖v‖`. -/
@[simp, grind =] theorem quadNorm_one [Fintype ι] [DecidableEq ι] (v : EuclideanSpace ℝ ι) :
    quadNorm (1 : Matrix ι ι ℝ) v = ‖v‖ := by
  rw [quadNorm, quadNormSq_one, Real.sqrt_sq (norm_nonneg v)]

/-- Negating the vector argument leaves `quadNormSq` unchanged. -/
@[simp, grind =] theorem quadNormSq_neg_right [Fintype ι] (A : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) : quadNormSq A (-v) = quadNormSq A v := by
  simpa using quadNormSq_smul_right A (-1) v

/-- Negating the vector argument leaves `quadNorm` unchanged. -/
@[simp, grind =] theorem quadNorm_neg_right [Fintype ι] (A : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) : quadNorm A (-v) = quadNorm A v := by
  rw [quadNorm, quadNormSq_neg_right, quadNorm]

/-- Additivity of `quadNormSq` in the matrix argument. -/
theorem quadNormSq_add_left [Fintype ι] (A B : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    quadNormSq (A + B) v = quadNormSq A v + quadNormSq B v := by
  simp [quadNormSq, add_mulVec, dotProduct_add]

/-- Nonnegativity of `quadNormSq A v` for positive-semidefinite `A`. -/
theorem quadNormSq_nonneg_of_posSemidef [Fintype ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (v : EuclideanSpace ℝ ι) : 0 ≤ quadNormSq A v := by
  simpa [quadNormSq] using hA.dotProduct_mulVec_nonneg v.ofLp

/-- Strict positivity of `quadNormSq A v` for positive-definite `A` and `v ≠ 0`. -/
theorem quadNormSq_pos_of_posDef [Fintype ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) : 0 < quadNormSq A v :=
  hA.dotProduct_mulVec_pos (fun h ↦ hv (WithLp.ofLp_injective 2 h))

/-- Nonnegativity of `quadNorm A v` for every matrix `A` and vector `v`. -/
theorem quadNorm_nonneg [Fintype ι] (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    0 ≤ quadNorm A v := Real.sqrt_nonneg _

/-- Squaring `quadNorm A v` recovers `quadNormSq A v` when `A` is positive semidefinite. -/
theorem sq_quadNorm_of_posSemidef [Fintype ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (v : EuclideanSpace ℝ ι) : quadNorm A v ^ 2 = quadNormSq A v :=
  Real.sq_sqrt (quadNormSq_nonneg_of_posSemidef hA v)

/-- Weighted Cauchy–Schwarz inequality for positive-semidefinite matrices:
`|u.ofLp ⬝ᵥ (A *ᵥ v.ofLp)| ≤ quadNorm A u * quadNorm A v`. -/
theorem abs_dotProduct_mulVec_le_of_posSemidef [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (u v : EuclideanSpace ℝ ι) :
    |u.ofLp ⬝ᵥ (A *ᵥ v.ofLp)| ≤ quadNorm A u * quadNorm A v := by
  set a := quadNormSq A u
  set b := u.ofLp ⬝ᵥ (A *ᵥ v.ofLp)
  set c := quadNormSq A v
  have hsym : v.ofLp ⬝ᵥ A *ᵥ u.ofLp = u.ofLp ⬝ᵥ A *ᵥ v.ofLp := by
    simpa [star_trivial] using (hA.isHermitian.star_dotProduct_mulVec_comm v.ofLp u.ofLp)
  have hquad : ∀ t : ℝ, 0 ≤ c * (t * t) + (2 * b) * t + a := fun t ↦ by
    have hnn := quadNormSq_nonneg_of_posSemidef hA (u + t • v)
    have hexp : quadNormSq A (u + t • v) = c * (t * t) + (2 * b) * t + a := by
      simp only [quadNormSq]
      rw [show (u + t • v).ofLp = u.ofLp + t • v.ofLp from rfl, mulVec_add, dotProduct_add,
        add_dotProduct, add_dotProduct, Matrix.mulVec_smul]
      simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym]
      dsimp only [a, b, c, quadNormSq]
      ring
    linarith
  have hdisc : discrim c (2 * b) a ≤ 0 := discrim_le_zero hquad
  rw [discrim] at hdisc
  calc |b| = Real.sqrt (b ^ 2) := (Real.sqrt_sq_eq_abs b).symm
    _ ≤ Real.sqrt (a * c) := Real.sqrt_le_sqrt (by linarith)
    _ = quadNorm A u * quadNorm A v :=
        Real.sqrt_mul (quadNormSq_nonneg_of_posSemidef hA u) c

/-- Triangle inequality for `quadNorm A` when `A` is positive semidefinite. -/
theorem quadNorm_add_le_of_posSemidef [Fintype ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (u v : EuclideanSpace ℝ ι) : quadNorm A (u + v) ≤ quadNorm A u + quadNorm A v := by
  have hcs : u.ofLp ⬝ᵥ A *ᵥ v.ofLp ≤ quadNorm A u * quadNorm A v :=
    (le_abs_self _).trans (abs_dotProduct_mulVec_le_of_posSemidef hA u v)
  have hsym : v.ofLp ⬝ᵥ A *ᵥ u.ofLp = u.ofLp ⬝ᵥ A *ᵥ v.ofLp := by
    simpa [star_trivial] using (hA.isHermitian.star_dotProduct_mulVec_comm v.ofLp u.ofLp)
  have hsq : quadNormSq A (u + v) ≤ (quadNorm A u + quadNorm A v) ^ 2 := by
    have hexp : quadNormSq A (u + v) =
        quadNormSq A u + quadNormSq A v + 2 * (u.ofLp ⬝ᵥ A *ᵥ v.ofLp) := by
      simp only [quadNormSq]
      rw [show (u + v).ofLp = u.ofLp + v.ofLp from rfl, mulVec_add, dotProduct_add,
        add_dotProduct, add_dotProduct, hsym]; ring
    rw [hexp, add_sq, sq_quadNorm_of_posSemidef hA u, sq_quadNorm_of_posSemidef hA v]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (quadNorm_nonneg A u) (quadNorm_nonneg A v), hsq⟩

/-- Difference triangle inequality for `quadNorm A` when `A` is positive semidefinite. -/
theorem quadNorm_sub_le_of_posSemidef [Fintype ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (u v : EuclideanSpace ℝ ι) : quadNorm A (u - v) ≤ quadNorm A u + quadNorm A v := by
  rw [sub_eq_add_neg]
  exact (quadNorm_add_le_of_posSemidef hA u (-v)).trans_eq (by rw [quadNorm_neg_right])

/-- Triangle inequality for `quadNorm A` when `A` is positive definite. -/
theorem quadNorm_add_le_of_posDef [Fintype ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (u v : EuclideanSpace ℝ ι) : quadNorm A (u + v) ≤ quadNorm A u + quadNorm A v :=
  quadNorm_add_le_of_posSemidef hA.posSemidef u v

/-- Difference triangle inequality for `quadNorm A` when `A` is positive definite. -/
theorem quadNorm_sub_le_of_posDef [Fintype ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (u v : EuclideanSpace ℝ ι) : quadNorm A (u - v) ≤ quadNorm A u + quadNorm A v :=
  quadNorm_sub_le_of_posSemidef hA.posSemidef u v

/-- Cauchy–Schwarz inequality for positive-definite matrix norms:
`|⟪u, v⟫_ℝ| ≤ quadNorm A u * quadNorm A⁻¹ v`. -/
theorem inner_le_quadNorm_mul_quadNorm_inv [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (u v : EuclideanSpace ℝ ι) :
    |inner ℝ u v| ≤ quadNorm A u * quadNorm A⁻¹ v := by
  let _ := hA.isUnit.invertible
  have hcs := hA.star_dotProduct_mulVec_mul_le u.ofLp (A⁻¹ *ᵥ v.ofLp)
  simp only [star_trivial, mulVec_mulVec, Matrix.mul_inv_of_invertible, one_mulVec] at hcs
  have hinn : u.ofLp ⬝ᵥ v.ofLp = inner ℝ u v := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hinn, show (A⁻¹ *ᵥ v.ofLp) ⬝ᵥ v.ofLp = quadNormSq A⁻¹ v from
    dotProduct_comm _ _, ← sq] at hcs
  rw [quadNorm, quadNorm, ← Real.sqrt_mul (quadNormSq_nonneg_of_posSemidef hA.posSemidef u),
    ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hcs

/-- Primal-to-dual evaluation for positive-definite `A`:
`quadNormSq A (A⁻¹.toEuclideanLin w) = quadNormSq A⁻¹ w`. -/
theorem quadNormSq_apply_inv_toEuclideanLin [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (w : EuclideanSpace ℝ ι) :
    quadNormSq A (A⁻¹.toEuclideanLin w) = quadNormSq A⁻¹ w := by
  let _ := hA.isUnit.invertible
  simp only [quadNormSq_def]
  change (A⁻¹ *ᵥ w.ofLp) ⬝ᵥ (A *ᵥ (A⁻¹ *ᵥ w.ofLp)) = w.ofLp ⬝ᵥ (A⁻¹ *ᵥ w.ofLp)
  rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec, dotProduct_comm]

/-- Dual-to-primal evaluation for positive-definite `A`:
`quadNormSq A⁻¹ (A.toEuclideanLin w) = quadNormSq A w`. -/
theorem quadNormSq_inv_apply_toEuclideanLin [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (w : EuclideanSpace ℝ ι) :
    quadNormSq A⁻¹ (A.toEuclideanLin w) = quadNormSq A w := by
  let _ := hA.isUnit.invertible
  have hL : A⁻¹.toEuclideanLin (A.toEuclideanLin w) = w := by
    apply WithLp.ofLp_injective 2
    change A⁻¹ *ᵥ (A *ᵥ w.ofLp) = w.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
  rw [← quadNormSq_apply_inv_toEuclideanLin hA (A.toEuclideanLin w), hL]

/-- Loewner order antitonicity of inverse quadratic forms: if `A.PosDef` and `A ≤ B`, then
`quadNormSq B⁻¹ v ≤ quadNormSq A⁻¹ v`. -/
theorem quadNormSq_inv_le_of_posDef_le [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hab : A ≤ B) (v : EuclideanSpace ℝ ι) :
    quadNormSq B⁻¹ v ≤ quadNormSq A⁻¹ v := by
  have hnn := (Matrix.le_iff.mp (hA.inv_le_inv hab)).dotProduct_mulVec_nonneg v.ofLp
  simpa [quadNormSq, star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] using hnn

/-- Loewner order antitonicity of inverse matrix norms: if `A.PosDef` and `A ≤ B`, then
`quadNorm B⁻¹ v ≤ quadNorm A⁻¹ v`. -/
theorem quadNorm_inv_le_of_posDef_le [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hab : A ≤ B) (v : EuclideanSpace ℝ ι) :
    quadNorm B⁻¹ v ≤ quadNorm A⁻¹ v :=
  Real.sqrt_le_sqrt (quadNormSq_inv_le_of_posDef_le hA hab v)

/-- Lower bound on `quadNormSq A v` when `lam • 1 ≤ A`. -/
theorem lam_mul_norm_sq_le_quadNormSq_of_smul_one_le [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {lam : ℝ} (hA : lam • (1 : Matrix ι ι ℝ) ≤ A)
    (v : EuclideanSpace ℝ ι) : lam * ‖v‖ ^ 2 ≤ quadNormSq A v := by
  have hnn := (Matrix.le_iff.mp hA).dotProduct_mulVec_nonneg v.ofLp
  have hdot : v.ofLp ⬝ᵥ (A - lam • (1 : Matrix ι ι ℝ)) *ᵥ v.ofLp =
      quadNormSq A v - lam * ‖v‖ ^ 2 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, quadNormSq_def, EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  rw [star_trivial, hdot] at hnn
  linarith

/-- Lower bound `Real.sqrt lam * ‖v‖ ≤ quadNorm A v` when `0 ≤ lam` and `lam • 1 ≤ A`. -/
theorem sqrt_lam_mul_norm_le_quadNorm_of_smul_one_le [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (hA : lam • (1 : Matrix ι ι ℝ) ≤ A)
    (v : EuclideanSpace ℝ ι) : Real.sqrt lam * ‖v‖ ≤ quadNorm A v := by
  rw [quadNorm_def]
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, Real.sq_sqrt hlam]
  exact lam_mul_norm_sq_le_quadNormSq_of_smul_one_le hA v

end QuadraticNorms

/-! ### 2. Regularized ridge design matrices and ridge estimator -/

section RidgeDesign

variable {ι : Type*} [DecidableEq ι]

/-- The regularized ridge design matrix `λ I + ∑ k ∈ Finset.range n, x_k x_kᵀ`. -/
@[expose] def ridgeDesign (lam : ℝ) (x : ℕ → EuclideanSpace ℝ ι) (n : ℕ) : Matrix ι ι ℝ :=
  lam • 1 + ∑ k ∈ Finset.range n, Matrix.vecMulVec (x k).ofLp (x k).ofLp

/-- Definitional expansion of `Matrix.ridgeDesign`. -/
theorem ridgeDesign_def (lam : ℝ) (x : ℕ → EuclideanSpace ℝ ι) (n : ℕ) :
    ridgeDesign lam x n =
      lam • 1 + ∑ k ∈ Finset.range n, Matrix.vecMulVec (x k).ofLp (x k).ofLp := rfl

/-- At horizon `0`, `ridgeDesign lam x 0 = lam • 1`. -/
@[simp, grind =] theorem ridgeDesign_zero (lam : ℝ) (x : ℕ → EuclideanSpace ℝ ι) :
    ridgeDesign lam x 0 = lam • 1 := by simp [ridgeDesign]

/-- Rank-one update step for `Matrix.ridgeDesign`. -/
@[simp, grind =] theorem ridgeDesign_succ (lam : ℝ) (x : ℕ → EuclideanSpace ℝ ι) (n : ℕ) :
    ridgeDesign lam x (n + 1) =
      ridgeDesign lam x n + Matrix.vecMulVec (x n).ofLp (x n).ofLp := by
  simp [ridgeDesign, Finset.sum_range_succ, add_assoc]

/-- Deterministic bridge identifying `ridgeDesign` with `ProbabilityTheory.selfNormDesignMatrix`. -/
theorem ridgeDesign_eq_selfNormDesignMatrix (lam : ℝ) (x : ℕ → EuclideanSpace ℝ ι) (n : ℕ) :
    ridgeDesign lam x n =
      ProbabilityTheory.selfNormDesignMatrix (lam • 1) (fun k (_ : Unit) ↦ x k) n () := rfl

/-- Every ridge design matrix `ridgeDesign lam x n` is Hermitian. -/
theorem isHermitian_ridgeDesign (lam : ℝ) (x : ℕ → EuclideanSpace ℝ ι) (n : ℕ) :
    (ridgeDesign lam x n).IsHermitian :=
  ProbabilityTheory.selfNormDesignMatrix_isHermitian
    (IsSelfAdjoint.smul (IsSelfAdjoint.all lam) isHermitian_one)
    (fun k (_ : Unit) ↦ x k) n ()

/-- For `0 < lam`, `ridgeDesign lam x n` is positive definite. -/
theorem posDef_ridgeDesign {lam : ℝ} (hlam : 0 < lam)
    (x : ℕ → EuclideanSpace ℝ ι) (n : ℕ) : (ridgeDesign lam x n).PosDef :=
  ProbabilityTheory.selfNormDesignMatrix_posDef (Matrix.PosDef.one.smul hlam)
    (fun k (_ : Unit) ↦ x k) n ()

/-- For `0 < lam`, the inverse `(ridgeDesign lam x n)⁻¹` is positive definite. -/
theorem posDef_ridgeDesign_inv [Fintype ι] {lam : ℝ} (hlam : 0 < lam)
    (x : ℕ → EuclideanSpace ℝ ι) (n : ℕ) :
    (ridgeDesign lam x n)⁻¹.PosDef := (posDef_ridgeDesign hlam x n).inv

/-- Loewner lower bound `lam • 1 ≤ ridgeDesign lam x n`. -/
theorem smul_one_le_ridgeDesign (lam : ℝ) (x : ℕ → EuclideanSpace ℝ ι) (n : ℕ) :
    lam • (1 : Matrix ι ι ℝ) ≤ ridgeDesign lam x n := by
  rw [Matrix.le_iff, ridgeDesign_def, add_sub_cancel_left]
  exact Matrix.posSemidef_sum _ fun k _ ↦ by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (x k).ofLp

/-- Regularization lower bound `Real.sqrt lam * ‖v‖ ≤ quadNorm (ridgeDesign lam x n) v` for
`0 ≤ lam`. -/
theorem sqrt_lam_mul_norm_le_quadNorm_ridgeDesign [Fintype ι] {lam : ℝ} (hlam : 0 ≤ lam)
    (x : ℕ → EuclideanSpace ℝ ι) (n : ℕ) (v : EuclideanSpace ℝ ι) :
    Real.sqrt lam * ‖v‖ ≤ quadNorm (ridgeDesign lam x n) v :=
  sqrt_lam_mul_norm_le_quadNorm_of_smul_one_le hlam (smul_one_le_ridgeDesign lam x n) v

/-- Log-determinant upper bound for regularized ridge design matrices under bounded covariates:
for `[Nonempty ι]`, `0 < lam`, and `∀ k < n, ‖x k‖ ≤ L`,
`Real.log ((ridgeDesign lam x n).det / lam ^ Fintype.card ι) ≤`
`(Fintype.card ι : ℝ) * Real.log (1 + (n : ℝ) * L ^ 2 / (lam * Fintype.card ι))`. -/
theorem log_det_ridgeDesign_div_pow_le_of_norm_le [Fintype ι] [Nonempty ι] {lam L : ℝ}
    (hlam : 0 < lam) (x : ℕ → EuclideanSpace ℝ ι) (n : ℕ) (hx : ∀ k < n, ‖x k‖ ≤ L) :
    Real.log ((ridgeDesign lam x n).det / lam ^ Fintype.card ι) ≤
      (Fintype.card ι : ℝ) * Real.log (1 + (n : ℝ) * L ^ 2 / (lam * Fintype.card ι)) := by
  have h := ProbabilityTheory.log_selfNormDesignMatrix_det_div_smul_one_le
    (fun k (_ : Unit) ↦ x k) n () hlam hx
  simpa [ridgeDesign_eq_selfNormDesignMatrix] using h

/-- **Unsquared elliptical potential lemma**: for `0 < lam`,
`∑ t ∈ Finset.range T, min 1 (quadNorm (ridgeDesign lam x t)⁻¹ (x t)) ≤`
`Real.sqrt (2 * (T : ℝ) * Real.log ((ridgeDesign lam x T).det / lam ^ Fintype.card ι))`. -/
theorem sum_min_one_quadNorm_inv_le [Fintype ι] {lam : ℝ} (hlam : 0 < lam)
    (x : ℕ → EuclideanSpace ℝ ι) (T : ℕ) :
    ∑ t ∈ Finset.range T, min 1 (quadNorm (ridgeDesign lam x t)⁻¹ (x t)) ≤
      Real.sqrt (2 * (T : ℝ) * Real.log ((ridgeDesign lam x T).det / lam ^ Fintype.card ι)) := by
  set a : ℕ → ℝ := fun t ↦ min 1 (quadNorm (ridgeDesign lam x t)⁻¹ (x t))
  have ha_sq : ∀ t, a t ^ 2 = min 1 (quadNormSq (ridgeDesign lam x t)⁻¹ (x t)) := fun t ↦ by
    have hnn := quadNormSq_nonneg_of_posSemidef (posDef_ridgeDesign_inv hlam x t).posSemidef (x t)
    rcases le_total (quadNorm (ridgeDesign lam x t)⁻¹ (x t)) 1 with ht | ht
    · rw [show a t = quadNorm (ridgeDesign lam x t)⁻¹ (x t) from min_eq_right ht,
        min_eq_right (by simpa [quadNorm_def, Real.sqrt_le_one] using ht),
        quadNorm_def, Real.sq_sqrt hnn]
    · rw [show a t = 1 from min_eq_left ht,
        min_eq_left (by simpa [quadNorm_def, Real.one_le_sqrt] using ht), one_pow]
  have hsq_sum : ∑ t ∈ Finset.range T, min 1 (quadNormSq (ridgeDesign lam x t)⁻¹ (x t)) ≤
      2 * Real.log ((ridgeDesign lam x T).det / lam ^ Fintype.card ι) := by
    have hpot := ProbabilityTheory.sum_min_selfNormDesignNormSq_one_le
      (Matrix.PosDef.one.smul hlam) (fun k (_ : Unit) ↦ x k) T ()
    simpa [ridgeDesign_eq_selfNormDesignMatrix, quadNormSq_inv_eq_selfNormDesignNormSq,
      min_comm] using hpot
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range T) (fun _ ↦ (1 : ℝ)) a
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
  refine Real.le_sqrt_of_sq_le ?_
  calc (∑ t ∈ Finset.range T, a t) ^ 2
      ≤ (T : ℝ) * ∑ t ∈ Finset.range T, a t ^ 2 := hcs
    _ = (T : ℝ) * ∑ t ∈ Finset.range T,
          min 1 (quadNormSq (ridgeDesign lam x t)⁻¹ (x t)) := by simp_rw [ha_sq]
    _ ≤ (T : ℝ) * (2 * Real.log ((ridgeDesign lam x T).det / lam ^ Fintype.card ι)) :=
        mul_le_mul_of_nonneg_left hsq_sum (Nat.cast_nonneg T)
    _ = 2 * (T : ℝ) * Real.log ((ridgeDesign lam x T).det / lam ^ Fintype.card ι) := by ring

/-- The regularized ridge least-squares estimator `V_n⁻¹ (∑ k ∈ Finset.range n, y_k x_k)` in
`EuclideanSpace ℝ ι`. -/
@[expose] noncomputable def ridgeEstimator [Fintype ι] (lam : ℝ) (x : ℕ → EuclideanSpace ℝ ι)
    (y : ℕ → ℝ) (n : ℕ) : EuclideanSpace ℝ ι :=
  (ridgeDesign lam x n)⁻¹.toEuclideanLin (∑ k ∈ Finset.range n, y k • x k)

/-- Definitional expansion of `Matrix.ridgeEstimator`. -/
theorem ridgeEstimator_def [Fintype ι] (lam : ℝ) (x : ℕ → EuclideanSpace ℝ ι)
    (y : ℕ → ℝ) (n : ℕ) :
    ridgeEstimator lam x y n =
      (ridgeDesign lam x n)⁻¹.toEuclideanLin (∑ k ∈ Finset.range n, y k • x k) := rfl

/-- At horizon `0`, the ridge estimator equals `0`. -/
@[simp, grind =] theorem ridgeEstimator_zero [Fintype ι] (lam : ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → ℝ) : ridgeEstimator lam x y 0 = 0 := by
  simp [ridgeEstimator]

private lemma vecMulVec_toEuclideanLin_eq_inner_smul [Fintype ι] (u θ : EuclideanSpace ℝ ι) :
    (Matrix.vecMulVec u.ofLp u.ofLp).toEuclideanLin θ = ⟪θ, u⟫_ℝ • u := by
  apply WithLp.ofLp_injective 2
  change Matrix.vecMulVec u.ofLp u.ofLp *ᵥ θ.ofLp = ⟪θ, u⟫_ℝ • u.ofLp
  rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]

/-- **Deterministic ridge error decomposition**: if `0 < lam` and `y k = ⟪θ, x k⟫_ℝ + η k` for
all `k < n`, then
`quadNorm (ridgeDesign lam x n) (θ - ridgeEstimator lam x y n) ≤`
`Real.sqrt lam * ‖θ‖ + quadNorm (ridgeDesign lam x n)⁻¹ (∑ k ∈ Finset.range n, η k • x k)`. -/
theorem quadNorm_sub_ridgeEstimator_le [Fintype ι] {lam : ℝ} (hlam : 0 < lam)
    (x : ℕ → EuclideanSpace ℝ ι) (y η : ℕ → ℝ) (θ : EuclideanSpace ℝ ι) (n : ℕ)
    (hy : ∀ k < n, y k = ⟪θ, x k⟫_ℝ + η k) :
    quadNorm (ridgeDesign lam x n) (θ - ridgeEstimator lam x y n) ≤
      Real.sqrt lam * ‖θ‖ +
        quadNorm (ridgeDesign lam x n)⁻¹ (∑ k ∈ Finset.range n, η k • x k) := by
  set V := ridgeDesign lam x n
  have hV : V.PosDef := posDef_ridgeDesign hlam x n
  let _ := hV.isUnit.invertible
  set S : EuclideanSpace ℝ ι := ∑ k ∈ Finset.range n, η k • x k
  have hsum_y : ∑ k ∈ Finset.range n, y k • x k =
      V.toEuclideanLin θ - lam • θ + S := by
    have hterm : ∀ k ∈ Finset.range n, y k • x k =
        (Matrix.vecMulVec (x k).ofLp (x k).ofLp).toEuclideanLin θ + η k • x k := fun k hk ↦ by
      rw [hy k (Finset.mem_range.mp hk), add_smul, vecMulVec_toEuclideanLin_eq_inner_smul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← LinearMap.sum_apply, ← map_sum]
    have hVsub : (∑ k ∈ Finset.range n, Matrix.vecMulVec (x k).ofLp (x k).ofLp).toEuclideanLin θ =
        V.toEuclideanLin θ - lam • θ := by
      have heq : ∑ k ∈ Finset.range n, Matrix.vecMulVec (x k).ofLp (x k).ofLp =
          V - lam • (1 : Matrix ι ι ℝ) := by simp [V, ridgeDesign_def]
      rw [heq, map_sub, LinearMap.sub_apply]
      congr 1
      apply WithLp.ofLp_injective 2
      change (lam • (1 : Matrix ι ι ℝ)) *ᵥ θ.ofLp = lam • θ.ofLp
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hVsub]
  have hdiff : θ - ridgeEstimator lam x y n =
      V⁻¹.toEuclideanLin (lam • θ) - V⁻¹.toEuclideanLin S := by
    have hVinv_V : V⁻¹.toEuclideanLin (V.toEuclideanLin θ) = θ := by
      apply WithLp.ofLp_injective 2
      change V⁻¹ *ᵥ (V *ᵥ θ.ofLp) = θ.ofLp
      rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
    rw [ridgeEstimator_def]
    change θ - V⁻¹.toEuclideanLin (∑ k ∈ Finset.range n, y k • x k) = _
    rw [hsum_y, map_add, map_sub, hVinv_V]
    abel
  have hu₁ : quadNorm V (V⁻¹.toEuclideanLin (lam • θ)) ≤ Real.sqrt lam * ‖θ‖ := by
    rw [quadNorm_def, quadNormSq_apply_inv_toEuclideanLin hV, ← quadNorm_def,
      quadNorm_smul_right, abs_of_pos hlam, quadNorm_def, quadNormSq_inv_eq_selfNormDesignNormSq]
    have hinv_le : ProbabilityTheory.selfNormDesignNormSq V θ ≤ ‖θ‖ ^ 2 / lam :=
      ProbabilityTheory.selfNormDesignNormSq_le_of_smul_one_le hlam
        (smul_one_le_ridgeDesign lam x n) θ
    have hsqrt_le : Real.sqrt (ProbabilityTheory.selfNormDesignNormSq V θ) ≤
        ‖θ‖ / Real.sqrt lam := by
      refine Real.sqrt_le_iff.mpr ⟨div_nonneg (norm_nonneg θ) (Real.sqrt_nonneg lam), ?_⟩
      rw [div_pow, Real.sq_sqrt hlam.le]
      exact hinv_le
    calc lam * Real.sqrt (ProbabilityTheory.selfNormDesignNormSq V θ)
        ≤ lam * (‖θ‖ / Real.sqrt lam) := mul_le_mul_of_nonneg_left hsqrt_le hlam.le
      _ = Real.sqrt lam * ‖θ‖ := by
          rw [mul_div_assoc', div_eq_iff (Real.sqrt_pos.mpr hlam).ne', mul_right_comm,
            Real.mul_self_sqrt hlam.le]
  have hu₂ : quadNorm V (V⁻¹.toEuclideanLin S) = quadNorm V⁻¹ S := by
    rw [quadNorm_def, quadNormSq_apply_inv_toEuclideanLin hV, quadNorm_def]
  rw [hdiff]
  exact (quadNorm_sub_le_of_posDef hV _ _).trans (add_le_add hu₁ hu₂.le)

end RidgeDesign

end Matrix

namespace ProbabilityTheory

/-! ### 3. Time-uniform ridge confidence ellipsoids -/

section ConfidenceEllipsoid

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma selfNorm_sq_threshold_of_ridge_gt {lam σ δ : ℝ}
    (hlam : 0 < lam) (hσ : 0 < σ) (hδ : 0 < δ)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (η : ℕ → Ω → ℝ)
    (θ : EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω)
    (hgt : Matrix.quadNorm (Matrix.ridgeDesign lam (fun k ↦ X k ω) n)
        (θ - Matrix.ridgeEstimator lam (fun k ↦ X k ω)
          (fun k ↦ inner ℝ θ (X k ω) + η k ω) n) >
      Real.sqrt lam * ‖θ‖ +
        σ * Real.sqrt (2 * Real.log (1 / δ) +
          Real.log ((Matrix.ridgeDesign lam (fun k ↦ X k ω) n).det / lam ^ Fintype.card ι))) :
    2 * σ ^ 2 * Real.log
        (Real.sqrt ((selfNormDesignMatrix (lam • (1 : Matrix ι ι ℝ)) X n ω).det /
          (lam • (1 : Matrix ι ι ℝ)).det) / δ) <
      selfNormDesignNormSq (selfNormDesignMatrix (lam • (1 : Matrix ι ι ℝ)) X n ω)
        (selfNormWeightedSum X η n ω) := by
  set V := Matrix.ridgeDesign lam (fun k ↦ X k ω) n
  have hV : V.PosDef := Matrix.posDef_ridgeDesign hlam (fun k ↦ X k ω) n
  have hdecomp := Matrix.quadNorm_sub_ridgeEstimator_le hlam (fun k ↦ X k ω)
    (fun k ↦ inner ℝ θ (X k ω) + η k ω) (fun k ↦ η k ω) θ n (fun _ _ ↦ rfl)
  set S := selfNormWeightedSum X η n ω
  have hS_eq : ∑ k ∈ Finset.range n, η k ω • X k ω = S := rfl
  rw [hS_eq] at hdecomp
  have hlt_norm : σ * Real.sqrt (2 * Real.log (1 / δ) +
      Real.log (V.det / lam ^ Fintype.card ι)) < Matrix.quadNorm V⁻¹ S := by linarith
  have hq_nn : 0 ≤ selfNormDesignNormSq V S :=
    selfNormDesignNormSq_nonneg hV.posSemidef S
  have hq_eq : Matrix.quadNorm V⁻¹ S = Real.sqrt (selfNormDesignNormSq V S) := by
    rw [Matrix.quadNorm_def, Matrix.quadNormSq_inv_eq_selfNormDesignNormSq]
  rw [hq_eq] at hlt_norm
  set L : ℝ := 2 * Real.log (1 / δ) + Real.log (V.det / lam ^ Fintype.card ι)
  have hsq_lt : σ ^ 2 * L < selfNormDesignNormSq V S := by
    rcases le_or_gt L 0 with hL | hL
    · have hsqrt0 : Real.sqrt L = 0 := Real.sqrt_eq_zero_of_nonpos hL
      rw [hsqrt0, mul_zero] at hlt_norm
      have hQ_pos : 0 < selfNormDesignNormSq V S := lt_of_not_ge fun hle ↦ by
        rw [Real.sqrt_eq_zero_of_nonpos hle] at hlt_norm; exact lt_irrefl 0 hlt_norm
      exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg σ) hL).trans_lt hQ_pos
    · have hpow := pow_lt_pow_left₀ hlt_norm (by positivity) (by norm_num : 2 ≠ 0)
      rw [mul_pow, Real.sq_sqrt hL.le, Real.sq_sqrt hq_nn] at hpow
      exact hpow
  have hdet_lam : (lam • (1 : Matrix ι ι ℝ)).det = lam ^ Fintype.card ι := by simp
  have hdes_eq : selfNormDesignMatrix (lam • (1 : Matrix ι ι ℝ)) X n ω = V := rfl
  rw [hdes_eq, hdet_lam]
  have hratio_pos : 0 < V.det / lam ^ Fintype.card ι :=
    div_pos hV.det_pos (pow_pos hlam _)
  have hlog_eq : 2 * σ ^ 2 * Real.log (Real.sqrt (V.det / lam ^ Fintype.card ι) / δ) =
      σ ^ 2 * L := by
    rw [Real.log_div (Real.sqrt_pos.mpr hratio_pos).ne' hδ.ne',
      Real.log_sqrt hratio_pos.le]
    dsimp only [L]
    rw [one_div, Real.log_inv]
    ring
  rw [hlog_eq]
  exact hsq_lt

/-- **Time-uniform regularized ridge confidence ellipsoid** (Abbasi-Yadkori–Pál–Szepesvári,
2011, Theorem 2; Lattimore–Szepesvári, Theorem 20.5): for adapted covariates `X` and
conditionally `σ`-sub-Gaussian noise `η` (`0 < σ`, `0 < lam`, `0 < δ`), with probability at
least `1 - δ`, simultaneously for all `n : ℕ`, the ridge least-squares estimator `θ_hat_n`
satisfies
`quadNorm V_n (θ - θ_hat_n) ≤ √lam * ‖θ‖ + σ * √(2 * log (1 / δ) + log (det V_n / lam^|ι|))`. -/
theorem measureReal_exists_quadNorm_sub_ridgeEstimator_gt_le
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {η : ℕ → Ω → ℝ} {lam σ δ : ℝ}
    (hX : StronglyAdapted ℱ X) (hη : IsCondSubgaussian ℱ P η σ)
    (hσ : 0 < σ) (hlam : 0 < lam) (hδ : 0 < δ) (θ : EuclideanSpace ℝ ι) :
    P.real {ω | ∃ n : ℕ,
      Matrix.quadNorm (Matrix.ridgeDesign lam (fun k ↦ X k ω) n)
        (θ - Matrix.ridgeEstimator lam (fun k ↦ X k ω)
          (fun k ↦ inner ℝ θ (X k ω) + η k ω) n) >
      Real.sqrt lam * ‖θ‖ +
        σ * Real.sqrt (2 * Real.log (1 / δ) +
          Real.log ((Matrix.ridgeDesign lam (fun k ↦ X k ω) n).det / lam ^ Fintype.card ι))} ≤
            δ := by
  have hV : (lam • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hlam
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (measureReal_exists_selfNormDesignNormSq_gt_le hV hX hη hδ)
  rcases hω with ⟨n, hn⟩
  exact ⟨n, selfNorm_sq_threshold_of_ridge_gt hlam hσ hδ X η θ n ω hn⟩

/-- **Finite-horizon bounded-covariate ridge confidence ellipsoid**: if `[Nonempty ι]`,
`0 < σ`, `0 < lam`, `0 < δ`, and `‖X k ω‖ ≤ L` for all `k < T`, then with probability at least
`1 - δ`, simultaneously for all `n ≤ T`,
`quadNorm V_n (θ - θ_hat_n) ≤
  √lam * ‖θ‖ + σ * √(2 * log (1 / δ) + |ι| * log (1 + T * L^2 / (lam * |ι|)))`. -/
theorem measureReal_exists_le_quadNorm_sub_ridgeEstimator_gt_le [Nonempty ι]
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {η : ℕ → Ω → ℝ} {lam σ δ L : ℝ} {T : ℕ}
    (hX : StronglyAdapted ℱ X) (hX_bd : ∀ k < T, ∀ ω, ‖X k ω‖ ≤ L)
    (hη : IsCondSubgaussian ℱ P η σ) (hσ : 0 < σ) (hlam : 0 < lam) (hδ : 0 < δ)
    (θ : EuclideanSpace ℝ ι) :
    P.real {ω | ∃ n ≤ T,
      Matrix.quadNorm (Matrix.ridgeDesign lam (fun k ↦ X k ω) n)
        (θ - Matrix.ridgeEstimator lam (fun k ↦ X k ω)
          (fun k ↦ inner ℝ θ (X k ω) + η k ω) n) >
      Real.sqrt lam * ‖θ‖ +
        σ * Real.sqrt (2 * Real.log (1 / δ) +
          (Fintype.card ι : ℝ) *
            Real.log (1 + (T : ℝ) * L ^ 2 / (lam * Fintype.card ι)))} ≤ δ := by
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (measureReal_exists_quadNorm_sub_ridgeEstimator_gt_le ℱ P hX hη hσ hlam hδ θ)
  rcases hω with ⟨n, hnT, hn⟩
  have hlog : Real.log ((Matrix.ridgeDesign lam (fun k ↦ X k ω) n).det / lam ^ Fintype.card ι) ≤
      (Fintype.card ι : ℝ) * Real.log (1 + (T : ℝ) * L ^ 2 / (lam * Fintype.card ι)) := by
    have hlog_n := Matrix.log_det_ridgeDesign_div_pow_le_of_norm_le hlam (fun k ↦ X k ω) n
      fun k hk ↦ hX_bd k (hk.trans_le hnT) ω
    have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hnum_le : (n : ℝ) * L ^ 2 ≤ (T : ℝ) * L ^ 2 :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnT) (sq_nonneg L)
    have harg_le : 1 + (n : ℝ) * L ^ 2 / (lam * Fintype.card ι) ≤
        1 + (T : ℝ) * L ^ 2 / (lam * Fintype.card ι) :=
      add_le_add_right (div_le_div_of_nonneg_right hnum_le (by positivity)) 1
    exact hlog_n.trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) harg_le) hcard_pos.le)
  exact ⟨n, lt_of_le_of_lt (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add le_rfl hlog)) hσ.le)) hn⟩

end ConfidenceEllipsoid

/-! ### 4. Internal non-vacuity and sharpness checks -/

section Witness

/-- Concrete non-vacuity witness on `Bool` and `EuclideanSpace ℝ (Fin 2)`: a filtered fair-coin
probability space with path-dependent covariates (`X 1 true ≠ X 1 false`), conditionally
`1`-sub-Gaussian noise (`η 0 true ≠ η 0 false`), a genuinely non-diagonal ridge design matrix
(`V_2 0 1 ≠ 0` and `det V_2 > 1`), nontrivial ridge estimation error (`θ_hat_2 ≠ θ`), and both
the unsquared elliptical potential bound and the time-uniform confidence ellipsoid bound. -/
private theorem exists_nontrivial_ridgeEllipsoid_witness :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : ℕ → Bool → EuclideanSpace ℝ (Fin 2)) (η : ℕ → Bool → ℝ)
      (θ : EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧ StronglyAdapted ℱ X ∧ IsCondSubgaussian ℱ P η 1 ∧
      X 1 true ≠ X 1 false ∧ η 0 true ≠ η 0 false ∧
      Matrix.ridgeDesign 1 (fun k ↦ X k false) 2 0 1 ≠ 0 ∧
      1 < (Matrix.ridgeDesign 1 (fun k ↦ X k false) 2).det ∧
      Matrix.ridgeEstimator 1 (fun k ↦ X k false)
        (fun k ↦ inner ℝ θ (X k false) + η k false) 2 ≠ θ ∧
      (∀ T ω, ∑ t ∈ Finset.range T,
          min 1 (Matrix.quadNorm (Matrix.ridgeDesign 1 (fun k ↦ X k ω) t)⁻¹ (X t ω)) ≤
        Real.sqrt (2 * (T : ℝ) *
          Real.log ((Matrix.ridgeDesign 1 (fun k ↦ X k ω) T).det /
            (1 : ℝ) ^ Fintype.card (Fin 2)))) ∧
      (∀ δ : ℝ, 0 < δ → P.real {ω | ∃ n : ℕ,
        Matrix.quadNorm (Matrix.ridgeDesign 1 (fun k ↦ X k ω) n)
          (θ - Matrix.ridgeEstimator 1 (fun k ↦ X k ω)
            (fun k ↦ inner ℝ θ (X k ω) + η k ω) n) >
        Real.sqrt 1 * ‖θ‖ +
          1 * Real.sqrt (2 * Real.log (1 / δ) +
            Real.log ((Matrix.ridgeDesign 1 (fun k ↦ X k ω) n).det /
              (1 : ℝ) ^ Fintype.card (Fin 2)))} ≤ δ) := by
  let P : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) := MeasureTheory.fairCoinFiltration
  let X : ℕ → Bool → EuclideanSpace ℝ (Fin 2) :=
    fun i b ↦ if i = 0 then !₂[1, 0] else if b then !₂[0, 1] else !₂[1, 1]
  let η : ℕ → Bool → ℝ := fun i b ↦ if i = 0 then (if b then 1 else -1) else 0
  let θ : EuclideanSpace ℝ (Fin 2) := !₂[1, -1]
  have hX : StronglyAdapted ℱ X := fun n ↦ by
    cases n with
    | zero =>
      change StronglyMeasurable[MeasureTheory.fairCoinFiltration 0] (X 0)
      rw [MeasureTheory.fairCoinFiltration_zero]; exact stronglyMeasurable_const
    | succ k =>
      change StronglyMeasurable[MeasureTheory.fairCoinFiltration (k + 1)] (X (k + 1))
      rw [MeasureTheory.fairCoinFiltration_succ]
      let _ : MeasurableSpace Bool := ⊤
      exact Measurable.stronglyMeasurable fun _ _ ↦ trivial
  have hη_meas : ∀ i, Measurable[ℱ (i + 1)] (η i) := fun i ↦ by
    change Measurable[MeasureTheory.fairCoinFiltration (i + 1)] (η i)
    rw [MeasureTheory.fairCoinFiltration_succ]; intro _ _; trivial
  have hη_bdd : ∀ i, ∀ᵐ ω ∂P, |η i ω| ≤ 1 := fun i ↦ ae_of_all _ fun b ↦ by
    cases i <;> cases b <;> norm_num [η]
  have hη_mean : ∀ i : ℕ, P[η i | ℱ i] =ᵐ[P] 0 := fun i ↦ by
    cases i with
    | zero =>
      change P[η 0 | MeasureTheory.fairCoinFiltration 0] =ᵐ[P] 0
      rw [MeasureTheory.fairCoinFiltration_zero]
      have hbot : P[η 0 | ⊥] = fun _ ↦ ∫ ω, η 0 ω ∂P := by simp
      rw [hbot]; refine ae_of_all _ fun _ ↦ ?_
      dsimp only [P, η]; rw [ProbabilityTheory.integral_bernoulliMeasure]; norm_num
    | succ k =>
      have hk : η (k + 1) = 0 := by ext b; simp [η]
      rw [hk, condExp_zero]
  have hη : IsCondSubgaussian ℱ P η 1 :=
    IsCondSubgaussian.of_condExp_eq_zero_of_abs_le hη_meas hη_bdd hη_mean
  have hX_ne : X 1 true ≠ X 1 false := fun h ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [X] at h0
  have hV01 : Matrix.ridgeDesign 1 (fun k ↦ X k false) 2 0 1 ≠ 0 := by
    simp [Matrix.ridgeDesign_def, X]
  have hVdet : 1 < (Matrix.ridgeDesign 1 (fun k ↦ X k false) 2).det := by
    rw [Matrix.det_fin_two]
    simp [Matrix.ridgeDesign_def, X]; norm_num
  have hest_ne : Matrix.ridgeEstimator 1 (fun k ↦ X k false)
      (fun k ↦ inner ℝ θ (X k false) + η k false) 2 ≠ θ := by
    intro heq
    have hV : (Matrix.ridgeDesign 1 (fun k ↦ X k false) 2).PosDef :=
      Matrix.posDef_ridgeDesign zero_lt_one _ 2
    let _ := hV.isUnit.invertible
    have hofLp := congrArg WithLp.ofLp heq
    rw [Matrix.ridgeEstimator_def] at hofLp
    change (Matrix.ridgeDesign 1 (fun k ↦ X k false) 2)⁻¹ *ᵥ
      (∑ k ∈ Finset.range 2, (inner ℝ θ (X k false) + η k false) • X k false).ofLp = θ.ofLp at hofLp
    have hmul := congrArg (Matrix.ridgeDesign 1 (fun k ↦ X k false) 2 *ᵥ ·) hofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec] at hmul
    have h0 := congrFun hmul 0
    simp only [Matrix.ridgeDesign_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      X, η, θ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    norm_num [PiLp.inner_apply] at h0
  refine ⟨P, ℱ, X, η, θ, inferInstance, hX, hη, hX_ne, by norm_num [η],
    hV01, hVdet, hest_ne,
    fun T ω ↦ Matrix.sum_min_one_quadNorm_inv_le zero_lt_one (fun k ↦ X k ω) T,
    fun δ hδ ↦ measureReal_exists_quadNorm_sub_ridgeEstimator_gt_le ℱ P hX hη
      zero_lt_one zero_lt_one hδ θ⟩

/-- Sharpness check on `Bool`: without `IsCondSubgaussian`, the ridge confidence ellipsoid bound
fails at `n = 1` with probability `1 > 1 / 2`. -/
example :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : ℕ → Bool → EuclideanSpace ℝ (Fin 1)) (η : ℕ → Bool → ℝ)
      (θ : EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure P ∧ StronglyAdapted ℱ X ∧
      (∀ i, Measurable[ℱ (i + 1)] (η i)) ∧ η 0 true ≠ η 0 false ∧
      ¬ IsCondSubgaussian ℱ P η 1 ∧
      (1 / 2 : ℝ) < P.real {ω | ∃ n : ℕ,
        Matrix.quadNorm (Matrix.ridgeDesign 1 (fun k ↦ X k ω) n)
          (θ - Matrix.ridgeEstimator 1 (fun k ↦ X k ω)
            (fun k ↦ inner ℝ θ (X k ω) + η k ω) n) >
        Real.sqrt 1 * ‖θ‖ +
          1 * Real.sqrt (2 * Real.log (1 / (1 / 2 : ℝ)) +
            Real.log ((Matrix.ridgeDesign 1 (fun k ↦ X k ω) n).det /
              (1 : ℝ) ^ Fintype.card (Fin 1)))} := by
  let P : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) := MeasureTheory.fairCoinFiltration
  let X : ℕ → Bool → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ !₂[1]
  let η : ℕ → Bool → ℝ := fun i b ↦ if i = 0 then (if b then 4 else 3) else 0
  let θ : EuclideanSpace ℝ (Fin 1) := 0
  have hX : StronglyAdapted ℱ X := fun _ ↦ stronglyMeasurable_const
  have hη_meas : ∀ i, Measurable[ℱ (i + 1)] (η i) := fun i ↦ by
    change Measurable[MeasureTheory.fairCoinFiltration (i + 1)] (η i)
    rw [MeasureTheory.fairCoinFiltration_succ]; intro _ _; trivial
  have hnot : ¬ IsCondSubgaussian ℱ P η 1 := by
    intro hsub
    have hconst (c : ℝ) : ∫ _ : Bool, c ∂P = c := by
      rw [integral_const, probReal_univ, one_smul]
    have hint : ∫ ω, Real.exp (1 * η 0 ω) ∂P ≤ Real.exp (1 ^ 2 * 1 ^ 2 / 2) := by
      rw [← integral_condExp (ℱ.le 0), ← hconst (Real.exp (1 ^ 2 * 1 ^ 2 / 2))]
      exact integral_mono_ae integrable_condExp (integrable_const _) (hsub.condExp_exp_mul_le 0 1)
    have hlow : Real.exp 3 ≤ ∫ ω, Real.exp (1 * η 0 ω) ∂P := by
      rw [← hconst (Real.exp 3)]
      exact integral_mono (integrable_const _) (hsub.integrable_exp_mul 0 1) fun b ↦ by
        cases b <;> simp [η]; norm_num
    linarith [Real.exp_lt_exp.mpr (by norm_num : (1 ^ 2 * 1 ^ 2 / 2 : ℝ) < 3)]
  have hset : {ω : Bool | ∃ n : ℕ,
      Matrix.quadNorm (Matrix.ridgeDesign 1 (fun k ↦ X k ω) n)
        (θ - Matrix.ridgeEstimator 1 (fun k ↦ X k ω)
          (fun k ↦ inner ℝ θ (X k ω) + η k ω) n) >
      Real.sqrt 1 * ‖θ‖ +
        1 * Real.sqrt (2 * Real.log (1 / (1 / 2 : ℝ)) +
          Real.log ((Matrix.ridgeDesign 1 (fun k ↦ X k ω) n).det /
            (1 : ℝ) ^ Fintype.card (Fin 1)))} = Set.univ := by
    ext b; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; refine ⟨1, ?_⟩
    have hV1 : Matrix.ridgeDesign 1 (fun k ↦ X k b) 1 = Matrix.diagonal ![2] := by
      ext i j; fin_cases i; fin_cases j; simp [Matrix.ridgeDesign_def, X]; norm_num
    have hdet1 : (Matrix.ridgeDesign 1 (fun k ↦ X k b) 1).det = 2 := by
      rw [hV1, Matrix.det_diagonal]; simp
    have hinv1 : (Matrix.ridgeDesign 1 (fun k ↦ X k b) 1)⁻¹ = Matrix.diagonal ![2⁻¹] := by
      rw [hV1]; exact Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp)
    have hquad_ge : (9 / 2 : ℝ) ≤ Matrix.quadNormSq (Matrix.ridgeDesign 1 (fun k ↦ X k b) 1)
        (θ - Matrix.ridgeEstimator 1 (fun k ↦ X k b)
          (fun k ↦ inner ℝ θ (X k b) + η k b) 1) := by
      rw [← Matrix.quadNormSq_neg_right, neg_sub]
      have hsub : Matrix.ridgeEstimator 1 (fun k ↦ X k b)
          (fun k ↦ inner ℝ θ (X k b) + η k b) 1 - θ =
          (Matrix.ridgeDesign 1 (fun k ↦ X k b) 1)⁻¹.toEuclideanLin (η 0 b • X 0 b) := by
        rw [Matrix.ridgeEstimator_def, sub_zero]
        simp [θ, Finset.range_one]
      rw [hsub,
        Matrix.quadNormSq_apply_inv_toEuclideanLin (Matrix.posDef_ridgeDesign zero_lt_one _ 1),
        Matrix.quadNormSq_def, hinv1]
      cases b <;> simp [X, η, dotProduct, Matrix.mulVec_diagonal]
      all_goals norm_num
    have hrad_lt : Real.sqrt 1 * ‖θ‖ +
        1 * Real.sqrt (2 * Real.log (1 / (1 / 2 : ℝ)) +
          Real.log ((Matrix.ridgeDesign 1 (fun k ↦ X k b) 1).det /
            (1 : ℝ) ^ Fintype.card (Fin 1))) < Real.sqrt (9 / 2) := by
      simp only [θ, norm_zero, mul_zero, zero_add, one_mul, hdet1, Fintype.card_fin, pow_one,
        div_one, one_div_one_div]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith [Real.log_two_lt_d9])
    exact hrad_lt.trans_le (Real.sqrt_le_sqrt hquad_ge)
  refine ⟨P, ℱ, X, η, θ, inferInstance, hX, hη_meas, by norm_num [η], hnot, ?_⟩
  rw [hset, probReal_univ]; norm_num

end Witness

end ProbabilityTheory
