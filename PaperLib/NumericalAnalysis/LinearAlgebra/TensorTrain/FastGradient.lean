module

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Functional
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Bidirectional Sweep Fast Gradient Evaluation for Functional Tensor Trains

Bidirectional prefix/suffix vector-sweep fast gradient evaluation (`fttFastGrad`) for functional
tensor trains, establishing upward/downward vector-matrix sweep recurrences, univariate coordinate
partial-derivative exactness over nontrivially normed fields, `C^m` smoothness and Euclidean
Fréchet gradient bridges on `EuclideanSpace ℝ (Fin d)`, and linear `(3 * d - 2) * m * r ^ 2` vs.
naive `d ^ 2 * m * r ^ 2` scalar core-contraction complexity bounds.

## Main declarations

* `TensorTrain.fttDerivCoreSlice`, `TensorTrain.fttPrefixVec`, `TensorTrain.fttSuffixVec`,
  `TensorTrain.fttFastGrad`.
* `TensorTrain.fttPrefixVec_zero`, `TensorTrain.fttPrefixVec_succ`,
  `TensorTrain.fttSuffixVec_last`, `TensorTrain.fttSuffixVec_of_lt`,
  `TensorTrain.fttEval_eq_fttPrefixVec_dotProduct_fttSuffixVec`.
* `TensorTrain.hasDerivAt_fttEval_update_fttFastGrad`,
  `TensorTrain.fttFastGrad_eq_deriv_update`,
  `TensorTrain.differentiableAt_fttEval_euclidean`,
  `TensorTrain.contDiff_fttEval_euclidean`,
  `TensorTrain.gradient_fttEval_euclidean_of_differentiableAt`,
  `TensorTrain.hasFDerivAt_fttEval_euclidean_of_differentiableAt`,
  `TensorTrain.hasFDerivAt_fttEval_euclidean`,
  `TensorTrain.gradient_fttEval_euclidean`.
* `TensorTrain.fttSweepCoreContractions`, `TensorTrain.fttNaiveCoreContractions`,
  `TensorTrain.fttSweepCoreContractions_eq_add_of_one_le`,
  `TensorTrain.fttSweepCoreContractions_le_mul`,
  `TensorTrain.fttSweepCoreContractions_lt_fttNaiveCoreContractions_of_three_le`,
  `TensorTrain.fttSweepCoreContractions_lt_fttNaiveCoreContractions`.
* `TensorTrain.exists_fttFastGrad_and_gradient_fin_two`.

## References

* Mathias Oster, Leon Sallandt, Reinhold Schneider, *Approximating Optimal feedback Controllers
  of Finite Horizon Control Problems Using Hierarchical Tensor Formats*, arXiv:2104.06108 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace TensorTrain

/-! ### 1. Bidirectional sweep contraction vectors and fast gradient operator -/

section SweepVectors
variable {d : ℕ} {X : Fin d → Type*} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}
  [Semiring R]

/-- The `p`-th derivative functional tensor-train core matrix `∑ s, Φ' p s x_p • H.slice p s`,
contracting discrete core `p` of `H` against univariate basis derivatives `Φ' p` (equivalently
`fttCoreSlice Φ' H p x_p`). -/
def fttDerivCoreSlice (Φ' : (p : Fin d) → Fin (n p) → X p → R)
    (H : TTDecomposition d n r R) (p : Fin d) (x_p : X p) :
    Matrix (Fin (r ⟨p.val, Nat.lt_succ_of_le p.isLt.le⟩))
      (Fin (r ⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩)) R :=
  ∑ s : Fin (n p), Φ' p s x_p • H.slice p s

/-- Definitional expansion of `TensorTrain.fttDerivCoreSlice`. -/
theorem fttDerivCoreSlice_def (Φ' : (p : Fin d) → Fin (n p) → X p → R)
    (H : TTDecomposition d n r R) (p : Fin d) (x_p : X p) :
    fttDerivCoreSlice Φ' H p x_p = ∑ s : Fin (n p), Φ' p s x_p • H.slice p s := by rfl

/-- Entrywise evaluation of `TensorTrain.fttDerivCoreSlice`. -/
@[simp, grind =] theorem fttDerivCoreSlice_apply (Φ' : (p : Fin d) → Fin (n p) → X p → R)
    (H : TTDecomposition d n r R) (p : Fin d) (x_p : X p)
    (α : Fin (r ⟨p.val, Nat.lt_succ_of_le p.isLt.le⟩))
    (β : Fin (r ⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩)) :
    fttDerivCoreSlice Φ' H p x_p α β = ∑ s : Fin (n p), Φ' p s x_p * H.cores p α s β := by
  simp [fttDerivCoreSlice, Matrix.sum_apply]

/-- Cached left-prefix row contraction vector `ψ_k⁻(x) = fttPrefixMat Φ H k hk x 0` of length
`r_k`. -/
def fttPrefixVec [NeZero (r 0)] (Φ : (p : Fin d) → Fin (n p) → X p → R)
    (H : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d) (x : (p : Fin d) → X p) :
    Fin (r ⟨k, Nat.lt_succ_of_le hk⟩) → R :=
  fun α ↦ fttPrefixMat Φ H k hk x ⟨0, NeZero.pos (r 0)⟩ α

/-- Definitional expansion of `TensorTrain.fttPrefixVec`. -/
theorem fttPrefixVec_def [NeZero (r 0)] (Φ : (p : Fin d) → Fin (n p) → X p → R)
    (H : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d) (x : (p : Fin d) → X p) :
    fttPrefixVec Φ H k hk x =
      fun α ↦ fttPrefixMat Φ H k hk x ⟨0, NeZero.pos (r 0)⟩ α := by rfl

/-- Coordinate evaluation of `TensorTrain.fttPrefixVec`. -/
@[simp, grind =] theorem fttPrefixVec_apply [NeZero (r 0)]
    (Φ : (p : Fin d) → Fin (n p) → X p → R) (H : TTDecomposition d n r R)
    (k : ℕ) (hk : k ≤ d) (x : (p : Fin d) → X p) (α : Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) :
    fttPrefixVec Φ H k hk x α = fttPrefixMat Φ H k hk x ⟨0, NeZero.pos (r 0)⟩ α := by rfl

/-- Base case `k = 0` of the left-prefix sweep vector `fttPrefixVec`. -/
@[simp] theorem fttPrefixVec_zero [NeZero (r 0)] (Φ : (p : Fin d) → Fin (n p) → X p → R)
    (H : TTDecomposition d n r R) (h₀ : 0 ≤ d) (x : (p : Fin d) → X p) :
    fttPrefixVec Φ H 0 h₀ x = Pi.single ⟨0, NeZero.pos (r 0)⟩ 1 := by
  ext α
  rw [fttPrefixVec_apply, fttPrefixMat_zero, Matrix.one_apply, Pi.single_apply]
  exact if_congr eq_comm rfl rfl

/-- Upward vector-matrix recurrence for `fttPrefixVec`:
`ψ_{k+1}⁻(x) = Matrix.vecMul (ψ_k⁻(x)) (G_k(x_k))`. -/
theorem fttPrefixVec_succ [NeZero (r 0)] (Φ : (p : Fin d) → Fin (n p) → X p → R)
    (H : TTDecomposition d n r R) (k : ℕ) (hk : k + 1 ≤ d) (x : (p : Fin d) → X p) :
    fttPrefixVec Φ H (k + 1) hk x =
      Matrix.vecMul (fttPrefixVec Φ H k (Nat.le_of_succ_le hk) x)
        (fttCoreSlice Φ H ⟨k, hk⟩ (x ⟨k, hk⟩)) := by
  ext β; rw [fttPrefixVec_apply, fttPrefixMat_succ, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  rfl

/-- Cached right-suffix column contraction vector `ψ_k⁺(x) = fttSuffixMat Φ H k hk x · 0` of
length `r_k`. -/
def fttSuffixVec [NeZero (r (Fin.last d))] (Φ : (p : Fin d) → Fin (n p) → X p → R)
    (H : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d) (x : (p : Fin d) → X p) :
    Fin (r ⟨k, Nat.lt_succ_of_le hk⟩) → R :=
  fun β ↦ fttSuffixMat Φ H k hk x β ⟨0, NeZero.pos (r (Fin.last d))⟩

/-- Definitional expansion of `TensorTrain.fttSuffixVec`. -/
theorem fttSuffixVec_def [NeZero (r (Fin.last d))] (Φ : (p : Fin d) → Fin (n p) → X p → R)
    (H : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d) (x : (p : Fin d) → X p) :
    fttSuffixVec Φ H k hk x =
      fun β ↦ fttSuffixMat Φ H k hk x β ⟨0, NeZero.pos (r (Fin.last d))⟩ := by rfl

/-- Coordinate evaluation of `TensorTrain.fttSuffixVec`. -/
@[simp, grind =] theorem fttSuffixVec_apply [NeZero (r (Fin.last d))]
    (Φ : (p : Fin d) → Fin (n p) → X p → R) (H : TTDecomposition d n r R)
    (k : ℕ) (hk : k ≤ d) (x : (p : Fin d) → X p) (β : Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) :
    fttSuffixVec Φ H k hk x β =
      fttSuffixMat Φ H k hk x β ⟨0, NeZero.pos (r (Fin.last d))⟩ := by rfl

/-- Base case `k = d` of the right-suffix sweep vector `fttSuffixVec`. -/
@[simp] theorem fttSuffixVec_last [NeZero (r (Fin.last d))]
    (Φ : (p : Fin d) → Fin (n p) → X p → R) (H : TTDecomposition d n r R)
    (x : (p : Fin d) → X p) :
    fttSuffixVec Φ H d le_rfl x = Pi.single ⟨0, NeZero.pos (r (Fin.last d))⟩ 1 := by
  ext β
  rw [fttSuffixVec_apply, fttSuffixMat_last, Matrix.one_apply, Pi.single_apply]

/-- Downward matrix-vector recurrence for `fttSuffixVec`:
`ψ_k⁺(x) = Matrix.mulVec (G_k(x_k)) (ψ_{k+1}⁺(x))`. -/
theorem fttSuffixVec_of_lt [NeZero (r (Fin.last d))]
    (Φ : (p : Fin d) → Fin (n p) → X p → R) (H : TTDecomposition d n r R)
    (k : ℕ) (hk : k < d) (x : (p : Fin d) → X p) :
    fttSuffixVec Φ H k hk.le x =
      Matrix.mulVec (fttCoreSlice Φ H ⟨k, hk⟩ (x ⟨k, hk⟩)) (fttSuffixVec Φ H (k + 1) hk x) := by
  ext α
  rw [fttSuffixVec_apply, fttSuffixMat_of_lt Φ H k hk x, Matrix.mul_apply, Matrix.mulVec,
    dotProduct]
  rfl

/-- Split dot-product evaluation identity `fttEval Φ H x = ψ_k⁻(x) ⬝ᵥ ψ_k⁺(x)` at any bond
`k ≤ d`. -/
theorem fttEval_eq_fttPrefixVec_dotProduct_fttSuffixVec [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (Φ : (p : Fin d) → Fin (n p) → X p → R) (H : TTDecomposition d n r R)
    (k : ℕ) (hk : k ≤ d) (x : (p : Fin d) → X p) :
    fttEval Φ H x = fttPrefixVec Φ H k hk x ⬝ᵥ fttSuffixVec Φ H k hk x := by
  rw [fttEval_eq_fttPrefixMat_mul_fttSuffixMat Φ H k hk x, Matrix.mul_apply, dotProduct]; rfl

/-- Bidirectional sweep fast gradient evaluation at coordinate `k : Fin d`, contracting cached
`fttPrefixVec` and `fttSuffixVec` vectors across `fttDerivCoreSlice Φ' H k (x k)`. -/
def fttFastGrad [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (Φ Φ' : (p : Fin d) → Fin (n p) → X p → R) (H : TTDecomposition d n r R)
    (x : (p : Fin d) → X p) (k : Fin d) : R :=
  fttPrefixVec Φ H k.val k.isLt.le x ⬝ᵥ
    Matrix.mulVec (fttDerivCoreSlice Φ' H k (x k)) (fttSuffixVec Φ H (k.val + 1) k.isLt x)

/-- Definitional expansion of `TensorTrain.fttFastGrad` as a `Fin d → R` gradient vector. -/
theorem fttFastGrad_def [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (Φ Φ' : (p : Fin d) → Fin (n p) → X p → R) (H : TTDecomposition d n r R)
    (x : (p : Fin d) → X p) :
    fttFastGrad Φ Φ' H x = fun k ↦
      fttPrefixVec Φ H k.val k.isLt.le x ⬝ᵥ
        Matrix.mulVec (fttDerivCoreSlice Φ' H k (x k))
          (fttSuffixVec Φ H (k.val + 1) k.isLt x) := by rfl

/-- Coordinate evaluation of `TensorTrain.fttFastGrad` at mode `k : Fin d`. -/
@[simp, grind =] theorem fttFastGrad_apply [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (Φ Φ' : (p : Fin d) → Fin (n p) → X p → R) (H : TTDecomposition d n r R)
    (x : (p : Fin d) → X p) (k : Fin d) :
    fttFastGrad Φ Φ' H x k =
      fttPrefixVec Φ H k.val k.isLt.le x ⬝ᵥ
        Matrix.mulVec (fttDerivCoreSlice Φ' H k (x k))
          (fttSuffixVec Φ H (k.val + 1) k.isLt x) := by rfl

end SweepVectors

/-! ### 2. Partial-derivative exactness and Euclidean Fréchet gradient bridges -/

section FastGradCalculus

/-- Over any nontrivially normed field `𝕜`, if each univariate basis function `Φ k s` has
derivative `Φ' k s (x k)` at `x k`, then `t ↦ fttEval Φ H (Function.update x k t)` has
derivative `fttFastGrad Φ Φ' H x k` at `x k`. -/
theorem hasDerivAt_fttEval_update_fttFastGrad {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (Φ Φ' : (p : Fin d) → Fin (n p) → 𝕜 → 𝕜) (H : TTDecomposition d n r 𝕜)
    (x : Fin d → 𝕜) (k : Fin d)
    (hΦ : ∀ s : Fin (n k), HasDerivAt (Φ k s) (Φ' k s (x k)) (x k)) :
    HasDerivAt (fun t ↦ fttEval Φ H (Function.update x k t)) (fttFastGrad Φ Φ' H x k) (x k) := by
  have hd := hasDerivAt_fttEval_update Φ H k x hΦ
  have hmul : fttPrefixMat Φ H k.val k.isLt.le x * (∑ s : Fin (n k), Φ' k s (x k) • H.slice k s) *
      fttSuffixMat Φ H (k.val + 1) k.isLt x =
      fttPrefixMat Φ H k.val k.isLt.le x *
        (fttDerivCoreSlice Φ' H k (x k) * fttSuffixMat Φ H (k.val + 1) k.isLt x) := by
    rw [Matrix.mul_assoc, fttDerivCoreSlice_def]
  have heq : ((fttPrefixMat Φ H k.val k.isLt.le x *
      (∑ s : Fin (n k), Φ' k s (x k) • H.slice k s) *
      fttSuffixMat Φ H (k.val + 1) k.isLt x)
        ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last d))⟩) = fttFastGrad Φ Φ' H x k := by
    rw [hmul, Matrix.mul_apply, fttFastGrad_apply, dotProduct]
    refine Finset.sum_congr rfl fun α _ ↦ congr_arg₂ (· * ·) rfl ?_
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]; rfl
  rwa [heq] at hd

/-- Exactness of `fttFastGrad`: each `k`-th component of `fttFastGrad Φ Φ' H x` equals the exact
coordinate partial derivative `deriv (fun t ↦ fttEval Φ H (Function.update x k t)) (x k)`. -/
theorem fttFastGrad_eq_deriv_update {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (Φ Φ' : (p : Fin d) → Fin (n p) → 𝕜 → 𝕜) (H : TTDecomposition d n r 𝕜)
    (x : Fin d → 𝕜) (k : Fin d)
    (hΦ : ∀ s : Fin (n k), HasDerivAt (Φ k s) (Φ' k s (x k)) (x k)) :
    fttFastGrad Φ Φ' H x k = deriv (fun t ↦ fttEval Φ H (Function.update x k t)) (x k) :=
  (hasDerivAt_fttEval_update_fttFastGrad Φ Φ' H x k hΦ).deriv.symm

section Euclidean
variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))]

/-- Pointwise differentiability of `y ↦ fttEval Φ H y.ofLp` on `EuclideanSpace ℝ (Fin d)` when
each univariate basis function `Φ p s` is differentiable at `x.ofLp p`. -/
theorem differentiableAt_fttEval_euclidean (Φ : (p : Fin d) → Fin (n p) → ℝ → ℝ)
    (H : TTDecomposition d n r ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hΦ : ∀ (p : Fin d) (s : Fin (n p)), DifferentiableAt ℝ (Φ p s) (x.ofLp p)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ fttEval Φ H y.ofLp) x := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ fttEval Φ H y.ofLp) =
      fun y ↦ ∑ i : (p : Fin d) → Fin (n p), H.eval i * ∏ p : Fin d, Φ p (i p) (y.ofLp p) := by
    ext y; exact fttEval_eq_sum_eval_mul_prod Φ H y.ofLp
  rw [hfun]
  refine DifferentiableAt.fun_sum fun i _ ↦ ?_
  have hprod : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦
      ∏ p : Fin d, Φ p (i p) (y.ofLp p)) x :=
    (HasFDerivAt.finsetProd fun p _ ↦
      ((hΦ p (i p)).comp x
        (EuclideanSpace.proj (𝕜 := ℝ) p).differentiableAt).hasFDerivAt).differentiableAt
  exact hprod.const_mul (H.eval i)

/-- `C^m` smoothness of `y ↦ fttEval Φ H y.ofLp` on `EuclideanSpace ℝ (Fin d)` when every
univariate basis function `Φ p s` is `C^m`. -/
theorem contDiff_fttEval_euclidean {m : WithTop ℕ∞} (Φ : (p : Fin d) → Fin (n p) → ℝ → ℝ)
    (H : TTDecomposition d n r ℝ) (hΦ : ∀ (p : Fin d) (s : Fin (n p)), ContDiff ℝ m (Φ p s)) :
    ContDiff ℝ m (fun y : EuclideanSpace ℝ (Fin d) ↦ fttEval Φ H y.ofLp) := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ fttEval Φ H y.ofLp) =
      fun y ↦ ∑ i : (p : Fin d) → Fin (n p), H.eval i * ∏ p : Fin d, Φ p (i p) (y.ofLp p) := by
    ext y; exact fttEval_eq_sum_eval_mul_prod Φ H y.ofLp
  rw [hfun]
  refine ContDiff.sum fun i _ ↦ contDiff_const.mul ?_
  exact contDiff_prod fun p _ ↦ (hΦ p (i p)).comp (EuclideanSpace.proj (𝕜 := ℝ) p).contDiff

/-- Euclidean gradient identification under pointwise differentiability: the gradient of
`y ↦ fttEval Φ H y.ofLp` at `x : EuclideanSpace ℝ (Fin d)` equals `WithLp.toLp 2` of
`fttFastGrad Φ (fun p s ↦ deriv (Φ p s)) H x.ofLp`. -/
theorem gradient_fttEval_euclidean_of_differentiableAt (Φ : (p : Fin d) → Fin (n p) → ℝ → ℝ)
    (H : TTDecomposition d n r ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hΦ : ∀ (p : Fin d) (s : Fin (n p)), DifferentiableAt ℝ (Φ p s) (x.ofLp p)) :
    gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ fttEval Φ H y.ofLp) x =
      WithLp.toLp 2 (fttFastGrad Φ (fun p s ↦ deriv (Φ p s)) H x.ofLp) := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ fttEval Φ H y.ofLp
  have hf : HasFDerivAt f (fderiv ℝ f x) x :=
    (differentiableAt_fttEval_euclidean Φ H x hΦ).hasFDerivAt
  ext k
  have hγ : HasDerivAt
      (fun t : ℝ ↦ x + (t - x.ofLp k) • EuclideanSpace.single k (1 : ℝ))
      (EuclideanSpace.single k (1 : ℝ)) (x.ofLp k) := by
    have hsub : HasDerivAt (fun t : ℝ ↦ t - x.ofLp k) 1 (x.ofLp k) :=
      (hasDerivAt_id (x.ofLp k)).sub_const (x.ofLp k)
    simpa using (hsub.smul_const (EuclideanSpace.single k (1 : ℝ))).const_add x
  have hcomp : HasDerivAt
      (fun t : ℝ ↦ f (x + (t - x.ofLp k) • EuclideanSpace.single k (1 : ℝ)))
      (fderiv ℝ f x (EuclideanSpace.single k (1 : ℝ))) (x.ofLp k) := by
    simpa [Function.comp_def] using
      HasFDerivAt.comp_hasDerivAt_of_eq (x.ofLp k) hf hγ (by simp)
  have hfeq : (fun t : ℝ ↦ f (x + (t - x.ofLp k) • EuclideanSpace.single k (1 : ℝ))) =
      fun t ↦ fttEval Φ H (Function.update x.ofLp k t) := by
    ext t; dsimp only [f]; congr 1; ext q
    by_cases hqk : q = k
    · subst hqk; simp
    · simp [hqk]
  have hfast : HasDerivAt (fun t : ℝ ↦ fttEval Φ H (Function.update x.ofLp k t))
      (fttFastGrad Φ (fun p s ↦ deriv (Φ p s)) H x.ofLp k) (x.ofLp k) :=
    hasDerivAt_fttEval_update_fttFastGrad Φ (fun p s ↦ deriv (Φ p s)) H x.ofLp k
      fun s ↦ (hΦ k s).hasDerivAt
  have heq_deriv : fderiv ℝ f x (EuclideanSpace.single k (1 : ℝ)) =
      fttFastGrad Φ (fun p s ↦ deriv (Φ p s)) H x.ofLp k :=
    (hfeq ▸ hcomp).unique hfast
  have hinner : inner ℝ (gradient f x) (EuclideanSpace.single k (1 : ℝ)) =
      fderiv ℝ f x (EuclideanSpace.single k (1 : ℝ)) := by
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient]
  have hcoord : inner ℝ (gradient f x) (EuclideanSpace.single k (1 : ℝ)) =
      (gradient f x).ofLp k := by
    rw [EuclideanSpace.inner_single_right]; simp
  change (gradient f x).ofLp k = fttFastGrad Φ (fun p s ↦ deriv (Φ p s)) H x.ofLp k
  rw [← hcoord, hinner, heq_deriv]

/-- Fréchet derivative of `y ↦ fttEval Φ H y.ofLp` on `EuclideanSpace ℝ (Fin d)` under pointwise
differentiability of `Φ p s` at `x.ofLp p`. -/
theorem hasFDerivAt_fttEval_euclidean_of_differentiableAt (Φ : (p : Fin d) → Fin (n p) → ℝ → ℝ)
    (H : TTDecomposition d n r ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hΦ : ∀ (p : Fin d) (s : Fin (n p)), DifferentiableAt ℝ (Φ p s) (x.ofLp p)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ fttEval Φ H y.ofLp)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (WithLp.toLp 2 (fttFastGrad Φ (fun p s ↦ deriv (Φ p s)) H x.ofLp))) x := by
  have hg := (differentiableAt_fttEval_euclidean Φ H x hΦ).hasGradientAt
  rw [gradient_fttEval_euclidean_of_differentiableAt Φ H x hΦ] at hg
  exact hg.hasFDerivAt

/-- Euclidean Fréchet derivative bridge for `fttFastGrad`: if every univariate basis function
`Φ p s` is `C^1`, then `y ↦ fttEval Φ H y.ofLp` has Fréchet derivative dual to
`WithLp.toLp 2 (fttFastGrad Φ (fun p s ↦ deriv (Φ p s)) H x.ofLp)` at every `x`. -/
theorem hasFDerivAt_fttEval_euclidean (Φ : (p : Fin d) → Fin (n p) → ℝ → ℝ)
    (H : TTDecomposition d n r ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hΦ : ∀ (p : Fin d) (s : Fin (n p)), ContDiff ℝ 1 (Φ p s)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ fttEval Φ H y.ofLp)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (WithLp.toLp 2 (fttFastGrad Φ (fun p s ↦ deriv (Φ p s)) H x.ofLp))) x :=
  hasFDerivAt_fttEval_euclidean_of_differentiableAt Φ H x
    fun p s ↦ ((hΦ p s).differentiable one_ne_zero).differentiableAt

/-- Euclidean gradient bridge for `fttFastGrad`: if every univariate basis function `Φ p s`
is `C^1`, then `gradient (fun x ↦ fttEval Φ H x.ofLp) x` equals
`WithLp.toLp 2 (fttFastGrad Φ (fun p s ↦ deriv (Φ p s)) H x.ofLp)`. -/
theorem gradient_fttEval_euclidean (Φ : (p : Fin d) → Fin (n p) → ℝ → ℝ)
    (H : TTDecomposition d n r ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hΦ : ∀ (p : Fin d) (s : Fin (n p)), ContDiff ℝ 1 (Φ p s)) :
    gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ fttEval Φ H y.ofLp) x =
      WithLp.toLp 2 (fttFastGrad Φ (fun p s ↦ deriv (Φ p s)) H x.ofLp) :=
  gradient_fttEval_euclidean_of_differentiableAt Φ H x
    fun p s ↦ ((hΦ p s).differentiable one_ne_zero).differentiableAt

end Euclidean

end FastGradCalculus

/-! ### 3. Scalar core-contraction complexity accounting -/

section Complexity

/-- Total scalar core-contraction count `(3 * d - 2) * m * r ^ 2` of the bidirectional-sweep fast
gradient algorithm for uniform mode size `m` and bond rank `r`. -/
def fttSweepCoreContractions (d m r : ℕ) : ℕ := (3 * d - 2) * m * r ^ 2

/-- Definitional expansion of `TensorTrain.fttSweepCoreContractions`. -/
theorem fttSweepCoreContractions_def :
    fttSweepCoreContractions = fun d m r ↦ (3 * d - 2) * m * r ^ 2 := by rfl

/-- Evaluation of `TensorTrain.fttSweepCoreContractions` at `(d, m, r)`. -/
@[simp, grind =] theorem fttSweepCoreContractions_apply (d m r : ℕ) :
    fttSweepCoreContractions d m r = (3 * d - 2) * m * r ^ 2 := by rfl

/-- Total scalar core-contraction count `d ^ 2 * m * r ^ 2` of naive coordinate-by-coordinate
gradient evaluation (`d` independent full contractions of `d` cores each). -/
def fttNaiveCoreContractions (d m r : ℕ) : ℕ := d ^ 2 * m * r ^ 2

/-- Definitional expansion of `TensorTrain.fttNaiveCoreContractions`. -/
theorem fttNaiveCoreContractions_def :
    fttNaiveCoreContractions = fun d m r ↦ d ^ 2 * m * r ^ 2 := by rfl

/-- Evaluation of `TensorTrain.fttNaiveCoreContractions` at `(d, m, r)`. -/
@[simp, grind =] theorem fttNaiveCoreContractions_apply (d m r : ℕ) :
    fttNaiveCoreContractions d m r = d ^ 2 * m * r ^ 2 := by rfl

/-- Exact three-pass additive accounting `(d - 1) m r^2 + (d - 1) m r^2 + d m r^2 = (3d - 2) m r^2`
for `1 ≤ d`. -/
theorem fttSweepCoreContractions_eq_add_of_one_le {d m r : ℕ} (hd : 1 ≤ d) :
    (d - 1) * m * r ^ 2 + (d - 1) * m * r ^ 2 + d * m * r ^ 2 =
      fttSweepCoreContractions d m r := by
  rw [fttSweepCoreContractions_apply]
  have h1 : (d - 1) + (d - 1) + d = 3 * d - 2 := by omega
  calc (d - 1) * m * r ^ 2 + (d - 1) * m * r ^ 2 + d * m * r ^ 2
      = ((d - 1) + (d - 1) + d) * (m * r ^ 2) := by ring
    _ = (3 * d - 2) * m * r ^ 2 := by rw [h1, Nat.mul_assoc]

/-- Linear scaling in dimension `d`: `fttSweepCoreContractions d m r ≤ 3 * d * m * r ^ 2`. -/
theorem fttSweepCoreContractions_le_mul (d m r : ℕ) :
    fttSweepCoreContractions d m r ≤ 3 * d * m * r ^ 2 := by
  rw [fttSweepCoreContractions_apply]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

/-- Sharp dominance threshold (`3 ≤ d`): bidirectional-sweep gradient evaluation uses strictly
fewer core contractions than naive evaluation for all `3 ≤ d`, `1 ≤ m`, and `1 ≤ r`. -/
theorem fttSweepCoreContractions_lt_fttNaiveCoreContractions_of_three_le {d m r : ℕ}
    (hd : 3 ≤ d) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    fttSweepCoreContractions d m r < fttNaiveCoreContractions d m r := by
  rw [fttSweepCoreContractions_apply, fttNaiveCoreContractions_apply]
  have hmr : 0 < m * r ^ 2 := Nat.mul_pos (by omega) (pow_pos (by omega) 2)
  have hd2 : 3 * d < d ^ 2 + 2 := by nlinarith
  have hd_lt : 3 * d - 2 < d ^ 2 := by omega
  calc (3 * d - 2) * m * r ^ 2 = (3 * d - 2) * (m * r ^ 2) := Nat.mul_assoc _ _ _
    _ < d ^ 2 * (m * r ^ 2) := Nat.mul_lt_mul_of_pos_right hd_lt hmr
    _ = d ^ 2 * m * r ^ 2 := (Nat.mul_assoc _ _ _).symm

/-- Strict complexity dominance for `4 ≤ d`, `1 ≤ m`, and `1 ≤ r`:
`fttSweepCoreContractions d m r < fttNaiveCoreContractions d m r` (a specialization of
`fttSweepCoreContractions_lt_fttNaiveCoreContractions_of_three_le`). -/
theorem fttSweepCoreContractions_lt_fttNaiveCoreContractions {d m r : ℕ}
    (hd : 4 ≤ d) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    fttSweepCoreContractions d m r < fttNaiveCoreContractions d m r :=
  fttSweepCoreContractions_lt_fttNaiveCoreContractions_of_three_le (by omega) hm hr

end Complexity

/-! ### 4. Concrete `Fin 2` witness -/

section Witnesses

/-- Concrete `Fin 2` witness verifying `fttFastGrad` and `gradient_fttEval_euclidean` on the
rank-`2` bivariate functional tensor train `f(x_0, x_1) = 1 + x_0 * x_1` at `(2, 3)`. -/
theorem exists_fttFastGrad_and_gradient_fin_two :
    ∃ (Φ : (p : Fin 2) → Fin 2 → ℝ → ℝ)
      (H : TTDecomposition 2 (fun _ ↦ 2) (sumRank (fun _ ↦ 1) (fun _ ↦ 1)) ℝ),
      (∀ p s, ContDiff ℝ 1 (Φ p s)) ∧
      (∀ x : Fin 2 → ℝ, fttEval Φ H x = 1 + x 0 * x 1) ∧
      fttFastGrad Φ (fun p s ↦ deriv (Φ p s)) H ![2, 3] = ![3, 2] ∧
      gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ fttEval Φ H y.ofLp) (WithLp.toLp 2 ![2, 3]) =
        WithLp.toLp 2 ![3, 2] := by
  let Φ : (p : Fin 2) → Fin 2 → ℝ → ℝ := fun _ s t ↦ if s = 0 then 1 else t
  let H : TTDecomposition 2 (fun _ ↦ 2) (sumRank (fun _ ↦ 1) (fun _ ↦ 1)) ℝ :=
    (TTDecomposition.ofOuterProd fun _ s ↦ if s = (0 : Fin 2) then (1 : ℝ) else 0).add
      (TTDecomposition.ofOuterProd fun _ s ↦ if s = (1 : Fin 2) then (1 : ℝ) else 0)
      rfl rfl rfl rfl
  have hcont : ∀ p s, ContDiff ℝ 1 (Φ p s) := fun p s ↦ by
    fin_cases s
    · change ContDiff ℝ 1 fun _ : ℝ ↦ (1 : ℝ); exact contDiff_const
    · change ContDiff ℝ 1 id; exact contDiff_id
  have heval : ∀ x : Fin 2 → ℝ, fttEval Φ H x = 1 + x 0 * x 1 := fun x ↦ by
    rw [fttEval_eq_sum_eval_mul_prod, TTDecomposition.eval_add _ _ rfl rfl rfl rfl (by decide),
      TTDecomposition.eval_ofOuterProd, TTDecomposition.eval_ofOuterProd]
    let ePair : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
      { toFun := fun ab p ↦ if p = 0 then ab.1 else ab.2
        invFun := fun i ↦ (i 0, i 1)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun i ↦ funext fun p ↦ by fin_cases p <;> rfl }
    rw [← ePair.sum_comp, Fintype.sum_prod_type]
    simp [ePair, Fin.sum_univ_two, Fin.prod_univ_two, Matrix.outerProd_apply, Φ]
  have hfast : fttFastGrad Φ (fun p s ↦ deriv (Φ p s)) H ![2, 3] = ![3, 2] := by
    ext k
    rw [fttFastGrad_eq_deriv_update Φ (fun p s ↦ deriv (Φ p s)) H ![2, 3] k
      (fun s ↦ ((hcont k s).differentiable one_ne_zero).differentiableAt.hasDerivAt)]
    fin_cases k
    · change deriv (fun t ↦ fttEval Φ H (Function.update (![2, 3] : Fin 2 → ℝ) 0 t)) 2 = 3
      have hfun : (fun t ↦ fttEval Φ H (Function.update (![2, 3] : Fin 2 → ℝ) 0 t)) =
          fun t : ℝ ↦ 1 + t * 3 := by ext t; rw [heval]; simp
      rw [hfun, (((hasDerivAt_id' (2 : ℝ)).mul_const (3 : ℝ)).const_add (1 : ℝ)).deriv]; norm_num
    · change deriv (fun t ↦ fttEval Φ H (Function.update (![2, 3] : Fin 2 → ℝ) 1 t)) 3 = 2
      have hfun : (fun t ↦ fttEval Φ H (Function.update (![2, 3] : Fin 2 → ℝ) 1 t)) =
          fun t : ℝ ↦ 1 + 2 * t := by ext t; rw [heval]; simp
      rw [hfun, (((hasDerivAt_id' (3 : ℝ)).const_mul (2 : ℝ)).const_add (1 : ℝ)).deriv]; norm_num
  refine ⟨Φ, H, hcont, heval, hfast, ?_⟩
  rw [gradient_fttEval_euclidean Φ H (WithLp.toLp 2 ![2, 3]) hcont, WithLp.ofLp_toLp, hfast]

end Witnesses

end TensorTrain
