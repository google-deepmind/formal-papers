module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.CStarAlgebra.Matrix

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Ben-Israel–Cohen Newton–Schulz Iteration for the Moore–Penrose Pseudoinverse

This module develops the Ben-Israel–Cohen (Newton–Schulz) hyperpower iteration
`X_{k+1} = X_k (2 I - A X_k)` for computing the Moore–Penrose pseudoinverse `A.pinv` of a
rectangular matrix `A : Matrix m n 𝕜` over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`):

1. **Iteration step and initialized sequence (`Matrix.benIsraelStep`, `Matrix.benIsraelIter`)**:
   the single Newton–Schulz step `X ↦ X * (2 • 1 - A * X)` over an arbitrary ring `R`, and the
   canonical scaled-adjoint initialization `X_0 = α • Aᴴ` over `[RCLike 𝕜]`.
2. **Exact algebraic recurrences and subspace invariants**:
   residual squaring `1 - A * benIsraelStep A X = (1 - A * X) ^ 2` and
   `1 - benIsraelStep A X * A = (1 - X * A) ^ 2`, doubly-exponential residual identities
   `1 - A * benIsraelIter A α k = (1 - α • (A * Aᴴ)) ^ (2 ^ k)` and
   `1 - benIsraelIter A α k * A = (1 - α • (Aᴴ * A)) ^ (2 ^ k)`, fixed-point characterization
   `benIsraelStep A X = X ↔ IsOuterInverse A X`, invariance under `A * A.pinv` and `A.pinv * A`,
   and the exact error formula
   `A.pinv - benIsraelIter A α k = A.pinv * (A * A.pinv - α • (A * Aᴴ)) ^ (2 ^ k)`.
3. **Spectral contraction and quadratic convergence**:
   under the exact step-size condition `0 < α` and `α * ‖A‖ ^ 2 < 2` (in the Euclidean spectral
   operator norm `Matrix.Norms.L2Operator`), the projected residual operator satisfies
   `‖A * A.pinv - α • (A * Aᴴ)‖ < 1`, yielding the doubly-exponential error bound
   `‖benIsraelIter A α k - A.pinv‖ ≤ ‖A.pinv‖ * ‖A * A.pinv - α • (A * Aᴴ)‖ ^ (2 ^ k)`,
   convergence `benIsraelIter A α → A.pinv` in `Matrix n m 𝕜`, and specialization to `A⁻¹` when
   `IsUnit A`.
4. **Concrete witnesses and step-size sharpness**:
   a positive rank-1 projection witness on `Fin 2 × Fin 2` with `α = 1 / 2`, a sharpness
   counterexample at the boundary `α = 2` for `A = (1 : Matrix (Fin 1) (Fin 1) ℝ)` where
   `benIsraelIter 1 2 (k + 1) = 0`, and a divergence witness at `α = 3`.

## Main declarations

- `Matrix.benIsraelStep`, `Matrix.benIsraelIter`: Newton–Schulz step and Ben-Israel–Cohen iterates.
- `Matrix.one_sub_mul_benIsraelStep`, `Matrix.one_sub_benIsraelStep_mul`,
  `Matrix.one_sub_mul_benIsraelIter`, `Matrix.one_sub_benIsraelIter_mul`: exact residual squaring
  and doubly-exponential power recurrences.
- `Matrix.benIsraelStep_eq_self_iff`, `Matrix.benIsraelStep_pinv`,
  `Matrix.benIsraelIter_mul_self_mul_pinv`, `Matrix.pinv_mul_self_mul_benIsraelIter`,
  `Matrix.pinv_sub_benIsraelIter_eq_mul_pow`: fixed points, projector invariants, and exact error.
- `Matrix.l2_opNorm_rangeProj_sub_smul_mul_conjTranspose_lt_one`,
  `Matrix.l2_opNorm_benIsraelIter_sub_pinv_le`, `Matrix.tendsto_benIsraelIter_pinv`,
  `Matrix.tendsto_benIsraelIter_inv_of_isUnit`: spectral contraction and quadratic convergence.
- `Matrix.benIsraelIter_fin_two_proj_witness`, `Matrix.benIsraelIter_one_two_succ`,
  `Matrix.not_tendsto_benIsraelIter_one_two`, `Matrix.not_tendsto_benIsraelIter_one_three`:
  positive `Fin 2 × Fin 2` witness and boundary/divergence sharpness witnesses.

## References

* Salman Ahmadi-Asl, Abbas Moradi, Yang Zhang, *Split Quaternion Toolbox: A MATLAB
  Implementation*, arXiv:2610.39904 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped Matrix ComplexOrder InnerProductSpace Topology

namespace Matrix

/-! ### Newton–Schulz step and algebraic recurrences -/

section RingStep

variable {m n R : Type*} [Ring R] [Fintype m] [DecidableEq m] [Fintype n]

/-- One Newton–Schulz (Ben-Israel–Cohen) hyperpower step `X * (2 • 1 - A * X)` refining an
approximate generalized inverse `X : Matrix n m R` of `A : Matrix m n R`. -/
def benIsraelStep (A : Matrix m n R) (X : Matrix n m R) : Matrix n m R :=
  X * (2 • (1 : Matrix m m R) - A * X)

/-- Definitional expansion of `Matrix.benIsraelStep`. -/
theorem benIsraelStep_def (A : Matrix m n R) (X : Matrix n m R) :
    benIsraelStep A X = X * (2 • (1 : Matrix m m R) - A * X) := rfl

/-- Applying `benIsraelStep` to the zero matrix yields `0`. -/
@[simp, grind =] theorem benIsraelStep_zero_right (A : Matrix m n R) :
    benIsraelStep A 0 = 0 := by
  simp [benIsraelStep_def]

/-- Applying `benIsraelStep` with `A = 0` doubles `X`. -/
@[simp, grind =] theorem benIsraelStep_zero_left (X : Matrix n m R) :
    benIsraelStep (0 : Matrix m n R) X = (2 : ℕ) • X := by
  simp [benIsraelStep_def, two_smul, Matrix.mul_add]

/-- Alternate left-factored form `benIsraelStep A X = (2 • 1 - X * A) * X`. -/
theorem benIsraelStep_eq_sub_mul [DecidableEq n] (A : Matrix m n R) (X : Matrix n m R) :
    benIsraelStep A X = (2 • (1 : Matrix n n R) - X * A) * X := by
  rw [benIsraelStep_def, Matrix.mul_sub, Matrix.sub_mul, two_smul, two_smul, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]

/-- Exact left-residual squaring law for one Newton–Schulz step:
`1 - A * benIsraelStep A X = (1 - A * X) ^ 2`. -/
theorem one_sub_mul_benIsraelStep (A : Matrix m n R) (X : Matrix n m R) :
    1 - A * benIsraelStep A X = (1 - A * X) ^ 2 := by
  rw [benIsraelStep_def, sq, two_smul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one,
    Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_one, Matrix.mul_assoc]
  abel

/-- Exact right-residual squaring law for one Newton–Schulz step:
`1 - benIsraelStep A X * A = (1 - X * A) ^ 2`. -/
theorem one_sub_benIsraelStep_mul [DecidableEq n] (A : Matrix m n R) (X : Matrix n m R) :
    1 - benIsraelStep A X * A = (1 - X * A) ^ 2 := by
  rw [benIsraelStep_eq_sub_mul, sq, two_smul, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul,
    Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
    Matrix.one_mul, Matrix.mul_assoc]
  abel

/-- Fixed points of the Newton–Schulz step are precisely the outer `{2}`-inverses of `A`:
`benIsraelStep A X = X ↔ IsOuterInverse A X`. -/
theorem benIsraelStep_eq_self_iff (A : Matrix m n R) (X : Matrix n m R) :
    benIsraelStep A X = X ↔ IsOuterInverse A X := by
  rw [benIsraelStep_def, isOuterInverse_iff, two_smul, Matrix.mul_sub, Matrix.mul_add,
    Matrix.mul_one, ← Matrix.mul_assoc]
  constructor
  · intro h
    have hsub : X - X * A * X = 0 := by
      have := congrArg (fun M ↦ M - X) h
      rw [sub_self, add_sub_assoc, add_sub_cancel_left] at this
      exact this
    exact (sub_eq_zero.mp hsub).symm
  · intro h
    rw [h, add_sub_cancel_right]

/-- Conjugate-transpose duality for `benIsraelStep` over a star-ring. -/
theorem benIsraelStep_conjTranspose [StarRing R] [DecidableEq n]
    (A : Matrix m n R) (X : Matrix n m R) :
    benIsraelStep Aᴴ Xᴴ = (benIsraelStep A X)ᴴ := by
  rw [benIsraelStep_def, benIsraelStep_eq_sub_mul, conjTranspose_mul, conjTranspose_sub,
    two_smul, conjTranspose_add, conjTranspose_one, conjTranspose_mul]

end RingStep

section StarOrderedFieldStep

variable {R m n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [DecidableEq m] [Fintype n]

/-- The Moore–Penrose pseudoinverse `A.pinv` is a fixed point of `benIsraelStep A`. -/
@[simp, grind =] theorem benIsraelStep_pinv (A : Matrix m n R) :
    benIsraelStep A A.pinv = A.pinv :=
  (benIsraelStep_eq_self_iff A A.pinv).mpr (isMoorePenroseInverse_pinv A).isOuterInverse

end StarOrderedFieldStep

/-! ### Ben-Israel–Cohen iterates and exact error identity -/

section PinvHelpers

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

private lemma conjTranspose_mul_self_mul_pinv_eq (A : Matrix m n 𝕜) :
    Aᴴ * (A * A.pinv) = Aᴴ := by
  rw [← Matrix.mul_assoc, conjTranspose_mul_self_mul_pinv]

private lemma pinv_mul_self_mul_conjTranspose_eq (A : Matrix m n 𝕜) :
    A.pinv * A * Aᴴ = Aᴴ := by
  calc A.pinv * A * Aᴴ
      = (A.pinv * A)ᴴ * Aᴴ := by rw [(isHermitian_pinv_mul A).eq]
    _ = (A * (A.pinv * A))ᴴ := by rw [← conjTranspose_mul]
    _ = (A * A.pinv * A)ᴴ := by rw [Matrix.mul_assoc]
    _ = Aᴴ := by rw [mul_pinv_mul_self]

private lemma mul_pinv_mul_self_mul_conjTranspose (A : Matrix m n 𝕜) :
    (A * A.pinv) * (A * Aᴴ) = A * Aᴴ := by
  rw [← Matrix.mul_assoc, mul_pinv_mul_self]

private lemma self_mul_conjTranspose_mul_mul_pinv (A : Matrix m n 𝕜) :
    (A * Aᴴ) * (A * A.pinv) = A * Aᴴ := by
  rw [Matrix.mul_assoc, conjTranspose_mul_self_mul_pinv_eq]

end PinvHelpers

section BenIsraelIterDefs

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n]

/-- The Ben-Israel–Cohen Newton–Schulz iteration for `A : Matrix m n 𝕜` with real step size `α`,
initialized at `X_0 = (α : 𝕜) • Aᴴ` and updated by `X_{k+1} = benIsraelStep A X_k`. -/
def benIsraelIter (A : Matrix m n 𝕜) (α : ℝ) : ℕ → Matrix n m 𝕜
  | 0 => (α : 𝕜) • Aᴴ
  | k + 1 => benIsraelStep A (benIsraelIter A α k)

/-- Initial iterate of `Matrix.benIsraelIter`: `benIsraelIter A α 0 = (α : 𝕜) • Aᴴ`. -/
@[simp, grind =] theorem benIsraelIter_zero (A : Matrix m n 𝕜) (α : ℝ) :
    benIsraelIter A α 0 = (α : 𝕜) • Aᴴ := rfl

/-- Recursive step of `Matrix.benIsraelIter`:
`benIsraelIter A α (k + 1) = benIsraelStep A (benIsraelIter A α k)`. -/
@[simp, grind =] theorem benIsraelIter_succ (A : Matrix m n 𝕜) (α : ℝ) (k : ℕ) :
    benIsraelIter A α (k + 1) = benIsraelStep A (benIsraelIter A α k) := rfl

/-- Every Ben-Israel–Cohen iterate of the zero matrix vanishes. -/
@[simp, grind =] theorem benIsraelIter_zero_matrix (α : ℝ) (k : ℕ) :
    benIsraelIter (0 : Matrix m n 𝕜) α k = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- Exact left-residual power law for `benIsraelIter`:
`1 - A * benIsraelIter A α k = (1 - (α : 𝕜) • (A * Aᴴ)) ^ (2 ^ k)`. -/
theorem one_sub_mul_benIsraelIter (A : Matrix m n 𝕜) (α : ℝ) (k : ℕ) :
    1 - A * benIsraelIter A α k = (1 - (α : 𝕜) • (A * Aᴴ)) ^ (2 ^ k) := by
  induction k with
  | zero => simp [Matrix.mul_smul]
  | succ k ih =>
    rw [benIsraelIter_succ, one_sub_mul_benIsraelStep, ih, ← pow_mul, ← pow_succ]

/-- Exact right-residual power law for `benIsraelIter`:
`1 - benIsraelIter A α k * A = (1 - (α : 𝕜) • (Aᴴ * A)) ^ (2 ^ k)`. -/
theorem one_sub_benIsraelIter_mul [DecidableEq n] (A : Matrix m n 𝕜) (α : ℝ) (k : ℕ) :
    1 - benIsraelIter A α k * A = (1 - (α : 𝕜) • (Aᴴ * A)) ^ (2 ^ k) := by
  induction k with
  | zero => simp [Matrix.smul_mul]
  | succ k ih =>
    rw [benIsraelIter_succ, one_sub_benIsraelStep_mul, ih, ← pow_mul, ← pow_succ]

/-- Conjugate-transpose equivariance of `benIsraelIter`:
`benIsraelIter Aᴴ α k = (benIsraelIter A α k)ᴴ`. -/
theorem benIsraelIter_conjTranspose [DecidableEq n] (A : Matrix m n 𝕜) (α : ℝ) (k : ℕ) :
    benIsraelIter Aᴴ α k = (benIsraelIter A α k)ᴴ := by
  induction k with
  | zero =>
    simp only [benIsraelIter_zero, conjTranspose_smul, conjTranspose_conjTranspose, RCLike.star_def,
      RCLike.conj_ofReal]
  | succ k ih =>
    rw [benIsraelIter_succ, benIsraelIter_succ, ih, benIsraelStep_conjTranspose]

/-- Right range-projector invariance of `benIsraelIter`: for every `k : ℕ`,
`benIsraelIter A α k * (A * A.pinv) = benIsraelIter A α k`. -/
theorem benIsraelIter_mul_self_mul_pinv (A : Matrix m n 𝕜) (α : ℝ) (k : ℕ) :
    benIsraelIter A α k * (A * A.pinv) = benIsraelIter A α k := by
  induction k with
  | zero =>
    rw [benIsraelIter_zero, Matrix.smul_mul, conjTranspose_mul_self_mul_pinv_eq]
  | succ k ih =>
    rw [benIsraelIter_succ, benIsraelStep_def]
    calc benIsraelIter A α k * (2 • (1 : Matrix m m 𝕜) - A * benIsraelIter A α k) * (A * A.pinv)
        = benIsraelIter A α k * (2 • (A * A.pinv) - A * (benIsraelIter A α k * (A * A.pinv))) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, two_smul, Matrix.mul_add, Matrix.add_mul,
              Matrix.mul_one, Matrix.mul_assoc]
      _ = benIsraelIter A α k * (2 • (A * A.pinv) - A * benIsraelIter A α k) := by rw [ih]
      _ = benIsraelIter A α k * (2 • (1 : Matrix m m 𝕜) - A * benIsraelIter A α k) := by
            simp only [Matrix.mul_sub, two_smul, Matrix.mul_add, Matrix.mul_one,
              ← Matrix.mul_assoc, ih]

/-- Left row-space-projector invariance of `benIsraelIter`: for every `k : ℕ`,
`A.pinv * A * benIsraelIter A α k = benIsraelIter A α k`. -/
theorem pinv_mul_self_mul_benIsraelIter (A : Matrix m n 𝕜) (α : ℝ) (k : ℕ) :
    A.pinv * A * benIsraelIter A α k = benIsraelIter A α k := by
  induction k with
  | zero =>
    rw [benIsraelIter_zero, Matrix.mul_smul, pinv_mul_self_mul_conjTranspose_eq]
  | succ k ih =>
    rw [benIsraelIter_succ, benIsraelStep_def, ← Matrix.mul_assoc, ih]

private lemma rangeProj_mul_pow_one_sub (A : Matrix m n 𝕜) (α : ℝ) (r : ℕ) :
    (A * A.pinv) * (1 - (α : 𝕜) • (A * Aᴴ)) ^ r =
      (A * A.pinv) * (A * A.pinv - (α : 𝕜) • (A * Aᴴ)) ^ r := by
  set P := A * A.pinv
  set E := P - (α : 𝕜) • (A * Aᴴ)
  have hP : P * P = P :=
    (isMoorePenroseInverse_pinv A).isInnerInverse.isIdempotentElem_mul_left
  have hstep : P * (1 - (α : 𝕜) • (A * Aᴴ)) = E := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, mul_pinv_mul_self_mul_conjTranspose]
  have hEP : E * P = E := by
    rw [Matrix.sub_mul, hP, Matrix.smul_mul, self_mul_conjTranspose_mul_mul_pinv]
  have hpowP : ∀ k : ℕ, P * E ^ k * P = P * E ^ k := fun k ↦ by
    cases k with
    | zero => rw [pow_zero, Matrix.mul_one, hP]
    | succ k' =>
      calc P * E ^ (k' + 1) * P = P * (E ^ k' * (E * P)) := by
              rw [pow_succ]; simp only [Matrix.mul_assoc]
        _ = P * E ^ (k' + 1) := by rw [hEP, ← pow_succ]
  induction r with
  | zero => simp
  | succ r ih =>
    calc P * (1 - (α : 𝕜) • (A * Aᴴ)) ^ (r + 1)
        = (P * (1 - (α : 𝕜) • (A * Aᴴ)) ^ r) * (1 - (α : 𝕜) • (A * Aᴴ)) := by
            rw [pow_succ, ← Matrix.mul_assoc]
      _ = (P * E ^ r) * (1 - (α : 𝕜) • (A * Aᴴ)) := by rw [ih]
      _ = (P * E ^ r * P) * (1 - (α : 𝕜) • (A * Aᴴ)) := by rw [hpowP]
      _ = (P * E ^ r) * (P * (1 - (α : 𝕜) • (A * Aᴴ))) := by rw [Matrix.mul_assoc]
      _ = P * (E ^ r * E) := by rw [hstep, Matrix.mul_assoc]
      _ = P * E ^ (r + 1) := by rw [← pow_succ]

/-- **Exact Ben-Israel–Cohen error identity.** For every `A : Matrix m n 𝕜`, `α : ℝ`, and `k : ℕ`,
`A.pinv - benIsraelIter A α k = A.pinv * (A * A.pinv - (α : 𝕜) • (A * Aᴴ)) ^ (2 ^ k)`. -/
theorem pinv_sub_benIsraelIter_eq_mul_pow (A : Matrix m n 𝕜) (α : ℝ) (k : ℕ) :
    A.pinv - benIsraelIter A α k =
      A.pinv * (A * A.pinv - (α : 𝕜) • (A * Aᴴ)) ^ (2 ^ k) := by
  have hleft : A.pinv - benIsraelIter A α k =
      A.pinv * (1 - A * benIsraelIter A α k) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, pinv_mul_self_mul_benIsraelIter]
  calc A.pinv - benIsraelIter A α k
      = A.pinv * (1 - (α : 𝕜) • (A * Aᴴ)) ^ (2 ^ k) := by
          rw [hleft, one_sub_mul_benIsraelIter]
    _ = (A.pinv * (A * A.pinv)) * (1 - (α : 𝕜) • (A * Aᴴ)) ^ (2 ^ k) := by
          rw [← Matrix.mul_assoc, pinv_mul_self_mul_pinv]
    _ = A.pinv * ((A * A.pinv) * (1 - (α : 𝕜) • (A * Aᴴ)) ^ (2 ^ k)) := by
          rw [Matrix.mul_assoc]
    _ = A.pinv * ((A * A.pinv) * (A * A.pinv - (α : 𝕜) • (A * Aᴴ)) ^ (2 ^ k)) := by
          rw [rangeProj_mul_pow_one_sub]
    _ = (A.pinv * A * A.pinv) * (A * A.pinv - (α : 𝕜) • (A * Aᴴ)) ^ (2 ^ k) := by
          simp only [Matrix.mul_assoc]
    _ = A.pinv * (A * A.pinv - (α : 𝕜) • (A * Aᴴ)) ^ (2 ^ k) := by
          rw [pinv_mul_self_mul_pinv]

end BenIsraelIterDefs

/-! ### Spectral contraction and quadratic convergence -/

section Convergence

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n]

private lemma rangeProj_apply_eigenvector_of_self_mul_conjTranspose (A : Matrix m n 𝕜)
    (i : m) :
    let hG := isHermitian_mul_conjTranspose_self A
    let μ := hG.eigenvalues i
    let v := hG.eigenvectorBasis i
    (A * A.pinv).toEuclideanLin v = if μ = 0 then 0 else v := by
  classical
  intro hG μ v
  have hGv : (A * Aᴴ).toEuclideanLin v = (μ : 𝕜) • v := by
    apply WithLp.ofLp_injective 2
    simpa only [toLpLin_apply, WithLp.ofLp_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜), v, μ]
      using hG.mulVec_eigenvectorBasis i
  split_ifs with hμ
  · have hGv0 : (A * Aᴴ).toEuclideanLin v = 0 := by rw [hGv, hμ, RCLike.ofReal_zero, zero_smul]
    have hinner : ⟪Aᴴ.toEuclideanLin v, Aᴴ.toEuclideanLin v⟫_𝕜 = 0 := by
      have hq := Aᴴ.inner_toEuclideanLin_toEuclideanLin 1 v
      simpa only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
        conjTranspose_conjTranspose, hGv0, inner_zero_right] using hq
    have hAv0 : Aᴴ.toEuclideanLin v = 0 := inner_self_eq_zero.mp hinner
    have hPeq : A * A.pinv = A.pinvᴴ * Aᴴ := by
      rw [← conjTranspose_mul, (isHermitian_mul_pinv A).eq]
    rw [hPeq, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    change A.pinvᴴ.toEuclideanLin (Aᴴ.toEuclideanLin v) = 0
    rw [hAv0, map_zero]
  · have hμne : (μ : 𝕜) ≠ 0 := by exact_mod_cast hμ
    have hPmul : (A * A.pinv).toEuclideanLin ((A * Aᴴ).toEuclideanLin v) =
        (A * Aᴴ).toEuclideanLin v := by
      rw [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
        mul_pinv_mul_self_mul_conjTranspose]
    rw [hGv, map_smul] at hPmul
    exact smul_right_injective (EuclideanSpace 𝕜 m) hμne hPmul

open scoped Matrix.Norms.L2Operator in
/-- **Spectral contraction of the Ben-Israel–Cohen error operator.** If `0 < α` and
`α * ‖A‖ ^ 2 < 2`, then `‖A * A.pinv - (α : 𝕜) • (A * Aᴴ)‖ < 1` in the Euclidean spectral
operator norm. -/
theorem l2_opNorm_rangeProj_sub_smul_mul_conjTranspose_lt_one [DecidableEq n] (A : Matrix m n 𝕜)
    {α : ℝ} (hα : 0 < α) (hαA : α * ‖A‖ ^ 2 < 2) :
    ‖A * A.pinv - (α : 𝕜) • (A * Aᴴ)‖ < 1 := by
  let hG := isHermitian_mul_conjTranspose_self A
  let hP := posSemidef_self_mul_conjTranspose A
  let U := hG.eigenvectorUnitary
  let d : m → 𝕜 := fun i ↦ (((if hG.eigenvalues i = 0 then (0 : ℝ) else 1 - α * hG.eigenvalues i) :
    ℝ) : 𝕜)
  have hdiag : A * A.pinv - (α : 𝕜) • (A * Aᴴ) = Unitary.conjStarAlgAut 𝕜 _ U (diagonal d) := by
    have hlin : (A * A.pinv - (α : 𝕜) • (A * Aᴴ)).toEuclideanLin =
        (Unitary.conjStarAlgAut 𝕜 _ U (diagonal d)).toEuclideanLin := by
      refine hG.eigenvectorBasis.toBasis.ext fun i ↦ ?_
      change (A * A.pinv - (α : 𝕜) • (A * Aᴴ)).toEuclideanLin (hG.eigenvectorBasis i) =
        (Unitary.conjStarAlgAut 𝕜 _ U (diagonal d)).toEuclideanLin (hG.eigenvectorBasis i)
      have hGv : (A * Aᴴ).toEuclideanLin (hG.eigenvectorBasis i) =
          (hG.eigenvalues i : 𝕜) • hG.eigenvectorBasis i := by
        apply WithLp.ofLp_injective 2
        simpa only [toLpLin_apply, WithLp.ofLp_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
          using hG.mulVec_eigenvectorBasis i
      have hPv := rangeProj_apply_eigenvector_of_self_mul_conjTranspose A i
      dsimp only at hPv
      have hLHS : (A * A.pinv - (α : 𝕜) • (A * Aᴴ)).toEuclideanLin (hG.eigenvectorBasis i) =
          d i • hG.eigenvectorBasis i := by
        rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hPv, hGv, smul_smul]
        by_cases hμ : hG.eigenvalues i = 0
        · simp [d, hμ]
        · simp only [d, hμ, ↓reduceIte, RCLike.ofReal_sub, RCLike.ofReal_one, RCLike.ofReal_mul,
            sub_smul, one_smul]
      have hRHS : (Unitary.conjStarAlgAut 𝕜 _ U (diagonal d)).toEuclideanLin
          (hG.eigenvectorBasis i) = d i • hG.eigenvectorBasis i := by
        have hUi : (U : Matrix m m 𝕜) *ᵥ Pi.single i (1 : 𝕜) = (hG.eigenvectorBasis i).ofLp := by
          ext j
          simp [U, mulVec_single]
        have hUstar : (star (U : Matrix m m 𝕜)) *ᵥ (hG.eigenvectorBasis i).ofLp =
            Pi.single i (1 : 𝕜) := by
          rw [← hUi, mulVec_mulVec, Unitary.coe_star_mul_self, one_mulVec]
        have hdiag_i : diagonal d *ᵥ Pi.single i (1 : 𝕜) = d i • Pi.single i (1 : 𝕜) := by
          ext j
          rw [mulVec_diagonal]
          by_cases hj : j = i <;> simp [hj]
        apply WithLp.ofLp_injective 2
        rw [WithLp.ofLp_smul, toLpLin_apply, WithLp.ofLp_toLp, Unitary.conjStarAlgAut_apply,
          ← mulVec_mulVec, ← mulVec_mulVec, hUstar, hdiag_i, mulVec_smul, hUi]
      rw [hLHS, hRHS]
    exact toEuclideanLin.injective hlin
  rw [hdiag, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  refine (pi_norm_lt_iff zero_lt_one).mpr fun i ↦ ?_
  set μ := hG.eigenvalues i
  have hμ_nn : 0 ≤ μ := hP.eigenvalues_nonneg i
  have hμ_le : μ ≤ ‖A‖ ^ 2 := by
    have hnormG : ‖A * Aᴴ‖ = ‖A‖ ^ 2 := by
      simpa only [conjTranspose_conjTranspose, l2_opNorm_conjTranspose, sq] using
        l2_opNorm_conjTranspose_mul_self Aᴴ
    rw [← hnormG, hG.l2_opNorm_eq_norm_eigenvalues]
    have hle := norm_le_pi_norm hG.eigenvalues i
    rwa [Real.norm_of_nonneg hμ_nn] at hle
  dsimp only [d]
  rw [RCLike.norm_ofReal]
  split_ifs with hμ0
  · simp
  · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nn (Ne.symm hμ0)
    have hαμ_pos : 0 < α * μ := mul_pos hα hμ_pos
    have hαμ_lt : α * μ < 2 :=
      (mul_le_mul_of_nonneg_left hμ_le hα.le).trans_lt hαA
    rw [abs_lt]
    constructor <;> linarith

open scoped Matrix.Norms.L2Operator in
/-- **Quantitative doubly-exponential error bound for Ben-Israel–Cohen iteration.** For every
`A : Matrix m n 𝕜`, `α : ℝ`, and `k : ℕ`,
`‖benIsraelIter A α k - A.pinv‖ ≤ ‖A.pinv‖ * ‖A * A.pinv - (α : 𝕜) • (A * Aᴴ)‖ ^ (2 ^ k)`. -/
theorem l2_opNorm_benIsraelIter_sub_pinv_le (A : Matrix m n 𝕜) (α : ℝ) (k : ℕ) :
    ‖benIsraelIter A α k - A.pinv‖ ≤
      ‖A.pinv‖ * ‖A * A.pinv - (α : 𝕜) • (A * Aᴴ)‖ ^ (2 ^ k) := by
  rw [norm_sub_rev, pinv_sub_benIsraelIter_eq_mul_pow]
  exact (l2_opNorm_mul _ _).trans <|
    mul_le_mul_of_nonneg_left (norm_pow_le' _ (pow_pos (by decide : 0 < 2) k)) (norm_nonneg _)

open scoped Matrix.Norms.L2Operator in
/-- **Quadratic convergence of Ben-Israel–Cohen iteration to `A.pinv`.** If `0 < α` and
`α * ‖A‖ ^ 2 < 2`, then `benIsraelIter A α k → A.pinv` as `k → ∞`. -/
theorem tendsto_benIsraelIter_pinv [DecidableEq n] (A : Matrix m n 𝕜) {α : ℝ} (hα : 0 < α)
    (hαA : α * ‖A‖ ^ 2 < 2) :
    Tendsto (benIsraelIter A α) atTop (𝓝 A.pinv) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set q : ℝ := ‖A * A.pinv - (α : 𝕜) • (A * Aᴴ)‖
  have hq_nn : 0 ≤ q := norm_nonneg _
  have hq_lt : q < 1 := l2_opNorm_rangeProj_sub_smul_mul_conjTranspose_lt_one A hα hαA
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ l2_opNorm_benIsraelIter_sub_pinv_le A α k) ?_
  have hpow : Tendsto (fun k : ℕ ↦ q ^ (2 ^ k)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2))
  simpa only [mul_zero] using hpow.const_mul ‖A.pinv‖

open scoped Matrix.Norms.L2Operator in
/-- **Specialization to nonsingular square matrices.** If `A : Matrix n n 𝕜` is invertible
(`IsUnit A`), `0 < α`, and `α * ‖A‖ ^ 2 < 2`, then `benIsraelIter A α k → A⁻¹` as `k → ∞`. -/
theorem tendsto_benIsraelIter_inv_of_isUnit [DecidableEq n] {A : Matrix n n 𝕜} (hA : IsUnit A)
    {α : ℝ} (hα : 0 < α) (hαA : α * ‖A‖ ^ 2 < 2) :
    Tendsto (benIsraelIter A α) atTop (𝓝 A⁻¹) := by
  rw [← IsUnit.pinv_eq_inv hA]
  exact tendsto_benIsraelIter_pinv A hα hαA

end Convergence

/-! ### Concrete witnesses and step-size sharpness -/

section Witnesses

private lemma finTwoProj_mul_self_real :
    Matrix.of ![![(1 : ℝ), 0], ![0, 0]] * Matrix.of ![![(1 : ℝ), 0], ![0, 0]] =
      Matrix.of ![![(1 : ℝ), 0], ![0, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma finTwoProj_conjTranspose_real :
    (Matrix.of ![![(1 : ℝ), 0], ![0, 0]])ᴴ = Matrix.of ![![(1 : ℝ), 0], ![0, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

open scoped Matrix.Norms.L2Operator in
/-- **Positive rank-1 witness on `Fin 2 × Fin 2`.** For the rank-1 orthogonal projection
`P = Matrix.of ![![(1 : ℝ), 0], ![0, 0]]` and step size `α = 1 / 2`, the contraction hypothesis
`0 < 1 / 2` and `(1 / 2) * ‖P‖ ^ 2 < 2` holds, `‖P * P.pinv - (1 / 2 : ℝ) • (P * Pᴴ)‖ = 1 / 2`,
`benIsraelIter P (1 / 2) k = (1 - (1 / 2) ^ (2 ^ k)) • P`, and `benIsraelIter P (1 / 2) → P.pinv`.
-/
theorem benIsraelIter_fin_two_proj_witness :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 0]]
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) * ‖P‖ ^ 2 < 2 ∧
      ‖P * P.pinv - (1 / 2 : ℝ) • (P * Pᴴ)‖ = 1 / 2 ∧
      (∀ k : ℕ, benIsraelIter P (1 / 2) k = (1 - (1 / 2 : ℝ) ^ (2 ^ k)) • P) ∧
      Tendsto (benIsraelIter P (1 / 2)) atTop (𝓝 P.pinv) := by
  intro P
  have hPdiag : P = diagonal ![(1 : ℝ), 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P]
  have hPnorm : ‖P‖ = 1 := by
    rw [hPdiag, l2_opNorm_diagonal]
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
      fin_cases i <;> norm_num
    · simpa using norm_le_pi_norm ![(1 : ℝ), 0] 0
  have hPpinv : P.pinv = P := pinv_fin_two_proj
  have hPmul : P * P = P := finTwoProj_mul_self_real
  have hPstar : Pᴴ = P := finTwoProj_conjTranspose_real
  have hres : P * P.pinv - (1 / 2 : ℝ) • (P * Pᴴ) = (1 / 2 : ℝ) • P := by
    rw [hPpinv, hPstar, hPmul]
    calc P - (1 / 2 : ℝ) • P = (1 : ℝ) • P - (1 / 2 : ℝ) • P := by rw [one_smul]
      _ = (1 - 1 / 2 : ℝ) • P := (sub_smul _ _ _).symm
      _ = (1 / 2 : ℝ) • P := by norm_num
  have hiter : ∀ k : ℕ, benIsraelIter P (1 / 2) k = (1 - (1 / 2 : ℝ) ^ (2 ^ k)) • P := by
    intro k
    induction k with
    | zero =>
      rw [benIsraelIter_zero, hPstar]
      norm_num
    | succ k ih =>
      rw [benIsraelIter_succ, benIsraelStep_def, ih, Matrix.mul_smul, hPmul, Matrix.mul_sub,
        two_smul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hPmul,
        smul_smul, ← add_smul, ← sub_smul]
      congr 1
      rw [pow_succ, pow_mul]
      ring
  refine ⟨by norm_num, by rw [hPnorm]; norm_num, ?_, hiter,
    tendsto_benIsraelIter_pinv P (by norm_num) (by rw [hPnorm]; norm_num)⟩
  rw [hres, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hPnorm, mul_one]

/-- Exact formula for Ben-Israel–Cohen iterates on `1 : Matrix (Fin 1) (Fin 1) ℝ`:
for every `α : ℝ` and `k : ℕ`, `benIsraelIter 1 α k = (1 - (1 - α) ^ (2 ^ k)) • 1`. -/
theorem benIsraelIter_one_fin_one (α : ℝ) (k : ℕ) :
    benIsraelIter (1 : Matrix (Fin 1) (Fin 1) ℝ) α k =
      (1 - (1 - α) ^ (2 ^ k)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hres := one_sub_mul_benIsraelIter (1 : Matrix (Fin 1) (Fin 1) ℝ) α k
  rw [Matrix.one_mul, conjTranspose_one, Matrix.mul_one, RCLike.ofReal_real_eq_id, id_eq] at hres
  have hpow : (1 - α • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ (2 ^ k) =
      ((1 - α) ^ (2 ^ k)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [show (1 : Matrix (Fin 1) (Fin 1) ℝ) - α • 1 = (1 - α) • (1 : Matrix (Fin 1) (Fin 1) ℝ) by
      rw [sub_smul, one_smul], smul_pow, one_pow]
  rw [hpow] at hres
  calc benIsraelIter (1 : Matrix (Fin 1) (Fin 1) ℝ) α k
      = 1 - (1 - benIsraelIter (1 : Matrix (Fin 1) (Fin 1) ℝ) α k) := (sub_sub_cancel _ _).symm
    _ = 1 - ((1 - α) ^ (2 ^ k)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rw [hres]
    _ = (1 - (1 - α) ^ (2 ^ k)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rw [sub_smul, one_smul]

/-- **Boundary sharpness at `α = 2`.** For `A = (1 : Matrix (Fin 1) (Fin 1) ℝ)`, every iterate
after initialization vanishes: `benIsraelIter 1 2 (k + 1) = 0`. -/
theorem benIsraelIter_one_two_succ (k : ℕ) :
    benIsraelIter (1 : Matrix (Fin 1) (Fin 1) ℝ) 2 (k + 1) = 0 := by
  rw [benIsraelIter_one_fin_one]
  have hpow : ((1 - (2 : ℝ)) ^ (2 ^ (k + 1))) = 1 := by
    rw [show (1 - (2 : ℝ)) = -1 by norm_num, pow_succ, pow_mul', neg_one_sq, one_pow]
  rw [hpow, sub_self, zero_smul]

/-- **Sharpness of `α * ‖A‖ ^ 2 < 2` at the boundary `α = 2`.** For
`A = (1 : Matrix (Fin 1) (Fin 1) ℝ)`, `benIsraelIter 1 2` converges to `0` and hence does not
converge to `1.pinv = 1`. -/
theorem not_tendsto_benIsraelIter_one_two :
    ¬ Tendsto (benIsraelIter (1 : Matrix (Fin 1) (Fin 1) ℝ) 2) atTop
        (𝓝 (1 : Matrix (Fin 1) (Fin 1) ℝ).pinv) := by
  intro htend
  have htend_shift : Tendsto (fun k ↦ benIsraelIter (1 : Matrix (Fin 1) (Fin 1) ℝ) 2 (k + 1))
      atTop (𝓝 (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [pinv_one] at htend
    exact htend.comp (tendsto_add_atTop_nat 1)
  have hzero : Tendsto (fun k ↦ benIsraelIter (1 : Matrix (Fin 1) (Fin 1) ℝ) 2 (k + 1))
      atTop (𝓝 (0 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    simp_rw [benIsraelIter_one_two_succ]
    exact tendsto_const_nhds
  have h01 : (0 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := tendsto_nhds_unique hzero htend_shift
  have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h01
  simp at h00

/-- Exact entry formula at `α = 3` on `1 : Matrix (Fin 1) (Fin 1) ℝ`:
`benIsraelIter 1 3 (k + 1) 0 0 = 1 - 2 ^ (2 ^ (k + 1))`. -/
theorem benIsraelIter_one_three_apply (k : ℕ) :
    benIsraelIter (1 : Matrix (Fin 1) (Fin 1) ℝ) 3 (k + 1) 0 0 =
      1 - (2 : ℝ) ^ (2 ^ (k + 1)) := by
  rw [benIsraelIter_one_fin_one]
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have hpow : (1 - (3 : ℝ)) ^ (2 ^ (k + 1)) = (2 : ℝ) ^ (2 ^ (k + 1)) := by
    rw [show (1 - (3 : ℝ)) = -(2 : ℝ) by norm_num, pow_succ, pow_mul', neg_sq, ← pow_mul',
      ← pow_succ]
  rw [hpow]

/-- **Divergence witness for `α = 3` (above the threshold `2`).** For
`A = (1 : Matrix (Fin 1) (Fin 1) ℝ)`, `benIsraelIter 1 3` does not converge to `1.pinv = 1`
(indeed its `(0, 0)` entry diverges to `-∞`). -/
theorem not_tendsto_benIsraelIter_one_three :
    ¬ Tendsto (benIsraelIter (1 : Matrix (Fin 1) (Fin 1) ℝ) 3) atTop
        (𝓝 (1 : Matrix (Fin 1) (Fin 1) ℝ).pinv) := by
  intro htend
  rw [pinv_one] at htend
  have hcoord : Tendsto (fun k ↦ benIsraelIter (1 : Matrix (Fin 1) (Fin 1) ℝ) 3 (k + 1) 0 0)
      atTop (𝓝 (1 : ℝ)) := by
    have h00 : Continuous (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) :=
      (continuous_apply 0).comp (continuous_apply 0)
    have hcomp := (h00.tendsto 1).comp (htend.comp (tendsto_add_atTop_nat 1))
    simpa only [Function.comp_def, Matrix.one_apply_eq] using hcomp
  have hev : ∀ᶠ k in atTop, benIsraelIter (1 : Matrix (Fin 1) (Fin 1) ℝ) 3 (k + 1) 0 0 ∈
      Set.Ioo (0 : ℝ) 2 :=
    hcoord.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨k, hk⟩ := hev.exists
  rw [benIsraelIter_one_three_apply] at hk
  have hge : (2 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (k + 1)) := by
    have hexp : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
  linarith [hk.1]

end Witnesses

end Matrix
