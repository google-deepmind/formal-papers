module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Logarithm

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse
import TauCeti.Analysis.Normed.Algebra.Logarithm.Naturality
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Operator–Frobenius Norm Equivalence, Unitary Invariance, and Complex Matrix Logarithms

This module develops foundational norm comparisons, unitary invariance, open-unit-ball inversion,
and complex logarithmic determinant–trace identities for finite matrices over `[RCLike 𝕜]` and `ℂ`:

1. **Operator–Frobenius norm equivalence and identity norms**: dimension-dependent upper bound
   `‖A‖_F ≤ √|n| * ‖A‖_op` complementing `Matrix.l2_opNorm_le_frobeniusNorm`, together with exact
   Frobenius and Euclidean operator norms of `1` and `c • 1`.
2. **Unitary invariance**: left, right, and conjugation invariance of both
   `Matrix.Norms.L2Operator` and `Matrix.Norms.Frobenius` norms over `[RCLike 𝕜]`, and
   `‖(U : Matrix n n 𝕜)‖_op = 1` for nonempty `n`.
3. **Matrix logarithm, continuity, determinant–trace, and unit-ball inversion**: continuity of
   `NormedSpace.log` on `Metric.ball 1 1`, Neumann-series invertibility and norm bounds on
   `Metric.ball 1 1` and around invertible matrices, `M.det = Complex.exp (NormedSpace.log M).trace`
   for `‖M - 1‖_op < 1`, scalar-multiple compatibility `log (z • 1) = (log z) • 1`, and explicit
   branch identification `NormedSpace.log (Complex.exp (θ * I)) = θ * I` for `|θ| < π / 3`.
4. **Nontrivial `Fin 2` witnesses**: strict separation `‖1‖_op < ‖1‖_F` (`1 < √2`) and a concrete
   non-diagonal matrix in `Metric.ball 1 1` satisfying `det = exp (trace log)`.

## Main declarations

- `Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm`, `Matrix.frobenius_norm_one`,
  `Matrix.frobenius_norm_smul_one`, `Matrix.l2_opNorm_one`, `Matrix.l2_opNorm_smul_one`.
- `Matrix.l2_opNorm_unitary_le_one`, `Matrix.l2_opNorm_unitary_eq_one`,
  `Matrix.l2_opNorm_unitary_mul`, `Matrix.l2_opNorm_mul_unitary`,
  `Matrix.l2_opNorm_unitary_conj`, `Matrix.frobenius_norm_unitary_mul`,
  `Matrix.frobenius_norm_mul_unitary`, `Matrix.frobenius_norm_unitary_conj`.
- `NormedSpace.continuousOn_log_ball`, `Matrix.isUnit_of_l2_opNorm_sub_one_lt_one`,
  `Matrix.l2_opNorm_inv_le_of_l2_opNorm_sub_one_lt`, `Matrix.isUnit_and_l2_opNorm_inv_le_of_sub_lt`,
  `Matrix.det_eq_exp_trace_log_of_l2_opNorm_sub_one_lt_one`,
  `NormedSpace.log_smul_one_eq_smul_one`, `Complex.norm_exp_ofReal_mul_I_sub_one_le`,
  `Complex.normedSpaceLog_exp_ofReal_mul_I`, `Matrix.trace_log_exp_ofReal_mul_I_smul_one`.
- `Matrix.l2_opNorm_lt_frobenius_norm_one_fin_two`, `Matrix.det_eq_exp_trace_log_witness_fin_two`.

## References

* Stéphane Chrétien, Andrew Thompson, Bogdan Toader, *The dual approach to non-negative
  super-resolution: perturbation analysis and $\ell_1$ data fidelity*, arXiv:2007.02708 (2020)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Matrix

/-! ### 1. Operator–Frobenius Comparison and Identity Norms -/

namespace Matrix

section L2OpIdentity

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_nonneg {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) : 0 ≤ ‖A‖ := norm_nonneg A

private lemma sum_col_norm_sq_le_l2_opNorm_sq {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) (j : n) :
    ∑ i : m, ‖A i j‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  have heq : ∑ i : m, ‖A i j‖ ^ 2 =
      ‖WithLp.toLp 2 (A *ᵥ (PiLp.single 2 j (1 : 𝕜)).ofLp)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.mulVec_single]
  rw [heq]
  have hle := A.l2_opNorm_mulVec (PiLp.single 2 j (1 : 𝕜)).ofLp
  simpa only [WithLp.toLp_ofLp, PiLp.norm_single, norm_one, mul_one] using
    pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Under `Matrix.Norms.L2Operator` on a nonempty index type, `‖(1 : Matrix n n 𝕜)‖ = 1`. -/
@[simp]
theorem l2_opNorm_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Nonempty n] :
    ‖(1 : Matrix n n 𝕜)‖ = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  exact le_antisymm l2_opNorm_one_le (by
    simpa only [Matrix.one_apply_eq, norm_one] using
      norm_apply_le_l2_opNorm (1 : Matrix n n 𝕜) i₀ i₀)

/-- Under `Matrix.Norms.L2Operator` on a nonempty index type, `‖c • (1 : Matrix n n 𝕜)‖ = ‖c‖`. -/
theorem l2_opNorm_smul_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Nonempty n]
    (c : 𝕜) : ‖c • (1 : Matrix n n 𝕜)‖ = ‖c‖ := by
  rw [norm_smul, l2_opNorm_one, mul_one]

end L2OpIdentity

section OpFrobAndIdentity

open scoped Matrix.Norms.Frobenius

/-- Under `Matrix.Norms.Frobenius` on the LHS and `instL2OpNormedAddCommGroup` on the RHS,
`‖A‖ ≤ √(Fintype.card n) * ‖A‖_op` for any matrix `A : Matrix m n 𝕜` over `[RCLike 𝕜]`. -/
theorem frobenius_norm_le_sqrt_card_mul_l2_opNorm {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) :
    ‖A‖ ≤ Real.sqrt (Fintype.card n : ℝ) *
      @Norm.norm (Matrix m n 𝕜) instL2OpNormedAddCommGroup.toNorm A := by
  let opN : ℝ := @Norm.norm (Matrix m n 𝕜) instL2OpNormedAddCommGroup.toNorm A
  have hop_nonneg : 0 ≤ opN := l2_opNorm_nonneg A
  have hfrob_sq : ‖A‖ ^ 2 = ∑ j : n, ∑ i : m, ‖A i j‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜), frobenius_inner_eq_sum_conj_mul, Finset.sum_comm, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← RCLike.inner_apply', inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hop_nonneg)).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hfrob_sq]
  calc
    ∑ j : n, ∑ i : m, ‖A i j‖ ^ 2
        ≤ ∑ _j : n, opN ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ sum_col_norm_sq_le_l2_opNorm_sq A j
    _ = (Fintype.card n : ℝ) * opN ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Under `Matrix.Norms.Frobenius`, the identity matrix has norm `√(Fintype.card n)`. -/
@[simp]
theorem frobenius_norm_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] :
    ‖(1 : Matrix n n 𝕜)‖ = Real.sqrt (Fintype.card n : ℝ) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_one, Matrix.mul_one, trace_one, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp

/-- Under `Matrix.Norms.Frobenius`, `‖c • (1 : Matrix n n 𝕜)‖ = ‖c‖ * √(Fintype.card n)`. -/
theorem frobenius_norm_smul_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (c : 𝕜) : ‖c • (1 : Matrix n n 𝕜)‖ = ‖c‖ * Real.sqrt (Fintype.card n : ℝ) := by
  rw [norm_smul, frobenius_norm_one]

end OpFrobAndIdentity

/-! ### 2. Unitary Invariance of `L2Operator` and `Frobenius` Norms -/

section L2OpUnitaryInvariance

open scoped Matrix.Norms.L2Operator

/-- Under `Matrix.Norms.L2Operator`, every unitary matrix has norm at most `1`. -/
theorem l2_opNorm_unitary_le_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (U : unitaryGroup n 𝕜) : ‖(U : Matrix n n 𝕜)‖ ≤ 1 := by
  have hsq : ‖(U : Matrix n n 𝕜)‖ * ‖(U : Matrix n n 𝕜)‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self (U : Matrix n n 𝕜)]
    have hU : (U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜) = 1 := by
      simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property
    rw [hU]
    exact l2_opNorm_one_le
  nlinarith [norm_nonneg (U : Matrix n n 𝕜)]

/-- Under `Matrix.Norms.L2Operator` on a nonempty index type, every unitary matrix has norm `1`. -/
theorem l2_opNorm_unitary_eq_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Nonempty n]
    (U : unitaryGroup n 𝕜) : ‖(U : Matrix n n 𝕜)‖ = 1 := by
  have hsq : ‖(U : Matrix n n 𝕜)‖ * ‖(U : Matrix n n 𝕜)‖ = 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self (U : Matrix n n 𝕜)]
    have hU : (U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜) = 1 := by
      simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property
    rw [hU, l2_opNorm_one]
  nlinarith [norm_nonneg (U : Matrix n n 𝕜)]

/-- Left multiplication by a unitary matrix preserves the `L2Operator` norm. -/
theorem l2_opNorm_unitary_mul {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (U : unitaryGroup m 𝕜) (A : Matrix m n 𝕜) :
    ‖(U : Matrix m m 𝕜) * A‖ = ‖A‖ := by
  have hle : ‖(U : Matrix m m 𝕜) * A‖ ≤ ‖A‖ :=
    (l2_opNorm_mul (U : Matrix m m 𝕜) A).trans
      (mul_le_of_le_one_left (norm_nonneg A) (l2_opNorm_unitary_le_one U))
  have hge : ‖A‖ ≤ ‖(U : Matrix m m 𝕜) * A‖ := by
    have hU : ((star U : unitaryGroup m 𝕜) : Matrix m m 𝕜) * (U : Matrix m m 𝕜) = 1 :=
      Unitary.star_mul_self_of_mem U.property
    calc
      ‖A‖ = ‖((star U : unitaryGroup m 𝕜) : Matrix m m 𝕜) * ((U : Matrix m m 𝕜) * A)‖ := by
            rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
      _ ≤ ‖((star U : unitaryGroup m 𝕜) : Matrix m m 𝕜)‖ * ‖(U : Matrix m m 𝕜) * A‖ :=
            l2_opNorm_mul _ _
      _ ≤ 1 * ‖(U : Matrix m m 𝕜) * A‖ :=
            mul_le_mul_of_nonneg_right (l2_opNorm_unitary_le_one (star U)) (norm_nonneg _)
      _ = ‖(U : Matrix m m 𝕜) * A‖ := one_mul _
  exact le_antisymm hle hge

/-- Right multiplication by a unitary matrix preserves the `L2Operator` norm. -/
theorem l2_opNorm_mul_unitary {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (U : unitaryGroup n 𝕜) :
    ‖A * (U : Matrix n n 𝕜)‖ = ‖A‖ := by
  have hle : ‖A * (U : Matrix n n 𝕜)‖ ≤ ‖A‖ :=
    (l2_opNorm_mul A (U : Matrix n n 𝕜)).trans
      (mul_le_of_le_one_right (norm_nonneg A) (l2_opNorm_unitary_le_one U))
  have hge : ‖A‖ ≤ ‖A * (U : Matrix n n 𝕜)‖ := by
    have hU : (U : Matrix n n 𝕜) * ((star U : unitaryGroup n 𝕜) : Matrix n n 𝕜) = 1 :=
      Unitary.mul_star_self_of_mem U.property
    calc
      ‖A‖ = ‖(A * (U : Matrix n n 𝕜)) * ((star U : unitaryGroup n 𝕜) : Matrix n n 𝕜)‖ := by
            rw [Matrix.mul_assoc, hU, Matrix.mul_one]
      _ ≤ ‖A * (U : Matrix n n 𝕜)‖ * ‖((star U : unitaryGroup n 𝕜) : Matrix n n 𝕜)‖ :=
            l2_opNorm_mul _ _
      _ ≤ ‖A * (U : Matrix n n 𝕜)‖ * 1 :=
            mul_le_mul_of_nonneg_left (l2_opNorm_unitary_le_one (star U)) (norm_nonneg _)
      _ = ‖A * (U : Matrix n n 𝕜)‖ := mul_one _
  exact le_antisymm hle hge

/-- Unitary conjugation preserves the `L2Operator` norm. -/
theorem l2_opNorm_unitary_conj {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (U : unitaryGroup n 𝕜) (A : Matrix n n 𝕜) :
    ‖(U : Matrix n n 𝕜) * A * (U : Matrix n n 𝕜)ᴴ‖ = ‖A‖ := by
  have hstar : (U : Matrix n n 𝕜)ᴴ = ((star U : unitaryGroup n 𝕜) : Matrix n n 𝕜) := rfl
  rw [hstar, l2_opNorm_mul_unitary, l2_opNorm_unitary_mul]

end L2OpUnitaryInvariance

section FrobeniusUnitaryInvariance

open scoped Matrix.Norms.Frobenius

/-- Left multiplication by a unitary matrix preserves the Frobenius norm over `[RCLike 𝕜]`. -/
theorem frobenius_norm_unitary_mul {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] (U : unitaryGroup m 𝕜) (A : Matrix m n 𝕜) :
    ‖(U : Matrix m m 𝕜) * A‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), norm_sq_eq_re_inner (𝕜 := 𝕜),
    frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul]
  have hU : (U : Matrix m m 𝕜)ᴴ * (U : Matrix m m 𝕜) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U : Matrix m m 𝕜)ᴴ, hU,
    Matrix.one_mul]

/-- Right multiplication by a unitary matrix preserves the Frobenius norm over `[RCLike 𝕜]`. -/
theorem frobenius_norm_mul_unitary {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) (U : unitaryGroup n 𝕜) :
    ‖A * (U : Matrix n n 𝕜)‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), norm_sq_eq_re_inner (𝕜 := 𝕜),
    frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul]
  have hU : (U : Matrix n n 𝕜) * (U : Matrix n n 𝕜)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.property
  rw [conjTranspose_mul, Matrix.mul_assoc, trace_mul_comm (U : Matrix n n 𝕜)ᴴ,
    Matrix.mul_assoc Aᴴ, Matrix.mul_assoc A, hU, Matrix.mul_one]

/-- Unitary conjugation preserves the Frobenius norm over `[RCLike 𝕜]`. -/
theorem frobenius_norm_unitary_conj {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (U : unitaryGroup n 𝕜) (A : Matrix n n 𝕜) :
    ‖(U : Matrix n n 𝕜) * A * (U : Matrix n n 𝕜)ᴴ‖ = ‖A‖ := by
  have hstar : (U : Matrix n n 𝕜)ᴴ = ((star U : unitaryGroup n 𝕜) : Matrix n n 𝕜) := rfl
  rw [hstar, frobenius_norm_mul_unitary, frobenius_norm_unitary_mul]

end FrobeniusUnitaryInvariance

end Matrix

/-! ### 3. Matrix Logarithm, Continuity, Determinant–Trace, and Unit-Ball Inversion -/

namespace NormedSpace

/-- `NormedSpace.log` is continuous on the open unit ball `Metric.ball (1 : A) 1` in any
complete normed `ℚ`-algebra. -/
theorem continuousOn_log_ball {A : Type*} [NormedRing A] [NormedAlgebra ℚ A] [CompleteSpace A] :
    ContinuousOn (NormedSpace.log : A → A) (Metric.ball (1 : A) 1) := by
  intro x hx
  have hx' : x ∈ Metric.eball (1 : A) 1 := by
    simpa only [Metric.mem_eball, Metric.mem_ball, edist_dist] using ENNReal.ofReal_lt_one.mpr hx
  exact ((log_hasFPowerSeriesOnBall ℚ A).analyticAt_of_mem hx').continuousAt.continuousWithinAt

/-- Scalar-multiple compatibility for `NormedSpace.log`: for `z : ℂ` with `‖z - 1‖ < 1` in any
normed `ℂ`-algebra `A`, `log (z • 1) = (log z) • 1`. -/
theorem log_smul_one_eq_smul_one {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {z : ℂ} (hz : ‖z - 1‖ < 1) :
    NormedSpace.log (z • (1 : A)) = (NormedSpace.log z) • (1 : A) := by
  have hball : z ∈ Metric.ball (1 : ℂ) 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
  have hmap := map_log_of_mem_ball (algebraMap ℂ A) (continuous_algebraMap ℂ A) hball
  simpa only [Algebra.algebraMap_eq_smul_one] using hmap.symm

end NormedSpace

namespace Complex

/-- Chord–arc bound on the unit circle: `‖Complex.exp (θ * I) - 1‖ ≤ |θ|` for all `θ : ℝ`. -/
theorem norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * Complex.I)
  have hderiv (t : ℝ) : HasDerivAt f (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := t)).mul_const Complex.I
    simpa [f] using h1.cexp
  have hbd : ∀ t ∈ Set.univ, ‖deriv f t‖ ≤ (1 : ℝ) := fun t _ ↦ by
    rw [(hderiv t).deriv, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ (hderiv t).differentiableAt)
    hbd convex_univ (Set.mem_univ 0) (Set.mem_univ θ)
  simpa [f, Real.norm_eq_abs] using hmv

private lemma mem_ball_exp_ofReal_mul_I {θ : ℝ} (hθ : |θ| < Real.pi / 3) :
    Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball (1 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_eq_norm]
  have hcos_lt : (1 / 2 : ℝ) < Real.cos θ := by
    rw [← Real.cos_pi_div_three, ← Real.cos_abs θ]
    exact Real.strictAntiOn_cos ⟨abs_nonneg θ, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 < 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
      Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
    have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    nlinarith
  nlinarith [norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1)]

/-- On the open arc `|θ| < π / 3`, the Banach-algebra logarithm `NormedSpace.log` inverts
`θ ↦ Complex.exp (θ * I)`: `NormedSpace.log (Complex.exp (θ * I)) = θ * I`. -/
theorem normedSpaceLog_exp_ofReal_mul_I {θ : ℝ} (hθ : |θ| < Real.pi / 3) :
    NormedSpace.log (Complex.exp ((θ : ℂ) * Complex.I)) = (θ : ℂ) * Complex.I := by
  let s : Set ℝ := Set.Ioo (-(Real.pi / 3)) (Real.pi / 3)
  have hana_lhs : AnalyticOnNhd ℝ
      (fun t : ℝ ↦ NormedSpace.log (Complex.exp ((t : ℂ) * Complex.I))) s := by
    intro t ht
    have hlin : AnalyticAt ℝ (fun u : ℝ ↦ (u : ℂ) * Complex.I) t :=
      (Complex.ofRealCLM.analyticAt t).mul analyticAt_const
    have hexp : AnalyticAt ℝ (Complex.exp : ℂ → ℂ) ((t : ℂ) * Complex.I) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.exp_analytic _
    have ht' : Complex.exp ((t : ℂ) * Complex.I) ∈ Metric.eball (1 : ℂ) 1 := by
      simpa only [Metric.mem_eball, edist_dist] using
        ENNReal.ofReal_lt_one.mpr (mem_ball_exp_ofReal_mul_I (abs_lt.mpr ht))
    have hlog : AnalyticAt ℝ (NormedSpace.log : ℂ → ℂ) (Complex.exp ((t : ℂ) * Complex.I)) :=
      (NormedSpace.log_hasFPowerSeriesOnBall ℝ ℂ).analyticAt_of_mem ht'
    exact AnalyticAt.comp hlog (AnalyticAt.comp hexp hlin)
  have hana_rhs : AnalyticOnNhd ℝ (fun t : ℝ ↦ (t : ℂ) * Complex.I) s := fun t _ ↦
    (Complex.ofRealCLM.analyticAt t).mul analyticAt_const
  have hev : (fun t : ℝ ↦ NormedSpace.log (Complex.exp ((t : ℂ) * Complex.I))) =ᶠ[nhds (0 : ℝ)]
      fun t : ℝ ↦ (t : ℂ) * Complex.I := by
    have htend : Filter.Tendsto (fun t : ℝ ↦ (t : ℂ) * Complex.I)
        (nhds (0 : ℝ)) (nhds (0 : ℂ)) := by
      have hc : Continuous (fun t : ℝ ↦ (t : ℂ) * Complex.I) :=
        Complex.continuous_ofReal.mul continuous_const
      simpa using hc.tendsto 0
    have h_ev := htend.eventually (NormedSpace.eventually_log_exp ℂ)
    exact h_ev.mono fun t ht ↦ by simpa only [Complex.exp_eq_exp_ℂ] using ht
  have h0 : (0 : ℝ) ∈ s := ⟨by linarith [Real.pi_pos], by positivity⟩
  exact hana_lhs.eqOn_of_preconnected_of_eventuallyEq hana_rhs
    (convex_Ioo _ _).isPreconnected h0 hev (abs_lt.mp hθ)

end Complex

namespace Matrix

section BallInversionAndLogDet

open scoped Matrix.Norms.L2Operator

/-- Every matrix `M : Matrix n n 𝕜` within unit `L2Operator` distance of `1` (`‖M - 1‖ < 1`)
is invertible. -/
theorem isUnit_of_l2_opNorm_sub_one_lt_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {M : Matrix n n 𝕜} (hM : ‖M - 1‖ < 1) : IsUnit M := by
  have h1M : ‖1 - M‖ < 1 := by rwa [norm_sub_rev]
  have hu := (Units.oneSub (1 - M) h1M).isUnit
  rwa [Units.val_oneSub, sub_sub_cancel] at hu

/-- Explicit Neumann-series inverse norm bound: if `‖1 - M‖ ≤ r < 1` in `Matrix.Norms.L2Operator`,
then `‖M⁻¹‖ ≤ (1 - r)⁻¹`. -/
theorem l2_opNorm_inv_le_of_l2_opNorm_sub_one_lt {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {M : Matrix n n 𝕜} {r : ℝ} (hMr : ‖1 - M‖ ≤ r) (hr : r < 1) :
    ‖M⁻¹‖ ≤ (1 - r)⁻¹ := by
  have h1M : ‖1 - M‖ < 1 := hMr.trans_lt hr
  have hunit : IsUnit M := isUnit_of_l2_opNorm_sub_one_lt_one (by rwa [norm_sub_rev])
  have hmul : M * M⁻¹ = 1 := mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hunit)
  have hid : M⁻¹ = 1 + (1 - M) * M⁻¹ := by
    calc
      M⁻¹ = M⁻¹ + (1 - M * M⁻¹) := by rw [hmul, sub_self, add_zero]
      _ = 1 + (1 - M) * M⁻¹ := by rw [sub_mul, one_mul]; abel
  have htri : ‖M⁻¹‖ ≤ 1 + r * ‖M⁻¹‖ :=
    calc
      ‖M⁻¹‖ = ‖1 + (1 - M) * M⁻¹‖ := congrArg norm hid
      _ ≤ ‖(1 : Matrix n n 𝕜)‖ + ‖(1 - M) * M⁻¹‖ := norm_add_le _ _
      _ ≤ 1 + ‖1 - M‖ * ‖M⁻¹‖ := add_le_add l2_opNorm_one_le (l2_opNorm_mul _ _)
      _ ≤ 1 + r * ‖M⁻¹‖ := add_le_add_right (mul_le_mul_of_nonneg_right hMr (norm_nonneg _)) _
  have h1r : 0 < 1 - r := sub_pos.mpr hr
  rw [inv_eq_one_div (1 - r), le_div_iff₀ h1r]
  linarith

/-- Banach perturbation stability in `L2Operator` norm: if `IsUnit A` and `‖B - A‖ < ‖A⁻¹‖⁻¹`,
then `IsUnit B` and `‖B⁻¹‖ ≤ ‖A⁻¹‖ / (1 - ‖A⁻¹‖ * ‖B - A‖)`. -/
theorem isUnit_and_l2_opNorm_inv_le_of_sub_lt {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : IsUnit A) (hBA : ‖B - A‖ < ‖A⁻¹‖⁻¹) :
    IsUnit B ∧ ‖B⁻¹‖ ≤ ‖A⁻¹‖ / (1 - ‖A⁻¹‖ * ‖B - A‖) := by
  have hinv_pos : 0 < ‖A⁻¹‖ := inv_pos.mp ((norm_nonneg _).trans_lt hBA)
  have hprod : ‖A⁻¹‖ * ‖B - A‖ < 1 :=
    (mul_lt_mul_of_pos_left hBA hinv_pos).trans_eq (mul_inv_cancel₀ hinv_pos.ne')
  let M : Matrix n n 𝕜 := A⁻¹ * B
  have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have h1M : 1 - M = A⁻¹ * (A - B) := by
    rw [mul_sub, nonsing_inv_mul A hdetA]
  have hnorm1M : ‖1 - M‖ ≤ ‖A⁻¹‖ * ‖B - A‖ := by
    rw [h1M, ← norm_neg (B - A), neg_sub]
    exact l2_opNorm_mul A⁻¹ (A - B)
  have hM_unit : IsUnit M :=
    isUnit_of_l2_opNorm_sub_one_lt_one (by rw [norm_sub_rev]; exact hnorm1M.trans_lt hprod)
  have hB_eq : A * M = B := by rw [← Matrix.mul_assoc, mul_nonsing_inv A hdetA, Matrix.one_mul]
  have hB_unit : IsUnit B := hB_eq ▸ hA.mul hM_unit
  have hM_inv : ‖M⁻¹‖ ≤ (1 - ‖A⁻¹‖ * ‖B - A‖)⁻¹ :=
    l2_opNorm_inv_le_of_l2_opNorm_sub_one_lt hnorm1M hprod
  have hB_inv : B⁻¹ = M⁻¹ * A⁻¹ := by rw [← hB_eq, Matrix.mul_inv_rev]
  refine ⟨hB_unit, ?_⟩
  calc
    ‖B⁻¹‖ = ‖M⁻¹ * A⁻¹‖ := congrArg norm hB_inv
    _ ≤ ‖M⁻¹‖ * ‖A⁻¹‖ := l2_opNorm_mul M⁻¹ A⁻¹
    _ ≤ (1 - ‖A⁻¹‖ * ‖B - A‖)⁻¹ * ‖A⁻¹‖ := mul_le_mul_of_nonneg_right hM_inv hinv_pos.le
    _ = ‖A⁻¹‖ / (1 - ‖A⁻¹‖ * ‖B - A‖) := by rw [div_eq_inv_mul]

/-- For a complex square matrix `M : Matrix n n ℂ` with `‖M - 1‖ < 1` in `Matrix.Norms.L2Operator`,
`M.det = Complex.exp (NormedSpace.log M).trace`. -/
theorem det_eq_exp_trace_log_of_l2_opNorm_sub_one_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : ‖M - 1‖ < 1) :
    M.det = Complex.exp (NormedSpace.log M).trace := by
  let +nondep : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  have hexp : NormedSpace.exp (NormedSpace.log M) = M :=
    NormedSpace.exp_log_of_norm_sub_one_lt_one hM
  calc
    M.det = (NormedSpace.exp (NormedSpace.log M)).det := by rw [hexp]
    _ = NormedSpace.exp (NormedSpace.log M).trace := Matrix.det_exp _
    _ = Complex.exp (NormedSpace.log M).trace := by rw [Complex.exp_eq_exp_ℂ]

/-- Trace of the matrix logarithm of a unimodular scalar multiple `exp (θ * I) • 1` on
`|θ| < π / 3`. -/
theorem trace_log_exp_ofReal_mul_I_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {θ : ℝ} (hθ : |θ| < Real.pi / 3) :
    (NormedSpace.log (Complex.exp ((θ : ℂ) * Complex.I) • (1 : Matrix n n ℂ))).trace =
      (Fintype.card n : ℂ) * ((θ : ℂ) * Complex.I) := by
  have hz : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ < 1 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using Complex.mem_ball_exp_ofReal_mul_I hθ
  rw [NormedSpace.log_smul_one_eq_smul_one hz, Complex.normedSpaceLog_exp_ofReal_mul_I hθ,
    trace_smul, trace_one, smul_eq_mul, mul_comm]

end BallInversionAndLogDet

/-! ### 4. Nontrivial `Fin 2` Witnesses -/

section FinTwoWitnesses

open scoped Matrix.Norms.Frobenius

/-- On `Fin 2`, the identity matrix strictly separates the Euclidean operator norm (`1`) from
the Frobenius norm (`√2`). -/
theorem l2_opNorm_lt_frobenius_norm_one_fin_two :
    @Norm.norm (Matrix (Fin 2) (Fin 2) ℂ) instL2OpNormedAddCommGroup.toNorm 1 <
      ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ := by
  have hop : @Norm.norm (Matrix (Fin 2) (Fin 2) ℂ) instL2OpNormedAddCommGroup.toNorm 1 = 1 :=
    l2_opNorm_one
  rw [hop, frobenius_norm_one, Fintype.card_fin, ← Real.sqrt_one,
    Real.sqrt_lt_sqrt_iff (by norm_num)]
  norm_num

end FinTwoWitnesses

section FinTwoLogDetWitness

open scoped Matrix.Norms.L2Operator

/-- Concrete non-diagonal unipotent witness `M = 1 + (1 / 2) • E₀₁` in `Metric.ball 1 1`
satisfying `M.det = Complex.exp (NormedSpace.log M).trace`. -/
theorem det_eq_exp_trace_log_witness_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 0 ∧ j = 1 then (1 / 2 : ℂ) else 0
    ‖M - 1‖ < 1 ∧ M.det = Complex.exp (NormedSpace.log M).trace := by
  intro M
  have hM_sub : M - 1 = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 1 then (1 / 2 : ℂ) else 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  have hM_le : ‖M - 1‖ ≤ (1 / 2 : ℝ) := by
    rw [← l2_opNorm_toEuclideanCLM]
    refine (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M - 1)).opNorm_le_bound (by norm_num) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, ofLp_toEuclideanCLM, hM_sub, mulVec, dotProduct, Matrix.of_apply]
    norm_num
    have hx1 : ‖x 1‖ ^ 2 ≤ ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
    nlinarith
  have hM_op : ‖M - 1‖ < 1 := hM_le.trans_lt (by norm_num)
  exact ⟨hM_op, det_eq_exp_trace_log_of_l2_opNorm_sub_one_lt_one hM_op⟩

end FinTwoLogDetWitness

end Matrix
