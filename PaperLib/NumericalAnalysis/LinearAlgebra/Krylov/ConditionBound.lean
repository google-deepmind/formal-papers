module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Euclidean Conjugate Gradient Convergence and Normal-Equations Conditioning

For Hermitian positive definite matrices $A > 0$ over `[RCLike 𝕜]` (`ℝ` and `ℂ`), this module
bridges the $A$-energy convergence theory of `Matrix.cgIterate` to Euclidean $\ell^2$ relative
error bounds and logarithmic iteration complexity (Greenbaum), and develops full-column-rank
normal-equations conditioning and pseudoinverse operator-norm formulas for rectangular matrices
$L \in M_{m \times n}(\mathbb{K})$:

1. **Rational-to-exponential contraction inequality**:
   `Real.sub_one_div_add_one_le_exp_neg_two_div` and
   `Real.sub_one_div_add_one_pow_le_exp` establishing $((x - 1)/(x + 1))^i \le \exp(-2i/x)$ for
   all $x \ge 1$ and $i \in \mathbb{N}$.
2. **Energy-norm to Euclidean-norm equivalence and spectral condition number**:
   two-sided quadratic and linear norm equivalences between `A.energyNorm` and `‖·‖` via
   `hA.isHermitian.minEigenvalue` and `hA.isHermitian.maxEigenvalue`, Rayleigh-quotient
   eigenvalue bounds over `[RCLike 𝕜]`, `A.l2CondNumber = λ_max(A) / λ_min(A)`,
   `1 ≤ A.l2CondNumber`, and the ratio comparison
   `‖v‖ / (√κ₂(A) * ‖w‖) ≤ ‖v‖_A / ‖w‖_A`.
3. **Euclidean relative error chain and iteration complexity for Conjugate Gradients**:
   the four-term Greenbaum relative-error chain for general initial guess `x₀` and zero start
   `x₀ = 0`, together with the explicit logarithmic iteration complexity bound
   `(√κ₂(A) / 2) * log(2 √κ₂(A) / ε) ≤ i → ‖xᵢ - x_*‖ / ‖x_*‖ ≤ ε`.
4. **Normal-equations positive definiteness, pseudoinverse norm, and Gram conditioning**:
   equivalence of `(Lᴴ * L).PosDef` with injectivity of `L.toEuclideanLin` and full column rank
   `L.rank = Fintype.card n`, unique closed-form least-squares characterization, the exact
   Euclidean operator-norm identity `‖(Lᴴ * L)⁻¹ * Lᴴ‖ = (√λ_min(Lᴴ * L))⁻¹`, and spectral
   condition-number bounds for `Lᴴ * L` including the `κ₂ ≤ 3` and `κ₂ = 1` specializations.
5. **Sharpness and non-vacuity witnesses**: concrete `[Nontrivial]` `Fin 2` witnesses verifying
   exact attainment on `A = diagonal ![4, 1]`, exact `κ₂(Lᴴ * L) = 3` on a full-column-rank
   rectangular `4 × 2` matrix, and rank-deficient failure of positive definiteness.

## Main declarations

- `Real.sub_one_div_add_one_le_exp_neg_two_div`, `Real.sub_one_div_add_one_pow_le_exp`.
- `Matrix.IsHermitian.le_minEigenvalue_of_forall_le_re_inner`,
  `Matrix.IsHermitian.maxEigenvalue_le_of_forall_re_inner_le`.
- `Matrix.PosDef.minEigenvalue_mul_norm_sq_le_energyNorm_sq`,
  `Matrix.PosDef.energyNorm_sq_le_maxEigenvalue_mul_norm_sq`,
  `Matrix.PosDef.sqrt_minEigenvalue_mul_norm_le_energyNorm`,
  `Matrix.PosDef.energyNorm_le_sqrt_maxEigenvalue_mul_norm`,
  `Matrix.PosDef.l2CondNumber_eq_div_eigenvalues`, `Matrix.PosDef.one_le_l2CondNumber`,
  `Matrix.PosDef.l2CondNumber_le_of_bounds`,
  `Matrix.PosDef.div_sqrt_l2CondNumber_mul_norm_le_div_energyNorm`,
  `Matrix.PosDef.energyNorm_div_eq_sqrt_re_inner_div`.
- `Matrix.cgIterate_l2_rel_error_chain`, `Matrix.cgIterate_zero_l2_rel_error_chain`,
  `Matrix.cgIterate_zero_l2_rel_error_le_exp`, `Matrix.cgIterate_zero_l2_rel_error_le_of_log`.
- `Matrix.posDef_conjTranspose_mul_self_iff_injective`,
  `Matrix.posDef_conjTranspose_mul_self_iff_rank_eq`,
  `Matrix.isLeastSquaresSol_iff_eq_inv_conjTranspose_mul_self`,
  `Matrix.l2_opNorm_inv_conjTranspose_mul_self_mul_conjTranspose_sq`,
  `Matrix.l2_opNorm_inv_conjTranspose_mul_self_mul_conjTranspose`,
  `Matrix.l2CondNumber_conjTranspose_mul_self_le`,
  `Matrix.l2CondNumber_conjTranspose_mul_self_le_three`,
  `Matrix.l2CondNumber_conjTranspose_mul_self_eq_one_of_eq_smul_one`.
- `Matrix.exists_energyNorm_equiv_and_cg_l2_sharp_fin_two`,
  `Matrix.exists_fullRank_gram_cond_three_fin_two`,
  `Matrix.exists_rank_deficient_not_posDef_gram_fin_two`.

## References

* Felix Bartel, Alexander D. Gilbert, Frances Y. Kuo, Ian H. Sloan, *Minimal Subsampled Rank-1
  Lattices for Multivariate Approximation with Optimal Convergence Rate*, arXiv:2506.07729
  (2026) (source licensed under CC BY 4.0).
-/

public section

/-! ### Elementary rational-to-exponential contraction inequality -/

namespace Real

/-- Elementary contraction inequality `(x - 1) / (x + 1) ≤ Real.exp (-2 / x)` for `1 ≤ x`. -/
theorem sub_one_div_add_one_le_exp_neg_two_div {x : ℝ} (hx : 1 ≤ x) :
    (x - 1) / (x + 1) ≤ Real.exp (-2 / x) := by
  rcases hx.eq_or_lt with rfl | hx_gt
  · simp only [sub_self, zero_div]
    exact (Real.exp_pos _).le
  · have hx_pos : 0 < x := zero_lt_one.trans hx_gt
    set u : ℝ := x⁻¹
    have hu_pos : 0 < u := inv_pos.mpr hx_pos
    have hu_lt : u < 1 := inv_lt_one_of_one_lt₀ hx_gt
    let h : ℝ → ℝ := fun t ↦ Real.log (1 - t) - Real.log (1 + t) + 2 * t
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u,
        HasDerivAt h (-1 / (1 - t) - 1 / (1 + t) + 2) t := fun t ht ↦ by
      have h1 : 1 - t ≠ 0 := by linarith [ht.2, hu_lt]
      have h2 : 1 + t ≠ 0 := by linarith [ht.1]
      have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-1 / (1 - t)) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1
      have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log h2
      have hd3 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      exact (hd1.sub hd2).add hd3
    have hanti : AntitoneOn h (Set.Icc 0 u) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 u)
        (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          have ht' : t ∈ Set.Icc 0 u := interior_subset ht
          rw [(hderiv t ht').deriv]
          have h1 : 0 < 1 - t := by linarith [ht'.2, hu_lt]
          have h2 : 0 < 1 + t := by linarith [ht'.1]
          have heq : -1 / (1 - t) - 1 / (1 + t) + 2 = -2 * t ^ 2 / ((1 - t) * (1 + t)) := by
            field_simp [h1.ne', h2.ne']
            ring
          rw [heq]
          exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg t]) (mul_pos h1 h2).le
    have hhu : h u ≤ h 0 := hanti ⟨le_rfl, hu_pos.le⟩ ⟨hu_pos.le, le_rfl⟩ hu_pos.le
    have hh0 : h 0 = 0 := by simp [h]
    rw [hh0] at hhu
    have h1u : 0 < 1 - u := sub_pos.mpr hu_lt
    have h2u : 0 < 1 + u := by linarith
    have hlog_le : Real.log ((1 - u) / (1 + u)) ≤ -2 * u := by
      rw [Real.log_div h1u.ne' h2u.ne']
      linarith [show Real.log (1 - u) - Real.log (1 + u) + 2 * u ≤ 0 from hhu]
    have hexp_u : (1 - u) / (1 + u) ≤ Real.exp (-2 * u) := by
      calc
        (1 - u) / (1 + u) = Real.exp (Real.log ((1 - u) / (1 + u))) :=
          (Real.exp_log (div_pos h1u h2u)).symm
        _ ≤ Real.exp (-2 * u) := Real.exp_le_exp.mpr hlog_le
    have hrat : (x - 1) / (x + 1) = (1 - u) / (1 + u) := by
      have hx_ne : x ≠ 0 := hx_pos.ne'
      have hx1 : x + 1 ≠ 0 := by linarith
      simp only [u]
      field_simp [hx_ne, hx1]
    have harg : -2 / x = -2 * u := by simp [u, div_eq_mul_inv]
    rwa [hrat, harg]

/-- Iterated rational-to-exponential contraction inequality
`((x - 1) / (x + 1)) ^ i ≤ Real.exp (-(2 * i) / x)` for `1 ≤ x` and `i : ℕ`. -/
theorem sub_one_div_add_one_pow_le_exp {x : ℝ} (hx : 1 ≤ x) (i : ℕ) :
    ((x - 1) / (x + 1)) ^ i ≤ Real.exp (-(2 * (i : ℝ)) / x) := by
  have hnn : 0 ≤ (x - 1) / (x + 1) := div_nonneg (by linarith) (by linarith)
  calc
    ((x - 1) / (x + 1)) ^ i ≤ Real.exp (-2 / x) ^ i :=
      pow_le_pow_left₀ hnn (sub_one_div_add_one_le_exp_neg_two_div hx) i
    _ = Real.exp ((i : ℝ) * (-2 / x)) := (exp_natCast_mul i (-2 / x)).symm
    _ = Real.exp (-(2 * (i : ℝ)) / x) := by congr 1; ring

end Real

/-! ### Energy-norm to Euclidean-norm equivalence and spectral condition number -/

namespace Matrix

open scoped Matrix InnerProductSpace ComplexOrder

section EnergyNormEquivalence

variable {I 𝕜 : Type*} [RCLike 𝕜] [Fintype I] [DecidableEq I] [Nonempty I]

/-- Rayleigh-quotient lower bound for `IsHermitian.minEigenvalue` over `[RCLike 𝕜]`: if
`a * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜` for all `x`, then `a ≤ hA.minEigenvalue`. -/
theorem IsHermitian.le_minEigenvalue_of_forall_le_re_inner {A : Matrix I I 𝕜} (hA : A.IsHermitian)
    {a : ℝ} (h : ∀ x : EuclideanSpace 𝕜 I, a * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜) :
    a ≤ hA.minEigenvalue := by
  obtain ⟨i, hi⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
  let v : EuclideanSpace 𝕜 I := hA.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.norm_eq_one i
  have hv_eig : A.toEuclideanLin v = (hA.eigenvalues i : 𝕜) • v := by
    apply WithLp.ofLp_injective 2
    simpa only [toLpLin_apply, WithLp.ofLp_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜), v] using
      hA.mulVec_eigenvectorBasis i
  have hre : RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜 = hA.minEigenvalue := by
    rw [hv_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm, RCLike.ofReal_one,
      one_pow, mul_one, RCLike.ofReal_re, hi]
  simpa only [hv_norm, one_pow, mul_one, hre] using h v

/-- Rayleigh-quotient upper bound for `IsHermitian.maxEigenvalue` over `[RCLike 𝕜]`: if
`RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 ≤ b * ‖x‖ ^ 2` for all `x`, then `hA.maxEigenvalue ≤ b`. -/
theorem IsHermitian.maxEigenvalue_le_of_forall_re_inner_le {A : Matrix I I 𝕜} (hA : A.IsHermitian)
    {b : ℝ} (h : ∀ x : EuclideanSpace 𝕜 I, RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 ≤ b * ‖x‖ ^ 2) :
    hA.maxEigenvalue ≤ b := by
  have hneg : -b ≤ hA.neg.minEigenvalue :=
    hA.neg.le_minEigenvalue_of_forall_le_re_inner fun x ↦ by
      rw [map_neg, LinearMap.neg_apply, inner_neg_right, map_neg]
      linarith [h x]
  rw [hA.minEigenvalue_neg] at hneg
  linarith

private lemma PosDef.re_inner_nonneg {A : Matrix I I 𝕜} (hA : A.PosDef)
    (v : EuclideanSpace 𝕜 I) : 0 ≤ RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜 :=
  (mul_nonneg hA.minEigenvalue_pos.le (sq_nonneg ‖v‖)).trans
    (hA.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner v)

/-- Squared lower equivalence between the `A`-energy norm and the Euclidean norm:
`λ_min(A) * ‖v‖ ^ 2 ≤ A.energyNorm v ^ 2`. -/
theorem PosDef.minEigenvalue_mul_norm_sq_le_energyNorm_sq {A : Matrix I I 𝕜} (hA : A.PosDef)
    (v : EuclideanSpace 𝕜 I) :
    hA.isHermitian.minEigenvalue * ‖v‖ ^ 2 ≤ A.energyNorm v ^ 2 := by
  rw [A.energyNorm_def, Real.sq_sqrt (hA.re_inner_nonneg v)]
  exact hA.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner v

/-- Squared upper equivalence between the `A`-energy norm and the Euclidean norm:
`A.energyNorm v ^ 2 ≤ λ_max(A) * ‖v‖ ^ 2`. -/
theorem PosDef.energyNorm_sq_le_maxEigenvalue_mul_norm_sq {A : Matrix I I 𝕜} (hA : A.PosDef)
    (v : EuclideanSpace 𝕜 I) :
    A.energyNorm v ^ 2 ≤ hA.isHermitian.maxEigenvalue * ‖v‖ ^ 2 := by
  rw [A.energyNorm_def, Real.sq_sqrt (hA.re_inner_nonneg v)]
  exact hA.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq v

/-- Lower equivalence between the `A`-energy norm and the Euclidean norm:
`√(λ_min(A)) * ‖v‖ ≤ A.energyNorm v`. -/
theorem PosDef.sqrt_minEigenvalue_mul_norm_le_energyNorm {A : Matrix I I 𝕜} (hA : A.PosDef)
    (v : EuclideanSpace 𝕜 I) :
    Real.sqrt hA.isHermitian.minEigenvalue * ‖v‖ ≤ A.energyNorm v := by
  refine (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (A.energyNorm_nonneg v)).mp ?_
  rw [mul_pow, Real.sq_sqrt hA.minEigenvalue_pos.le]
  exact hA.minEigenvalue_mul_norm_sq_le_energyNorm_sq v

/-- Upper equivalence between the `A`-energy norm and the Euclidean norm:
`A.energyNorm v ≤ √(λ_max(A)) * ‖v‖`. -/
theorem PosDef.energyNorm_le_sqrt_maxEigenvalue_mul_norm {A : Matrix I I 𝕜} (hA : A.PosDef)
    (v : EuclideanSpace 𝕜 I) :
    A.energyNorm v ≤ Real.sqrt hA.isHermitian.maxEigenvalue * ‖v‖ := by
  have hmax_nn : 0 ≤ hA.isHermitian.maxEigenvalue :=
    hA.minEigenvalue_pos.le.trans hA.isHermitian.minEigenvalue_le_maxEigenvalue
  refine (sq_le_sq₀ (A.energyNorm_nonneg v) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt hmax_nn]
  exact hA.energyNorm_sq_le_maxEigenvalue_mul_norm_sq v

/-- Spectral condition number of a positive definite matrix in terms of extreme eigenvalues:
`A.l2CondNumber = λ_max(A) / λ_min(A)`. -/
theorem PosDef.l2CondNumber_eq_div_eigenvalues {A : Matrix I I 𝕜} (hA : A.PosDef) :
    A.l2CondNumber = hA.isHermitian.maxEigenvalue / hA.isHermitian.minEigenvalue := by
  open scoped Matrix.Norms.L2Operator in
  rw [A.l2CondNumber_def, hA.l2_opNorm_mul_l2_opNorm_inv]

/-- Every positive definite matrix on a nonempty index type satisfies `1 ≤ A.l2CondNumber`. -/
theorem PosDef.one_le_l2CondNumber {A : Matrix I I 𝕜} (hA : A.PosDef) :
    1 ≤ A.l2CondNumber :=
  Matrix.one_le_l2CondNumber hA.isUnit

/-- Spectral condition-number upper bound from two-sided eigenvalue bounds on `A.PosDef`. -/
theorem PosDef.l2CondNumber_le_of_bounds {A : Matrix I I 𝕜} (hA : A.PosDef) {a b : ℝ}
    (ha : 0 < a) (hmin : a ≤ hA.isHermitian.minEigenvalue)
    (hmax : hA.isHermitian.maxEigenvalue ≤ b) :
    A.l2CondNumber ≤ b / a := by
  have hmax_nn : 0 ≤ hA.isHermitian.maxEigenvalue :=
    hA.minEigenvalue_pos.le.trans hA.isHermitian.minEigenvalue_le_maxEigenvalue
  rw [hA.l2CondNumber_eq_div_eigenvalues]
  exact (div_le_div_of_nonneg_right hmax hA.minEigenvalue_pos.le).trans
    (div_le_div_of_nonneg_left (hmax_nn.trans hmax) ha hmin)

/-- Ratio comparison converting Euclidean relative error to energy-norm relative error:
for `w ≠ 0`, `‖v‖ / (√κ₂(A) * ‖w‖) ≤ A.energyNorm v / A.energyNorm w`. -/
theorem PosDef.div_sqrt_l2CondNumber_mul_norm_le_div_energyNorm {A : Matrix I I 𝕜} (hA : A.PosDef)
    (v : EuclideanSpace 𝕜 I) {w : EuclideanSpace 𝕜 I} (hw : w ≠ 0) :
    ‖v‖ / (Real.sqrt A.l2CondNumber * ‖w‖) ≤ A.energyNorm v / A.energyNorm w := by
  have hmin_pos : 0 < hA.isHermitian.minEigenvalue := hA.minEigenvalue_pos
  have hmax_pos : 0 < hA.isHermitian.maxEigenvalue :=
    hmin_pos.trans_le hA.isHermitian.minEigenvalue_le_maxEigenvalue
  have hsmin_pos : 0 < Real.sqrt hA.isHermitian.minEigenvalue := Real.sqrt_pos.mpr hmin_pos
  have hsmax_pos : 0 < Real.sqrt hA.isHermitian.maxEigenvalue := Real.sqrt_pos.mpr hmax_pos
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hw_epos : 0 < A.energyNorm w :=
    lt_of_le_of_ne (A.energyNorm_nonneg w) (Ne.symm (mt (energyNorm_eq_zero_iff hA).mp hw))
  have hsqrt_cond : Real.sqrt A.l2CondNumber =
      Real.sqrt hA.isHermitian.maxEigenvalue / Real.sqrt hA.isHermitian.minEigenvalue := by
    rw [hA.l2CondNumber_eq_div_eigenvalues, Real.sqrt_div hmax_pos.le]
  calc
    ‖v‖ / (Real.sqrt A.l2CondNumber * ‖w‖)
        = (Real.sqrt hA.isHermitian.minEigenvalue * ‖v‖) /
            (Real.sqrt hA.isHermitian.maxEigenvalue * ‖w‖) := by
          rw [hsqrt_cond]
          field_simp [hsmin_pos.ne', hsmax_pos.ne', hw_pos.ne']
    _ ≤ A.energyNorm v / (Real.sqrt hA.isHermitian.maxEigenvalue * ‖w‖) :=
          div_le_div_of_nonneg_right (hA.sqrt_minEigenvalue_mul_norm_le_energyNorm v)
            (mul_pos hsmax_pos hw_pos).le
    _ ≤ A.energyNorm v / A.energyNorm w :=
          div_le_div_of_nonneg_left (A.energyNorm_nonneg v) hw_epos
            (hA.energyNorm_le_sqrt_maxEigenvalue_mul_norm w)

/-- Quotient of energy norms written as a single square root of the ratio of quadratic forms. -/
theorem PosDef.energyNorm_div_eq_sqrt_re_inner_div {A : Matrix I I 𝕜} (hA : A.PosDef)
    (v w : EuclideanSpace 𝕜 I) :
    A.energyNorm v / A.energyNorm w =
      Real.sqrt (RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜 / RCLike.re ⟪w, A.toEuclideanLin w⟫_𝕜) := by
  rw [A.energyNorm_def, A.energyNorm_def, Real.sqrt_div (hA.re_inner_nonneg v)]

end EnergyNormEquivalence

/-! ### Greenbaum Euclidean relative-error chain and logarithmic CG iteration bound -/

section ConjugateGradientL2

variable {I 𝕜 : Type*} [RCLike 𝕜] [Fintype I] [DecidableEq I] [Nonempty I]

/-- **Greenbaum four-term Conjugate Gradient relative-error chain** for an arbitrary initial guess
`x₀ ≠ A⁻¹ b`: converts the Chebyshev $A$-energy bound into a Euclidean relative-error bound and
an exponential decay rate in `i / √κ₂(A)`. -/
theorem cgIterate_l2_rel_error_chain {A : Matrix I I 𝕜} (hA : A.PosDef)
    (b x₀ : EuclideanSpace 𝕜 I) (hx₀ : x₀ ≠ A⁻¹.toEuclideanLin b) (i : ℕ) :
    let x_star := A⁻¹.toEuclideanLin b
    let e₀ := x₀ - x_star
    let eᵢ := A.cgIterate b x₀ i - x_star
    ‖eᵢ‖ / (Real.sqrt A.l2CondNumber * ‖e₀‖) ≤ A.energyNorm eᵢ / A.energyNorm e₀ ∧
      A.energyNorm eᵢ / A.energyNorm e₀ ≤
        2 * ((Real.sqrt A.l2CondNumber - 1) / (Real.sqrt A.l2CondNumber + 1)) ^ i ∧
      2 * ((Real.sqrt A.l2CondNumber - 1) / (Real.sqrt A.l2CondNumber + 1)) ^ i ≤
        2 * Real.exp (-(2 * (i : ℝ)) / Real.sqrt A.l2CondNumber) := by
  intro x_star e₀ eᵢ
  have he₀ : e₀ ≠ 0 := sub_ne_zero.mpr hx₀
  have he₀_epos : 0 < A.energyNorm e₀ :=
    lt_of_le_of_ne (A.energyNorm_nonneg e₀) (Ne.symm (mt (energyNorm_eq_zero_iff hA).mp he₀))
  have hsqrt_ge : 1 ≤ Real.sqrt A.l2CondNumber := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hA.one_le_l2CondNumber
  refine ⟨hA.div_sqrt_l2CondNumber_mul_norm_le_div_energyNorm eᵢ he₀, ?_, ?_⟩
  · exact (div_le_iff₀ he₀_epos).mpr (energyNorm_cgIterate_sub_le_l2CondNumber hA b x₀ i)
  · exact mul_le_mul_of_nonneg_left (Real.sub_one_div_add_one_pow_le_exp hsqrt_ge i) zero_le_two

/-- **Greenbaum four-term Conjugate Gradient relative-error chain from zero start (`x₀ = 0`)**:
for `x_* = A⁻¹ b ≠ 0`, bounds `‖xᵢ - x_*‖ / (√κ₂(A) * ‖x_*‖)` through the energy-norm ratio,
the Chebyshev rate, and `2 * exp (-2i / √κ₂(A))`. -/
theorem cgIterate_zero_l2_rel_error_chain {A : Matrix I I 𝕜} (hA : A.PosDef)
    (b : EuclideanSpace 𝕜 I) (hx : A⁻¹.toEuclideanLin b ≠ 0) (i : ℕ) :
    let x_star := A⁻¹.toEuclideanLin b
    let eᵢ := A.cgIterate b 0 i - x_star
    ‖eᵢ‖ / (Real.sqrt A.l2CondNumber * ‖x_star‖) ≤ A.energyNorm eᵢ / A.energyNorm x_star ∧
      A.energyNorm eᵢ / A.energyNorm x_star ≤
        2 * ((Real.sqrt A.l2CondNumber - 1) / (Real.sqrt A.l2CondNumber + 1)) ^ i ∧
      2 * ((Real.sqrt A.l2CondNumber - 1) / (Real.sqrt A.l2CondNumber + 1)) ^ i ≤
        2 * Real.exp (-(2 * (i : ℝ)) / Real.sqrt A.l2CondNumber) := by
  have hchain := cgIterate_l2_rel_error_chain hA b 0 hx.symm i
  simpa only [zero_sub, norm_neg, energyNorm_neg] using hchain

/-- Direct Euclidean relative-error exponential bound for zero-start Conjugate Gradients:
`‖A.cgIterate b 0 i - x_*‖ / ‖x_*‖ ≤ 2 * √κ₂(A) * exp (-2i / √κ₂(A))`. -/
theorem cgIterate_zero_l2_rel_error_le_exp {A : Matrix I I 𝕜} (hA : A.PosDef)
    (b : EuclideanSpace 𝕜 I) (hx : A⁻¹.toEuclideanLin b ≠ 0) (i : ℕ) :
    let x_star := A⁻¹.toEuclideanLin b
    ‖A.cgIterate b 0 i - x_star‖ / ‖x_star‖ ≤
      2 * Real.sqrt A.l2CondNumber * Real.exp (-(2 * (i : ℝ)) / Real.sqrt A.l2CondNumber) := by
  intro x_star
  obtain ⟨h1, h2, h3⟩ := cgIterate_zero_l2_rel_error_chain hA b hx i
  have hchain := h1.trans (h2.trans h3)
  have hs_pos : 0 < Real.sqrt A.l2CondNumber :=
    Real.sqrt_pos.mpr (zero_lt_one.trans_le hA.one_le_l2CondNumber)
  have hx_pos : 0 < ‖x_star‖ := norm_pos_iff.mpr hx
  have hmul := mul_le_mul_of_nonneg_left hchain hs_pos.le
  calc
    ‖A.cgIterate b 0 i - x_star‖ / ‖x_star‖
        = Real.sqrt A.l2CondNumber *
            (‖A.cgIterate b 0 i - x_star‖ / (Real.sqrt A.l2CondNumber * ‖x_star‖)) := by
          field_simp [hs_pos.ne', hx_pos.ne']
    _ ≤ Real.sqrt A.l2CondNumber *
          (2 * Real.exp (-(2 * (i : ℝ)) / Real.sqrt A.l2CondNumber)) := hmul
    _ = 2 * Real.sqrt A.l2CondNumber * Real.exp (-(2 * (i : ℝ)) / Real.sqrt A.l2CondNumber) := by
          ring

/-- **Logarithmic Conjugate Gradient iteration complexity**: for any target relative accuracy
`0 < ε`, whenever `(√κ₂(A) / 2) * log (2 √κ₂(A) / ε) ≤ i`, the `i`-th zero-start CG iterate
satisfies `‖A.cgIterate b 0 i - A⁻¹ b‖ / ‖A⁻¹ b‖ ≤ ε`. -/
theorem cgIterate_zero_l2_rel_error_le_of_log {A : Matrix I I 𝕜} (hA : A.PosDef)
    (b : EuclideanSpace 𝕜 I) (hx : A⁻¹.toEuclideanLin b ≠ 0) {ε : ℝ} (hε : 0 < ε) {i : ℕ}
    (hi : (Real.sqrt A.l2CondNumber / 2) * Real.log (2 * Real.sqrt A.l2CondNumber / ε) ≤ i) :
    let x_star := A⁻¹.toEuclideanLin b
    ‖A.cgIterate b 0 i - x_star‖ / ‖x_star‖ ≤ ε := by
  intro x_star
  set s : ℝ := Real.sqrt A.l2CondNumber
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (zero_lt_one.trans_le hA.one_le_l2CondNumber)
  have h2s_pos : 0 < 2 * s := by positivity
  have hlog_le : Real.log (2 * s / ε) ≤ (2 * (i : ℝ)) / s := by
    have hmul := mul_le_mul_of_nonneg_left hi (div_nonneg zero_le_two hs_pos.le)
    refine le_trans ?_ hmul |>.trans_eq (by ring)
    have hs_ne : s ≠ 0 := hs_pos.ne'
    exact le_of_eq (by field_simp [hs_ne])
  have hexp_arg : -(2 * (i : ℝ)) / s ≤ Real.log (ε / (2 * s)) := by
    have hneg_log : -Real.log (2 * s / ε) = Real.log (ε / (2 * s)) := by
      rw [← Real.log_inv, inv_div]
    linarith [show -(2 * (i : ℝ)) / s = -((2 * (i : ℝ)) / s) by ring]
  have hexp_le : Real.exp (-(2 * (i : ℝ)) / s) ≤ ε / (2 * s) :=
    (Real.exp_le_exp.mpr hexp_arg).trans_eq (Real.exp_log (div_pos hε h2s_pos))
  calc
    ‖A.cgIterate b 0 i - x_star‖ / ‖x_star‖
        ≤ 2 * s * Real.exp (-(2 * (i : ℝ)) / s) := cgIterate_zero_l2_rel_error_le_exp hA b hx i
    _ ≤ 2 * s * (ε / (2 * s)) := mul_le_mul_of_nonneg_left hexp_le h2s_pos.le
    _ = ε := mul_div_cancel₀ ε h2s_pos.ne'

end ConjugateGradientL2

/-! ### Normal-equations positive definiteness, pseudoinverse norm, and Gram conditioning -/

section NormalEquations

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

private lemma posDef_conjTranspose_mul_self_iff_mulVec_injective {L : Matrix m n 𝕜} :
    (Lᴴ * L).PosDef ↔ Function.Injective L.mulVec := by
  refine ⟨fun hG x y hxy ↦ hG.mulVec_injective ?_, fun hL ↦ PosDef.conjTranspose_mul_self L hL⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, hxy]

/-- The normal-equations Gram matrix `Lᴴ * L` is positive definite if and only if
`L.toEuclideanLin` is injective. -/
theorem posDef_conjTranspose_mul_self_iff_injective [DecidableEq n] {L : Matrix m n 𝕜} :
    (Lᴴ * L).PosDef ↔ Function.Injective L.toEuclideanLin := by
  rw [posDef_conjTranspose_mul_self_iff_mulVec_injective]
  constructor
  · intro hinj x y hxy
    apply WithLp.ofLp_injective 2
    exact hinj (congrArg WithLp.ofLp hxy)
  · intro hinj x y hxy
    have heq : L.toEuclideanLin (WithLp.toLp 2 x) = L.toEuclideanLin (WithLp.toLp 2 y) :=
      WithLp.ofLp_injective 2 hxy
    exact congrArg WithLp.ofLp (hinj heq)

/-- The normal-equations Gram matrix `Lᴴ * L` is positive definite if and only if `L` has full
column rank `L.rank = Fintype.card n`. -/
theorem posDef_conjTranspose_mul_self_iff_rank_eq {L : Matrix m n 𝕜} :
    (Lᴴ * L).PosDef ↔ L.rank = Fintype.card n := by
  rw [posDef_conjTranspose_mul_self_iff_mulVec_injective, L.rank_eq_card_iff_mulVec_injective]

/-- Under `(Lᴴ * L).PosDef`, a vector `x` is a Euclidean least-squares solution for `(L, b)` if
and only if `x = ((Lᴴ * L)⁻¹ * Lᴴ).toEuclideanLin b`. -/
theorem isLeastSquaresSol_iff_eq_inv_conjTranspose_mul_self [DecidableEq m] [DecidableEq n]
    {L : Matrix m n 𝕜} (hG : (Lᴴ * L).PosDef) {b : EuclideanSpace 𝕜 m}
    {x : EuclideanSpace 𝕜 n} :
    L.IsLeastSquaresSol b x ↔ x = ((Lᴴ * L)⁻¹ * Lᴴ).toEuclideanLin b := by
  have hdet : IsUnit (Lᴴ * L).det := (isUnit_iff_isUnit_det _).mp hG.isUnit
  rw [isLeastSquaresSol_iff_normal_eq]
  constructor
  · intro h
    apply WithLp.ofLp_injective 2
    have hmul : (Lᴴ * L) *ᵥ x.ofLp = Lᴴ *ᵥ b.ofLp := congrArg WithLp.ofLp h
    change x.ofLp = ((Lᴴ * L)⁻¹ * Lᴴ) *ᵥ b.ofLp
    rw [← mulVec_mulVec, ← hmul, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  · intro h
    subst h
    apply WithLp.ofLp_injective 2
    change (Lᴴ * L) *ᵥ (((Lᴴ * L)⁻¹ * Lᴴ) *ᵥ b.ofLp) = Lᴴ *ᵥ b.ofLp
    rw [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul]

section NormalOpNorm

open scoped Matrix.Norms.L2Operator

/-- Squared Euclidean operator norm of the full-column-rank pseudoinverse `(Lᴴ * L)⁻¹ * Lᴴ`:
`‖(Lᴴ * L)⁻¹ * Lᴴ‖ ^ 2 = λ_min(Lᴴ * L)⁻¹`. -/
theorem l2_opNorm_inv_conjTranspose_mul_self_mul_conjTranspose_sq [DecidableEq m] [DecidableEq n]
    [Nonempty n] {L : Matrix m n 𝕜} (hG : (Lᴴ * L).PosDef) :
    ‖(Lᴴ * L)⁻¹ * Lᴴ‖ ^ 2 = hG.isHermitian.minEigenvalue⁻¹ := by
  set M : Matrix n m 𝕜 := (Lᴴ * L)⁻¹ * Lᴴ
  have hdet : IsUnit (Lᴴ * L).det := (isUnit_iff_isUnit_det _).mp hG.isUnit
  have hM_mul : M * Mᴴ = (Lᴴ * L)⁻¹ := by
    calc
      M * Mᴴ = (Lᴴ * L)⁻¹ * Lᴴ * (L * ((Lᴴ * L)⁻¹)ᴴ) := by
            simp only [M, conjTranspose_mul, conjTranspose_conjTranspose]
      _ = (Lᴴ * L)⁻¹ * ((Lᴴ * L) * (Lᴴ * L)⁻¹) := by
            rw [conjTranspose_nonsing_inv, hG.isHermitian.eq]
            simp only [Matrix.mul_assoc]
      _ = (Lᴴ * L)⁻¹ := by rw [mul_nonsing_inv _ hdet, Matrix.mul_one]
  calc
    ‖M‖ ^ 2 = ‖Mᴴ‖ * ‖Mᴴ‖ := by rw [sq, l2_opNorm_conjTranspose]
    _ = ‖Mᴴᴴ * Mᴴ‖ := (l2_opNorm_conjTranspose_mul_self Mᴴ).symm
    _ = ‖(Lᴴ * L)⁻¹‖ := by rw [conjTranspose_conjTranspose, hM_mul]
    _ = hG.isHermitian.minEigenvalue⁻¹ := hG.l2_opNorm_inv_eq_inv_minEigenvalue

/-- **Exact Euclidean operator norm of the normal-equations pseudoinverse**: for full-column-rank
`L` (`hG : (Lᴴ * L).PosDef`), `‖(Lᴴ * L)⁻¹ * Lᴴ‖ = (√λ_min(Lᴴ * L))⁻¹`. -/
theorem l2_opNorm_inv_conjTranspose_mul_self_mul_conjTranspose [DecidableEq m] [DecidableEq n]
    [Nonempty n] {L : Matrix m n 𝕜} (hG : (Lᴴ * L).PosDef) :
    ‖(Lᴴ * L)⁻¹ * Lᴴ‖ = (Real.sqrt hG.isHermitian.minEigenvalue)⁻¹ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))).mp ?_
  rw [l2_opNorm_inv_conjTranspose_mul_self_mul_conjTranspose_sq hG, inv_pow,
    Real.sq_sqrt hG.minEigenvalue_pos.le]

end NormalOpNorm

/-- **Gram condition-number upper bound**: if `hG : (Lᴴ * L).PosDef`, `0 < a`,
`a ≤ λ_min(Lᴴ * L)`, and `λ_max(Lᴴ * L) ≤ b`, then `(Lᴴ * L).l2CondNumber ≤ b / a`. -/
theorem l2CondNumber_conjTranspose_mul_self_le [DecidableEq n] [Nonempty n]
    {L : Matrix m n 𝕜} (hG : (Lᴴ * L).PosDef) {a b : ℝ} (ha : 0 < a)
    (hmin : a ≤ hG.isHermitian.minEigenvalue) (hmax : hG.isHermitian.maxEigenvalue ≤ b) :
    (Lᴴ * L).l2CondNumber ≤ b / a :=
  hG.l2CondNumber_le_of_bounds ha hmin hmax

/-- Specialization of `l2CondNumber_conjTranspose_mul_self_le` to the factor-`1/2` / `3/2`
spectral window: if `c / 2 ≤ λ_min(Lᴴ * L)` and `λ_max(Lᴴ * L) ≤ 3 * c / 2` for `0 < c`, then
`(Lᴴ * L).l2CondNumber ≤ 3`. -/
theorem l2CondNumber_conjTranspose_mul_self_le_three [DecidableEq n] [Nonempty n]
    {L : Matrix m n 𝕜} (hG : (Lᴴ * L).PosDef) {c : ℝ} (hc : 0 < c)
    (hmin : c / 2 ≤ hG.isHermitian.minEigenvalue)
    (hmax : hG.isHermitian.maxEigenvalue ≤ 3 * c / 2) :
    (Lᴴ * L).l2CondNumber ≤ 3 :=
  (l2CondNumber_conjTranspose_mul_self_le hG (half_pos hc) hmin hmax).trans_eq <| by
    have hc_ne : c ≠ 0 := hc.ne'
    field_simp [hc_ne]

/-- If `Lᴴ * L = (c : 𝕜) • 1` with `0 < c`, then `(Lᴴ * L).l2CondNumber = 1`. -/
theorem l2CondNumber_conjTranspose_mul_self_eq_one_of_eq_smul_one [DecidableEq n] [Nonempty n]
    {L : Matrix m n 𝕜} {c : ℝ} (hc : 0 < c) (hL : Lᴴ * L = (c : 𝕜) • (1 : Matrix n n 𝕜)) :
    (Lᴴ * L).l2CondNumber = 1 := by
  rw [hL, Matrix.l2CondNumber_smul_of_ne_zero _ (RCLike.ofReal_ne_zero.mpr hc.ne'),
    Matrix.l2CondNumber_one]

end NormalEquations

/-! ### Concrete `[Nontrivial]` `Fin 2` sharpness and non-vacuity witnesses -/

section FinTwoWitnesses

private lemma isHermitian_diagonal_real (d : Fin 2 → ℝ) : (diagonal d).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

private lemma minMaxEigenvalue_diagonal_fin_two {a b : ℝ} (hab : b ≤ a) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![a, b]
    have hH : A.IsHermitian := isHermitian_diagonal_real ![a, b]
    hH.minEigenvalue = b ∧ hH.maxEigenvalue = a := by
  intro A hH
  have hquad : ∀ x : EuclideanSpace ℝ (Fin 2),
      RCLike.re ⟪x, A.toEuclideanLin x⟫_ℝ = a * x 0 ^ 2 + b * x 1 ^ 2 := fun x ↦ by
    rw [RCLike.re_to_real, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [A, toLpLin_apply, WithLp.ofLp_toLp, mulVec_diagonal, RCLike.inner_apply,
      conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hnorm_sq : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hmin_ge : b ≤ hH.minEigenvalue :=
    hH.le_minEigenvalue_of_forall_le_re_inner fun x ↦ by
      rw [hquad, hnorm_sq]; nlinarith [sq_nonneg (x 0)]
  have hmax_le : hH.maxEigenvalue ≤ a :=
    hH.maxEigenvalue_le_of_forall_re_inner_le fun x ↦ by
      rw [hquad, hnorm_sq]; nlinarith [sq_nonneg (x 1)]
  have hmin_le : hH.minEigenvalue ≤ b := by
    have h := hH.minEigenvalue_mul_norm_sq_le_re_inner (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    rw [hquad, hnorm_sq] at h
    simpa [EuclideanSpace.single, Pi.single_apply] using h
  have hmax_ge : a ≤ hH.maxEigenvalue := by
    have h := hH.re_inner_le_maxEigenvalue_mul_norm_sq (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    rw [hquad, hnorm_sq] at h
    simpa [EuclideanSpace.single, Pi.single_apply] using h
  exact ⟨le_antisymm hmin_le hmin_ge, le_antisymm hmax_le hmax_ge⟩

/-- **Sharpness witness on `A = diagonal ![4, 1]` over `ℝ`**: `A.PosDef` has extreme eigenvalues
`1` and `4`, condition number `A.l2CondNumber = 4`, nonzero vectors `v, w` attaining both
energy-norm bounds and exact equality in `div_sqrt_l2CondNumber_mul_norm_le_div_energyNorm`, and
a right-hand side `b` with `A⁻¹ b ≠ 0` and contraction factor
`(√A.l2CondNumber - 1) / (√A.l2CondNumber + 1) = 1 / 3`. -/
theorem exists_energyNorm_equiv_and_cg_l2_sharp_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 1]
    ∃ (hA : A.PosDef) (v w b : EuclideanSpace ℝ (Fin 2)),
      hA.isHermitian.minEigenvalue = 1 ∧
      hA.isHermitian.maxEigenvalue = 4 ∧
      A.l2CondNumber = 4 ∧
      v ≠ 0 ∧ w ≠ 0 ∧
      Real.sqrt hA.isHermitian.minEigenvalue * ‖v‖ = A.energyNorm v ∧
      A.energyNorm w = Real.sqrt hA.isHermitian.maxEigenvalue * ‖w‖ ∧
      ‖v‖ / (Real.sqrt A.l2CondNumber * ‖w‖) = A.energyNorm v / A.energyNorm w ∧
      A⁻¹.toEuclideanLin b ≠ 0 ∧
      ((Real.sqrt A.l2CondNumber - 1) / (Real.sqrt A.l2CondNumber + 1) = 1 / 3) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 1]
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have ⟨hmin, hmax⟩ := minMaxEigenvalue_diagonal_fin_two (a := 4) (b := 1) (by norm_num)
  have hcond : A.l2CondNumber = 4 := by
    rw [hA.l2CondNumber_eq_div_eigenvalues, hmin, hmax, div_one]
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  let w : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 1]
  have hv_norm : ‖v‖ = 1 := by simp [v]
  have hw_norm : ‖w‖ = 1 := by simp [w]
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv_norm]; norm_num)
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw_norm]; norm_num)
  have hAv : A.toEuclideanLin v = v := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [A, v, toLpLin_apply, EuclideanSpace.single]
  have hAw : A.toEuclideanLin w = (4 : ℝ) • w := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [A, w, toLpLin_apply, EuclideanSpace.single]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hv_enorm : A.energyNorm v = 1 := by
    rw [A.energyNorm_def, hAv, real_inner_self_eq_norm_sq, hv_norm]; norm_num
  have hw_enorm : A.energyNorm w = 2 := by
    rw [A.energyNorm_def, hAw, inner_smul_right, real_inner_self_eq_norm_sq, hw_norm,
      one_pow, mul_one, RCLike.re_to_real, hsqrt4]
  have hb_ne : A⁻¹.toEuclideanLin b ≠ 0 := by
    intro h0
    have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA.isUnit
    have hb0 : b = 0 := by
      have hmul : A.toEuclideanLin (A⁻¹.toEuclideanLin b) = b := by
        apply WithLp.ofLp_injective 2
        change A *ᵥ (A⁻¹ *ᵥ b.ofLp) = b.ofLp
        rw [mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec]
      rw [← hmul, h0, map_zero]
    simpa [b] using congrFun (congrArg WithLp.ofLp hb0) 0
  refine ⟨hA, v, w, b, hmin, hmax, hcond, hv_ne, hw_ne, ?_, ?_, ?_, hb_ne, ?_⟩
  · rw [hmin, hv_norm, hv_enorm]; norm_num
  · rw [hmax, hw_norm, hw_enorm, hsqrt4]; norm_num
  · rw [hv_norm, hw_norm, hv_enorm, hw_enorm, hcond, hsqrt4]; norm_num
  · rw [hcond, hsqrt4]; norm_num

/-- **Sharpness witness for full-rank Gram conditioning (`κ₂(Lᴴ * L) = 3`)**: an explicit
full-column-rank rectangular matrix `L : Matrix (Fin 4) (Fin 2) ℝ` satisfies `(Lᴴ * L).PosDef`,
`Function.Injective L.toEuclideanLin`, `L.rank = Fintype.card (Fin 2)`, `λ_min = 1`, `λ_max = 3`,
`(Lᴴ * L).l2CondNumber = 3`, and `‖(Lᴴ * L)⁻¹ * Lᴴ‖ = 1` (in `Matrix.Norms.L2Operator`). -/
theorem exists_fullRank_gram_cond_three_fin_two :
    open scoped Matrix.Norms.L2Operator in
    ∃ (L : Matrix (Fin 4) (Fin 2) ℝ) (hG : (Lᴴ * L).PosDef),
      Function.Injective L.toEuclideanLin ∧
      L.rank = Fintype.card (Fin 2) ∧
      hG.isHermitian.minEigenvalue = 1 ∧
      hG.isHermitian.maxEigenvalue = 3 ∧
      (Lᴴ * L).l2CondNumber = 3 ∧
      ‖(Lᴴ * L)⁻¹ * Lᴴ‖ = 1 := by
  open scoped Matrix.Norms.L2Operator in
  let L : Matrix (Fin 4) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if j = 0 then (if i.val < 3 then 1 else 0)
      else (if i.val = 3 then 1 else 0)
  have hgram : Lᴴ * L = diagonal ![3, 1] := by
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [L, Matrix.mul_apply, Fin.sum_univ_four, Function.swap]
    norm_num
  have hG : (Lᴴ * L).PosDef := by
    rw [hgram]
    exact Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have ⟨hmin_d, hmax_d⟩ := minMaxEigenvalue_diagonal_fin_two (a := 3) (b := 1) (by norm_num)
  have hH_d : (diagonal (![3, 1] : Fin 2 → ℝ)).IsHermitian :=
    isHermitian_diagonal_real ![3, 1]
  have hmin : hG.isHermitian.minEigenvalue = 1 :=
    (hG.isHermitian.minEigenvalue_congr hgram hH_d).trans hmin_d
  have hmax : hG.isHermitian.maxEigenvalue = 3 := by
    have hcongr : hG.isHermitian.maxEigenvalue = hH_d.maxEigenvalue := by
      have h1 := hG.isHermitian.neg.minEigenvalue_congr (congrArg Neg.neg hgram) hH_d.neg
      rw [hG.isHermitian.minEigenvalue_neg, hH_d.minEigenvalue_neg] at h1
      linarith
    exact hcongr.trans hmax_d
  have hcond : (Lᴴ * L).l2CondNumber = 3 := by
    rw [hG.l2CondNumber_eq_div_eigenvalues, hmin, hmax, div_one]
  have hpinv : ‖(Lᴴ * L)⁻¹ * Lᴴ‖ = 1 := by
    rw [l2_opNorm_inv_conjTranspose_mul_self_mul_conjTranspose hG, hmin, Real.sqrt_one, inv_one]
  exact ⟨L, hG, posDef_conjTranspose_mul_self_iff_injective.mp hG,
    posDef_conjTranspose_mul_self_iff_rank_eq.mp hG, hmin, hmax, hcond, hpinv⟩

/-- **Negative separation witness on `Fin 2` over `ℝ`**: the nonzero rank-deficient matrix
`L = diagonal ![1, 0]` fails `(Lᴴ * L).PosDef`, injectivity of `L.toEuclideanLin`, and
`L.rank = Fintype.card (Fin 2)`. -/
theorem exists_rank_deficient_not_posDef_gram_fin_two :
    ∃ L : Matrix (Fin 2) (Fin 2) ℝ,
      L ≠ 0 ∧ ¬ (Lᴴ * L).PosDef ∧ ¬ Function.Injective L.toEuclideanLin ∧
        L.rank ≠ Fintype.card (Fin 2) := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  have hL_ne : L ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [L] at h00
  have hnot_inj : ¬ Function.Injective L.toEuclideanLin := fun hinj ↦ by
    have h1 : L.toEuclideanLin (EuclideanSpace.single (1 : Fin 2) 1) = L.toEuclideanLin 0 := by
      rw [map_zero]
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;> simp [L, toLpLin_apply, EuclideanSpace.single]
    have h0 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = 0 := hinj h1
    simpa [EuclideanSpace.single, Pi.single_apply] using congrFun (congrArg WithLp.ofLp h0) 1
  have hnot_pd : ¬ (Lᴴ * L).PosDef :=
    fun hG ↦ hnot_inj (posDef_conjTranspose_mul_self_iff_injective.mp hG)
  have hnot_rank : L.rank ≠ Fintype.card (Fin 2) :=
    fun hrk ↦ hnot_pd (posDef_conjTranspose_mul_self_iff_rank_eq.mpr hrk)
  exact ⟨L, hL_ne, hnot_pd, hnot_inj, hnot_rank⟩

end FinTwoWitnesses

end Matrix
