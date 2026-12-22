module

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.WeightedNorm
public import TauCeti.Dynamics.Flow.Variational

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Infinitesimal Limit of Right Cauchy--Green FTLE and Eulerian Strain Eigenvalues

For finite-dimensional real matrix deformation families `Φ : ℝ → Matrix ι ι ℝ` satisfying
`Φ 0 = 1` and `HasDerivAt Φ D 0` (such as the spatial Jacobian `∇ F_t(x₀)` of an autonomous ODE
flow with velocity Jacobian `D = ∇ v(x₀)`), this module proves the short-time asymptotic expansion
of the right Cauchy--Green strain tensor `Matrix.rightCauchyGreen (Φ t)` and the Nolan--Serra--Ross
infinitesimal limit theorem identifying the forward- and backward-time finite-time Lyapunov
exponents (`Matrix.ftle`) with the extreme eigenvalues of the Eulerian rate-of-strain tensor
`Matrix.infinitesimalStrain D`:
$$\lim_{t \to 0^+} \frac{1}{2 |t|} \ln \lambda_{\max}(\mathbf{C}_t) = s_{\max}(\mathbf{S}),
\qquad \lim_{t \to 0^-} \frac{1}{2 |t|} \ln \lambda_{\max}(\mathbf{C}_t) = -s_{\min}(\mathbf{S}).$$
It also provides entrywise `Fin 2` eigenvalue formulas for `2 × 2` real symmetric matrices and
Eulerian rate-of-strain tensors, together with Lipschitz `C¹` flow specializations via
`TauCeti.flowOfLipschitz` and `Fin 2` non-vacuity and sharpness witnesses.

## Main declarations

- `Matrix.IsSymm.minEigenvalue_fin_two_entries`, `Matrix.IsSymm.maxEigenvalue_fin_two_entries`,
  `Matrix.minEigenvalue_infinitesimalStrain_fin_two`,
  `Matrix.maxEigenvalue_infinitesimalStrain_fin_two`: closed-form entrywise `Fin 2` eigenvalue
  expressions for real symmetric matrices and Eulerian rate-of-strain tensors.
- `Matrix.hasDerivAt_rightCauchyGreen_zero`: derivative `2 • infinitesimalStrain D` at `t = 0` of
  `rightCauchyGreen (Φ t)` when `Φ 0 = 1` and `HasDerivAt Φ D 0`.
- `Matrix.tendsto_ftle_maxEigenvalue_rightCauchyGreen_right`,
  `Matrix.tendsto_ftle_maxEigenvalue_rightCauchyGreen_left`: general `n`-dimensional forward- and
  backward-time infinitesimal FTLE limit theorems.
- `Matrix.tendsto_ftle_flowOfLipschitz_right`, `Matrix.tendsto_ftle_flowOfLipschitz_left`:
  specialization to spatial Jacobians of globally Lipschitz `C¹` autonomous flows.
- `Matrix.ftle_limit_diagonal_fin_two_witness`, `Matrix.ftle_limit_shear_fin_two_witness`:
  non-vacuity and non-normal shear witnesses on `Fin 2`.

## References

* Erik M. Bollt, Shane D. Ross, *Is the Finite-Time Lyapunov Exponent Field a Koopman
  Eigenfunction?*, arXiv:2109.12163 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace Matrix

/-! ### 1. Entrywise `2 × 2` Eigenvalue Formulas for Eulerian Strain Tensors -/

section FinTwoEntries

private lemma fin_two_symm_discriminant {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.IsSymm) :
    S.trace ^ 2 - 4 * S.det = (S 0 0 - S 1 1) ^ 2 + 4 * S 0 1 ^ 2 := by
  have h10 : S 1 0 = S 0 1 := (congrFun (congrFun hS 1) 0).symm
  rw [trace_fin_two, det_fin_two, h10]
  ring

/-- Entrywise minimum eigenvalue of a `2 × 2` real symmetric matrix `S`. -/
theorem IsSymm.minEigenvalue_fin_two_entries {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.IsSymm) :
    (isHermitian_iff_isSymm.mpr hS).minEigenvalue =
      (S 0 0 + S 1 1 - Real.sqrt ((S 0 0 - S 1 1) ^ 2 + 4 * S 0 1 ^ 2)) / 2 := by
  rw [minEigenvalue_fin_two_of_isSymm hS, fin_two_symm_discriminant hS, trace_fin_two]

/-- Entrywise maximum eigenvalue of a `2 × 2` real symmetric matrix `S`. -/
theorem IsSymm.maxEigenvalue_fin_two_entries {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.IsSymm) :
    (isHermitian_iff_isSymm.mpr hS).maxEigenvalue =
      (S 0 0 + S 1 1 + Real.sqrt ((S 0 0 - S 1 1) ^ 2 + 4 * S 0 1 ^ 2)) / 2 := by
  rw [maxEigenvalue_fin_two_of_isSymm hS, fin_two_symm_discriminant hS, trace_fin_two]

/-- Minimum eigenvalue of the `2 × 2` Eulerian rate-of-strain tensor `infinitesimalStrain D`. -/
theorem minEigenvalue_infinitesimalStrain_fin_two (D : Matrix (Fin 2) (Fin 2) ℝ) :
    (isHermitian_iff_isSymm.mpr (isSymm_infinitesimalStrain D)).minEigenvalue =
      ((D 0 0 + D 1 1) -
        Real.sqrt ((D 0 0 - D 1 1) ^ 2 + (D 0 1 + D 1 0) ^ 2)) / 2 := by
  rw [(isSymm_infinitesimalStrain D).minEigenvalue_fin_two_entries]
  simp only [infinitesimalStrain_apply]
  have h1 : 1 / 2 * (D 0 0 + D 0 0) + 1 / 2 * (D 1 1 + D 1 1) = D 0 0 + D 1 1 := by ring
  have h2 : (1 / 2 * (D 0 0 + D 0 0) - 1 / 2 * (D 1 1 + D 1 1)) ^ 2 +
      4 * (1 / 2 * (D 0 1 + D 1 0)) ^ 2 = (D 0 0 - D 1 1) ^ 2 + (D 0 1 + D 1 0) ^ 2 := by ring
  rw [h1, h2]

/-- Maximum eigenvalue of the `2 × 2` Eulerian rate-of-strain tensor `infinitesimalStrain D`. -/
theorem maxEigenvalue_infinitesimalStrain_fin_two (D : Matrix (Fin 2) (Fin 2) ℝ) :
    (isHermitian_iff_isSymm.mpr (isSymm_infinitesimalStrain D)).maxEigenvalue =
      ((D 0 0 + D 1 1) +
        Real.sqrt ((D 0 0 - D 1 1) ^ 2 + (D 0 1 + D 1 0) ^ 2)) / 2 := by
  rw [(isSymm_infinitesimalStrain D).maxEigenvalue_fin_two_entries]
  simp only [infinitesimalStrain_apply]
  have h1 : 1 / 2 * (D 0 0 + D 0 0) + 1 / 2 * (D 1 1 + D 1 1) = D 0 0 + D 1 1 := by ring
  have h2 : (1 / 2 * (D 0 0 + D 0 0) - 1 / 2 * (D 1 1 + D 1 1)) ^ 2 +
      4 * (1 / 2 * (D 0 1 + D 1 0)) ^ 2 = (D 0 0 - D 1 1) ^ 2 + (D 0 1 + D 1 0) ^ 2 := by ring
  rw [h1, h2]

end FinTwoEntries

/-! ### 2. First-Order Taylor Expansion of Right Cauchy--Green Tensors -/

section CauchyGreenTaylor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def transposeLin : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ where
  toFun := Matrix.transpose
  map_add' := transpose_add
  map_smul' := transpose_smul

private def transposeCLM : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
  { toLinearMap := transposeLin
    cont := LinearMap.continuous_of_finiteDimensional (transposeLin (ι := ι)) }

omit [Fintype ι] in
private lemma isSymm_one_add_smul {S : Matrix ι ι ℝ} (hS : S.IsSymm) (r : ℝ) :
    (1 + r • S).IsSymm :=
  isSymm_one.add (hS.smul r)

/-- If `Φ : ℝ → Matrix ι ι ℝ` satisfies `Φ 0 = 1` and `HasDerivAt Φ D 0`, then
`t ↦ rightCauchyGreen (Φ t)` has derivative `2 • infinitesimalStrain D` at `t = 0`. -/
theorem hasDerivAt_rightCauchyGreen_zero {Φ : ℝ → Matrix ι ι ℝ} {D : Matrix ι ι ℝ}
    (hΦ0 : Φ 0 = 1) (hΦd : HasDerivAt Φ D 0) :
    HasDerivAt (fun t ↦ rightCauchyGreen (Φ t)) ((2 : ℝ) • infinitesimalStrain D) 0 := by
  have hT : HasDerivAt (fun t ↦ (Φ t)ᵀ) Dᵀ 0 :=
    (transposeCLM (ι := ι)).hasFDerivAt.comp_hasDerivAt 0 hΦd
  have hmul := hT.mul hΦd
  rw [hΦ0, transpose_one, Matrix.mul_one, Matrix.one_mul] at hmul
  have hmul' : HasDerivAt (fun t ↦ (Φ t)ᵀ * Φ t) (Dᵀ + D) 0 := hmul
  refine hmul'.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
  · rw [rightCauchyGreen_def]
  · rw [infinitesimalStrain_def, smul_smul]; norm_num; rw [add_comm]

private lemma inner_one_add_smul (S : Matrix ι ι ℝ) (r : ℝ)
    (u : EuclideanSpace ℝ ι) :
    ⟪u, (1 + r • S).toEuclideanLin u⟫_ℝ = ‖u‖ ^ 2 + r * ⟪u, S.toEuclideanLin u⟫_ℝ := by
  have hlin : (1 + r • S).toEuclideanLin u = u + r • S.toEuclideanLin u := by
    change ((1 + r • S).toLpLin 2 2) u = u + r • (S.toLpLin 2 2) u
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Matrix.toLpLin_one,
      LinearMap.id_apply]
  rw [hlin, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]

private lemma maxEigenvalue_one_add_smul_of_nonneg [Nonempty ι] {S : Matrix ι ι ℝ}
    (hS : S.IsSymm) {r : ℝ} (hr : 0 ≤ r) :
    (isHermitian_iff_isSymm.mpr (isSymm_one_add_smul hS r)).maxEigenvalue =
      1 + r * (isHermitian_iff_isSymm.mpr hS).maxEigenvalue := by
  let hH : S.IsHermitian := isHermitian_iff_isSymm.mpr hS
  let hB : (1 + r • S).IsHermitian := isHermitian_iff_isSymm.mpr (isSymm_one_add_smul hS r)
  apply le_antisymm
  · obtain ⟨k, hk⟩ := hB.isGreatest_range_eigenvalues_maxEigenvalue.1
    set u : EuclideanSpace ℝ ι := (hB.eigenvectorBasis k : EuclideanSpace ℝ ι)
    have hu_norm : ‖u‖ = 1 := hB.eigenvectorBasis.orthonormal.1 k
    have h1 : ⟪u, (1 + r • S).toEuclideanLin u⟫_ℝ = hB.maxEigenvalue := by
      have hmul : (1 + r • S).toEuclideanLin u = (hB.eigenvalues k) • u := by
        ext i; exact congrFun (hB.mulVec_eigenvectorBasis k) i
      rw [hmul, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one, hk]
    have h2 : ⟪u, S.toEuclideanLin u⟫_ℝ ≤ hH.maxEigenvalue * ‖u‖ ^ 2 := by
      simpa only [RCLike.re_to_real] using hH.re_inner_le_maxEigenvalue_mul_norm_sq u
    rw [inner_one_add_smul, hu_norm, one_pow] at h1
    rw [hu_norm, one_pow, mul_one] at h2
    nlinarith
  · obtain ⟨k, hk⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
    set u : EuclideanSpace ℝ ι := (hH.eigenvectorBasis k : EuclideanSpace ℝ ι)
    have hu_norm : ‖u‖ = 1 := hH.eigenvectorBasis.orthonormal.1 k
    have h1 : ⟪u, S.toEuclideanLin u⟫_ℝ = hH.maxEigenvalue := by
      have hmul : S.toEuclideanLin u = (hH.eigenvalues k) • u := by
        ext i; exact congrFun (hH.mulVec_eigenvectorBasis k) i
      rw [hmul, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one, hk]
    have h2 : ⟪u, (1 + r • S).toEuclideanLin u⟫_ℝ ≤ hB.maxEigenvalue * ‖u‖ ^ 2 := by
      simpa only [RCLike.re_to_real] using hB.re_inner_le_maxEigenvalue_mul_norm_sq u
    rw [inner_one_add_smul, h1, hu_norm, one_pow, mul_one] at h2
    exact h2

private lemma maxEigenvalue_one_add_smul_of_nonpos [Nonempty ι] {S : Matrix ι ι ℝ}
    (hS : S.IsSymm) {r : ℝ} (hr : r ≤ 0) :
    (isHermitian_iff_isSymm.mpr (isSymm_one_add_smul hS r)).maxEigenvalue =
      1 + r * (isHermitian_iff_isSymm.mpr hS).minEigenvalue := by
  let hH : S.IsHermitian := isHermitian_iff_isSymm.mpr hS
  let hB : (1 + r • S).IsHermitian := isHermitian_iff_isSymm.mpr (isSymm_one_add_smul hS r)
  apply le_antisymm
  · obtain ⟨k, hk⟩ := hB.isGreatest_range_eigenvalues_maxEigenvalue.1
    set u : EuclideanSpace ℝ ι := (hB.eigenvectorBasis k : EuclideanSpace ℝ ι)
    have hu_norm : ‖u‖ = 1 := hB.eigenvectorBasis.orthonormal.1 k
    have h1 : ⟪u, (1 + r • S).toEuclideanLin u⟫_ℝ = hB.maxEigenvalue := by
      have hmul : (1 + r • S).toEuclideanLin u = (hB.eigenvalues k) • u := by
        ext i; exact congrFun (hB.mulVec_eigenvectorBasis k) i
      rw [hmul, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one, hk]
    have h2 : hH.minEigenvalue * ‖u‖ ^ 2 ≤ ⟪u, S.toEuclideanLin u⟫_ℝ := by
      simpa only [RCLike.re_to_real] using hH.minEigenvalue_mul_norm_sq_le_re_inner u
    rw [inner_one_add_smul, hu_norm, one_pow] at h1
    rw [hu_norm, one_pow, mul_one] at h2
    nlinarith
  · obtain ⟨k, hk⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
    set u : EuclideanSpace ℝ ι := (hH.eigenvectorBasis k : EuclideanSpace ℝ ι)
    have hu_norm : ‖u‖ = 1 := hH.eigenvectorBasis.orthonormal.1 k
    have h1 : ⟪u, S.toEuclideanLin u⟫_ℝ = hH.minEigenvalue := by
      have hmul : S.toEuclideanLin u = (hH.eigenvalues k) • u := by
        ext i; exact congrFun (hH.mulVec_eigenvectorBasis k) i
      rw [hmul, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one, hk]
    have h2 : ⟪u, (1 + r • S).toEuclideanLin u⟫_ℝ ≤ hB.maxEigenvalue * ‖u‖ ^ 2 := by
      simpa only [RCLike.re_to_real] using hB.re_inner_le_maxEigenvalue_mul_norm_sq u
    rw [inner_one_add_smul, h1, hu_norm, one_pow, mul_one] at h2
    exact h2

end CauchyGreenTaylor

/-! ### 3. Infinitesimal FTLE Limit Theorems (Nolan--Serra--Ross) -/

section InfinitesimalFTLE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private lemma tendsto_ftle_branch_aux {Φ : ℝ → Matrix ι ι ℝ} {D : Matrix ι ι ℝ}
    (hΦ0 : Φ 0 = 1) (hΦd : HasDerivAt Φ D 0) {l : Filter ℝ} (hl : l ≤ 𝓝[≠] (0 : ℝ))
    {s sgn : ℝ} (hsgn : ∀ᶠ t in l, sgn * t = |t|)
    (hbranch : ∀ᶠ t in l,
      (isHermitian_iff_isSymm (A := 1 + (2 * t) • infinitesimalStrain D).mpr
        (isSymm_one_add_smul (isSymm_infinitesimalStrain D) (2 * t))).maxEigenvalue =
        1 + (2 * t) * s) :
    Tendsto (fun t ↦
      ftle √((posSemidef_rightCauchyGreen (Φ t)).isHermitian.maxEigenvalue) |t|) l
      (𝓝 (sgn * s)) := by
  let S := infinitesimalStrain D
  have hS := isSymm_infinitesimalStrain D
  have hC := hasDerivAt_rightCauchyGreen_zero hΦ0 hΦd
  have hC_o : (fun t ↦ rightCauchyGreen (Φ t) - (1 + (2 * t) • S)) =o[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ t) := by
    have hlo := (hasDerivAt_iff_isLittleO.mp hC).congr_right fun t ↦ sub_zero t
    refine hlo.congr_left fun t ↦ ?_
    change rightCauchyGreen (Φ t) - rightCauchyGreen (Φ 0) -
        ((t - 0) • ((2 : ℝ) • S)) =
      rightCauchyGreen (Φ t) - (1 + (2 * t) • S)
    simp only [rightCauchyGreen_def, hΦ0, transpose_one, Matrix.mul_one, sub_zero, smul_smul,
      sub_sub]
    congr 2; rw [mul_comm]
  have hlog_o : (fun u : ℝ ↦ Real.log (1 + u) - u) =o[𝓝 (0 : ℝ)] (fun u : ℝ ↦ u) := by
    have h := hasDerivAt_iff_isLittleO_nhds_zero.mp (Real.hasDerivAt_log one_ne_zero)
    refine h.congr_left fun u ↦ ?_
    simp [Real.log_one]
  have hlam_diff_o : (fun t ↦
      (posSemidef_rightCauchyGreen (Φ t)).isHermitian.maxEigenvalue - (1 + (2 * t) * s))
      =o[l] (fun t : ℝ ↦ t) := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have h1 := (hl.trans nhdsWithin_le_nhds) (Asymptotics.isLittleO_iff.mp hC_o hε)
    filter_upwards [h1, hbranch] with t ht hbr
    have hweyl := (posSemidef_rightCauchyGreen (Φ t)).isHermitian.abs_maxEigenvalue_sub_le_l2_opNorm
      (isHermitian_iff_isSymm (A := 1 + (2 * t) • S).mpr (isSymm_one_add_smul hS (2 * t)))
    rw [hbr] at hweyl
    simpa only [Real.norm_eq_abs] using hweyl.trans ht
  have hlam_tends : Tendsto (fun t ↦
      (posSemidef_rightCauchyGreen (Φ t)).isHermitian.maxEigenvalue - 1) l (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ (2 * t) * s) l (𝓝 0) := by
      have htz : Tendsto (fun t : ℝ ↦ t) l (𝓝 0) := hl.trans nhdsWithin_le_nhds
      simpa using (htz.const_mul 2).mul_const s
    have h1 := hlam_diff_o.tendsto_zero_of_tendsto (hl.trans nhdsWithin_le_nhds)
    have hsum := h1.add h0
    rw [add_zero] at hsum
    exact hsum.congr fun t ↦ by ring
  have hlam_pos : ∀ᶠ t in l,
      0 < (posSemidef_rightCauchyGreen (Φ t)).isHermitian.maxEigenvalue := by
    filter_upwards [hlam_tends.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))]
      with t ht
    rw [Real.dist_eq, sub_zero, abs_lt] at ht
    linarith
  have hlog_err : (fun t ↦
      Real.log ((posSemidef_rightCauchyGreen (Φ t)).isHermitian.maxEigenvalue) - (2 * t) * s)
      =o[l] (fun t : ℝ ↦ t) := by
    have hcomp := hlog_o.comp_tendsto hlam_tends
    have hcomp' : (fun t ↦
        Real.log ((posSemidef_rightCauchyGreen (Φ t)).isHermitian.maxEigenvalue) -
          ((posSemidef_rightCauchyGreen (Φ t)).isHermitian.maxEigenvalue - 1)) =o[l]
        (fun t ↦ (posSemidef_rightCauchyGreen (Φ t)).isHermitian.maxEigenvalue - 1) :=
      hcomp.congr_left fun t ↦ by dsimp only [Function.comp_def]; ring_nf
    have hO : (fun t ↦
        (posSemidef_rightCauchyGreen (Φ t)).isHermitian.maxEigenvalue - 1) =O[l]
        (fun t : ℝ ↦ t) := by
      have h2s : (fun t : ℝ ↦ (2 * t) * s) =O[l] (fun t : ℝ ↦ t) := by
        rw [Asymptotics.isBigO_iff]
        refine ⟨2 * |s|, Eventually.of_forall fun t ↦ ?_⟩
        simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        nlinarith [abs_nonneg t, abs_nonneg s]
      exact (hlam_diff_o.isBigO.add h2s).congr_left fun t ↦ by ring
    exact ((hcomp'.trans_isBigO hO).add hlam_diff_o).congr_left fun t ↦ by ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hbound := Asymptotics.isLittleO_iff.mp hlog_err hε
  have hne : ∀ᶠ t in l, t ≠ 0 := hl self_mem_nhdsWithin
  filter_upwards [hbound, hsgn, hne, hlam_pos] with t ht hsgn_t htn hlp
  have htabs : 0 < |t| := abs_pos.mpr htn
  have hsq : sgn ^ 2 = 1 := by
    have hsq1 : (sgn * t) ^ 2 = |t| ^ 2 := congrArg (· ^ 2) hsgn_t
    rw [mul_pow, sq_abs] at hsq1
    exact mul_right_cancel₀ (pow_ne_zero 2 htn) (by simpa using hsq1)
  have hrew : ftle √((posSemidef_rightCauchyGreen (Φ t)).isHermitian.maxEigenvalue) |t| -
      sgn * s =
      (Real.log (posSemidef_rightCauchyGreen (Φ t)).isHermitian.maxEigenvalue -
        2 * t * s) / (2 * |t|) := by
    rw [ftle_def, Real.log_sqrt hlp.le, ← hsgn_t]
    have hsgn0 : sgn ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hsgn_t; exact htabs.ne hsgn_t
    have hrew1 : Real.log (posSemidef_rightCauchyGreen (Φ t)).isHermitian.maxEigenvalue / 2 /
        (sgn * t) - sgn * s =
        (Real.log (posSemidef_rightCauchyGreen (Φ t)).isHermitian.maxEigenvalue -
          2 * (sgn ^ 2 * t) * s) / (2 * (sgn * t)) := by
      field_simp [htn, hsgn0]
    rw [hsq, one_mul] at hrew1
    exact hrew1
  have hpos2 : 0 < 2 * |t| := by linarith
  rw [Real.dist_eq, hrew, abs_div, abs_of_pos hpos2, div_lt_iff₀ hpos2]
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at ht
  nlinarith

/-- **Forward-time infinitesimal FTLE limit (Nolan--Serra--Ross)**: for any differentiable matrix
family `Φ : ℝ → Matrix ι ι ℝ` with `Φ 0 = 1` and `HasDerivAt Φ D 0`, the forward-time FTLE
converges as `t → 0⁺` to the maximum eigenvalue `s_max` of `infinitesimalStrain D`. -/
theorem tendsto_ftle_maxEigenvalue_rightCauchyGreen_right {Φ : ℝ → Matrix ι ι ℝ}
    {D : Matrix ι ι ℝ} (hΦ0 : Φ 0 = 1) (hΦd : HasDerivAt Φ D 0) :
    Tendsto (fun t ↦
      ftle √((posSemidef_rightCauchyGreen (Φ t)).isHermitian.maxEigenvalue) |t|)
      (𝓝[>] (0 : ℝ))
      (𝓝 (isHermitian_iff_isSymm.mpr (isSymm_infinitesimalStrain D)).maxEigenvalue) := by
  have hl : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx
  have h := tendsto_ftle_branch_aux hΦ0 hΦd hl (s :=
    (isHermitian_iff_isSymm.mpr (isSymm_infinitesimalStrain D)).maxEigenvalue) (sgn := 1)
    (eventually_mem_nhdsWithin.mono fun t ht ↦ by rw [one_mul, abs_of_pos ht])
    (eventually_mem_nhdsWithin.mono fun t ht ↦
      maxEigenvalue_one_add_smul_of_nonneg (isSymm_infinitesimalStrain D) (by linarith [ht.out]))
  simpa only [one_mul] using h

/-- **Backward-time infinitesimal FTLE limit (Nolan--Serra--Ross)**: for any differentiable matrix
family `Φ : ℝ → Matrix ι ι ℝ` with `Φ 0 = 1` and `HasDerivAt Φ D 0`, the backward-time FTLE
converges as `t → 0⁻` to `-s_min`, where `s_min` is the minimum eigenvalue of
`infinitesimalStrain D`. -/
theorem tendsto_ftle_maxEigenvalue_rightCauchyGreen_left {Φ : ℝ → Matrix ι ι ℝ}
    {D : Matrix ι ι ℝ} (hΦ0 : Φ 0 = 1) (hΦd : HasDerivAt Φ D 0) :
    Tendsto (fun t ↦
      ftle √((posSemidef_rightCauchyGreen (Φ t)).isHermitian.maxEigenvalue) |t|)
      (𝓝[<] (0 : ℝ))
      (𝓝 (-(isHermitian_iff_isSymm.mpr (isSymm_infinitesimalStrain D)).minEigenvalue)) := by
  have hl : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 fun _ hx ↦ ne_of_lt hx
  have h := tendsto_ftle_branch_aux hΦ0 hΦd hl (s :=
    (isHermitian_iff_isSymm.mpr (isSymm_infinitesimalStrain D)).minEigenvalue) (sgn := -1)
    (eventually_mem_nhdsWithin.mono fun t ht ↦ by rw [neg_one_mul, abs_of_neg ht])
    (eventually_mem_nhdsWithin.mono fun t ht ↦
      maxEigenvalue_one_add_smul_of_nonpos (isSymm_infinitesimalStrain D) (by linarith [ht.out]))
  simpa only [neg_one_mul] using h

end InfinitesimalFTLE

/-! ### 4. Autonomous ODE Flow Specialization (`TauCeti.flowOfLipschitz`) -/

section FlowLimit

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [Nonempty ι] in
private lemma toEuclideanCLM_symm_eq (f : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    (toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm f =
      toEuclideanLin.symm (f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) := by
  apply toEuclideanLin.injective
  rw [toEuclideanLin.apply_symm_apply, ← coe_toEuclideanCLM_eq_toEuclideanLin,
    (toEuclideanCLM (n := ι) (𝕜 := ℝ)).apply_symm_apply]

omit [Nonempty ι] in
private lemma hasDerivAt_deformationMatrix_flowOfLipschitz {K : NNReal}
    {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v)
    (x₀ : EuclideanSpace ℝ ι) :
    HasDerivAt (fun t ↦ deformationMatrix (TauCeti.flowOfLipschitz v hv t) x₀)
      (deformationMatrix v x₀) 0 := by
  have hvar := TauCeti.hasDerivAt_fderiv_flowOfLipschitz hv hvs x₀ 0
  have h0 : TauCeti.flowOfLipschitz v hv 0 x₀ = x₀ :=
    (TauCeti.flowOfLipschitz v hv).map_zero_apply x₀
  have hf0 : fderiv ℝ (TauCeti.flowOfLipschitz v hv 0) x₀ =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) := by
    have hfun : TauCeti.flowOfLipschitz v hv 0 = id :=
      funext fun y ↦ (TauCeti.flowOfLipschitz v hv).map_zero_apply y
    rw [hfun, fderiv_id]
  rw [h0, hf0, ContinuousLinearMap.comp_id] at hvar
  let L : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) →L[ℝ] Matrix ι ι ℝ :=
    { toLinearMap := (toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm.toAlgEquiv.toLinearEquiv.toLinearMap
      cont := continuous_toEuclideanCLM_symm }
  have hcomp := L.hasFDerivAt.comp_hasDerivAt 0 hvar
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
  · rw [deformationMatrix_def]
    exact (toEuclideanCLM_symm_eq (fderiv ℝ (TauCeti.flowOfLipschitz v hv t) x₀)).symm
  · rw [deformationMatrix_def]
    exact (toEuclideanCLM_symm_eq (fderiv ℝ v x₀)).symm

omit [Nonempty ι] in
private lemma deformationMatrix_flowOfLipschitz_zero {K : NNReal}
    {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hv : LipschitzWith K v)
    (x₀ : EuclideanSpace ℝ ι) :
    deformationMatrix (TauCeti.flowOfLipschitz v hv 0) x₀ = 1 := by
  have hfun : TauCeti.flowOfLipschitz v hv 0 = id :=
    funext fun y ↦ (TauCeti.flowOfLipschitz v hv).map_zero_apply y
  rw [hfun, deformationMatrix_id]

/-- Forward-time infinitesimal FTLE limit for the flow of a globally Lipschitz `C¹` vector field
on `EuclideanSpace ℝ ι`: as `t → 0⁺`, the FTLE converges to the repulsion rate (maximum
eigenvalue of the Eulerian rate-of-strain tensor `infinitesimalStrain (deformationMatrix v x₀)`). -/
theorem tendsto_ftle_flowOfLipschitz_right {K : NNReal}
    {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v)
    (x₀ : EuclideanSpace ℝ ι) :
    Tendsto (fun t ↦ ftle √((posSemidef_rightCauchyGreen
      (deformationMatrix (TauCeti.flowOfLipschitz v hv t) x₀)).isHermitian.maxEigenvalue) |t|)
      (𝓝[>] (0 : ℝ))
      (𝓝 (isHermitian_iff_isSymm.mpr
        (isSymm_infinitesimalStrain (deformationMatrix v x₀))).maxEigenvalue) :=
  tendsto_ftle_maxEigenvalue_rightCauchyGreen_right
    (deformationMatrix_flowOfLipschitz_zero hv x₀)
    (hasDerivAt_deformationMatrix_flowOfLipschitz hv hvs x₀)

/-- Backward-time infinitesimal FTLE limit for the flow of a globally Lipschitz `C¹` vector field
on `EuclideanSpace ℝ ι`: as `t → 0⁻`, the FTLE converges to `-s_min`, minus the attraction rate
(minimum eigenvalue of the Eulerian rate-of-strain tensor
`infinitesimalStrain (deformationMatrix v x₀)`). -/
theorem tendsto_ftle_flowOfLipschitz_left {K : NNReal}
    {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v)
    (x₀ : EuclideanSpace ℝ ι) :
    Tendsto (fun t ↦ ftle √((posSemidef_rightCauchyGreen
      (deformationMatrix (TauCeti.flowOfLipschitz v hv t) x₀)).isHermitian.maxEigenvalue) |t|)
      (𝓝[<] (0 : ℝ))
      (𝓝 (-(isHermitian_iff_isSymm.mpr
        (isSymm_infinitesimalStrain (deformationMatrix v x₀))).minEigenvalue)) :=
  tendsto_ftle_maxEigenvalue_rightCauchyGreen_left
    (deformationMatrix_flowOfLipschitz_zero hv x₀)
    (hasDerivAt_deformationMatrix_flowOfLipschitz hv hvs x₀)

end FlowLimit

/-! ### 5. Non-Vacuity and Non-Normal Shear Witnesses on `Fin 2` -/

section Witnesses

/-- Non-vacuity witness on `Fin 2`: for `Φ(t) = diag(e^t, e^{-2t})`, the forward-time FTLE
limit as `t → 0⁺` is `1` and the backward-time FTLE limit as `t → 0⁻` is `-(-2) = 2`. -/
theorem ftle_limit_diagonal_fin_two_witness :
    let Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.diagonal ![Real.exp t, Real.exp (-2 * t)]
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -2]
    (isHermitian_iff_isSymm.mpr (isSymm_infinitesimalStrain D)).maxEigenvalue = 1 ∧
    -(isHermitian_iff_isSymm.mpr (isSymm_infinitesimalStrain D)).minEigenvalue = 2 ∧
    Tendsto (fun t ↦
      ftle √((posSemidef_rightCauchyGreen (Φ t)).isHermitian.maxEigenvalue) |t|)
      (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
    Tendsto (fun t ↦
      ftle √((posSemidef_rightCauchyGreen (Φ t)).isHermitian.maxEigenvalue) |t|)
      (𝓝[<] (0 : ℝ)) (𝓝 2) := by
  dsimp only
  set Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.diagonal ![Real.exp t, Real.exp (-2 * t)]
  set D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -2]
  have hsq9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hS_max : (isHermitian_iff_isSymm.mpr (isSymm_infinitesimalStrain D)).maxEigenvalue = 1 := by
    rw [maxEigenvalue_infinitesimalStrain_fin_two]; simp [D]; norm_num [hsq9]
  have hS_neg_min : -(isHermitian_iff_isSymm.mpr
      (isSymm_infinitesimalStrain D)).minEigenvalue = 2 := by
    rw [minEigenvalue_infinitesimalStrain_fin_two]; simp [D]; norm_num [hsq9]
  have hΦ0 : Φ 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Φ]
  have hΦd : HasDerivAt Φ D 0 := by
    have hdiag : ∀ i j : Fin 2, HasDerivAt (fun t ↦ Φ t i j) (D i j) 0 := by
      intro i j; fin_cases i <;> fin_cases j
      · simpa [Φ, D] using Real.hasDerivAt_exp 0
      · simpa [Φ, D] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa [Φ, D] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · have h2 := (hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)
        simpa [Φ, D] using h2.exp
    exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hdiag i j
  refine ⟨hS_max, hS_neg_min, ?_, ?_⟩
  · simpa only [hS_max] using tendsto_ftle_maxEigenvalue_rightCauchyGreen_right hΦ0 hΦd
  · simpa only [hS_neg_min] using tendsto_ftle_maxEigenvalue_rightCauchyGreen_left hΦ0 hΦd

/-- Non-normal shear witness on `Fin 2`: for `D = ![![0, 2], ![0, 0]]` (zero eigenvalues yet nonzero
shear), `infinitesimalStrain D` has eigenvalues `±1`, and the linear flow `Φ(t) = 1 + t • D`
attains forward FTLE limit `1` and backward FTLE limit `1`. -/
theorem ftle_limit_shear_fin_two_witness :
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 2], ![0, 0]]
    let Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ 1 + t • D
    (isHermitian_iff_isSymm.mpr (isSymm_infinitesimalStrain D)).maxEigenvalue = 1 ∧
    -(isHermitian_iff_isSymm.mpr (isSymm_infinitesimalStrain D)).minEigenvalue = 1 ∧
    Tendsto (fun t ↦
      ftle √((posSemidef_rightCauchyGreen (Φ t)).isHermitian.maxEigenvalue) |t|)
      (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
    Tendsto (fun t ↦
      ftle √((posSemidef_rightCauchyGreen (Φ t)).isHermitian.maxEigenvalue) |t|)
      (𝓝[<] (0 : ℝ)) (𝓝 1) := by
  dsimp only
  set D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 2], ![0, 0]]
  set Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ 1 + t • D
  have hS_max : (isHermitian_iff_isSymm.mpr (isSymm_infinitesimalStrain D)).maxEigenvalue = 1 := by
    rw [maxEigenvalue_infinitesimalStrain_fin_two]; simp [D]
  have hS_neg_min : -(isHermitian_iff_isSymm.mpr
      (isSymm_infinitesimalStrain D)).minEigenvalue = 1 := by
    rw [minEigenvalue_infinitesimalStrain_fin_two]; simp [D]
  have hΦ0 : Φ 0 = 1 := by simp [Φ]
  have hΦd : HasDerivAt Φ D 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const D).const_add (1 : Matrix (Fin 2) (Fin 2) ℝ)
    simpa [Φ] using h
  refine ⟨hS_max, hS_neg_min, ?_, ?_⟩
  · simpa only [hS_max] using tendsto_ftle_maxEigenvalue_rightCauchyGreen_right hΦ0 hΦd
  · simpa only [hS_neg_min] using tendsto_ftle_maxEigenvalue_rightCauchyGreen_left hΦ0 hΦd

end Witnesses

end Matrix
