/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.ContinuousLyapunov
public import PaperLib.Probability.StochasticPartialDifferentialEquation.OrnsteinUhlenbeck
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Finite-Dimensional Continuous and Discrete Ornstein–Uhlenbeck Covariances

Finite-dimensional continuous-time matrix Lyapunov equations with general (possibly non-symmetric)
drift, discrete-time matrix Ornstein–Uhlenbeck / Stein equations over `[RCLike 𝕜]`, and closed-form
scalar complex modal discrete Ornstein–Uhlenbeck covariances.

## Main declarations

* `Matrix.generalLyapunovMap`, `Matrix.generalLyapunovMap_of_isSymm`,
  `Matrix.generalLyapunovMap_smul_one_of_skew`, `Matrix.generalLyapunovMap_add_smul_one_of_skew`:
  general continuous-time matrix Lyapunov operator and hyperbolic–diffusive decoupling.
* `Matrix.posDef_add_transpose_iff_exists_coercive`, `Matrix.dotProduct_exp_neg_smul_mulVec_le`,
  `Matrix.norm_exp_neg_smul_le_of_coercive`, `Matrix.tendsto_exp_neg_smul_atTop_of_coercive`,
  `Matrix.duhamelCov`, `Matrix.stationaryDuhamelCov`, `Matrix.generalLyapunovMap_duhamelCov`,
  `Matrix.eq_of_generalLyapunovMap_eq_of_tendsto_exp`,
  `Matrix.existsUnique_generalLyapunovMap_of_posDef_add_transpose`,
  `Matrix.existsUnique_projected_generalLyapunovMap`,
  `Matrix.projected_generalLyapunovMap_smul_eq_iff`: coercivity, Duhamel covariance, and subspace
  Lyapunov uniqueness.
* `Matrix.discreteOUCov`, `Matrix.discreteOUCov_sub_conj`, `Matrix.stationaryDiscreteOUCov`,
  `Matrix.stationaryDiscreteOUCov_stein_eq`, `Matrix.eq_stationaryDiscreteOUCov_of_stein_eq`,
  `Matrix.existsUnique_stein_eq_of_norm_pow_le`, `Matrix.existsUnique_stein_eq_of_norm_lt_one`,
  `Matrix.discreteOULagCov`: discrete-time matrix OU / Stein theory and lag correlations.
* `ProbabilityTheory.scalarDiscreteOUVar`, `ProbabilityTheory.scalarDiscreteOUVar_eq`,
  `ProbabilityTheory.tendsto_scalarDiscreteOUVar_atTop`, `ProbabilityTheory.scalar_stein_eq_iff`,
  `ProbabilityTheory.scalarDiscreteOULagCov`,
  `ProbabilityTheory.scalarDiscreteOUVar_exp_sampling_eq_ouCovarianceOp`: scalar modal formulas and
  continuous-time sampling bridge.
* `Matrix.generalLyapunovMap_finTwo_nonsymm_witness`,
  `Matrix.discreteOUCov_finTwo_contraction_witness`, `Matrix.not_exists_stein_eq_finTwo_one`,
  `ProbabilityTheory.scalarDiscreteOUVar_unstable_witness`: concrete `Fin 2` and boundary witnesses.

## References

* Alejandro L. Garcia, John B. Bell, Andrew Nonaka, Ishan Srivastava, Daniel Ladiges, et al.,
  *An Introduction to Computational Fluctuating Hydrodynamics*, arXiv:2406.12157 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped Matrix NNReal

namespace Matrix

/-! ### 1. General Continuous-Time Matrix Lyapunov Operator -/

section GeneralLyapunovSemiring

variable {R m : Type*} [CommSemiring R] [Fintype m]

/-- The general (possibly non-symmetric) continuous-time matrix Lyapunov operator
`S ↦ L * S + S * Lᵀ` on `Matrix m m R` over any commutative semiring `R`. -/
def generalLyapunovMap (L : Matrix m m R) : Matrix m m R →ₗ[R] Matrix m m R :=
  mulLeftLinearMap m R L + mulRightLinearMap m R Lᵀ

theorem generalLyapunovMap_def (L : Matrix m m R) :
    generalLyapunovMap L = mulLeftLinearMap m R L + mulRightLinearMap m R Lᵀ := by rfl

@[simp, grind =]
theorem generalLyapunovMap_apply (L S : Matrix m m R) :
    generalLyapunovMap L S = L * S + S * Lᵀ := by simp [generalLyapunovMap_def]

/-- Additivity of `Matrix.generalLyapunovMap` in the drift matrix `L`. -/
theorem generalLyapunovMap_add_left (L₁ L₂ : Matrix m m R) :
    generalLyapunovMap (L₁ + L₂) = generalLyapunovMap L₁ + generalLyapunovMap L₂ := by
  refine LinearMap.ext fun S ↦ ?_
  simp only [generalLyapunovMap_apply, LinearMap.add_apply, transpose_add, Matrix.add_mul,
    Matrix.mul_add]
  exact add_add_add_comm _ _ _ _

/-- Scalar homogeneity of `Matrix.generalLyapunovMap` in the drift matrix `L`. -/
theorem generalLyapunovMap_smul_left (c : R) (L : Matrix m m R) :
    generalLyapunovMap (c • L) = c • generalLyapunovMap L := by
  ext S i j
  simp only [generalLyapunovMap_apply, LinearMap.smul_apply, transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_add]

/-- Transposing `generalLyapunovMap L S` transposes `S`. -/
theorem transpose_generalLyapunovMap (L S : Matrix m m R) :
    (generalLyapunovMap L S)ᵀ = generalLyapunovMap L Sᵀ := by
  simp only [generalLyapunovMap_apply, transpose_add, transpose_mul, transpose_transpose, add_comm]

/-- Symmetry of `S` is preserved by `Matrix.generalLyapunovMap L`. -/
theorem generalLyapunovMap_isSymm {L S : Matrix m m R} (hS : S.IsSymm) :
    (generalLyapunovMap L S).IsSymm := by rw [IsSymm, transpose_generalLyapunovMap, hS.eq]

/-- When `L` is symmetric, `Matrix.generalLyapunovMap L` coincides with `Matrix.lyapunovMap L`. -/
theorem generalLyapunovMap_of_isSymm {L : Matrix m m R} (hL : L.IsSymm) :
    generalLyapunovMap L = lyapunovMap L :=
  LinearMap.ext fun S ↦ by rw [generalLyapunovMap_apply, lyapunovMap_apply, hL.eq]

end GeneralLyapunovSemiring

section GeneralLyapunovRing

variable {R m : Type*} [CommRing R] [Fintype m]

/-- A skew-symmetric drift `L_Hᵀ = -L_H` annihilates every scalar multiple `c • 1`. -/
theorem generalLyapunovMap_smul_one_of_skew [DecidableEq m] {L_H : Matrix m m R}
    (hH : L_Hᵀ = -L_H) (c : R) : generalLyapunovMap L_H (c • (1 : Matrix m m R)) = 0 := by
  rw [generalLyapunovMap_apply, hH, Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, add_neg_cancel]

/-- **Hyperbolic–diffusive decoupling**: a skew-symmetric perturbation `L_Hᵀ = -L_H` drops out of
`generalLyapunovMap (L_H + L_D) (c • 1)`. -/
theorem generalLyapunovMap_add_smul_one_of_skew [DecidableEq m] {L_H L_D : Matrix m m R}
    (hH : L_Hᵀ = -L_H) (c : R) :
    generalLyapunovMap (L_H + L_D) (c • (1 : Matrix m m R)) =
      generalLyapunovMap L_D (c • (1 : Matrix m m R)) := by
  rw [generalLyapunovMap_add_left, LinearMap.add_apply, generalLyapunovMap_smul_one_of_skew hH c,
    zero_add]

end GeneralLyapunovRing

/-! ### 2. Coercivity, Matrix Exponential Decay, Duhamel Covariance, and Subspace Uniqueness -/

section CoercivityCharacterization

variable {m : Type*} [Fintype m]

private lemma dotProduct_transpose_mulVec_self (L : Matrix m m ℝ) (v : m → ℝ) :
    v ⬝ᵥ (Lᵀ *ᵥ v) = v ⬝ᵥ (L *ᵥ v) := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

private lemma dotProduct_add_transpose_mulVec (L : Matrix m m ℝ) (v : m → ℝ) :
    v ⬝ᵥ ((L + Lᵀ) *ᵥ v) = 2 * (v ⬝ᵥ (L *ᵥ v)) := by
  rw [add_mulVec, dotProduct_add, dotProduct_transpose_mulVec_self, two_mul]

/-- A real square matrix `L` has positive-definite symmetric part `L + Lᵀ` if and only if it is
uniformly coercive: there exists `γ > 0` with `γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (L *ᵥ v)` for all `v`. -/
theorem posDef_add_transpose_iff_exists_coercive (L : Matrix m m ℝ) :
    (L + Lᵀ).PosDef ↔ ∃ γ > 0, ∀ v : m → ℝ, γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (L *ᵥ v) := by
  classical
  constructor
  · intro hpos
    by_cases hne : Nonempty m
    · have hH : (L + Lᵀ).IsHermitian := hpos.isHermitian
      let d := hH.eigenvalues; let μ := Finset.univ.inf' Finset.univ_nonempty d
      have hμ_pos : 0 < μ :=
        (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hpos.eigenvalues_pos i
      refine ⟨μ / 2, by positivity, fun v ↦ ?_⟩
      set U : Matrix m m ℝ := (hH.eigenvectorUnitary : Matrix m m ℝ)
      have hspec : L + Lᵀ = U * diagonal d * Uᴴ := by
        simpa [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
          hH.spectral_theorem
      set w : m → ℝ := Uᴴ *ᵥ v
      have hvt : v ᵥ* U = w := by rw [← mulVec_transpose, ← conjTranspose_eq_transpose_of_trivial]
      have hUU : U * Uᴴ = 1 := by
        simpa [U, Matrix.star_eq_conjTranspose] using
          Unitary.coe_mul_star_self hH.eigenvectorUnitary
      have hw_dot : w ⬝ᵥ w = v ⬝ᵥ v := by
        calc w ⬝ᵥ w = (v ᵥ* U) ⬝ᵥ (Uᴴ *ᵥ v) := by rw [hvt]
          _ = v ⬝ᵥ v := by rw [← dotProduct_mulVec, mulVec_mulVec, hUU, one_mulVec]
      have hquad : v ⬝ᵥ ((L + Lᵀ) *ᵥ v) = ∑ i : m, d i * (w i * w i) := by
        rw [hspec, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, hvt, ← mulVec_mulVec]
        change w ⬝ᵥ (diagonal d *ᵥ w) = _
        simp only [dotProduct, mulVec_diagonal]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hle : μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((L + Lᵀ) *ᵥ v) := by
        rw [← hw_dot, hquad, dotProduct, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (Finset.inf'_le d (Finset.mem_univ i)) (mul_self_nonneg (w i))
      rw [dotProduct_add_transpose_mulVec] at hle; linarith
    · rw [not_nonempty_iff] at hne; exact ⟨1, zero_lt_one, fun v ↦ by simp [dotProduct]⟩
  · rintro ⟨γ, hγ, hL⟩
    refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun v hv ↦ ?_⟩
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_transpose,
        add_comm]
    · rw [star_trivial, dotProduct_add_transpose_mulVec]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      have hv_pos : 0 < v ⬝ᵥ v := Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
      nlinarith [hL v]

end CoercivityCharacterization

section CoercivityAndDuhamel

open scoped Matrix.Norms.L2Operator

variable {m : Type*} [Fintype m] [DecidableEq m]

private lemma hasDerivAt_exp_neg_smul (L : Matrix m m ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (-s • L)) ((-L) * NormedSpace.exp (-t • L)) t := by
  have hfun : (fun s : ℝ ↦ NormedSpace.exp (s • (-L))) = fun s ↦ NormedSpace.exp (-s • L) :=
    funext fun s ↦ by rw [smul_neg, neg_smul]
  simpa only [hfun, smul_neg, neg_smul] using hasDerivAt_exp_smul_const' (-L) t

private lemma hasDerivAt_exp_neg_smul_right (L : Matrix m m ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (-s • L)) (NormedSpace.exp (-t • L) * (-L)) t := by
  have hfun : (fun s : ℝ ↦ NormedSpace.exp (s • (-L))) = fun s ↦ NormedSpace.exp (-s • L) :=
    funext fun s ↦ by rw [smul_neg, neg_smul]
  simpa only [hfun, smul_neg, neg_smul] using hasDerivAt_exp_smul_const (-L) t

private lemma continuous_exp_neg_smul (L : Matrix m m ℝ) :
    Continuous (fun s : ℝ ↦ NormedSpace.exp (-s • L)) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_neg_smul L t).continuousAt

/-- Quadratic energy decay for `t ↦ exp (-t • L) *ᵥ v` under coercivity
`∀ v, γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (L *ᵥ v)`. -/
theorem dotProduct_exp_neg_smul_mulVec_le {L : Matrix m m ℝ} {γ : ℝ}
    (hL : ∀ v : m → ℝ, γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (L *ᵥ v)) {t : ℝ} (ht : 0 ≤ t) (v : m → ℝ) :
    (NormedSpace.exp (-t • L) *ᵥ v) ⬝ᵥ (NormedSpace.exp (-t • L) *ᵥ v) ≤
      Real.exp (-2 * γ * t) * (v ⬝ᵥ v) := by
  let u : ℝ → m → ℝ := fun s ↦ NormedSpace.exp (-s • L) *ᵥ v
  have hu_coord : ∀ (i : m) (s : ℝ), HasDerivAt (fun r : ℝ ↦ u r i) (-(L *ᵥ u s) i) s := by
    intro i s
    let φ : Matrix m m ℝ →ₗ[ℝ] ℝ :=
      ⟨⟨fun M ↦ (M *ᵥ v) i, fun _ _ ↦ by simp [add_mulVec]⟩, fun _ _ ↦ by simp [smul_mulVec]⟩
    refine (φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_exp_neg_smul L s)).congr_deriv ?_
    change (((-L) * NormedSpace.exp (-s • L)) *ᵥ v) i = -(L *ᵥ (NormedSpace.exp (-s • L) *ᵥ v)) i
    rw [neg_mul, neg_mulVec, ← mulVec_mulVec, Pi.neg_apply]
  let f : ℝ → ℝ := fun s ↦ u s ⬝ᵥ u s
  have hf : ∀ s : ℝ, HasDerivAt f (-2 * (u s ⬝ᵥ (L *ᵥ u s))) s := fun s ↦
    (HasDerivAt.fun_sum fun i _ ↦ (hu_coord i s).mul (hu_coord i s)).congr_deriv
      (by simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring)
  let g : ℝ → ℝ := fun s ↦ Real.exp (2 * γ * s) * f s
  have hg : ∀ s : ℝ, HasDerivAt g
      (Real.exp (2 * γ * s) * (2 * γ * f s - 2 * (u s ⬝ᵥ (L *ᵥ u s)))) s := fun s ↦
    ((by simpa using ((hasDerivAt_id' s).const_mul (2 * γ)).exp :
      HasDerivAt (fun r : ℝ ↦ Real.exp (2 * γ * r)) (Real.exp (2 * γ * s) * (2 * γ)) s).mul
      (hf s)).congr_deriv (by ring)
  have hg_anti : Antitone g :=
    antitone_of_deriv_nonpos (fun s ↦ (hg s).differentiableAt) fun s ↦ by
      rw [(hg s).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by dsimp [f]; linarith [hL (u s)])
  have hgt : g t ≤ v ⬝ᵥ v := by simpa [g, f, u, NormedSpace.exp_zero] using hg_anti ht
  calc
    f t = Real.exp (-2 * γ * t) * g t := by
        dsimp [g]; rw [← mul_assoc, ← Real.exp_add, show -2 * γ * t + 2 * γ * t = 0 by ring,
          Real.exp_zero, one_mul]
    _ ≤ Real.exp (-2 * γ * t) * (v ⬝ᵥ v) := mul_le_mul_of_nonneg_left hgt (Real.exp_nonneg _)

/-- Under coercivity `∀ v, γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (L *ᵥ v)`, `‖exp (-t • L)‖ ≤ exp (-γ * t)` for all
`t ≥ 0` in the $L^2$-operator norm. -/
theorem norm_exp_neg_smul_le_of_coercive {L : Matrix m m ℝ} {γ : ℝ}
    (hL : ∀ v : m → ℝ, γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (L *ᵥ v)) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (-t • L)‖ ≤ Real.exp (-γ * t) := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun x ↦ ?_
  have hnorm_eq : ∀ y : EuclideanSpace ℝ m, ‖y‖ ^ 2 = y.ofLp ⬝ᵥ y.ofLp := fun y ↦ by
    rw [EuclideanSpace.norm_sq_eq, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))).mp ?_
  rw [hnorm_eq, ofLp_toEuclideanCLM, mul_pow, hnorm_eq, ← Real.exp_natCast_mul,
    show (2 : ℕ) * (-γ * t) = -2 * γ * t by push_cast; ring]
  exact dotProduct_exp_neg_smul_mulVec_le hL ht x.ofLp

/-- Under positive coercivity `γ > 0`, `NormedSpace.exp (-t • L) → 0` as `t → ∞`. -/
theorem tendsto_exp_neg_smul_atTop_of_coercive {L : Matrix m m ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hL : ∀ v : m → ℝ, γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (L *ᵥ v)) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (-t • L)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hγ)).mpr
      tendsto_id))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact norm_exp_neg_smul_le_of_coercive hL ht

/-- If `L + Lᵀ` is positive definite, then `NormedSpace.exp (-t • L) → 0` as `t → ∞`. -/
theorem tendsto_exp_neg_smul_atTop_of_posDef_add_transpose {L : Matrix m m ℝ}
    (hL : (L + Lᵀ).PosDef) : Tendsto (fun t : ℝ ↦ NormedSpace.exp (-t • L)) atTop (𝓝 0) := by
  obtain ⟨γ, hγ, hcoer⟩ := (posDef_add_transpose_iff_exists_coercive L).mp hL
  exact tendsto_exp_neg_smul_atTop_of_coercive hγ hcoer

/-- The finite-horizon matrix Duhamel covariance integral
`∫ s in 0..t, exp ((s - t) • L) * Q * exp ((s - t) • Lᵀ)`. -/
noncomputable def duhamelCov (L Q : Matrix m m ℝ) (t : ℝ) : Matrix m m ℝ :=
  ∫ s in (0 : ℝ)..t, NormedSpace.exp ((s - t) • L) * Q * NormedSpace.exp ((s - t) • Lᵀ)

theorem duhamelCov_def (L Q : Matrix m m ℝ) (t : ℝ) :
    duhamelCov L Q t =
      ∫ s in (0 : ℝ)..t, NormedSpace.exp ((s - t) • L) * Q * NormedSpace.exp ((s - t) • Lᵀ) := by
  rfl

@[simp, grind =]
theorem duhamelCov_zero (L Q : Matrix m m ℝ) : duhamelCov L Q 0 = 0 := by simp [duhamelCov_def]

/-- Change-of-variables formula rewriting `Matrix.duhamelCov L Q t` on `[0, t]`. -/
theorem duhamelCov_eq_integral_neg (L Q : Matrix m m ℝ) (t : ℝ) :
    duhamelCov L Q t =
      ∫ u in (0 : ℝ)..t, NormedSpace.exp (-u • L) * Q * NormedSpace.exp (-u • Lᵀ) := by
  rw [duhamelCov_def]
  let f : ℝ → Matrix m m ℝ := fun y ↦ NormedSpace.exp (y • L) * Q * NormedSpace.exp (y • Lᵀ)
  exact (by simpa only [zero_sub, sub_self] using
    intervalIntegral.integral_comp_sub_right (a := 0) (b := t) f t :
    (∫ s in (0 : ℝ)..t, f (s - t)) = ∫ y in (-t)..(0 : ℝ), f y).trans
    (by simpa only [neg_zero] using intervalIntegral.integral_comp_neg (a := 0) (b := t) f :
      (∫ u in (0 : ℝ)..t, f (-u)) = ∫ y in (-t)..(0 : ℝ), f y).symm

/-- **Finite-horizon Lyapunov identity for `Matrix.duhamelCov`**:
`L * duhamelCov L Q t + duhamelCov L Q t * Lᵀ = Q - exp (-t • L) * Q * exp (-t • Lᵀ)`. -/
theorem generalLyapunovMap_duhamelCov (L Q : Matrix m m ℝ) (t : ℝ) :
    generalLyapunovMap L (duhamelCov L Q t) =
      Q - NormedSpace.exp (-t • L) * Q * NormedSpace.exp (-t • Lᵀ) := by
  let F : ℝ → Matrix m m ℝ := fun u ↦ NormedSpace.exp (-u • L) * Q * NormedSpace.exp (-u • Lᵀ)
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (-generalLyapunovMap L (F u)) u := fun u ↦
    (((hasDerivAt_exp_neg_smul L u).mul_const Q).mul
      (hasDerivAt_exp_neg_smul_right Lᵀ u)).congr_deriv
      (by simp only [F, generalLyapunovMap_apply, neg_mul, mul_neg, Matrix.mul_assoc, neg_add])
  have hF_cont : Continuous F :=
    ((continuous_exp_neg_smul L).mul continuous_const).mul (continuous_exp_neg_smul Lᵀ)
  let GCLM : Matrix m m ℝ →L[ℝ] Matrix m m ℝ := (generalLyapunovMap L).toContinuousLinearMap
  have hftc : -(∫ u in (0 : ℝ)..t, GCLM (F u)) = F t - Q := by
    have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hF_deriv u)
      ((GCLM.continuous.comp hF_cont).neg.intervalIntegrable 0 t)
    rw [intervalIntegral.integral_neg] at h0; simpa [F, GCLM, NormedSpace.exp_zero] using h0
  rw [duhamelCov_eq_integral_neg]
  change GCLM (∫ u in (0 : ℝ)..t, F u) = Q - F t
  rw [← GCLM.intervalIntegral_comp_comm (μ := volume) (hF_cont.intervalIntegrable 0 t)]
  exact (neg_eq_iff_eq_neg.mp hftc).trans (neg_sub _ _)

/-- For any solution `S` of `generalLyapunovMap L S = Q`,
`duhamelCov L Q t = S - exp (-t • L) * S * exp (-t • Lᵀ)`. -/
theorem duhamelCov_eq_sub_of_generalLyapunovMap_eq {L Q S : Matrix m m ℝ}
    (hS : generalLyapunovMap L S = Q) (t : ℝ) :
    duhamelCov L Q t = S - NormedSpace.exp (-t • L) * S * NormedSpace.exp (-t • Lᵀ) := by
  let G : ℝ → Matrix m m ℝ := fun u ↦ NormedSpace.exp (-u • L) * S * NormedSpace.exp (-u • Lᵀ)
  let F : ℝ → Matrix m m ℝ := fun u ↦ NormedSpace.exp (-u • L) * Q * NormedSpace.exp (-u • Lᵀ)
  have hG_deriv : ∀ u : ℝ, HasDerivAt G (-F u) u := fun u ↦ by
    refine (((hasDerivAt_exp_neg_smul_right L u).mul_const S).mul
      (hasDerivAt_exp_neg_smul Lᵀ u)).congr_deriv ?_
    have hSQ : L * S + S * Lᵀ = Q := by simpa only [generalLyapunovMap_apply] using hS
    dsimp only [F]; rw [← hSQ]
    simp only [Matrix.mul_add, Matrix.add_mul, mul_neg, neg_mul, Matrix.mul_assoc, neg_add]
  have hF_cont : Continuous F :=
    ((continuous_exp_neg_smul L).mul continuous_const).mul (continuous_exp_neg_smul Lᵀ)
  have hftc : -(∫ u in (0 : ℝ)..t, F u) = G t - S := by
    have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hG_deriv u)
      (hF_cont.neg.intervalIntegrable 0 t)
    rw [intervalIntegral.integral_neg] at h0; simpa [G, NormedSpace.exp_zero] using h0
  rw [duhamelCov_eq_integral_neg]; exact (neg_eq_iff_eq_neg.mp hftc).trans (neg_sub _ _)

/-- If `generalLyapunovMap L S = Q` and `exp (-t • L) → 0` as `t → ∞`, then
`duhamelCov L Q t → S`. -/
theorem tendsto_duhamelCov_of_generalLyapunovMap_eq {L Q S : Matrix m m ℝ}
    (hS : generalLyapunovMap L S = Q)
    (hL : Tendsto (fun t : ℝ ↦ NormedSpace.exp (-t • L)) atTop (𝓝 0)) :
    Tendsto (duhamelCov L Q) atTop (𝓝 S) := by
  let T : Matrix m m ℝ →L[ℝ] Matrix m m ℝ :=
    (transposeLinearEquiv m m ℝ ℝ).toLinearMap.toContinuousLinearMap
  have hL_T : Tendsto (fun t : ℝ ↦ NormedSpace.exp (-t • Lᵀ)) atTop (𝓝 0) :=
    (by simpa only [map_zero] using (T.continuous.tendsto 0).comp hL :
      Tendsto (T ∘ fun t : ℝ ↦ NormedSpace.exp (-t • L)) atTop (𝓝 0)).congr fun t ↦ by
      change (NormedSpace.exp (-t • L))ᵀ = _; rw [← exp_transpose, transpose_smul]
  exact (by simpa only [Matrix.zero_mul, Matrix.mul_zero, sub_zero] using
    tendsto_const_nhds.sub ((hL.mul tendsto_const_nhds).mul hL_T) :
    Tendsto (fun t : ℝ ↦ S - NormedSpace.exp (-t • L) * S * NormedSpace.exp (-t • Lᵀ))
      atTop (𝓝 S)).congr fun t ↦ (duhamelCov_eq_sub_of_generalLyapunovMap_eq hS t).symm

/-- **Uniqueness for the general continuous-time Lyapunov equation**: whenever
`exp (-t • L) → 0` as `t → ∞`, any two solutions `S₁, S₂` of `L * S + S * Lᵀ = Q` coincide. -/
theorem eq_of_generalLyapunovMap_eq_of_tendsto_exp {L Q S₁ S₂ : Matrix m m ℝ}
    (hS₁ : generalLyapunovMap L S₁ = Q) (hS₂ : generalLyapunovMap L S₂ = Q)
    (hL : Tendsto (fun t : ℝ ↦ NormedSpace.exp (-t • L)) atTop (𝓝 0)) : S₁ = S₂ :=
  tendsto_nhds_unique (tendsto_duhamelCov_of_generalLyapunovMap_eq hS₁ hL)
    (tendsto_duhamelCov_of_generalLyapunovMap_eq hS₂ hL)

/-- The improper stationary Duhamel covariance integral
`∫ u in Set.Ioi 0, exp (-u • L) * Q * exp (-u • Lᵀ)`. -/
noncomputable def stationaryDuhamelCov (L Q : Matrix m m ℝ) : Matrix m m ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), NormedSpace.exp (-u • L) * Q * NormedSpace.exp (-u • Lᵀ)

theorem stationaryDuhamelCov_def (L Q : Matrix m m ℝ) :
    stationaryDuhamelCov L Q =
      ∫ u in Set.Ioi (0 : ℝ), NormedSpace.exp (-u • L) * Q * NormedSpace.exp (-u • Lᵀ) := by rfl

/-- Under positive coercivity `γ > 0`, the Duhamel integrand is Bochner integrable on `(0, ∞)`. -/
theorem integrableOn_exp_mul_exp_transpose_Ioi_of_coercive {L : Matrix m m ℝ} (Q : Matrix m m ℝ)
    {γ : ℝ} (hγ : 0 < γ) (hL : ∀ v : m → ℝ, γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (L *ᵥ v)) :
    IntegrableOn (fun u : ℝ ↦ NormedSpace.exp (-u • L) * Q * NormedSpace.exp (-u • Lᵀ))
      (Set.Ioi (0 : ℝ)) volume := by
  have hcont : Continuous
      (fun u : ℝ ↦ NormedSpace.exp (-u • L) * Q * NormedSpace.exp (-u • Lᵀ)) :=
    ((continuous_exp_neg_smul L).mul continuous_const).mul (continuous_exp_neg_smul Lᵀ)
  refine ((integrableOn_exp_mul_Ioi (by linarith : -2 * γ < 0) 0).const_mul ‖Q‖).mono'
    hcont.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
  have h1 := norm_exp_neg_smul_le_of_coercive hL hu.le
  have h2 := norm_exp_neg_smul_le_of_coercive (L := Lᵀ)
    (fun v ↦ by rw [dotProduct_transpose_mulVec_self]; exact hL v) hu.le
  calc
    ‖NormedSpace.exp (-u • L) * Q * NormedSpace.exp (-u • Lᵀ)‖
        ≤ (‖NormedSpace.exp (-u • L)‖ * ‖Q‖) * ‖NormedSpace.exp (-u • Lᵀ)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (Real.exp (-γ * u) * ‖Q‖) * Real.exp (-γ * u) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2 (norm_nonneg _)
          (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
    _ = ‖Q‖ * Real.exp ((-2 * γ) * u) := by
        have hexp : Real.exp (-γ * u) * Real.exp (-γ * u) = Real.exp ((-2 * γ) * u) := by
          rw [← Real.exp_add]; congr 1; ring
        linear_combination ‖Q‖ * hexp

/-- Under positive coercivity `γ > 0`, `duhamelCov L Q t → stationaryDuhamelCov L Q` as `t → ∞`. -/
theorem tendsto_duhamelCov_atTop_of_coercive {L : Matrix m m ℝ} (Q : Matrix m m ℝ) {γ : ℝ}
    (hγ : 0 < γ) (hL : ∀ v : m → ℝ, γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (L *ᵥ v)) :
    Tendsto (duhamelCov L Q) atTop (𝓝 (stationaryDuhamelCov L Q)) :=
  (intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ))
    (integrableOn_exp_mul_exp_transpose_Ioi_of_coercive Q hγ hL) tendsto_id).congr
    fun t ↦ (duhamelCov_eq_integral_neg L Q t).symm

/-- Under positive coercivity `γ > 0`, `stationaryDuhamelCov L Q` solves `L * S + S * Lᵀ = Q`. -/
theorem generalLyapunovMap_stationaryDuhamelCov_of_coercive {L : Matrix m m ℝ} (Q : Matrix m m ℝ)
    {γ : ℝ} (hγ : 0 < γ) (hL : ∀ v : m → ℝ, γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (L *ᵥ v)) :
    generalLyapunovMap L (stationaryDuhamelCov L Q) = Q := by
  have hLexp := tendsto_exp_neg_smul_atTop_of_coercive hγ hL
  have hLTexp := tendsto_exp_neg_smul_atTop_of_coercive (L := Lᵀ) hγ fun v ↦ by
    rw [dotProduct_transpose_mulVec_self]; exact hL v
  exact tendsto_nhds_unique
    (((generalLyapunovMap L).toContinuousLinearMap.continuous.tendsto _).comp
      (tendsto_duhamelCov_atTop_of_coercive Q hγ hL))
    ((by simpa only [Matrix.zero_mul, Matrix.mul_zero, sub_zero] using
      tendsto_const_nhds.sub ((hLexp.mul tendsto_const_nhds).mul hLTexp) :
      Tendsto (fun t : ℝ ↦ Q - NormedSpace.exp (-t • L) * Q * NormedSpace.exp (-t • Lᵀ))
        atTop (𝓝 Q)).congr fun t ↦ (generalLyapunovMap_duhamelCov L Q t).symm)

end CoercivityAndDuhamel

section ProjectedLyapunov

variable {m : Type*} [Fintype m]

/-- **Existence and uniqueness for the general continuous-time Lyapunov equation** under
`(L + Lᵀ).PosDef`: there exists a unique `S` solving `L * S + S * Lᵀ = Q`. -/
theorem existsUnique_generalLyapunovMap_of_posDef_add_transpose {L : Matrix m m ℝ}
    (hL : (L + Lᵀ).PosDef) (Q : Matrix m m ℝ) :
    ∃! S : Matrix m m ℝ, generalLyapunovMap L S = Q := by
  classical
  obtain ⟨γ, hγ, hcoer⟩ := (posDef_add_transpose_iff_exists_coercive L).mp hL
  exact ⟨stationaryDuhamelCov L Q, generalLyapunovMap_stationaryDuhamelCov_of_coercive Q hγ hcoer,
    fun S hS ↦ eq_of_generalLyapunovMap_eq_of_tendsto_exp hS
      (generalLyapunovMap_stationaryDuhamelCov_of_coercive Q hγ hcoer)
      (tendsto_exp_neg_smul_atTop_of_coercive hγ hcoer)⟩

/-- **Orthogonal-projection subspace FDB uniqueness**: if `P` is a symmetric idempotent commuting
with `L`, `P * Q * P = Q`, and `L` is strictly positive on `range P`, then `L * S + S * Lᵀ = Q`
with `P * S * P = S` admits a unique solution `S`. -/
theorem existsUnique_projected_generalLyapunovMap {P L Q : Matrix m m ℝ}
    (hPs : Pᵀ = P) (hPi : P * P = P) (hPL : P * L = L * P) (hPQP : P * Q * P = Q)
    (hLpos : ∀ v : m → ℝ, P *ᵥ v = v → v ≠ 0 → 0 < v ⬝ᵥ (L *ᵥ v)) :
    ∃! S : Matrix m m ℝ, P * S * P = S ∧ generalLyapunovMap L S = Q := by
  classical
  set L_P : Matrix m m ℝ := P * L * P + (1 - P) with hLP_def
  have hP_sub : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPi, sub_self]
  have hsub_P : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPi, sub_self]
  have hLP_posDef : (L_P + L_Pᵀ).PosDef := by
    refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun v hv ↦ ?_⟩
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_transpose,
        add_comm]
    · rw [star_trivial, dotProduct_add_transpose_mulVec]
      let v₁ : m → ℝ := P *ᵥ v; let v₂ : m → ℝ := (1 - P) *ᵥ v
      have hv_split : v = v₁ + v₂ := by simp only [v₁, v₂, sub_mulVec, one_mulVec, add_sub_cancel]
      have hv₁₂ : v₁ ⬝ᵥ v₂ = 0 := by
        dsimp only [v₁, v₂]
        rw [← hPs, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, hPs, hP_sub, zero_mulVec,
          dotProduct_zero]
      have hquad : v ⬝ᵥ (L_P *ᵥ v) = v₁ ⬝ᵥ (L *ᵥ v₁) + v₂ ⬝ᵥ v₂ := by
        rw [hLP_def, add_mulVec, dotProduct_add,
          show v ⬝ᵥ ((P * L * P) *ᵥ v) = v₁ ⬝ᵥ (L *ᵥ v₁) by
            rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hPs,
              ← mulVec_mulVec],
          show v ⬝ᵥ ((1 - P) *ᵥ v) = v₂ ⬝ᵥ v₂ by
            change v ⬝ᵥ v₂ = v₂ ⬝ᵥ v₂; rw [hv_split, add_dotProduct, hv₁₂, zero_add]]
      rw [hquad]
      by_cases hv₁ : v₁ = 0
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp (show v₂ ≠ 0 from fun h0 ↦ hv (by
          rw [hv_split, hv₁, h0, add_zero]))
        have h2pos : 0 < v₂ ⬝ᵥ v₂ := Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v₂ j))
          ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
        rw [hv₁, zero_dotProduct]; linarith
      · have hnn : 0 ≤ v₂ ⬝ᵥ v₂ := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v₂ i)
        linarith [hLpos v₁ (by simp only [v₁, mulVec_mulVec, hPi]) hv₁]
  have hP_LP : P * L_P = L_P * P := by
    rw [hLP_def, Matrix.mul_add, Matrix.add_mul, hP_sub, hsub_P, add_zero, add_zero]
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P P, hPi]
  have hP_LPT : P * L_Pᵀ = L_Pᵀ * P := by
    simpa only [transpose_mul, hPs] using (congrArg transpose hP_LP).symm
  have hPT_L : P * Lᵀ = Lᵀ * P := by
    simpa only [transpose_mul, hPs] using (congrArg transpose hPL).symm
  have hLP_eq_L : ∀ S : Matrix m m ℝ, P * S * P = S →
      generalLyapunovMap L_P S = generalLyapunovMap L S := fun S hS ↦ by
    have hPS : P * S = S := by rw [← hS, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPi]
    have hSP : S * P = S := by rw [← hS, Matrix.mul_assoc, hPi]
    have h1 : L_P * S = L * S := by
      rw [hLP_def, Matrix.add_mul, ← hPS, ← Matrix.mul_assoc (1 - P) P S, hsub_P, Matrix.zero_mul,
        add_zero, Matrix.mul_assoc P L P, Matrix.mul_assoc P (L * P) (P * S), hPS, ← hPL,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPi, hPL, Matrix.mul_assoc, hPS]
    have h2 : S * L_Pᵀ = S * Lᵀ := by
      rw [show L_Pᵀ = P * Lᵀ * P + (1 - P) by
          rw [hLP_def, transpose_add, transpose_sub, transpose_one, hPs, transpose_mul,
            transpose_mul, hPs, Matrix.mul_assoc],
        Matrix.mul_add, ← hSP, Matrix.mul_assoc S P (1 - P), hP_sub, Matrix.mul_zero, add_zero,
        ← Matrix.mul_assoc (S * P) (P * Lᵀ) P, ← Matrix.mul_assoc (S * P) P Lᵀ,
        Matrix.mul_assoc S P P, hPi, hSP, Matrix.mul_assoc S Lᵀ P, ← hPT_L, ← Matrix.mul_assoc, hSP]
    rw [generalLyapunovMap_apply, generalLyapunovMap_apply, h1, h2]
  obtain ⟨S₀, hS₀_eq, hS₀_uniq⟩ :=
    existsUnique_generalLyapunovMap_of_posDef_add_transpose hLP_posDef Q
  have hS₀_proj : P * S₀ * P = S₀ := hS₀_uniq (P * S₀ * P) (by
    change generalLyapunovMap L_P (P * S₀ * P) = Q
    rw [generalLyapunovMap_apply,
      show L_P * (P * S₀ * P) + (P * S₀ * P) * L_Pᵀ = P * (L_P * S₀ + S₀ * L_Pᵀ) * P by
        have h1 : L_P * (P * S₀ * P) = P * (L_P * S₀) * P := by
          rw [← Matrix.mul_assoc L_P (P * S₀) P, ← Matrix.mul_assoc L_P P S₀, ← hP_LP,
            Matrix.mul_assoc P L_P S₀]
        have h2 : (P * S₀ * P) * L_Pᵀ = P * (S₀ * L_Pᵀ) * P := by
          rw [Matrix.mul_assoc (P * S₀) P L_Pᵀ, hP_LPT, ← Matrix.mul_assoc (P * S₀) L_Pᵀ P,
            Matrix.mul_assoc P S₀ L_Pᵀ]
        rw [h1, h2]
        conv_rhs => rw [Matrix.mul_add, Matrix.add_mul],
      ← generalLyapunovMap_apply, hS₀_eq, hPQP])
  exact ⟨S₀, ⟨hS₀_proj, by rwa [← hLP_eq_L S₀ hS₀_proj]⟩, fun S ⟨hS_proj, hS_eq⟩ ↦
    hS₀_uniq S (by change generalLyapunovMap L_P S = Q; rwa [hLP_eq_L S hS_proj])⟩

/-- **Symmetric scalar-multiple characterization on a projected subspace**: when `L` is symmetric
and `Q = (2 * c) • L` satisfies `P * Q * P = Q`, `S = c • P` is the unique (automatically
symmetric) solution of `P * S * P = S` and `L * S + S * Lᵀ = (2 * c) • L`. -/
theorem projected_generalLyapunovMap_smul_eq_iff {P L : Matrix m m ℝ} {c : ℝ}
    (hPs : Pᵀ = P) (hPi : P * P = P) (hPL : P * L = L * P) (hLsymm : L.IsSymm)
    (hPQP : P * ((2 * c) • L) * P = (2 * c) • L)
    (hLpos : ∀ v : m → ℝ, P *ᵥ v = v → v ≠ 0 → 0 < v ⬝ᵥ (L *ᵥ v)) (S : Matrix m m ℝ) :
    (P * S * P = S ∧ generalLyapunovMap L S = (2 * c) • L) ↔ S = c • P := by
  have hcP_proj : P * (c • P) * P = c • P := by rw [Matrix.mul_smul, Matrix.smul_mul, hPi, hPi]
  have hPL_eq : P * L = P * L * P := by
    conv_lhs => rw [← hPi, Matrix.mul_assoc, hPL, ← Matrix.mul_assoc]
  have hcP_eq : generalLyapunovMap L (c • P) = (2 * c) • L := by
    rw [generalLyapunovMap_apply, hLsymm.eq, Matrix.mul_smul, Matrix.smul_mul, ← hPL,
      ← two_smul ℝ (c • (P * L)), smul_smul, hPL_eq, ← Matrix.smul_mul, ← Matrix.mul_smul, hPQP]
  obtain ⟨S₀, _, huniq⟩ := existsUnique_projected_generalLyapunovMap hPs hPi hPL hPQP hLpos
  have hcP_eq_S₀ : c • P = S₀ := huniq (c • P) ⟨hcP_proj, hcP_eq⟩
  exact ⟨fun hS ↦ (huniq S hS).trans hcP_eq_S₀.symm, fun hS ↦ hS ▸ ⟨hcP_proj, hcP_eq⟩⟩

end ProjectedLyapunov

/-! ### 3. Discrete-Time Matrix Ornstein–Uhlenbeck / Stein Equation -/

section DiscreteOUAlgebra

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- The $n$-step discrete-time matrix Ornstein–Uhlenbeck covariance
`∑ k ∈ Finset.range n, G ^ k * Q * (G ^ k)ᴴ`. -/
def discreteOUCov (G Q : Matrix m m 𝕜) (n : ℕ) : Matrix m m 𝕜 :=
  ∑ k ∈ Finset.range n, G ^ k * Q * (G ^ k)ᴴ

theorem discreteOUCov_def (G Q : Matrix m m 𝕜) (n : ℕ) :
    discreteOUCov G Q n = ∑ k ∈ Finset.range n, G ^ k * Q * (G ^ k)ᴴ := by rfl

@[simp, grind =]
theorem discreteOUCov_zero (G Q : Matrix m m 𝕜) : discreteOUCov G Q 0 = 0 := by
  simp [discreteOUCov_def]

/-- Right-hand step recursion for `Matrix.discreteOUCov`. -/
theorem discreteOUCov_succ (G Q : Matrix m m 𝕜) (n : ℕ) :
    discreteOUCov G Q (n + 1) = discreteOUCov G Q n + G ^ n * Q * (G ^ n)ᴴ := by
  rw [discreteOUCov_def, Finset.sum_range_succ, ← discreteOUCov_def]

/-- Left-hand Lyapunov-step recursion for `Matrix.discreteOUCov`. -/
theorem discreteOUCov_succ_left (G Q : Matrix m m 𝕜) (n : ℕ) :
    discreteOUCov G Q (n + 1) = Q + G * discreteOUCov G Q n * Gᴴ := by
  rw [discreteOUCov_def, Finset.sum_range_succ', pow_zero, conjTranspose_one, Matrix.one_mul,
    Matrix.mul_one, add_comm, discreteOUCov_def, Matrix.mul_sum, Matrix.sum_mul]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
    rw [pow_succ', conjTranspose_mul]; simp only [Matrix.mul_assoc]

/-- Finite-horizon Stein telescoping identity: `S_n - G * S_n * Gᴴ = Q - G ^ n * Q * (G ^ n)ᴴ`. -/
theorem discreteOUCov_sub_conj (G Q : Matrix m m 𝕜) (n : ℕ) :
    discreteOUCov G Q n - G * discreteOUCov G Q n * Gᴴ = Q - G ^ n * Q * (G ^ n)ᴴ := by
  have h := (discreteOUCov_succ G Q n).symm.trans (discreteOUCov_succ_left G Q n)
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm Q, h, add_comm])

/-- If `Q` is Hermitian, then `Matrix.discreteOUCov G Q n` is Hermitian for every `n`. -/
theorem isHermitian_discreteOUCov {G Q : Matrix m m 𝕜} (hQ : Q.IsHermitian) (n : ℕ) :
    (discreteOUCov G Q n).IsHermitian := by
  rw [IsHermitian, discreteOUCov_def, conjTranspose_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hQ.eq, Matrix.mul_assoc]

/-- For any solution `S` of `S - G * S * Gᴴ = Q`, `discreteOUCov G Q n = S - G ^ n * S * (G ^ n)ᴴ`.
-/
theorem discreteOUCov_eq_sub_of_stein_eq {G Q S : Matrix m m 𝕜} (hS : S - G * S * Gᴴ = Q) (n : ℕ) :
    discreteOUCov G Q n = S - G ^ n * S * (G ^ n)ᴴ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [discreteOUCov_succ_left, ih, Matrix.mul_sub, Matrix.sub_mul, ← hS,
      show G * (G ^ n * S * (G ^ n)ᴴ) * Gᴴ = G ^ (n + 1) * S * (G ^ (n + 1))ᴴ by
        rw [pow_succ', conjTranspose_mul]; simp only [Matrix.mul_assoc]]
    abel

/-- The stationary discrete-time matrix Ornstein–Uhlenbeck covariance series
`∑' k : ℕ, G ^ k * Q * (G ^ k)ᴴ`. -/
noncomputable def stationaryDiscreteOUCov (G Q : Matrix m m 𝕜) : Matrix m m 𝕜 :=
  ∑' k : ℕ, G ^ k * Q * (G ^ k)ᴴ

theorem stationaryDiscreteOUCov_def (G Q : Matrix m m 𝕜) :
    stationaryDiscreteOUCov G Q = ∑' k : ℕ, G ^ k * Q * (G ^ k)ᴴ := by rfl

/-- When the covariance series is summable, `discreteOUCov G Q n → stationaryDiscreteOUCov G Q`. -/
theorem tendsto_discreteOUCov_atTop {G Q : Matrix m m 𝕜}
    (hsum : Summable (fun k : ℕ ↦ G ^ k * Q * (G ^ k)ᴴ)) :
    Tendsto (discreteOUCov G Q) atTop (𝓝 (stationaryDiscreteOUCov G Q)) :=
  hsum.hasSum.tendsto_sum_nat

/-- When the covariance series is summable, `stationaryDiscreteOUCov G Q` solves
`S - G * S * Gᴴ = Q`. -/
theorem stationaryDiscreteOUCov_stein_eq {G Q : Matrix m m 𝕜}
    (hsum : Summable (fun k : ℕ ↦ G ^ k * Q * (G ^ k)ᴴ)) :
    stationaryDiscreteOUCov G Q - G * stationaryDiscreteOUCov G Q * Gᴴ = Q := by
  have hcov := tendsto_discreteOUCov_atTop hsum
  exact tendsto_nhds_unique
    (hcov.sub ((tendsto_const_nhds (x := G).mul hcov).mul (tendsto_const_nhds (x := Gᴴ))))
    ((by simpa only [sub_zero] using tendsto_const_nhds.sub hsum.tendsto_atTop_zero :
      Tendsto (fun n : ℕ ↦ Q - G ^ n * Q * (G ^ n)ᴴ) atTop (𝓝 Q)).congr fun n ↦
        (discreteOUCov_sub_conj G Q n).symm)

/-- If `Q` is Hermitian and the covariance series is summable, then `stationaryDiscreteOUCov G Q`
is Hermitian. -/
theorem isHermitian_stationaryDiscreteOUCov {G Q : Matrix m m 𝕜} (hQ : Q.IsHermitian)
    (hsum : Summable (fun k : ℕ ↦ G ^ k * Q * (G ^ k)ᴴ)) :
    (stationaryDiscreteOUCov G Q).IsHermitian := by
  have hcov := tendsto_discreteOUCov_atTop hsum
  exact (tendsto_nhds_unique hcov (((continuous_star.tendsto _).comp hcov).congr fun n ↦
    (isHermitian_discreteOUCov hQ n).eq)).symm

/-- **Uniqueness for the discrete Stein equation**: whenever `G ^ n → 0`, any two solutions
`S₁, S₂` of `S - G * S * Gᴴ = Q` coincide. -/
theorem eq_of_stein_eq_of_tendsto_pow {G Q S₁ S₂ : Matrix m m 𝕜}
    (hS₁ : S₁ - G * S₁ * Gᴴ = Q) (hS₂ : S₂ - G * S₂ * Gᴴ = Q)
    (hG : Tendsto (fun n : ℕ ↦ G ^ n) atTop (𝓝 0)) : S₁ = S₂ := by
  have hGstar : Tendsto (fun n : ℕ ↦ (G ^ n)ᴴ) atTop (𝓝 0) := by
    simpa only [star_zero, Function.comp_def, Matrix.star_eq_conjTranspose] using
      (continuous_star.tendsto 0).comp hG
  have hlim : ∀ S, S - G * S * Gᴴ = Q → Tendsto (discreteOUCov G Q) atTop (𝓝 S) := fun S hS ↦
    (by simpa only [Matrix.zero_mul, Matrix.mul_zero, sub_zero] using
      tendsto_const_nhds.sub ((hG.mul tendsto_const_nhds).mul hGstar) :
      Tendsto (fun n : ℕ ↦ S - G ^ n * S * (G ^ n)ᴴ) atTop (𝓝 S)).congr fun n ↦
        (discreteOUCov_eq_sub_of_stein_eq hS n).symm
  exact tendsto_nhds_unique (hlim S₁ hS₁) (hlim S₂ hS₂)

/-- Under `G ^ n → 0` and summability of the covariance series, any solution `S` of
`S - G * S * Gᴴ = Q` equals `Matrix.stationaryDiscreteOUCov G Q`. -/
theorem eq_stationaryDiscreteOUCov_of_stein_eq {G Q S : Matrix m m 𝕜}
    (hS : S - G * S * Gᴴ = Q) (hG : Tendsto (fun n : ℕ ↦ G ^ n) atTop (𝓝 0))
    (hsum : Summable (fun k : ℕ ↦ G ^ k * Q * (G ^ k)ᴴ)) :
    S = stationaryDiscreteOUCov G Q :=
  eq_of_stein_eq_of_tendsto_pow hS (stationaryDiscreteOUCov_stein_eq hsum) hG

/-- The lag-$k$ stationary time-correlation matrix `G ^ k * S`. -/
def discreteOULagCov (G S : Matrix m m 𝕜) (k : ℕ) : Matrix m m 𝕜 := G ^ k * S

theorem discreteOULagCov_def (G S : Matrix m m 𝕜) (k : ℕ) :
    discreteOULagCov G S k = G ^ k * S := by rfl

@[simp, grind =]
theorem discreteOULagCov_zero (G S : Matrix m m 𝕜) : discreteOULagCov G S 0 = S := by
  simp [discreteOULagCov_def]

/-- Step recursion for `Matrix.discreteOULagCov`. -/
theorem discreteOULagCov_succ (G S : Matrix m m 𝕜) (k : ℕ) :
    discreteOULagCov G S (k + 1) = G * discreteOULagCov G S k := by
  rw [discreteOULagCov_def, discreteOULagCov_def, pow_succ', Matrix.mul_assoc]

end DiscreteOUAlgebra

section DiscreteOUAnalysis

open scoped Matrix.Norms.L2Operator

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- Exponential power decay `‖G ^ n‖ ≤ C * r ^ n` with `0 ≤ r < 1` implies `G ^ n → 0`. -/
theorem tendsto_pow_zero_of_norm_pow_le {G : Matrix m m 𝕜} {C r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hG : ∀ n : ℕ, ‖G ^ n‖ ≤ C * r ^ n) :
    Tendsto (fun n : ℕ ↦ G ^ n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hG
    (by simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul C)

/-- Exponential power decay `‖G ^ n‖ ≤ C * r ^ n` (`0 ≤ C`, `0 ≤ r < 1`) implies summability of
`k ↦ G ^ k * Q * (G ^ k)ᴴ`. -/
theorem summable_pow_mul_conjTranspose_of_norm_pow_le {G : Matrix m m 𝕜} (Q : Matrix m m 𝕜)
    {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1) (hG : ∀ n : ℕ, ‖G ^ n‖ ≤ C * r ^ n) :
    Summable (fun k : ℕ ↦ G ^ k * Q * (G ^ k)ᴴ) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)).mul_left (C ^ 2 * ‖Q‖)) fun k ↦ ?_
  have hGk := hG k
  calc
    ‖G ^ k * Q * (G ^ k)ᴴ‖ ≤ (‖G ^ k‖ * ‖Q‖) * ‖(G ^ k)ᴴ‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = (‖G ^ k‖ * ‖Q‖) * ‖G ^ k‖ := by rw [l2_opNorm_conjTranspose]
    _ ≤ (C * r ^ k * ‖Q‖) * (C * r ^ k) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hGk (norm_nonneg _)) hGk (norm_nonneg _)
          (mul_nonneg (mul_nonneg hC (pow_nonneg hr0 k)) (norm_nonneg _))
    _ = (C ^ 2 * ‖Q‖) * (r ^ 2) ^ k := by rw [← pow_mul, mul_comm 2 k, pow_mul]; ring

/-- **Existence and uniqueness for the discrete Stein equation** under `‖G ^ n‖ ≤ C * r ^ n`
(`0 ≤ C`, `0 ≤ r < 1`). -/
theorem existsUnique_stein_eq_of_norm_pow_le {G : Matrix m m 𝕜} (Q : Matrix m m 𝕜) {C r : ℝ}
    (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1) (hG : ∀ n : ℕ, ‖G ^ n‖ ≤ C * r ^ n) :
    ∃! S : Matrix m m 𝕜, S - G * S * Gᴴ = Q := by
  have hsum := summable_pow_mul_conjTranspose_of_norm_pow_le Q hC hr0 hr1 hG
  exact ⟨stationaryDiscreteOUCov G Q, stationaryDiscreteOUCov_stein_eq hsum,
    fun S hS ↦ eq_stationaryDiscreteOUCov_of_stein_eq hS
      (tendsto_pow_zero_of_norm_pow_le hr0 hr1 hG) hsum⟩

private lemma norm_pow_le_pow_norm {G : Matrix m m 𝕜} (n : ℕ) : ‖G ^ n‖ ≤ 1 * ‖G‖ ^ n := by
  rw [one_mul]; cases n with
  | zero =>
    rw [pow_zero, pow_zero, ← l2_opNorm_toEuclideanCLM, map_one]
    exact ContinuousLinearMap.norm_id_le
  | succ k => exact norm_pow_le' G (Nat.succ_pos k)

/-- Strict contraction `‖G‖ < 1` implies existence and uniqueness for `S - G * S * Gᴴ = Q`. -/
theorem existsUnique_stein_eq_of_norm_lt_one {G : Matrix m m 𝕜} (Q : Matrix m m 𝕜) (hG : ‖G‖ < 1) :
    ∃! S : Matrix m m 𝕜, S - G * S * Gᴴ = Q :=
  existsUnique_stein_eq_of_norm_pow_le Q zero_le_one (norm_nonneg G) hG norm_pow_le_pow_norm

/-- Exponential decay bound for `Matrix.discreteOULagCov`. -/
theorem norm_discreteOULagCov_le {G : Matrix m m 𝕜} (S : Matrix m m 𝕜) {C r : ℝ}
    (hG : ∀ n : ℕ, ‖G ^ n‖ ≤ C * r ^ n) (k : ℕ) :
    ‖discreteOULagCov G S k‖ ≤ C * ‖S‖ * r ^ k := by
  rw [discreteOULagCov_def]
  exact (norm_mul_le _ _).trans
    ((mul_le_mul_of_nonneg_right (hG k) (norm_nonneg S)).trans_eq (by ring))

/-- Under `‖G ^ n‖ ≤ C * r ^ n` with `0 ≤ r < 1`, `discreteOULagCov G S k → 0` as `k → ∞`. -/
theorem tendsto_discreteOULagCov_atTop {G : Matrix m m 𝕜} (S : Matrix m m 𝕜) {C r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hG : ∀ n : ℕ, ‖G ^ n‖ ≤ C * r ^ n) :
    Tendsto (discreteOULagCov G S) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (norm_discreteOULagCov_le S hG)
    (by simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (C * ‖S‖))

end DiscreteOUAnalysis

end Matrix

/-! ### 4. Scalar Complex Modal Discrete OU Variance and Continuous-Time Sampling Bridge -/

namespace ProbabilityTheory

section ScalarDiscreteOU

/-- The $n$-step variance `∑ k ∈ Finset.range n, ‖g‖ ^ (2 * k) * σsq` of a scalar complex modal
discrete-time Ornstein–Uhlenbeck recursion. -/
noncomputable def scalarDiscreteOUVar (g : ℂ) (σsq : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, ‖g‖ ^ (2 * k) * σsq

theorem scalarDiscreteOUVar_def (g : ℂ) (σsq : ℝ) (n : ℕ) :
    scalarDiscreteOUVar g σsq n = ∑ k ∈ Finset.range n, ‖g‖ ^ (2 * k) * σsq := by rfl

@[simp, grind =]
theorem scalarDiscreteOUVar_zero (g : ℂ) (σsq : ℝ) : scalarDiscreteOUVar g σsq 0 = 0 := by
  simp [scalarDiscreteOUVar_def]

/-- Step recursion for `ProbabilityTheory.scalarDiscreteOUVar`. -/
theorem scalarDiscreteOUVar_succ (g : ℂ) (σsq : ℝ) (n : ℕ) :
    scalarDiscreteOUVar g σsq (n + 1) = scalarDiscreteOUVar g σsq n + ‖g‖ ^ (2 * n) * σsq := by
  rw [scalarDiscreteOUVar_def, Finset.sum_range_succ, ← scalarDiscreteOUVar_def]

/-- Closed-form geometric evaluation of `ProbabilityTheory.scalarDiscreteOUVar` for `‖g‖ ≠ 1`. -/
theorem scalarDiscreteOUVar_eq {g : ℂ} (hg : ‖g‖ ≠ 1) (σsq : ℝ) (n : ℕ) :
    scalarDiscreteOUVar g σsq n = σsq * (1 - ‖g‖ ^ (2 * n)) / (1 - ‖g‖ ^ 2) := by
  have hsq_ne : ‖g‖ ^ 2 ≠ 1 := fun h ↦
    (sq_eq_one_iff.mp h).elim hg fun h1 ↦ by linarith [norm_nonneg g]
  rw [scalarDiscreteOUVar_def, ← Finset.sum_mul,
    show (fun k : ℕ ↦ ‖g‖ ^ (2 * k)) = fun k ↦ (‖g‖ ^ 2) ^ k from funext fun k ↦ pow_mul _ _ _,
    geom_sum_eq hsq_ne, ← pow_mul]
  have hden : 1 - ‖g‖ ^ 2 ≠ 0 := sub_ne_zero.mpr hsq_ne.symm
  have hden' : ‖g‖ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hsq_ne
  field_simp; ring

/-- For `‖g‖ < 1`, `scalarDiscreteOUVar g σsq n → σsq / (1 - ‖g‖ ^ 2)` as `n → ∞`. -/
theorem tendsto_scalarDiscreteOUVar_atTop {g : ℂ} (hg : ‖g‖ < 1) (σsq : ℝ) :
    Tendsto (scalarDiscreteOUVar g σsq) atTop (𝓝 (σsq / (1 - ‖g‖ ^ 2))) := by
  have hpow : Tendsto (fun n : ℕ ↦ ‖g‖ ^ (2 * n)) atTop (𝓝 0) := by
    simpa only [pow_mul] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) (by nlinarith [norm_nonneg g])
  exact (by simpa only [sub_zero, mul_one] using
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).const_mul σsq).div_const (1 - ‖g‖ ^ 2) :
    Tendsto (fun n : ℕ ↦ σsq * (1 - ‖g‖ ^ (2 * n)) / (1 - ‖g‖ ^ 2)) atTop
      (𝓝 (σsq / (1 - ‖g‖ ^ 2)))).congr fun n ↦ (scalarDiscreteOUVar_eq hg.ne σsq n).symm

/-- **Scalar Stein uniqueness**: for `‖g‖ ≠ 1`,
`s - ‖g‖ ^ 2 * s = σsq ↔ s = σsq / (1 - ‖g‖ ^ 2)`. -/
theorem scalar_stein_eq_iff {g : ℂ} (hg : ‖g‖ ≠ 1) (σsq s : ℝ) :
    s - ‖g‖ ^ 2 * s = σsq ↔ s = σsq / (1 - ‖g‖ ^ 2) := by
  have hden : 1 - ‖g‖ ^ 2 ≠ 0 := fun h ↦
    (sq_eq_one_iff.mp (by linarith)).elim hg fun h1 ↦ by linarith [norm_nonneg g]
  rw [show s - ‖g‖ ^ 2 * s = (1 - ‖g‖ ^ 2) * s by ring, eq_div_iff hden, mul_comm]

/-- Stationary lag-$m$ complex modal time correlation `g ^ m * (σsq / (1 - ‖g‖ ^ 2))`. -/
noncomputable def scalarDiscreteOULagCov (g : ℂ) (σsq : ℝ) (m : ℕ) : ℂ :=
  g ^ m * ((σsq / (1 - ‖g‖ ^ 2) : ℝ) : ℂ)

theorem scalarDiscreteOULagCov_def (g : ℂ) (σsq : ℝ) (m : ℕ) :
    scalarDiscreteOULagCov g σsq m = g ^ m * ((σsq / (1 - ‖g‖ ^ 2) : ℝ) : ℂ) := by rfl

@[simp, grind =]
theorem scalarDiscreteOULagCov_zero (g : ℂ) (σsq : ℝ) :
    scalarDiscreteOULagCov g σsq 0 = ((σsq / (1 - ‖g‖ ^ 2) : ℝ) : ℂ) := by
  simp [scalarDiscreteOULagCov_def]

/-- Step recursion for `ProbabilityTheory.scalarDiscreteOULagCov`. -/
theorem scalarDiscreteOULagCov_succ (g : ℂ) (σsq : ℝ) (m : ℕ) :
    scalarDiscreteOULagCov g σsq (m + 1) = g * scalarDiscreteOULagCov g σsq m := by
  rw [scalarDiscreteOULagCov_def, scalarDiscreteOULagCov_def, pow_succ', mul_assoc]

/-- Exact modulus of the lag-$m$ modal correlation for `‖g‖ < 1` and `0 ≤ σsq`. -/
theorem norm_scalarDiscreteOULagCov {g : ℂ} (hg : ‖g‖ < 1) {σsq : ℝ} (hσ : 0 ≤ σsq) (m : ℕ) :
    ‖scalarDiscreteOULagCov g σsq m‖ = ‖g‖ ^ m * (σsq / (1 - ‖g‖ ^ 2)) := by
  have hnn : 0 ≤ σsq / (1 - ‖g‖ ^ 2) := div_nonneg hσ (by nlinarith [norm_nonneg g])
  rw [scalarDiscreteOULagCov_def, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hnn]

/-- For `‖g‖ < 1`, the lag-$m$ modal correlation decays to `0` as `m → ∞`. -/
theorem tendsto_scalarDiscreteOULagCov_atTop {g : ℂ} (hg : ‖g‖ < 1) (σsq : ℝ) :
    Tendsto (scalarDiscreteOULagCov g σsq) atTop (𝓝 0) := by
  change Tendsto (fun m : ℕ ↦ g ^ m * ((σsq / (1 - ‖g‖ ^ 2) : ℝ) : ℂ)) atTop (𝓝 0)
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hg).mul_const ((σsq / (1 - ‖g‖ ^ 2) : ℝ) : ℂ)

/-- **Exact continuous-to-discrete Ornstein–Uhlenbeck sampling bridge**: sampling
`ProbabilityTheory.ouCovarianceOp` with decay rate `γ > 0` and diffusion `σ` at step `Δt > 0`
yields `g = exp (-γ * Δt)` and `σsq = ouCovarianceOp ... Δt 1`, matching the continuous covariance
at `n • Δt` and `ProbabilityTheory.stationaryOUCovarianceOp`. -/
theorem scalarDiscreteOUVar_exp_sampling_eq_ouCovarianceOp {γ : ℝ} (hγ : 0 < γ) (σ : ℝ)
    {Δt : ℝ≥0} (hΔt : 0 < Δt) (n : ℕ) :
    let T := (TauCeti.Semigroups.StronglyContinuousSemigroup.id ℝ).expShift γ
    let R := (σ ^ 2) • ContinuousLinearMap.id ℝ ℝ
    let g : ℂ := (Real.exp (-γ * (Δt : ℝ)) : ℂ)
    let σsq : ℝ := ouCovarianceOp T R Δt 1
    scalarDiscreteOUVar g σsq n = ouCovarianceOp T R (n • Δt) 1 ∧
      σsq / (1 - ‖g‖ ^ 2) = stationaryOUCovarianceOp T R 1 := by
  intro T R g σsq
  have hΔt_pos : (0 : ℝ) < (Δt : ℝ) := hΔt
  have hgnorm : ‖g‖ = Real.exp (-γ * (Δt : ℝ)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hg_lt : ‖g‖ < 1 := by rw [hgnorm, Real.exp_lt_one_iff]; nlinarith
  have hsq : ‖g‖ ^ 2 = Real.exp (-2 * γ * (Δt : ℝ)) := by
    rw [hgnorm, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hpow : ‖g‖ ^ (2 * n) = Real.exp (-2 * γ * ((n • Δt : ℝ≥0) : ℝ)) := by
    rw [hgnorm, ← Real.exp_natCast_mul, NNReal.coe_nsmul, nsmul_eq_mul]; congr 1; push_cast; ring
  have hσsq : σsq = σ ^ 2 / (2 * γ) * (1 - Real.exp (-2 * γ * (Δt : ℝ))) := by
    dsimp [σsq, T, R]; rw [ouCovarianceOp_expShift_id_real hγ σ Δt]; simp
  have hden_ne : 1 - Real.exp (-2 * γ * (Δt : ℝ)) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)).ne'
  refine ⟨?_, ?_⟩
  · rw [scalarDiscreteOUVar_eq hg_lt.ne, hσsq, hsq, hpow]; dsimp [T, R]
    rw [ouCovarianceOp_expShift_id_real hγ σ (n • Δt), smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, mul_one, mul_assoc, mul_div_assoc, mul_div_cancel_left₀ _ hden_ne,
      NNReal.coe_nsmul]
  · rw [hσsq, hsq]; dsimp [T, R]
    rw [stationaryOUCovarianceOp_expShift_id_real hγ σ, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, mul_one, mul_div_cancel_right₀ _ hden_ne]

end ScalarDiscreteOU

end ProbabilityTheory

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

namespace Matrix

section Witnesses

open scoped Matrix.Norms.L2Operator

/-- **Continuous-time non-symmetric `Fin 2` witness**: for `L = L_H + 1` with skew-symmetric
`L_H = [[0, 1], [-1, 0]]`, `L` is genuinely non-symmetric, `L + Lᵀ = 2 • 1` is positive definite,
`S = 1` uniquely solves `L * S + S * Lᵀ = 2 • 1`, and `duhamelCov L (2 • 1) t → 1`. -/
theorem generalLyapunovMap_finTwo_nonsymm_witness :
    let L_H : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 1 => (1 : ℝ) | 1, 0 => -1 | _, _ => 0
    let L : Matrix (Fin 2) (Fin 2) ℝ := L_H + 1
    L_Hᵀ = -L_H ∧ ¬ L.IsSymm ∧ (L + Lᵀ).PosDef ∧
      (∀ S : Matrix (Fin 2) (Fin 2) ℝ, generalLyapunovMap L S = (2 : ℝ) • 1 ↔ S = 1) ∧
      Tendsto (duhamelCov L ((2 : ℝ) • 1)) atTop (𝓝 1) := by
  intro L_H L
  have hH : L_Hᵀ = -L_H := by ext i j; fin_cases i <;> fin_cases j <;> simp [L_H]
  have hnsymm : ¬ L.IsSymm := fun h ↦ by
    have h01 := congrFun (congrFun h.eq 0) 1; norm_num [L, L_H] at h01
  have hsum : L + Lᵀ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    dsimp [L]; rw [transpose_add, transpose_one, hH]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [L_H]
  have hpos : (L + Lᵀ).PosDef := hsum ▸ PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have h1 : generalLyapunovMap L (1 : Matrix (Fin 2) (Fin 2) ℝ) = (2 : ℝ) • 1 := by
    simpa [L, two_smul] using
      generalLyapunovMap_add_smul_one_of_skew (L_D := (1 : Matrix (Fin 2) (Fin 2) ℝ)) hH 1
  have hLexp := tendsto_exp_neg_smul_atTop_of_posDef_add_transpose hpos
  exact ⟨hH, hnsymm, hpos, fun S ↦ ⟨fun hS ↦ eq_of_generalLyapunovMap_eq_of_tendsto_exp hS h1 hLexp,
    fun hS ↦ hS ▸ h1⟩, tendsto_duhamelCov_of_generalLyapunovMap_eq h1 hLexp⟩

/-- **Discrete-time `Fin 2` contraction witness**: for `G = (1 / 2) • 1` and `Q = (3 / 4) • 1`,
`‖G‖ < 1`, `stationaryDiscreteOUCov G Q = 1`, and `S = 1` uniquely solves `S - G * S * Gᴴ = Q`. -/
theorem discreteOUCov_finTwo_contraction_witness :
    let G : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := (3 / 4 : ℝ) • 1
    ‖G‖ < 1 ∧ stationaryDiscreteOUCov G Q = 1 ∧
      ∀ S : Matrix (Fin 2) (Fin 2) ℝ, S - G * S * Gᴴ = Q ↔ S = 1 := by
  intro G Q
  have h1_norm : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 := by
    rw [← l2_opNorm_toEuclideanCLM, map_one]; exact ContinuousLinearMap.norm_id_le
  have hG_norm : ‖G‖ < 1 := by
    dsimp [G]; rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith
  have h1_stein : (1 : Matrix (Fin 2) (Fin 2) ℝ) - G * 1 * Gᴴ = Q := by
    dsimp [G, Q]
    rw [Matrix.mul_one, conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, star_trivial]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  obtain ⟨_, _, huniq⟩ := existsUnique_stein_eq_of_norm_lt_one Q hG_norm
  have hsum := summable_pow_mul_conjTranspose_of_norm_pow_le Q zero_le_one (norm_nonneg G) hG_norm
    norm_pow_le_pow_norm
  exact ⟨hG_norm, (huniq _ (stationaryDiscreteOUCov_stein_eq hsum)).trans (huniq 1 h1_stein).symm,
    fun S ↦ ⟨fun hS ↦ (huniq S hS).trans (huniq 1 h1_stein).symm, fun hS ↦ hS ▸ h1_stein⟩⟩

/-- **Discrete-time unstable matrix witness**: for `G = 1` and `Q = 1` on `Fin 2`, no matrix `S`
solves `S - G * S * Gᴴ = Q`. -/
theorem not_exists_stein_eq_finTwo_one :
    ¬ ∃ S : Matrix (Fin 2) (Fin 2) ℝ,
      S - (1 : Matrix (Fin 2) (Fin 2) ℝ) * S * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᴴ = 1 := by
  rintro ⟨S, hS⟩; simp at hS

end Witnesses

end Matrix

namespace ProbabilityTheory

/-- **Scalar unstable boundary witness**: at `g = 1` (`‖g‖ = 1`) and `σsq = 1`, the $n$-step
variance grows linearly (`scalarDiscreteOUVar 1 1 n = n`), diverges to `+∞`, and no real scalar
solves `s - ‖1‖ ^ 2 * s = 1`. -/
theorem scalarDiscreteOUVar_unstable_witness :
    (∀ n : ℕ, scalarDiscreteOUVar 1 1 n = (n : ℝ)) ∧
      Tendsto (scalarDiscreteOUVar 1 1) atTop atTop ∧
      ¬ ∃ s : ℝ, s - ‖(1 : ℂ)‖ ^ 2 * s = 1 := by
  have hlin : ∀ n : ℕ, scalarDiscreteOUVar 1 1 n = (n : ℝ) := fun n ↦ by
    simp [scalarDiscreteOUVar_def]
  exact ⟨hlin, tendsto_natCast_atTop_atTop.congr fun n ↦ (hlin n).symm,
    fun ⟨s, hs⟩ ↦ by norm_num at hs⟩

end ProbabilityTheory
