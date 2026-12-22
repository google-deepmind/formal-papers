module

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Oblivious Subspace Embeddings and Sketched Gram Conditioning

This module develops the deterministic linear-algebraic and spectral conditioning theory of
$\varepsilon$-subspace embeddings $\Theta \in M_{s \times m}(\mathbb{K})$ on a subspace
$Y \le \ell^2(m, \mathbb{K})$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ (`[RCLike 𝕜]`):

1. **Subspace embeddings (`Matrix.IsSubspaceEmbedding`)**: two-sided squared Euclidean distortion
   bounds $(1 - \varepsilon)\|y\|_2^2 \le \|\Theta y\|_2^2 \le (1 + \varepsilon)\|y\|_2^2$ for
   $0 \le \varepsilon < 1$ and all $y \in Y$, square-root norm sandwiches, monotonicity in the
   subspace $Y$ and distortion parameter $\varepsilon$, injectivity on $Y$, and the identity
   embedding.
2. **Approximate inner-product preservation and bilinear spectral error bounds**: phase-rotated
   polarization and parallelogram bounds yielding
   $\|\langle y_1, y_2\rangle - \langle \Theta y_1, \Theta y_2\rangle\| \le
   \varepsilon \|y_1\|_2 \|y_2\|_2$
   uniformly over `ℝ` and `ℂ` (plus the real specialization), and the induced bilinear operator-norm
   bound $\|A^*(\Theta^* \Theta - I)B\|_{2 \to 2} \le \varepsilon \|A\|_{2 \to 2}\|B\|_{2 \to 2}$
   for matrices $A, B$ whose column spaces lie in $Y$.
3. **Sketched Gram conditioning and full-column-rank sketched least squares**: for
   $Q \in M_{m \times \ell}(\mathbb{K})$ with orthonormal columns ($Q^* Q = I_\ell$) and $\Theta$
   an $\varepsilon$-subspace embedding for $\mathrm{range}(Q)$, two-sided quadratic form bounds on
   the sketched Gram matrix $(\Theta Q)^*(\Theta Q) = Q^* \Theta^* \Theta Q$, positive definiteness
   and invertibility, the inverse spectral-norm bound
   $\|((\Theta Q)^*(\Theta Q))^{-1}\|_{2 \to 2} \le (1 - \varepsilon)^{-1}$, injectivity of
   $(\Theta Q)\mathrm{mulVec}$, closed-form Moore–Penrose pseudoinverse and normal equations,
   unique vector least-squares characterization, general Frobenius Pythagorean optimality, and
   sketched Frobenius normal-equation optimality and uniqueness.
4. **Non-vacuity and sharpness witnesses**: concrete `Fin 2` witnesses exhibiting a nontrivial
   subspace embedding with $0 < \varepsilon < 1$ and a nonzero rank-deficient matrix failing to be
   a subspace embedding of $\top$ for every $\varepsilon \in \mathbb{R}$.

## Main declarations

- `Matrix.IsSubspaceEmbedding`, `Matrix.isSubspaceEmbedding_def`,
  `Matrix.isSubspaceEmbedding_iff`, `Matrix.isSubspaceEmbedding_one`.
- `Matrix.IsSubspaceEmbedding.norm_inner_sub_le`, `Matrix.IsSubspaceEmbedding.abs_inner_sub_le`,
  `Matrix.IsSubspaceEmbedding.l2_opNorm_conjTranspose_mul_sub_one_mul_le`.
- `Matrix.IsSubspaceEmbedding.sketchedGram_quadratic_bounds`,
  `Matrix.IsSubspaceEmbedding.posDef_sketchedGram`,
  `Matrix.IsSubspaceEmbedding.posDef_conjTranspose_mul_sketchedGram`,
  `Matrix.IsSubspaceEmbedding.isUnit_sketchedGram`,
  `Matrix.IsSubspaceEmbedding.isUnit_conjTranspose_mul_sketchedGram`,
  `Matrix.IsSubspaceEmbedding.l2_opNorm_sketchedGram_inv_le`,
  `Matrix.IsSubspaceEmbedding.l2_opNorm_conjTranspose_mul_sketchedGram_inv_le`,
  `Matrix.IsSubspaceEmbedding.mulVec_injective_mul`,
  `Matrix.IsSubspaceEmbedding.pinv_mul_eq`,
  `Matrix.IsSubspaceEmbedding.pinv_mul_mul_eq_normal`,
  `Matrix.IsSubspaceEmbedding.isLeastSquaresSol_sketched_iff`,
  `Matrix.frobenius_norm_mul_sub_sq_eq_pinv`,
  `Matrix.frobenius_norm_mul_pinv_mul_sub_le`,
  `Matrix.IsSubspaceEmbedding.frobenius_sketched_leastSquares_le`,
  `Matrix.IsSubspaceEmbedding.frobenius_sketched_leastSquares_eq_iff`,
  `Matrix.IsSubspaceEmbedding.frobenius_sketched_leastSquares_normal_eq_iff`,
  `Matrix.IsSubspaceEmbedding.existsUnique_frobenius_sketched_leastSquares`.
- `Matrix.isSubspaceEmbedding_fin_two_diagonal`, `Matrix.exists_isSubspaceEmbedding_fin_two`,
  `Matrix.not_isSubspaceEmbedding_fin_two_proj`, `Matrix.exists_not_isSubspaceEmbedding_fin_two`.
-/

@[expose] public section

open scoped Matrix ComplexOrder InnerProductSpace

namespace Matrix

/-! ### Subspace embeddings and basic distortion API -/

section Defs

variable {s m 𝕜 : Type*} [RCLike 𝕜] [Fintype s] [Fintype m] [DecidableEq m]

/-- A matrix `Θ : Matrix s m 𝕜` is an `ε`-*subspace embedding* for a subspace
`Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)` if `0 ≤ ε < 1` and
`(1 - ε) * ‖y‖ ^ 2 ≤ ‖Θ.toEuclideanLin y‖ ^ 2 ≤ (1 + ε) * ‖y‖ ^ 2` for every `y ∈ Y`. -/
def IsSubspaceEmbedding (Θ : Matrix s m 𝕜) (Y : Submodule 𝕜 (EuclideanSpace 𝕜 m))
    (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ε < 1 ∧ ∀ y ∈ Y,
    (1 - ε) * ‖y‖ ^ 2 ≤ ‖Θ.toEuclideanLin y‖ ^ 2 ∧
      ‖Θ.toEuclideanLin y‖ ^ 2 ≤ (1 + ε) * ‖y‖ ^ 2

/-- Definitional unfolding of `Matrix.IsSubspaceEmbedding`. -/
theorem isSubspaceEmbedding_def (Θ : Matrix s m 𝕜) (Y : Submodule 𝕜 (EuclideanSpace 𝕜 m))
    (ε : ℝ) :
    Θ.IsSubspaceEmbedding Y ε ↔
      0 ≤ ε ∧ ε < 1 ∧ ∀ y ∈ Y,
        (1 - ε) * ‖y‖ ^ 2 ≤ ‖Θ.toEuclideanLin y‖ ^ 2 ∧
          ‖Θ.toEuclideanLin y‖ ^ 2 ≤ (1 + ε) * ‖y‖ ^ 2 :=
  Iff.rfl

/-- Simplification characterization of `Matrix.IsSubspaceEmbedding`. -/
@[simp, grind =]
theorem isSubspaceEmbedding_iff {Θ : Matrix s m 𝕜} {Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)}
    {ε : ℝ} :
    Θ.IsSubspaceEmbedding Y ε ↔
      0 ≤ ε ∧ ε < 1 ∧ ∀ y ∈ Y,
        (1 - ε) * ‖y‖ ^ 2 ≤ ‖Θ.toEuclideanLin y‖ ^ 2 ∧
          ‖Θ.toEuclideanLin y‖ ^ 2 ≤ (1 + ε) * ‖y‖ ^ 2 :=
  Iff.rfl

/-- The distortion parameter `ε` of a subspace embedding is nonnegative. -/
theorem IsSubspaceEmbedding.nonneg {Θ : Matrix s m 𝕜} {Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)}
    {ε : ℝ} (hΘ : Θ.IsSubspaceEmbedding Y ε) : 0 ≤ ε :=
  hΘ.1

/-- The distortion parameter `ε` of a subspace embedding is strictly less than `1`. -/
theorem IsSubspaceEmbedding.lt_one {Θ : Matrix s m 𝕜} {Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)}
    {ε : ℝ} (hΘ : Θ.IsSubspaceEmbedding Y ε) : ε < 1 :=
  hΘ.2.1

/-- The lower distortion factor `1 - ε` of a subspace embedding is strictly positive. -/
theorem IsSubspaceEmbedding.one_sub_pos {Θ : Matrix s m 𝕜} {Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)}
    {ε : ℝ} (hΘ : Θ.IsSubspaceEmbedding Y ε) : 0 < 1 - ε :=
  sub_pos.mpr hΘ.lt_one

/-- Lower squared-norm distortion bound `(1 - ε) * ‖y‖ ^ 2 ≤ ‖Θ y‖ ^ 2` for `y ∈ Y`. -/
theorem IsSubspaceEmbedding.le_norm_sq {Θ : Matrix s m 𝕜} {Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)}
    {ε : ℝ} (hΘ : Θ.IsSubspaceEmbedding Y ε) {y : EuclideanSpace 𝕜 m} (hy : y ∈ Y) :
    (1 - ε) * ‖y‖ ^ 2 ≤ ‖Θ.toEuclideanLin y‖ ^ 2 :=
  (hΘ.2.2 y hy).1

/-- Upper squared-norm distortion bound `‖Θ y‖ ^ 2 ≤ (1 + ε) * ‖y‖ ^ 2` for `y ∈ Y`. -/
theorem IsSubspaceEmbedding.norm_sq_le {Θ : Matrix s m 𝕜} {Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)}
    {ε : ℝ} (hΘ : Θ.IsSubspaceEmbedding Y ε) {y : EuclideanSpace 𝕜 m} (hy : y ∈ Y) :
    ‖Θ.toEuclideanLin y‖ ^ 2 ≤ (1 + ε) * ‖y‖ ^ 2 :=
  (hΘ.2.2 y hy).2

/-- Absolute squared-norm distortion bound `|‖Θ y‖ ^ 2 - ‖y‖ ^ 2| ≤ ε * ‖y‖ ^ 2` for `y ∈ Y`. -/
theorem IsSubspaceEmbedding.abs_norm_sq_sub_le {Θ : Matrix s m 𝕜}
    {Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)} {ε : ℝ} (hΘ : Θ.IsSubspaceEmbedding Y ε)
    {y : EuclideanSpace 𝕜 m} (hy : y ∈ Y) :
    |‖Θ.toEuclideanLin y‖ ^ 2 - ‖y‖ ^ 2| ≤ ε * ‖y‖ ^ 2 := by
  have hlo := hΘ.le_norm_sq hy
  have hhi := hΘ.norm_sq_le hy
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Lower Euclidean-norm distortion bound `√(1 - ε) * ‖y‖ ≤ ‖Θ y‖` for `y ∈ Y`. -/
theorem IsSubspaceEmbedding.sqrt_mul_norm_le {Θ : Matrix s m 𝕜}
    {Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)} {ε : ℝ} (hΘ : Θ.IsSubspaceEmbedding Y ε)
    {y : EuclideanSpace 𝕜 m} (hy : y ∈ Y) :
    Real.sqrt (1 - ε) * ‖y‖ ≤ ‖Θ.toEuclideanLin y‖ := by
  refine (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp ?_
  rw [mul_pow, Real.sq_sqrt hΘ.one_sub_pos.le]
  exact hΘ.le_norm_sq hy

/-- Upper Euclidean-norm distortion bound `‖Θ y‖ ≤ √(1 + ε) * ‖y‖` for `y ∈ Y`. -/
theorem IsSubspaceEmbedding.norm_le_sqrt_mul {Θ : Matrix s m 𝕜}
    {Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)} {ε : ℝ} (hΘ : Θ.IsSubspaceEmbedding Y ε)
    {y : EuclideanSpace 𝕜 m} (hy : y ∈ Y) :
    ‖Θ.toEuclideanLin y‖ ≤ Real.sqrt (1 + ε) * ‖y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (by linarith [hΘ.nonneg])]
  exact hΘ.norm_sq_le hy

/-- Restricting a subspace embedding from `Y` to any smaller subspace `Y' ≤ Y`. -/
theorem IsSubspaceEmbedding.mono {Θ : Matrix s m 𝕜} {Y Y' : Submodule 𝕜 (EuclideanSpace 𝕜 m)}
    {ε : ℝ} (hΘ : Θ.IsSubspaceEmbedding Y ε) (hY : Y' ≤ Y) :
    Θ.IsSubspaceEmbedding Y' ε :=
  ⟨hΘ.nonneg, hΘ.lt_one, fun y hy ↦ hΘ.2.2 y (hY hy)⟩

/-- Monotonicity of a subspace embedding in the distortion parameter `ε ≤ ε' < 1`. -/
theorem IsSubspaceEmbedding.mono_eps {Θ : Matrix s m 𝕜} {Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)}
    {ε ε' : ℝ} (hΘ : Θ.IsSubspaceEmbedding Y ε) (hε : ε ≤ ε') (hε' : ε' < 1) :
    Θ.IsSubspaceEmbedding Y ε' := by
  refine ⟨hΘ.nonneg.trans hε, hε', fun y hy ↦ ⟨?_, ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans (hΘ.le_norm_sq hy)
  · exact (hΘ.norm_sq_le hy).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

/-- A subspace embedding has trivial kernel on `Y`: `y ∈ Y` and `Θ y = 0` imply `y = 0`. -/
theorem IsSubspaceEmbedding.eq_zero_of_apply_eq_zero {Θ : Matrix s m 𝕜}
    {Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)} {ε : ℝ} (hΘ : Θ.IsSubspaceEmbedding Y ε)
    {y : EuclideanSpace 𝕜 m} (hy : y ∈ Y) (h0 : Θ.toEuclideanLin y = 0) :
    y = 0 := by
  have hle := hΘ.le_norm_sq hy
  rw [h0, norm_zero, zero_pow two_ne_zero] at hle
  have hnorm_sq : ‖y‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hΘ.one_sub_pos
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm_sq (sq_nonneg _)))

/-- A subspace embedding `Θ` acts injectively on `Y`. -/
theorem IsSubspaceEmbedding.injOn {Θ : Matrix s m 𝕜} {Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)}
    {ε : ℝ} (hΘ : Θ.IsSubspaceEmbedding Y ε) :
    Set.InjOn Θ.toEuclideanLin Y := fun x hx y hy hxy ↦ by
  have hsub : Θ.toEuclideanLin (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  exact sub_eq_zero.mp (hΘ.eq_zero_of_apply_eq_zero (Y.sub_mem hx hy) hsub)

/-- The identity matrix is an `ε`-subspace embedding for any subspace `Y` and `0 ≤ ε < 1`. -/
theorem isSubspaceEmbedding_one {Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)} {ε : ℝ}
    (h0 : 0 ≤ ε) (h1 : ε < 1) :
    (1 : Matrix m m 𝕜).IsSubspaceEmbedding Y ε := by
  refine ⟨h0, h1, fun y _ ↦ ?_⟩
  simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply]
  exact ⟨by nlinarith [sq_nonneg ‖y‖], by nlinarith [sq_nonneg ‖y‖]⟩

end Defs

/-! ### Approximate inner-product preservation and bilinear spectral error bounds -/

section InnerAndBilinear

variable {s m 𝕜 : Type*} [RCLike 𝕜] [Fintype s] [Fintype m] [DecidableEq m]

private lemma re_inner_polarization {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (a b : E) :
    4 * RCLike.re ⟪a, b⟫_𝕜 = ‖a + b‖ ^ 2 - ‖a - b‖ ^ 2 := by
  have hadd := norm_add_sq (𝕜 := 𝕜) a b
  have hsub := norm_sub_sq (𝕜 := 𝕜) a b
  linarith

private lemma parallelogram_sq {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (a b : E) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have hadd := norm_add_sq (𝕜 := 𝕜) a b
  have hsub := norm_sub_sq (𝕜 := 𝕜) a b
  linarith

private lemma norm_inner_sub_le_of_unit {Θ : Matrix s m 𝕜} {Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)}
    {ε : ℝ} (hΘ : Θ.IsSubspaceEmbedding Y ε) {u₁ u₂ : EuclideanSpace 𝕜 m}
    (hu₁ : u₁ ∈ Y) (hu₂ : u₂ ∈ Y) (hn₁ : ‖u₁‖ = 1) (hn₂ : ‖u₂‖ = 1) :
    ‖⟪u₁, u₂⟫_𝕜 - ⟪Θ.toEuclideanLin u₁, Θ.toEuclideanLin u₂⟫_𝕜‖ ≤ ε := by
  set d : 𝕜 := ⟪u₁, u₂⟫_𝕜 - ⟪Θ.toEuclideanLin u₁, Θ.toEuclideanLin u₂⟫_𝕜
  by_cases hd : d = 0
  · rw [hd, norm_zero]
    exact hΘ.nonneg
  · have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
    let ω : 𝕜 := ((‖d‖⁻¹ : ℝ) : 𝕜) * starRingEnd 𝕜 d
    have hω_norm : ‖ω‖ = 1 := by
      simp [ω, hdpos.ne']
    have hω_mul : ω * d = (‖d‖ : 𝕜) := by
      dsimp [ω]
      rw [mul_assoc, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul]
      exact congrArg (RCLike.ofReal (K := 𝕜)) (by field_simp [hdpos.ne'])
    let u₂' : EuclideanSpace 𝕜 m := ω • u₂
    have hu₂' : u₂' ∈ Y := Y.smul_mem ω hu₂
    have hn₂' : ‖u₂'‖ = 1 := by simp [u₂', norm_smul, hω_norm, hn₂]
    have hre_diff : RCLike.re ⟪u₁, u₂'⟫_𝕜 - RCLike.re ⟪Θ.toEuclideanLin u₁,
        Θ.toEuclideanLin u₂'⟫_𝕜 = ‖d‖ := by
      have hsub_eq :
          ⟪u₁, u₂'⟫_𝕜 - ⟪Θ.toEuclideanLin u₁, Θ.toEuclideanLin u₂'⟫_𝕜 = (‖d‖ : 𝕜) := by
        simp only [u₂', map_smul, inner_smul_right, ← mul_sub, d, hω_mul]
      calc RCLike.re ⟪u₁, u₂'⟫_𝕜 - RCLike.re ⟪Θ.toEuclideanLin u₁, Θ.toEuclideanLin u₂'⟫_𝕜
          = RCLike.re (⟪u₁, u₂'⟫_𝕜 - ⟪Θ.toEuclideanLin u₁, Θ.toEuclideanLin u₂'⟫_𝕜) := by
              rw [map_sub]
        _ = RCLike.re (‖d‖ : 𝕜) := congrArg RCLike.re hsub_eq
        _ = ‖d‖ := RCLike.ofReal_re ‖d‖
    have hpol₁ := re_inner_polarization (𝕜 := 𝕜) u₁ u₂'
    have hpol₂ := re_inner_polarization (𝕜 := 𝕜) (Θ.toEuclideanLin u₁) (Θ.toEuclideanLin u₂')
    rw [← map_add, ← map_sub] at hpol₂
    have hlo := hΘ.le_norm_sq (Y.add_mem hu₁ hu₂')
    have hhi := hΘ.norm_sq_le (Y.sub_mem hu₁ hu₂')
    have hpara := parallelogram_sq (𝕜 := 𝕜) u₁ u₂'
    rw [hn₁, hn₂'] at hpara
    nlinarith

/-- **Approximate inner-product preservation.** If `Θ` is an `ε`-subspace embedding for `Y` over
`𝕜 ∈ {ℝ, ℂ}`, then for all `y₁, y₂ ∈ Y`,
`‖⟪y₁, y₂⟫_𝕜 - ⟪Θ y₁, Θ y₂⟫_𝕜‖ ≤ ε * ‖y₁‖ * ‖y₂‖`. -/
theorem IsSubspaceEmbedding.norm_inner_sub_le {Θ : Matrix s m 𝕜}
    {Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)} {ε : ℝ} (hΘ : Θ.IsSubspaceEmbedding Y ε)
    {y₁ y₂ : EuclideanSpace 𝕜 m} (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y) :
    ‖⟪y₁, y₂⟫_𝕜 - ⟪Θ.toEuclideanLin y₁, Θ.toEuclideanLin y₂⟫_𝕜‖ ≤ ε * ‖y₁‖ * ‖y₂‖ := by
  by_cases hy₁0 : y₁ = 0
  · simp [hy₁0]
  by_cases hy₂0 : y₂ = 0
  · simp [hy₂0]
  have hn₁ : 0 < ‖y₁‖ := norm_pos_iff.mpr hy₁0
  have hn₂ : 0 < ‖y₂‖ := norm_pos_iff.mpr hy₂0
  let u₁ : EuclideanSpace 𝕜 m := ((‖y₁‖⁻¹ : ℝ) : 𝕜) • y₁
  let u₂ : EuclideanSpace 𝕜 m := ((‖y₂‖⁻¹ : ℝ) : 𝕜) • y₂
  have hu₁ : u₁ ∈ Y := Y.smul_mem _ hy₁
  have hu₂ : u₂ ∈ Y := Y.smul_mem _ hy₂
  have hnu₁ : ‖u₁‖ = 1 := by simp [u₁, norm_smul, hn₁.ne']
  have hnu₂ : ‖u₂‖ = 1 := by simp [u₂, norm_smul, hn₂.ne']
  have hy₁_eq : y₁ = (‖y₁‖ : 𝕜) • u₁ := by
    simp only [u₁, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hn₁.ne', RCLike.ofReal_one,
      one_smul]
  have hy₂_eq : y₂ = (‖y₂‖ : 𝕜) • u₂ := by
    simp only [u₂, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hn₂.ne', RCLike.ofReal_one,
      one_smul]
  have hscale :
      ⟪y₁, y₂⟫_𝕜 - ⟪Θ.toEuclideanLin y₁, Θ.toEuclideanLin y₂⟫_𝕜 =
        ((‖y₁‖ * ‖y₂‖ : ℝ) : 𝕜) *
          (⟪u₁, u₂⟫_𝕜 - ⟪Θ.toEuclideanLin u₁, Θ.toEuclideanLin u₂⟫_𝕜) := by
    conv_lhs => rw [hy₁_eq, hy₂_eq]
    simp only [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, RCLike.ofReal_mul]
    ring
  rw [hscale, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (mul_nonneg hn₁.le hn₂.le)]
  have hunit := norm_inner_sub_le_of_unit hΘ hu₁ hu₂ hnu₁ hnu₂
  calc ‖y₁‖ * ‖y₂‖ * ‖⟪u₁, u₂⟫_𝕜 - ⟪Θ.toEuclideanLin u₁, Θ.toEuclideanLin u₂⟫_𝕜‖
      ≤ ‖y₁‖ * ‖y₂‖ * ε := mul_le_mul_of_nonneg_left hunit (mul_nonneg hn₁.le hn₂.le)
    _ = ε * ‖y₁‖ * ‖y₂‖ := by ring

/-- Real specialization of approximate inner-product preservation: for `Θ : Matrix s m ℝ` an
`ε`-subspace embedding for `Y`, `|⟪y₁, y₂⟫_ℝ - ⟪Θ y₁, Θ y₂⟫_ℝ| ≤ ε * ‖y₁‖ * ‖y₂‖`. -/
theorem IsSubspaceEmbedding.abs_inner_sub_le {Θ : Matrix s m ℝ}
    {Y : Submodule ℝ (EuclideanSpace ℝ m)} {ε : ℝ} (hΘ : Θ.IsSubspaceEmbedding Y ε)
    {y₁ y₂ : EuclideanSpace ℝ m} (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y) :
    |⟪y₁, y₂⟫_ℝ - ⟪Θ.toEuclideanLin y₁, Θ.toEuclideanLin y₂⟫_ℝ| ≤ ε * ‖y₁‖ * ‖y₂‖ := by
  simpa only [Real.norm_eq_abs] using hΘ.norm_inner_sub_le hy₁ hy₂

open scoped Matrix.Norms.L2Operator in
/-- **Bilinear sketched error operator-norm bound.** If `Θ` is an `ε`-subspace embedding for `Y`
and both `A : Matrix m p 𝕜` and `B : Matrix m q 𝕜` have ranges contained in `Y`, then
`‖Aᴴ * (Θᴴ * Θ - 1) * B‖ ≤ ε * ‖A‖ * ‖B‖` in the Euclidean spectral operator norm. -/
theorem IsSubspaceEmbedding.l2_opNorm_conjTranspose_mul_sub_one_mul_le
    {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {Θ : Matrix s m 𝕜} {Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)} {ε : ℝ}
    (hΘ : Θ.IsSubspaceEmbedding Y ε)
    {A : Matrix m p 𝕜} {B : Matrix m q 𝕜}
    (hA : LinearMap.range A.toEuclideanLin ≤ Y)
    (hB : LinearMap.range B.toEuclideanLin ≤ Y) :
    ‖Aᴴ * (Θᴴ * Θ - 1) * B‖ ≤ ε * ‖A‖ * ‖B‖ := by
  classical
  let M : Matrix p q 𝕜 := Aᴴ * (Θᴴ * Θ - 1) * B
  change ‖M‖ ≤ ε * ‖A‖ * ‖B‖
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity [hΘ.nonneg]) fun x ↦ ?_
  change ‖M.toEuclideanLin x‖ ≤ ε * ‖A‖ * ‖B‖ * ‖x‖
  set v : EuclideanSpace 𝕜 p := M.toEuclideanLin x
  by_cases hv : v = 0
  · rw [hv, norm_zero]
    positivity [hΘ.nonneg]
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hinner :
      ⟪v, M.toEuclideanLin x⟫_𝕜 =
        -(⟪A.toEuclideanLin v, B.toEuclideanLin x⟫_𝕜 -
          ⟪Θ.toEuclideanLin (A.toEuclideanLin v), Θ.toEuclideanLin (B.toEuclideanLin x)⟫_𝕜) := by
    have hM : M.toEuclideanLin x =
        Aᴴ.toEuclideanLin (Θᴴ.toEuclideanLin (Θ.toEuclideanLin (B.toEuclideanLin x)) -
          B.toEuclideanLin x) := by
      simp only [M, toEuclideanLin, toLpLin_mul_same, map_sub, toLpLin_one, LinearMap.comp_apply,
        LinearMap.sub_apply, LinearMap.id_apply]
    rw [hM, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      inner_sub_right, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      neg_sub]
  have hAv : A.toEuclideanLin v ∈ Y := hA ⟨v, rfl⟩
  have hBx : B.toEuclideanLin x ∈ Y := hB ⟨x, rfl⟩
  have hAv_norm : ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := A.l2_opNorm_mulVec v
  have hBx_norm : ‖B.toEuclideanLin x‖ ≤ ‖B‖ * ‖x‖ := B.l2_opNorm_mulVec x
  have hε : 0 ≤ ε := hΘ.nonneg
  have hsq : ‖v‖ ^ 2 ≤ ε * ‖A‖ * ‖B‖ * ‖x‖ * ‖v‖ := by
    calc ‖v‖ ^ 2
        = ‖⟪v, v⟫_𝕜‖ := by
            rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
              abs_of_nonneg (norm_nonneg _)]
      _ = ‖⟪v, M.toEuclideanLin x⟫_𝕜‖ := rfl
      _ = ‖⟪A.toEuclideanLin v, B.toEuclideanLin x⟫_𝕜 -
            ⟪Θ.toEuclideanLin (A.toEuclideanLin v), Θ.toEuclideanLin (B.toEuclideanLin x)⟫_𝕜‖ := by
            rw [hinner, norm_neg]
      _ ≤ ε * ‖A.toEuclideanLin v‖ * ‖B.toEuclideanLin x‖ := hΘ.norm_inner_sub_le hAv hBx
      _ ≤ ε * (‖A‖ * ‖v‖) * (‖B‖ * ‖x‖) := by gcongr
      _ = ε * ‖A‖ * ‖B‖ * ‖x‖ * ‖v‖ := by ring
  nlinarith

end InnerAndBilinear

/-! ### General Frobenius matrix least-squares optimality -/

section FrobeniusLeastSquares

variable {s ℓ p 𝕜 : Type*} [RCLike 𝕜] [Fintype s] [Fintype ℓ] [Fintype p]

open scoped Matrix.Norms.Frobenius in
/-- **Pythagorean Frobenius decomposition for matrix least squares.** For any matrices
`A : Matrix s ℓ 𝕜`, `C : Matrix s p 𝕜`, and `X : Matrix ℓ p 𝕜`,
`‖A * X - C‖ ^ 2 = ‖A * (X - A.pinv * C)‖ ^ 2 + ‖A * (A.pinv * C) - C‖ ^ 2`. -/
theorem frobenius_norm_mul_sub_sq_eq_pinv (A : Matrix s ℓ 𝕜) (C : Matrix s p 𝕜)
    (X : Matrix ℓ p 𝕜) :
    ‖A * X - C‖ ^ 2 = ‖A * (X - A.pinv * C)‖ ^ 2 + ‖A * (A.pinv * C) - C‖ ^ 2 := by
  let X₀ : Matrix ℓ p 𝕜 := A.pinv * C
  have hdecomp : A * X - C = A * (X - X₀) + (A * X₀ - C) := by
    rw [Matrix.mul_sub]
    abel
  have horth : ⟪A * (X - X₀), A * X₀ - C⟫_𝕜 = 0 := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_mul]
    have hkill : Aᴴ * (A * X₀ - C) = 0 := by
      dsimp [X₀]
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        conjTranspose_mul_self_mul_pinv, sub_self]
    rw [Matrix.mul_assoc, hkill, Matrix.mul_zero, trace_zero]
  change ‖A * X - C‖ ^ 2 = ‖A * (X - X₀)‖ ^ 2 + ‖A * X₀ - C‖ ^ 2
  rw [hdecomp, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) _ _ horth,
    ← sq, ← sq]

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius optimality of `A.pinv * C`.** For any matrices `A : Matrix s ℓ 𝕜`,
`C : Matrix s p 𝕜`, and `X : Matrix ℓ p 𝕜`, `‖A * (A.pinv * C) - C‖ ≤ ‖A * X - C‖`. -/
theorem frobenius_norm_mul_pinv_mul_sub_le (A : Matrix s ℓ 𝕜) (C : Matrix s p 𝕜)
    (X : Matrix ℓ p 𝕜) :
    ‖A * (A.pinv * C) - C‖ ≤ ‖A * X - C‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_mul_sub_sq_eq_pinv A C X]
  exact le_add_of_nonneg_left (sq_nonneg _)

end FrobeniusLeastSquares

/-! ### Sketched Gram conditioning and full-column-rank sketched least squares -/

section SketchedGram

private lemma norm_sq_toEuclideanLin_of_orthonormal {m ℓ 𝕜 : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype ℓ] [DecidableEq ℓ] {Q : Matrix m ℓ 𝕜} (hQ : Qᴴ * Q = 1)
    (x : EuclideanSpace 𝕜 ℓ) :
    ‖Q.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
  classical
  have hinner := Q.inner_toEuclideanLin_toEuclideanLin 1 x
  simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one, hQ] at hinner
  have hre := congrArg RCLike.re hinner
  simpa only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] using hre

private lemma sketchedGram_eq {s m ℓ 𝕜 : Type*} [RCLike 𝕜] [Fintype s] [Fintype m]
    (Θ : Matrix s m 𝕜) (Q : Matrix m ℓ 𝕜) :
    (Θ * Q)ᴴ * (Θ * Q) = Qᴴ * Θᴴ * Θ * Q := by
  rw [conjTranspose_mul, ← Matrix.mul_assoc]

variable {s m ℓ 𝕜 : Type*} [RCLike 𝕜] [Fintype s] [Fintype m] [DecidableEq m]
  [Fintype ℓ] [DecidableEq ℓ]

/-- **Two-sided quadratic form bounds for the sketched Gram matrix.** If `Q` has orthonormal columns
(`Qᴴ * Q = 1`) and `Θ` is an `ε`-subspace embedding for `range Q`, then for every `x`,
`(1 - ε) * ‖x‖ ^ 2 ≤ re ⟪x, ((Θ * Q)ᴴ * (Θ * Q)) x⟫ ≤ (1 + ε) * ‖x‖ ^ 2`. -/
theorem IsSubspaceEmbedding.sketchedGram_quadratic_bounds {Θ : Matrix s m 𝕜} {Q : Matrix m ℓ 𝕜}
    {ε : ℝ} (hΘ : Θ.IsSubspaceEmbedding (LinearMap.range Q.toEuclideanLin) ε)
    (hQ : Qᴴ * Q = 1) (x : EuclideanSpace 𝕜 ℓ) :
    (1 - ε) * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, ((Θ * Q)ᴴ * (Θ * Q)).toEuclideanLin x⟫_𝕜 ∧
      RCLike.re ⟪x, ((Θ * Q)ᴴ * (Θ * Q)).toEuclideanLin x⟫_𝕜 ≤ (1 + ε) * ‖x‖ ^ 2 := by
  classical
  have hquad : RCLike.re ⟪x, ((Θ * Q)ᴴ * (Θ * Q)).toEuclideanLin x⟫_𝕜 =
      ‖Θ.toEuclideanLin (Q.toEuclideanLin x)‖ ^ 2 := by
    have hinner := (Θ * Q).inner_toEuclideanLin_toEuclideanLin 1 x
    simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one] at hinner
    have hre := congrArg RCLike.re hinner.symm
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] at hre
    simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using hre
  rw [hquad, ← norm_sq_toEuclideanLin_of_orthonormal hQ x]
  exact hΘ.2.2 (Q.toEuclideanLin x) ⟨x, rfl⟩

/-- The sketched Gram matrix `(Θ * Q)ᴴ * (Θ * Q)` is Hermitian positive definite when `Qᴴ * Q = 1`
and `Θ` is an `ε`-subspace embedding for `range Q`. -/
theorem IsSubspaceEmbedding.posDef_sketchedGram {Θ : Matrix s m 𝕜} {Q : Matrix m ℓ 𝕜} {ε : ℝ}
    (hΘ : Θ.IsSubspaceEmbedding (LinearMap.range Q.toEuclideanLin) ε) (hQ : Qᴴ * Q = 1) :
    ((Θ * Q)ᴴ * (Θ * Q)).PosDef := by
  have hH : ((Θ * Q)ᴴ * (Θ * Q)).IsHermitian := isHermitian_conjTranspose_mul_self (Θ * Q)
  refine PosDef.of_dotProduct_mulVec_pos hH fun v hv ↦ ?_
  let x : EuclideanSpace 𝕜 ℓ := WithLp.toLp 2 v
  have hx : x ≠ 0 := fun h ↦ hv (by simpa [x] using congrArg WithLp.ofLp h)
  have hdot : star v ⬝ᵥ ((Θ * Q)ᴴ * (Θ * Q)) *ᵥ v =
      ⟪x, ((Θ * Q)ᴴ * (Θ * Q)).toEuclideanLin x⟫_𝕜 := by
    simp only [x, PiLp.inner_apply, toEuclideanLin, toLpLin_toLp, RCLike.inner_apply', dotProduct,
      Pi.star_apply, RCLike.star_def]
  have hre : 0 < RCLike.re (star v ⬝ᵥ ((Θ * Q)ᴴ * (Θ * Q)) *ᵥ v) := by
    rw [hdot]
    exact lt_of_lt_of_le (mul_pos hΘ.one_sub_pos (sq_pos_of_pos (norm_pos_iff.mpr hx)))
      (hΘ.sketchedGram_quadratic_bounds hQ x).1
  exact RCLike.pos_iff.mpr ⟨hre, hH.im_star_dotProduct_mulVec_self v⟩

/-- Expanded-product form of `IsSubspaceEmbedding.posDef_sketchedGram`: `Qᴴ * Θᴴ * Θ * Q` is
Hermitian positive definite. -/
theorem IsSubspaceEmbedding.posDef_conjTranspose_mul_sketchedGram {Θ : Matrix s m 𝕜}
    {Q : Matrix m ℓ 𝕜} {ε : ℝ}
    (hΘ : Θ.IsSubspaceEmbedding (LinearMap.range Q.toEuclideanLin) ε) (hQ : Qᴴ * Q = 1) :
    (Qᴴ * Θᴴ * Θ * Q).PosDef := by
  rw [← sketchedGram_eq]
  exact hΘ.posDef_sketchedGram hQ

/-- The sketched Gram matrix `(Θ * Q)ᴴ * (Θ * Q)` is nonsingular (`IsUnit`). -/
theorem IsSubspaceEmbedding.isUnit_sketchedGram {Θ : Matrix s m 𝕜} {Q : Matrix m ℓ 𝕜} {ε : ℝ}
    (hΘ : Θ.IsSubspaceEmbedding (LinearMap.range Q.toEuclideanLin) ε) (hQ : Qᴴ * Q = 1) :
    IsUnit ((Θ * Q)ᴴ * (Θ * Q)) :=
  (hΘ.posDef_sketchedGram hQ).isUnit

/-- Expanded-product form of `IsSubspaceEmbedding.isUnit_sketchedGram`: `Qᴴ * Θᴴ * Θ * Q` is
nonsingular (`IsUnit`). -/
theorem IsSubspaceEmbedding.isUnit_conjTranspose_mul_sketchedGram {Θ : Matrix s m 𝕜}
    {Q : Matrix m ℓ 𝕜} {ε : ℝ}
    (hΘ : Θ.IsSubspaceEmbedding (LinearMap.range Q.toEuclideanLin) ε) (hQ : Qᴴ * Q = 1) :
    IsUnit (Qᴴ * Θᴴ * Θ * Q) :=
  (hΘ.posDef_conjTranspose_mul_sketchedGram hQ).isUnit

open scoped Matrix.Norms.L2Operator in
/-- **Inverse sketched Gram spectral-norm bound.** Under `Qᴴ * Q = 1` and `Θ` an `ε`-subspace
embedding for `range Q`, `‖((Θ * Q)ᴴ * (Θ * Q))⁻¹‖ ≤ (1 - ε)⁻¹`. -/
theorem IsSubspaceEmbedding.l2_opNorm_sketchedGram_inv_le {Θ : Matrix s m 𝕜} {Q : Matrix m ℓ 𝕜}
    {ε : ℝ} (hΘ : Θ.IsSubspaceEmbedding (LinearMap.range Q.toEuclideanLin) ε) (hQ : Qᴴ * Q = 1) :
    ‖((Θ * Q)ᴴ * (Θ * Q))⁻¹‖ ≤ (1 - ε)⁻¹ := by
  let M : Matrix ℓ ℓ 𝕜 := (Θ * Q)ᴴ * (Θ * Q)
  have hdet : IsUnit M.det := (isUnit_iff_isUnit_det M).mp (hΘ.isUnit_sketchedGram hQ)
  have hMM : M * M⁻¹ = 1 := mul_nonsing_inv M hdet
  change ‖M⁻¹‖ ≤ (1 - ε)⁻¹
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hΘ.one_sub_pos.le) fun x ↦ ?_
  change ‖M⁻¹.toEuclideanLin x‖ ≤ (1 - ε)⁻¹ * ‖x‖
  set y : EuclideanSpace 𝕜 ℓ := M⁻¹.toEuclideanLin x
  by_cases hy : y = 0
  · rw [hy, norm_zero]
    exact mul_nonneg (inv_nonneg.mpr hΘ.one_sub_pos.le) (norm_nonneg x)
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hMy : M.toEuclideanLin y = x := by
    simp only [y, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hMM, toLpLin_one,
      LinearMap.id_apply]
  have hlo := (hΘ.sketchedGram_quadratic_bounds hQ y).1
  change (1 - ε) * ‖y‖ ^ 2 ≤ RCLike.re ⟪y, M.toEuclideanLin y⟫_𝕜 at hlo
  rw [hMy] at hlo
  have hcs : RCLike.re ⟪y, x⟫_𝕜 ≤ ‖y‖ * ‖x‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm y x)
  have hprod : (1 - ε) * ‖y‖ ≤ ‖x‖ := by nlinarith [hlo, hcs, hypos]
  exact (le_inv_mul_iff₀ hΘ.one_sub_pos).mpr hprod

open scoped Matrix.Norms.L2Operator in
/-- Expanded-product form of `IsSubspaceEmbedding.l2_opNorm_sketchedGram_inv_le`:
`‖(Qᴴ * Θᴴ * Θ * Q)⁻¹‖ ≤ (1 - ε)⁻¹`. -/
theorem IsSubspaceEmbedding.l2_opNorm_conjTranspose_mul_sketchedGram_inv_le
    {Θ : Matrix s m 𝕜} {Q : Matrix m ℓ 𝕜} {ε : ℝ}
    (hΘ : Θ.IsSubspaceEmbedding (LinearMap.range Q.toEuclideanLin) ε) (hQ : Qᴴ * Q = 1) :
    ‖(Qᴴ * Θᴴ * Θ * Q)⁻¹‖ ≤ (1 - ε)⁻¹ := by
  rw [← sketchedGram_eq]
  exact hΘ.l2_opNorm_sketchedGram_inv_le hQ

/-- The sketched matrix `Θ * Q` has injective `mulVec` (full column rank). -/
theorem IsSubspaceEmbedding.mulVec_injective_mul {Θ : Matrix s m 𝕜} {Q : Matrix m ℓ 𝕜} {ε : ℝ}
    (hΘ : Θ.IsSubspaceEmbedding (LinearMap.range Q.toEuclideanLin) ε) (hQ : Qᴴ * Q = 1) :
    Function.Injective (Θ * Q).mulVec :=
  (isUnit_conjTranspose_mul_self_iff_mulVec_injective (Θ * Q)).mp (hΘ.isUnit_sketchedGram hQ)

/-- Closed-form Moore–Penrose pseudoinverse of `Θ * Q`:
`(Θ * Q).pinv = ((Θ * Q)ᴴ * (Θ * Q))⁻¹ * (Θ * Q)ᴴ`. -/
theorem IsSubspaceEmbedding.pinv_mul_eq {Θ : Matrix s m 𝕜} {Q : Matrix m ℓ 𝕜} {ε : ℝ}
    (hΘ : Θ.IsSubspaceEmbedding (LinearMap.range Q.toEuclideanLin) ε) (hQ : Qᴴ * Q = 1) :
    (Θ * Q).pinv = ((Θ * Q)ᴴ * (Θ * Q))⁻¹ * (Θ * Q)ᴴ :=
  pinv_eq_of_mulVec_injective (hΘ.mulVec_injective_mul hQ)

/-- Normal-equation form of the sketched least-squares operator: for any `B : Matrix m p 𝕜`,
`(Θ * Q).pinv * (Θ * B) = (Qᴴ * Θᴴ * Θ * Q)⁻¹ * (Qᴴ * Θᴴ * Θ * B)`. -/
theorem IsSubspaceEmbedding.pinv_mul_mul_eq_normal {p : Type*} {Θ : Matrix s m 𝕜}
    {Q : Matrix m ℓ 𝕜} {ε : ℝ}
    (hΘ : Θ.IsSubspaceEmbedding (LinearMap.range Q.toEuclideanLin) ε) (hQ : Qᴴ * Q = 1)
    (B : Matrix m p 𝕜) :
    (Θ * Q).pinv * (Θ * B) = (Qᴴ * Θᴴ * Θ * Q)⁻¹ * (Qᴴ * Θᴴ * Θ * B) := by
  rw [hΘ.pinv_mul_eq hQ, sketchedGram_eq, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Unique vector sketched least-squares characterization: `x` is a Euclidean least-squares
minimizer for `(Θ * Q, Θ b)` if and only if `x = ((Θ * Q).pinv * Θ).toEuclideanLin b`. -/
theorem IsSubspaceEmbedding.isLeastSquaresSol_sketched_iff {Θ : Matrix s m 𝕜} {Q : Matrix m ℓ 𝕜}
    {ε : ℝ} (hΘ : Θ.IsSubspaceEmbedding (LinearMap.range Q.toEuclideanLin) ε) (hQ : Qᴴ * Q = 1)
    (b : EuclideanSpace 𝕜 m) (x : EuclideanSpace 𝕜 ℓ) :
    (Θ * Q).IsLeastSquaresSol (Θ.toEuclideanLin b) x ↔
      x = ((Θ * Q).pinv * Θ).toEuclideanLin b := by
  classical
  rw [isLeastSquaresSol_iff_toEuclideanLin_eq]
  have hcomp : ((Θ * Q) * (Θ * Q).pinv).toEuclideanLin (Θ.toEuclideanLin b) =
      (Θ * Q).toEuclideanLin (((Θ * Q).pinv * Θ).toEuclideanLin b) := by
    simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  rw [hcomp]
  have hinj : Function.Injective (Θ * Q).toEuclideanLin := fun u v huv ↦ by
    apply WithLp.ofLp_injective 2
    exact hΘ.mulVec_injective_mul hQ (congrArg WithLp.ofLp huv)
  exact hinj.eq_iff

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius optimality of the normal-equation sketched least-squares solution.** For any
`B : Matrix m p 𝕜` and `X : Matrix ℓ p 𝕜`,
`‖Θ * Q * ((Qᴴ * Θᴴ * Θ * Q)⁻¹ * (Qᴴ * Θᴴ * Θ * B)) - Θ * B‖ ≤ ‖Θ * Q * X - Θ * B‖`. -/
theorem IsSubspaceEmbedding.frobenius_sketched_leastSquares_le {p : Type*} [Fintype p]
    {Θ : Matrix s m 𝕜} {Q : Matrix m ℓ 𝕜} {ε : ℝ}
    (hΘ : Θ.IsSubspaceEmbedding (LinearMap.range Q.toEuclideanLin) ε) (hQ : Qᴴ * Q = 1)
    (B : Matrix m p 𝕜) (X : Matrix ℓ p 𝕜) :
    ‖Θ * Q * ((Qᴴ * Θᴴ * Θ * Q)⁻¹ * (Qᴴ * Θᴴ * Θ * B)) - Θ * B‖ ≤ ‖Θ * Q * X - Θ * B‖ := by
  rw [← hΘ.pinv_mul_mul_eq_normal hQ B]
  exact frobenius_norm_mul_pinv_mul_sub_le (Θ * Q) (Θ * B) X

open scoped Matrix.Norms.Frobenius in
/-- **Uniqueness of the Frobenius sketched least-squares minimizer.** For any `B : Matrix m p 𝕜` and
`X : Matrix ℓ p 𝕜`, equality `‖Θ * Q * X - Θ * B‖ = ‖Θ * Q * ((Θ * Q).pinv * (Θ * B)) - Θ * B‖`
holds if and only if `X = (Θ * Q).pinv * (Θ * B)`. -/
theorem IsSubspaceEmbedding.frobenius_sketched_leastSquares_eq_iff {p : Type*} [Fintype p]
    {Θ : Matrix s m 𝕜} {Q : Matrix m ℓ 𝕜} {ε : ℝ}
    (hΘ : Θ.IsSubspaceEmbedding (LinearMap.range Q.toEuclideanLin) ε) (hQ : Qᴴ * Q = 1)
    (B : Matrix m p 𝕜) (X : Matrix ℓ p 𝕜) :
    ‖Θ * Q * X - Θ * B‖ = ‖Θ * Q * ((Θ * Q).pinv * (Θ * B)) - Θ * B‖ ↔
      X = (Θ * Q).pinv * (Θ * B) := by
  refine ⟨fun heq ↦ ?_, fun hX ↦ by rw [hX]⟩
  have hsq := frobenius_norm_mul_sub_sq_eq_pinv (Θ * Q) (Θ * B) X
  rw [heq] at hsq
  have hzero_norm : ‖Θ * Q * (X - (Θ * Q).pinv * (Θ * B))‖ = 0 :=
    sq_eq_zero_iff.mp (by linarith)
  have hzero : Θ * Q * (X - (Θ * Q).pinv * (Θ * B)) = 0 := norm_eq_zero.mp hzero_norm
  refine sub_eq_zero.mp ?_
  ext i j
  have hcol : (Θ * Q) *ᵥ (X - (Θ * Q).pinv * (Θ * B)).col j = (Θ * Q) *ᵥ 0 := by
    ext k
    have hk := congrArg (fun M : Matrix s p 𝕜 ↦ M k j) hzero
    simpa [mulVec, dotProduct, Matrix.mul_apply, Matrix.col_apply] using hk
  have hcol0 := hΘ.mulVec_injective_mul hQ hcol
  exact congrFun hcol0 i

open scoped Matrix.Norms.Frobenius in
/-- Normal-equation form of Frobenius sketched least-squares uniqueness: equality
`‖Θ * Q * X - Θ * B‖ = ‖Θ * Q * ((Qᴴ * Θᴴ * Θ * Q)⁻¹ * (Qᴴ * Θᴴ * Θ * B)) - Θ * B‖` holds if and
only if `X = (Qᴴ * Θᴴ * Θ * Q)⁻¹ * (Qᴴ * Θᴴ * Θ * B)`. -/
theorem IsSubspaceEmbedding.frobenius_sketched_leastSquares_normal_eq_iff {p : Type*} [Fintype p]
    {Θ : Matrix s m 𝕜} {Q : Matrix m ℓ 𝕜} {ε : ℝ}
    (hΘ : Θ.IsSubspaceEmbedding (LinearMap.range Q.toEuclideanLin) ε) (hQ : Qᴴ * Q = 1)
    (B : Matrix m p 𝕜) (X : Matrix ℓ p 𝕜) :
    ‖Θ * Q * X - Θ * B‖ = ‖Θ * Q * ((Qᴴ * Θᴴ * Θ * Q)⁻¹ * (Qᴴ * Θᴴ * Θ * B)) - Θ * B‖ ↔
      X = (Qᴴ * Θᴴ * Θ * Q)⁻¹ * (Qᴴ * Θᴴ * Θ * B) := by
  rw [← hΘ.pinv_mul_mul_eq_normal hQ B]
  exact hΘ.frobenius_sketched_leastSquares_eq_iff hQ B X

open scoped Matrix.Norms.Frobenius in
/-- **Existence and uniqueness of the Frobenius sketched least-squares minimizer.** There is a
unique matrix `X₀ : Matrix ℓ p 𝕜` minimizing `‖Θ * Q * X - Θ * B‖` over all `X : Matrix ℓ p 𝕜`,
namely `X₀ = (Θ * Q).pinv * (Θ * B)`. -/
theorem IsSubspaceEmbedding.existsUnique_frobenius_sketched_leastSquares {p : Type*} [Fintype p]
    {Θ : Matrix s m 𝕜} {Q : Matrix m ℓ 𝕜} {ε : ℝ}
    (hΘ : Θ.IsSubspaceEmbedding (LinearMap.range Q.toEuclideanLin) ε) (hQ : Qᴴ * Q = 1)
    (B : Matrix m p 𝕜) :
    ∃! X₀ : Matrix ℓ p 𝕜, ∀ X : Matrix ℓ p 𝕜, ‖Θ * Q * X₀ - Θ * B‖ ≤ ‖Θ * Q * X - Θ * B‖ := by
  refine ⟨(Θ * Q).pinv * (Θ * B),
    fun X ↦ frobenius_norm_mul_pinv_mul_sub_le (Θ * Q) (Θ * B) X, fun X hX ↦ ?_⟩
  exact (hΘ.frobenius_sketched_leastSquares_eq_iff hQ B X).mp
    (le_antisymm (hX ((Θ * Q).pinv * (Θ * B)))
      (frobenius_norm_mul_pinv_mul_sub_le (Θ * Q) (Θ * B) X))

end SketchedGram

/-! ### Non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Positive `Fin 2` witness: `diag(1, 1/2)` is a `(3/4)`-subspace embedding of `⊤` over any
`𝕜 ∈ {ℝ, ℂ}`, with `diag(1, 1/2) ≠ 1` and `0 < 3/4 < 1`. -/
theorem isSubspaceEmbedding_fin_two_diagonal :
    let Θ : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![(1 : 𝕜), ((2⁻¹ : ℝ) : 𝕜)]
    Θ ≠ 1 ∧ Θ.IsSubspaceEmbedding ⊤ (3 / 4) := by
  intro Θ
  refine ⟨fun h ↦ ?_, by norm_num, by norm_num, fun y _ ↦ ?_⟩
  · have h11 : ((2⁻¹ : ℝ) : 𝕜) = (1 : 𝕜) := by
      simpa [Θ] using congrArg (fun M : Matrix (Fin 2) (Fin 2) 𝕜 ↦ M 1 1) h
    have hre := congrArg RCLike.re h11
    rw [RCLike.ofReal_re, RCLike.one_re] at hre
    norm_num at hre
  · rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : (Θ.toEuclideanLin y) 0 = y 0 := by
      simp [Θ, toEuclideanLin, toLpLin_apply, mulVec_diagonal]
    have h1 : (Θ.toEuclideanLin y) 1 = ((2⁻¹ : ℝ) : 𝕜) * y 1 := by
      simp [Θ, toEuclideanLin, toLpLin_apply, mulVec_diagonal]
    rw [h0, h1, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    constructor <;> nlinarith [sq_nonneg ‖y 0‖, sq_nonneg ‖y 1‖]

/-- Existential non-vacuity witness on `Fin 2`: there exist a non-identity matrix
`Θ : Matrix (Fin 2) (Fin 2) 𝕜` and distortion `0 < ε < 1` such that `Θ` is an `ε`-subspace
embedding of `⊤`. -/
theorem exists_isSubspaceEmbedding_fin_two :
    ∃ (Θ : Matrix (Fin 2) (Fin 2) 𝕜) (ε : ℝ),
      Θ ≠ 1 ∧ 0 < ε ∧ ε < 1 ∧ Θ.IsSubspaceEmbedding ⊤ ε :=
  ⟨diagonal ![(1 : 𝕜), ((2⁻¹ : ℝ) : 𝕜)], 3 / 4, isSubspaceEmbedding_fin_two_diagonal.1,
    by norm_num, by norm_num, isSubspaceEmbedding_fin_two_diagonal.2⟩

/-- Negative `Fin 2` witness: the rank-1 coordinate projector `diag(1, 0)` is nonzero yet fails to
be an `ε`-subspace embedding of `⊤` for every `ε : ℝ`. -/
theorem not_isSubspaceEmbedding_fin_two_proj :
    let Θ : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![(1 : 𝕜), 0]
    Θ ≠ 0 ∧ ∀ ε : ℝ, ¬ Θ.IsSubspaceEmbedding ⊤ ε := by
  intro Θ
  refine ⟨fun h ↦ ?_, fun ε hΘ ↦ ?_⟩
  · have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) 𝕜 ↦ M 0 0) h
    simp [Θ] at h00
  · let y : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 1 1
    have hker : Θ.toEuclideanLin y = 0 := by
      ext i
      fin_cases i <;> simp [Θ, y, toEuclideanLin, toLpLin_apply, EuclideanSpace.single]
    have hy0 := hΘ.eq_zero_of_apply_eq_zero Submodule.mem_top hker
    have hy1 := congrArg (fun v : EuclideanSpace 𝕜 (Fin 2) ↦ v 1) hy0
    simp [y, EuclideanSpace.single] at hy1

/-- Existential negative witness on `Fin 2`: there exists a nonzero `2 × 2` matrix failing to be a
subspace embedding of `⊤` for every `ε : ℝ`. -/
theorem exists_not_isSubspaceEmbedding_fin_two :
    ∃ Θ : Matrix (Fin 2) (Fin 2) 𝕜, Θ ≠ 0 ∧ ∀ ε : ℝ, ¬ Θ.IsSubspaceEmbedding ⊤ ε :=
  ⟨diagonal ![(1 : 𝕜), 0], not_isSubspaceEmbedding_fin_two_proj.1,
    not_isSubspaceEmbedding_fin_two_proj.2⟩

end Witnesses

end Matrix
