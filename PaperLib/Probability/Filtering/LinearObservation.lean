/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Filtering.KalmanRecursion
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

/-!
# Finite-Dimensional Linear-Gaussian Observation Conditioning

This module develops finite-dimensional linear-Gaussian observation conditioning, connecting the
general block-Gaussian conditional kernel (`TauCeti.Probability.condDistrib_multivariateGaussian`,
`EuclideanSpace.gaussianCondMean`, `Matrix.gaussianCondCov`) with the Kalman filter update
operators (`ProbabilityTheory.kalmanInnovCov`, `ProbabilityTheory.kalmanFilterGain`,
`ProbabilityTheory.kalmanMeasUpdateCov`).

Given a prior law $\mathcal{N}(m_0, C)$ on $\mathbb{R}^\iota$, a linear observation matrix
$H \in \mathbb{R}^{\kappa \times \iota}$, and additive independent Gaussian noise
$\mathcal{N}(0, R)$ on $\mathbb{R}^\kappa$, we construct the joint mean `linearObsJointMean H m₀`
and joint block covariance `linearObsJointCov H C R`, prove the noiseless and noisy joint
pushforward laws and regular conditional distributions, specialize to the Kalman, Joseph, and
Woodbury precision identities when $H C H^\top + R \succ 0$, establish invertible-observation
collapse and the contraction identity, prove the prior-plus-noise posterior sampling theorem, and
provide a singular innovation-covariance sharpness example.

## Main declarations

- `ProbabilityTheory.linearObsJointMean`, `ProbabilityTheory.linearObsJointMean_def`,
  `ProbabilityTheory.linearObsJointMean_inl`, `ProbabilityTheory.linearObsJointMean_inr`,
  `ProbabilityTheory.sumEquivProd_linearObsJointMean`, `ProbabilityTheory.linearObsJointMean_zero`:
  joint mean $(m_0, H m_0)$ and coordinate API.
- `ProbabilityTheory.linearObsJointCov`, `ProbabilityTheory.linearObsJointCov_def`,
  `ProbabilityTheory.linearObsJointCov_submatrix_inl_inl`,
  `ProbabilityTheory.linearObsJointCov_submatrix_inl_inr`,
  `ProbabilityTheory.linearObsJointCov_submatrix_inr_inl`,
  `ProbabilityTheory.linearObsJointCov_submatrix_inr_inr`,
  `ProbabilityTheory.isSymm_linearObsJointCov`, `ProbabilityTheory.posSemidef_linearObsJointCov`,
  `ProbabilityTheory.posDef_linearObsJointCov`: joint covariance block matrix and positivity.
- `ProbabilityTheory.map_linearObs_noiseless`, `ProbabilityTheory.map_linearObs_noisy`,
  `ProbabilityTheory.condDistrib_linearObs_noiseless`,
  `ProbabilityTheory.condDistrib_linearObs_noisy`: joint Gaussian pushforward laws and regular
  conditional distributions via `TauCeti.Probability.condDistrib_multivariateGaussian`.
- `ProbabilityTheory.gaussianCondMean_linearObsJointCov_of_posDef`,
  `ProbabilityTheory.gaussianCondMean_linearObsJointCov_zero_of_posDef`,
  `ProbabilityTheory.gaussianCondCov_linearObsJointCov_of_posDef`,
  `ProbabilityTheory.gaussianCondCov_linearObsJointCov_eq_joseph`,
  `ProbabilityTheory.gaussianCondCov_linearObsJointCov_eq_inv_precision`,
  `ProbabilityTheory.gaussianCondKernel_linearObsJointCov_of_posDef`,
  `ProbabilityTheory.condDistrib_linearObs_noisy_of_posDef`: Kalman, Joseph, and
  Sherman–Morrison–Woodbury posterior identities under positive-definite innovation covariance.
- `ProbabilityTheory.kalmanFilterGain_zero_of_isUnit`,
  `ProbabilityTheory.gaussianCondCov_linearObsJointCov_eq_zero_of_isUnit`,
  `ProbabilityTheory.gaussianCondMean_linearObsJointCov_of_isUnit`,
  `ProbabilityTheory.gaussianCondKernel_linearObsJointCov_of_isUnit`,
  `ProbabilityTheory.condDistrib_linearObs_noiseless_of_isUnit`,
  `ProbabilityTheory.linearObsContraction_mulVec`: invertible-observation collapse and
  posterior-covariance contraction identity.
- `ProbabilityTheory.map_kalmanSample_eq_multivariateGaussian`,
  `ProbabilityTheory.map_kalmanSample_condMean_eq_gaussianCondKernel`,
  `ProbabilityTheory.map_kalmanObsUpdate_eq_gaussianCondKernel`: prior-plus-noise
  posterior sampling theorems.
- `ProbabilityTheory.exists_linearObs_singular_sharpness`: rank-deficient observation example
  where `gaussianCondCov` remains positive semidefinite while $H C H^\top$ fails `PosDef`.

## References

* Anne Poot, Pierre Kerfriden, Iuri Rocha, Frans van der Meer, *A Bayesian Approach to Modeling
  Finite Element Discretization Error*, arXiv:2306.05993 (2023) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open MeasureTheory Matrix
open scoped MatrixOrder RealInnerProductSpace

namespace ProbabilityTheory

section JointParameters

section Mean
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- Joint mean vector $(m_0, H m_0) \in \mathbb{R}^{\iota \oplus \kappa}$ for a prior mean
$m_0 \in \mathbb{R}^\iota$ and observation matrix $H \in \mathbb{R}^{\kappa \times \iota}$. -/
def linearObsJointMean (H : Matrix κ ι ℝ) (m₀ : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ (ι ⊕ κ) :=
  (EuclideanSpace.sumEquivProd (ι := ι) (κ := κ)).symm (m₀, H.toEuclideanLin m₀)

/-- Definitional unfolding of `linearObsJointMean`. -/
lemma linearObsJointMean_def (H : Matrix κ ι ℝ) (m₀ : EuclideanSpace ℝ ι) :
    linearObsJointMean H m₀ =
      (EuclideanSpace.sumEquivProd (ι := ι) (κ := κ)).symm (m₀, H.toEuclideanLin m₀) := by rfl

/-- Left-block coordinate evaluation of `linearObsJointMean`. -/
@[simp, grind =]
lemma linearObsJointMean_inl (H : Matrix κ ι ℝ) (m₀ : EuclideanSpace ℝ ι) (i : ι) :
    linearObsJointMean H m₀ (Sum.inl i) = m₀ i := by rfl

/-- Right-block coordinate evaluation of `linearObsJointMean`. -/
@[simp, grind =]
lemma linearObsJointMean_inr (H : Matrix κ ι ℝ) (m₀ : EuclideanSpace ℝ ι) (j : κ) :
    linearObsJointMean H m₀ (Sum.inr j) = H.toEuclideanLin m₀ j := by rfl

/-- Splitting `linearObsJointMean` via `EuclideanSpace.sumEquivProd` recovers `(m₀, H m₀)`. -/
@[grind =]
lemma sumEquivProd_linearObsJointMean (H : Matrix κ ι ℝ) (m₀ : EuclideanSpace ℝ ι) :
    EuclideanSpace.sumEquivProd (linearObsJointMean H m₀) = (m₀, H.toEuclideanLin m₀) := by
  exact (EuclideanSpace.sumEquivProd (ι := ι) (κ := κ)).apply_symm_apply _

/-- Joint mean vanishes when the prior mean is zero. -/
@[simp]
lemma linearObsJointMean_zero (H : Matrix κ ι ℝ) :
    linearObsJointMean H 0 = 0 := by
  rw [linearObsJointMean_def, map_zero, Prod.mk_zero_zero, map_zero]

end Mean

section Cov
variable {ι κ : Type*} [Fintype ι]

/-- Joint covariance matrix $\begin{pmatrix} C & C H^\top \\ H C &
H C H^\top + R \end{pmatrix}$ for prior covariance $C$, observation matrix $H$, and
observation noise covariance $R$. -/
def linearObsJointCov (H : Matrix κ ι ℝ) (C : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  Matrix.fromBlocks C (C * Hᵀ) (H * C) (H * C * Hᵀ + R)

/-- Definitional unfolding of `linearObsJointCov`. -/
lemma linearObsJointCov_def (H : Matrix κ ι ℝ) (C : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) :
    linearObsJointCov H C R = Matrix.fromBlocks C (C * Hᵀ) (H * C) (H * C * Hᵀ + R) := by rfl

/-- Upper-left block submatrix of `linearObsJointCov`. -/
@[simp, grind =]
lemma linearObsJointCov_submatrix_inl_inl (H : Matrix κ ι ℝ) (C : Matrix ι ι ℝ)
    (R : Matrix κ κ ℝ) :
    (linearObsJointCov H C R).submatrix Sum.inl Sum.inl = C := by rfl

/-- Upper-right block submatrix of `linearObsJointCov`. -/
@[simp, grind =]
lemma linearObsJointCov_submatrix_inl_inr (H : Matrix κ ι ℝ) (C : Matrix ι ι ℝ)
    (R : Matrix κ κ ℝ) :
    (linearObsJointCov H C R).submatrix Sum.inl Sum.inr = C * Hᵀ := by rfl

/-- Lower-left block submatrix of `linearObsJointCov`. -/
@[simp, grind =]
lemma linearObsJointCov_submatrix_inr_inl (H : Matrix κ ι ℝ) (C : Matrix ι ι ℝ)
    (R : Matrix κ κ ℝ) :
    (linearObsJointCov H C R).submatrix Sum.inr Sum.inl = H * C := by rfl

/-- Lower-right block submatrix of `linearObsJointCov`. -/
@[simp, grind =]
lemma linearObsJointCov_submatrix_inr_inr (H : Matrix κ ι ℝ) (C : Matrix ι ι ℝ)
    (R : Matrix κ κ ℝ) :
    (linearObsJointCov H C R).submatrix Sum.inr Sum.inr = H * C * Hᵀ + R := by rfl

/-- Symmetry of `linearObsJointCov H C R` when $C$ and $R$ are symmetric. -/
theorem isSymm_linearObsJointCov (H : Matrix κ ι ℝ) {C : Matrix ι ι ℝ} {R : Matrix κ κ ℝ}
    (hC : C.IsSymm) (hR : R.IsSymm) : (linearObsJointCov H C R).IsSymm := by
  rw [linearObsJointCov_def, Matrix.IsSymm, Matrix.fromBlocks_transpose]
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
    hC.eq, hR.eq, Matrix.mul_assoc]

private lemma linearObs_factor_mul_diag [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (H : Matrix κ ι ℝ) (C : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) :
    Matrix.fromBlocks (1 : Matrix ι ι ℝ) 0 H (1 : Matrix κ κ ℝ) * Matrix.fromBlocks C 0 0 R *
      (Matrix.fromBlocks (1 : Matrix ι ι ℝ) 0 H (1 : Matrix κ κ ℝ))ᵀ =
      linearObsJointCov H C R := by
  simp only [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
    Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add, linearObsJointCov_def]

end Cov

section Positivity
variable {ι κ : Type*}

private lemma posSemidef_fromBlocks_diag [Finite ι] [Finite κ]
    {C : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} (hC : C.PosSemidef) (hR : R.PosSemidef) :
    (Matrix.fromBlocks C 0 0 R).PosSemidef := by
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype κ := Fintype.ofFinite κ
  have hSymm : (Matrix.fromBlocks C 0 0 R).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero,
      hC.isHermitian.isSymm.eq, hR.isHermitian.isSymm.eq]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hSymm fun x ↦ ?_
  rw [Matrix.dotProduct_block, Matrix.fromBlocks_mulVec]
  simp only [star_trivial, Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl,
    Sum.elim_comp_inr]
  exact add_nonneg (by simpa only [star_trivial] using hC.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
    (by simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg (x ∘ Sum.inr))

private lemma posDef_fromBlocks_diag [Finite ι] [Finite κ]
    {C : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} (hC : C.PosDef) (hR : R.PosDef) :
    (Matrix.fromBlocks C 0 0 R).PosDef := by
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype κ := Fintype.ofFinite κ
  have hSymm : (Matrix.fromBlocks C 0 0 R).IsHermitian :=
    (posSemidef_fromBlocks_diag hC.posSemidef hR.posSemidef).isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hSymm fun x hx ↦ ?_
  rw [Matrix.dotProduct_block, Matrix.fromBlocks_mulVec]
  simp only [star_trivial, Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl,
    Sum.elim_comp_inr]
  by_cases h1 : x ∘ Sum.inl = 0
  · have h2 : x ∘ Sum.inr ≠ 0 := fun h2 ↦ hx (funext fun
      | Sum.inl i => congr_fun h1 i
      | Sum.inr j => congr_fun h2 j)
    have hpos := hR.dotProduct_mulVec_pos h2
    simp only [star_trivial] at hpos
    have hnonneg := hC.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
    simp only [star_trivial] at hnonneg
    linarith
  · have hpos := hC.dotProduct_mulVec_pos h1
    simp only [star_trivial] at hpos
    have hnonneg := hR.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
    simp only [star_trivial] at hnonneg
    linarith

/-- Positive semidefiniteness of `linearObsJointCov H C R` for $C \succeq 0$ and
$R \succeq 0$. -/
theorem posSemidef_linearObsJointCov [Fintype ι] [Finite κ] (H : Matrix κ ι ℝ)
    {C : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} (hC : C.PosSemidef) (hR : R.PosSemidef) :
    (linearObsJointCov H C R).PosSemidef := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  rw [← linearObs_factor_mul_diag H C R]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_fromBlocks_diag hC hR).mul_mul_conjTranspose_same
      (Matrix.fromBlocks (1 : Matrix ι ι ℝ) 0 H 1)

/-- Positive definiteness of `linearObsJointCov H C R` for $C \succ 0$ and $R \succ 0$. -/
theorem posDef_linearObsJointCov [Fintype ι] [Finite κ] (H : Matrix κ ι ℝ)
    {C : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} (hC : C.PosDef) (hR : R.PosDef) :
    (linearObsJointCov H C R).PosDef := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  rw [← linearObs_factor_mul_diag H C R]
  have hL : IsUnit (Matrix.fromBlocks (1 : Matrix ι ι ℝ) 0 H 1) :=
    Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one, isUnit_one⟩
  simpa only [star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hL.posDef_star_right_conjugate_iff.mpr (posDef_fromBlocks_diag hC hR)

end Positivity

end JointParameters

section JointLawsAndCondDistrib

private lemma inner_sumEquivProd_symm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) (t : EuclideanSpace ℝ (ι ⊕ κ)) :
    ⟪(EuclideanSpace.sumEquivProd (ι := ι) (κ := κ)).symm p, t⟫ =
      ⟪p.1, (EuclideanSpace.sumEquivProd (ι := ι) (κ := κ) t).1⟫ +
        ⟪p.2, (EuclideanSpace.sumEquivProd (ι := ι) (κ := κ) t).2⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_sum_type]
  rfl

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private lemma map_sumEquivProd_symm_prod_multivariateGaussian
    (m₁ : EuclideanSpace ℝ ι) (m₂ : EuclideanSpace ℝ κ)
    {S₁ : Matrix ι ι ℝ} {S₂ : Matrix κ κ ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    ((multivariateGaussian m₁ S₁).prod (multivariateGaussian m₂ S₂)).map
        (EuclideanSpace.sumEquivProd (ι := ι) (κ := κ)).symm =
      multivariateGaussian ((EuclideanSpace.sumEquivProd (ι := ι) (κ := κ)).symm (m₁, m₂))
        (Matrix.fromBlocks S₁ 0 0 S₂) := by
  apply Measure.ext_of_charFun
  funext t
  set e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := κ)
  have hLHS :
      charFun (((multivariateGaussian m₁ S₁).prod (multivariateGaussian m₂ S₂)).map e.symm) t =
        charFun (multivariateGaussian m₁ S₁) (e t).1 *
          charFun (multivariateGaussian m₂ S₂) (e t).2 := by
    rw [charFun_apply, integral_map (e.symm.continuous.measurable.aemeasurable)
      (by fun_prop)]
    have hpt : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
          Complex.exp (⟪e.symm p, t⟫ * Complex.I)) =
        fun p ↦ Complex.exp (⟪p.1, (e t).1⟫ * Complex.I) *
          Complex.exp (⟪p.2, (e t).2⟫ * Complex.I) := by
      funext p
      rw [inner_sumEquivProd_symm, Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [hpt, integral_prod_mul (f := fun u : EuclideanSpace ℝ ι ↦
        Complex.exp (⟪u, (e t).1⟫ * Complex.I))
      (g := fun v : EuclideanSpace ℝ κ ↦ Complex.exp (⟪v, (e t).2⟫ * Complex.I))]
    simp only [charFun_apply]
  rw [hLHS, charFun_multivariateGaussian hS₁, charFun_multivariateGaussian hS₂,
    charFun_multivariateGaussian (posSemidef_fromBlocks_diag hS₁ hS₂), ← Complex.exp_add]
  congr 1
  have hmean : ⟪t, e.symm (m₁, m₂)⟫ = ⟪(e t).1, m₁⟫ + ⟪(e t).2, m₂⟫ := by
    rw [real_inner_comm, inner_sumEquivProd_symm, real_inner_comm m₁, real_inner_comm m₂]
  have hquad : t.ofLp ⬝ᵥ Matrix.fromBlocks S₁ 0 0 S₂ *ᵥ t.ofLp =
      (e t).1.ofLp ⬝ᵥ S₁ *ᵥ (e t).1.ofLp + (e t).2.ofLp ⬝ᵥ S₂ *ᵥ (e t).2.ofLp := by
    rw [Matrix.dotProduct_block, Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
    rfl
  rw [hmean, hquad]
  simp only [Complex.ofReal_add]
  ring

/-- Pushing $\mathcal{N}(m_0, C)$ forward along $u \mapsto (u, H u)$ yields
$\mathcal{N}(\mathrm{linearObsJointMean}\,H\,m_0, \mathrm{linearObsJointCov}\,H\,C\,0)$. -/
theorem map_linearObs_noiseless (H : Matrix κ ι ℝ) (m₀ : EuclideanSpace ℝ ι)
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    (multivariateGaussian m₀ C).map
        (fun u ↦ (EuclideanSpace.sumEquivProd (ι := ι) (κ := κ)).symm (u, H.toEuclideanLin u)) =
      multivariateGaussian (linearObsJointMean H m₀) (linearObsJointCov H C 0) := by
  let L : Matrix (ι ⊕ κ) ι ℝ := Matrix.fromRows 1 H
  have hL_apply (u : EuclideanSpace ℝ ι) :
      L.toEuclideanLin u =
        (EuclideanSpace.sumEquivProd (ι := ι) (κ := κ)).symm (u, H.toEuclideanLin u) := by
    ext (i | j)
    · have h0 : (L.toEuclideanLin u).ofLp (Sum.inl i) = (L *ᵥ u.ofLp) (Sum.inl i) := rfl
      rw [show (L.toEuclideanLin u) (Sum.inl i) = (L.toEuclideanLin u).ofLp (Sum.inl i) from rfl,
        h0]
      simp [L]
    · have h0 : (L.toEuclideanLin u).ofLp (Sum.inr j) = (L *ᵥ u.ofLp) (Sum.inr j) := rfl
      rw [show (L.toEuclideanLin u) (Sum.inr j) = (L.toEuclideanLin u).ofLp (Sum.inr j) from rfl,
        h0]
      simp [L]
  have hcov : L * C * Lᵀ = linearObsJointCov H C 0 := by
    rw [linearObsJointCov_def]
    dsimp only [L]
    rw [Matrix.fromRows_mul, Matrix.transpose_fromRows, Matrix.transpose_one,
      Matrix.fromRows_mul_fromCols]
    simp only [Matrix.one_mul, Matrix.mul_one, add_zero, Matrix.mul_assoc]
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian m₀ hC L 0
  rw [hcov] at hmap
  simpa only [hL_apply, add_zero, linearObsJointMean_def] using hmap

/-- Pushing $\mathcal{N}(m_0, C) \otimes \mathcal{N}(0, R)$ forward along
$(u, \varepsilon) \mapsto (u, H u + \varepsilon)$ yields
$\mathcal{N}(\mathrm{linearObsJointMean}\,H\,m_0, \mathrm{linearObsJointCov}\,H\,C\,R)$. -/
theorem map_linearObs_noisy (H : Matrix κ ι ℝ) (m₀ : EuclideanSpace ℝ ι)
    {C : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} (hC : C.PosSemidef) (hR : R.PosSemidef) :
    ((multivariateGaussian m₀ C).prod (multivariateGaussian 0 R)).map
        (fun p ↦ (EuclideanSpace.sumEquivProd (ι := ι) (κ := κ)).symm
          (p.1, H.toEuclideanLin p.1 + p.2)) =
      multivariateGaussian (linearObsJointMean H m₀) (linearObsJointCov H C R) := by
  let L : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks 1 0 H 1
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := κ)
  have hcomp :
      (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
          e.symm (p.1, H.toEuclideanLin p.1 + p.2)) =
        (fun x : EuclideanSpace ℝ (ι ⊕ κ) ↦ L.toEuclideanLin x + 0) ∘ e.symm := by
    funext p
    ext (i | j)
    · have h0 : (L.toEuclideanLin (e.symm p)).ofLp (Sum.inl i) =
          (L *ᵥ (e.symm p).ofLp) (Sum.inl i) := rfl
      rw [Function.comp_apply, add_zero]
      change _ = (L.toEuclideanLin (e.symm p)).ofLp (Sum.inl i)
      rw [h0]
      simp [L, Matrix.fromBlocks_mulVec]
      rfl
    · have h0 : (L.toEuclideanLin (e.symm p)).ofLp (Sum.inr j) =
          (L *ᵥ (e.symm p).ofLp) (Sum.inr j) := rfl
      rw [Function.comp_apply, add_zero]
      change _ = (L.toEuclideanLin (e.symm p)).ofLp (Sum.inr j)
      rw [h0]
      simp [L, Matrix.fromBlocks_mulVec]
      rfl
  have hmean : L.toEuclideanLin (e.symm (m₀, 0)) + 0 = linearObsJointMean H m₀ := by
    have h0 : L.toEuclideanLin (e.symm (m₀, 0)) + 0 = e.symm (m₀, H.toEuclideanLin m₀ + 0) :=
      (congr_fun hcomp (m₀, 0)).symm
    simpa only [add_zero, linearObsJointMean_def] using h0
  rw [hcomp, ← Measure.map_map (by fun_prop) (e.symm.continuous.measurable),
    map_sumEquivProd_symm_prod_multivariateGaussian m₀ 0 hC hR,
    TauCeti.Probability.map_affine_multivariateGaussian _ (posSemidef_fromBlocks_diag hC hR) L 0,
    hmean, linearObs_factor_mul_diag]

/-- Regular conditional distribution of $u \sim \mathcal{N}(m_0, C)$ given the noiseless
linear observation $g = H u$. -/
theorem condDistrib_linearObs_noiseless {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (H : Matrix κ ι ℝ) (m₀ : EuclideanSpace ℝ ι)
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef)
    {u : Ω → EuclideanSpace ℝ ι} (hu : HasLaw u (multivariateGaussian m₀ C) P) :
    condDistrib u (fun ω ↦ H.toEuclideanLin (u ω)) P =ᵐ[
        P.map (fun ω ↦ H.toEuclideanLin (u ω))]
      (linearObsJointMean H m₀).gaussianCondKernel (linearObsJointCov H C 0) := by
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := κ)
  let X : Ω → EuclideanSpace ℝ (ι ⊕ κ) := fun ω ↦ e.symm (u ω, H.toEuclideanLin (u ω))
  have hX : HasLaw X (multivariateGaussian (linearObsJointMean H m₀)
      (linearObsJointCov H C 0)) P := by
    refine ⟨by fun_prop, ?_⟩
    have hcomp : X = (fun z ↦ e.symm (z, H.toEuclideanLin z)) ∘ u := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hu.aemeasurable,
      hu.map_eq, map_linearObs_noiseless H m₀ hC]
  have h1 : (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).1) = u := by
    funext ω
    simp [X, e]
  have h2 : (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2) =
      fun ω ↦ H.toEuclideanLin (u ω) := by
    funext ω
    simp [X, e]
  have hcd := TauCeti.Probability.condDistrib_multivariateGaussian X
    (linearObsJointMean H m₀) hX (posSemidef_linearObsJointCov H hC Matrix.PosSemidef.zero)
  rwa [h1, h2] at hcd

/-- Regular conditional distribution of $u \sim \mathcal{N}(m_0, C)$ given the noisy
linear observation $g = H u + \varepsilon$ with independent noise
$\varepsilon \sim \mathcal{N}(0, R)$. -/
theorem condDistrib_linearObs_noisy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (H : Matrix κ ι ℝ) (m₀ : EuclideanSpace ℝ ι)
    {C : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} (hC : C.PosSemidef) (hR : R.PosSemidef)
    {u : Ω → EuclideanSpace ℝ ι} {ε : Ω → EuclideanSpace ℝ κ}
    (hu : HasLaw u (multivariateGaussian m₀ C) P)
    (hε : HasLaw ε (multivariateGaussian 0 R) P)
    (hind : IndepFun u ε P) :
    condDistrib u (fun ω ↦ H.toEuclideanLin (u ω) + ε ω) P =ᵐ[
        P.map (fun ω ↦ H.toEuclideanLin (u ω) + ε ω)]
      (linearObsJointMean H m₀).gaussianCondKernel (linearObsJointCov H C R) := by
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := κ)
  let X : Ω → EuclideanSpace ℝ (ι ⊕ κ) :=
    fun ω ↦ e.symm (u ω, H.toEuclideanLin (u ω) + ε ω)
  have hprod : HasLaw (fun ω ↦ (u ω, ε ω))
      ((multivariateGaussian m₀ C).prod (multivariateGaussian 0 R)) P :=
    hind.hasLaw_prod hu hε
  have hX : HasLaw X (multivariateGaussian (linearObsJointMean H m₀)
      (linearObsJointCov H C R)) P := by
    refine ⟨by fun_prop, ?_⟩
    have hcomp : X = (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
        e.symm (p.1, H.toEuclideanLin p.1 + p.2)) ∘ (fun ω ↦ (u ω, ε ω)) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hprod.aemeasurable,
      hprod.map_eq, map_linearObs_noisy H m₀ hC hR]
  have h1 : (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).1) = u := by
    funext ω
    simp [X, e]
  have h2 : (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2) =
      fun ω ↦ H.toEuclideanLin (u ω) + ε ω := by
    funext ω
    simp [X, e]
  have hcd := TauCeti.Probability.condDistrib_multivariateGaussian X
    (linearObsJointMean H m₀) hX (posSemidef_linearObsJointCov H hC hR)
  rwa [h1, h2] at hcd

end JointLawsAndCondDistrib

section KalmanAndCollapse

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- When $H C H^\top + R \succ 0$, `EuclideanSpace.gaussianCondMean` reduces to the Kalman
posterior mean $m_0 + K^*(H, R, C)(g - H m_0)$. -/
theorem gaussianCondMean_linearObsJointCov_of_posDef (H : Matrix κ ι ℝ) (m₀ : EuclideanSpace ℝ ι)
    {C : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} (hS : (H * C * Hᵀ + R).PosDef)
    (g : EuclideanSpace ℝ κ) :
    (linearObsJointMean H m₀).gaussianCondMean (linearObsJointCov H C R) g =
      m₀ + (kalmanFilterGain H R C).toEuclideanLin (g - H.toEuclideanLin m₀) := by
  have hS₂₂ : ((linearObsJointCov H C R).submatrix Sum.inr Sum.inr).PosDef := by
    simpa only [linearObsJointCov_submatrix_inr_inr] using hS
  rw [EuclideanSpace.gaussianCondMean_of_posDef _ hS₂₂, sumEquivProd_linearObsJointMean,
    linearObsJointCov_submatrix_inl_inr, linearObsJointCov_submatrix_inr_inr,
    ← kalmanFilterGain_def]

/-- Zero-mean specialization of `gaussianCondMean_linearObsJointCov_of_posDef`: when $m_0 = 0$ and
$H C H^\top + R \succ 0$, the conditional mean is $K^*(H, R, C) g$. -/
theorem gaussianCondMean_linearObsJointCov_zero_of_posDef (H : Matrix κ ι ℝ)
    {C : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} (hS : (H * C * Hᵀ + R).PosDef)
    (g : EuclideanSpace ℝ κ) :
    (linearObsJointMean H 0).gaussianCondMean (linearObsJointCov H C R) g =
      (kalmanFilterGain H R C).toEuclideanLin g := by
  rw [gaussianCondMean_linearObsJointCov_of_posDef H 0 hS g, map_zero, sub_zero, zero_add]

/-- When $H C H^\top + R \succ 0$, `Matrix.gaussianCondCov` equals the Kalman measurement-update
covariance `kalmanMeasUpdateCov H R C`. -/
theorem gaussianCondCov_linearObsJointCov_of_posDef (H : Matrix κ ι ℝ)
    {C : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} (hS : (H * C * Hᵀ + R).PosDef) :
    (linearObsJointCov H C R).gaussianCondCov = kalmanMeasUpdateCov H R C := by
  have hS₂₂ : ((linearObsJointCov H C R).submatrix Sum.inr Sum.inr).PosDef := by
    simpa only [linearObsJointCov_submatrix_inr_inr] using hS
  rw [Matrix.gaussianCondCov_of_posDef hS₂₂, linearObsJointCov_submatrix_inl_inl,
    linearObsJointCov_submatrix_inl_inr, linearObsJointCov_submatrix_inr_inr,
    linearObsJointCov_submatrix_inr_inl, ← kalmanFilterGain_def, ← Matrix.mul_assoc,
    ← kalmanMeasUpdateCov_eq_sub]

/-- Stabilized Joseph form of the conditional covariance: for symmetric $C, R$ with
$H C H^\top + R \succ 0$, `gaussianCondCov` equals
$(I - K^* H) C (I - K^* H)^\top + K^* R (K^*)^\top$. -/
theorem gaussianCondCov_linearObsJointCov_eq_joseph (H : Matrix κ ι ℝ)
    {C : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} (hC : C.IsSymm) (hR : R.IsSymm)
    (hS : (H * C * Hᵀ + R).PosDef) :
    (linearObsJointCov H C R).gaussianCondCov =
      (1 - kalmanFilterGain H R C * H) * C * (1 - kalmanFilterGain H R C * H)ᵀ +
        kalmanFilterGain H R C * R * (kalmanFilterGain H R C)ᵀ := by
  have hInnov : IsUnit (kalmanInnovCov H R C) := by
    rw [kalmanInnovCov_def]; exact hS.isUnit
  rw [gaussianCondCov_linearObsJointCov_of_posDef H hS,
    joseph_completion_of_squares_of_isUnit H hC hR hInnov (kalmanFilterGain H R C),
    sub_self, Matrix.zero_mul, Matrix.zero_mul, add_zero]

/-- Sherman–Morrison–Woodbury precision form of the conditional covariance: when $C \succ 0$ and
$R \succ 0$, `(linearObsJointCov H C R).gaussianCondCov = (C⁻¹ + Hᵀ * R⁻¹ * H)⁻¹`. -/
theorem gaussianCondCov_linearObsJointCov_eq_inv_precision (H : Matrix κ ι ℝ)
    {C : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} (hC : C.PosDef) (hR : R.PosDef) :
    (linearObsJointCov H C R).gaussianCondCov = (C⁻¹ + Hᵀ * R⁻¹ * H)⁻¹ := by
  rw [gaussianCondCov_linearObsJointCov_of_posDef H (posDef_kalmanInnovCov H hC.posSemidef hR),
    kalmanMeasUpdateCov_eq_inv_precision H hC hR]

/-- Evaluation of the conditional Gaussian kernel when $H C H^\top + R \succ 0$. -/
theorem gaussianCondKernel_linearObsJointCov_of_posDef (H : Matrix κ ι ℝ)
    (m₀ : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ} {R : Matrix κ κ ℝ}
    (hS : (H * C * Hᵀ + R).PosDef) (g : EuclideanSpace ℝ κ) :
    (linearObsJointMean H m₀).gaussianCondKernel (linearObsJointCov H C R) g =
      multivariateGaussian
        (m₀ + (kalmanFilterGain H R C).toEuclideanLin (g - H.toEuclideanLin m₀))
        (kalmanMeasUpdateCov H R C) := by
  rw [EuclideanSpace.gaussianCondKernel_apply,
    gaussianCondMean_linearObsJointCov_of_posDef H m₀ hS g,
    gaussianCondCov_linearObsJointCov_of_posDef H hS]

/-- Regular conditional distribution of noisy linear observations specialized to the explicit
Kalman posterior Gaussian law when $H C H^\top + R \succ 0$. -/
theorem condDistrib_linearObs_noisy_of_posDef {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (H : Matrix κ ι ℝ) (m₀ : EuclideanSpace ℝ ι)
    {C : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} (hC : C.PosSemidef) (hR : R.PosSemidef)
    (hS : (H * C * Hᵀ + R).PosDef) {u : Ω → EuclideanSpace ℝ ι} {ε : Ω → EuclideanSpace ℝ κ}
    (hu : HasLaw u (multivariateGaussian m₀ C) P)
    (hε : HasLaw ε (multivariateGaussian 0 R) P)
    (hind : IndepFun u ε P) :
    condDistrib u (fun ω ↦ H.toEuclideanLin (u ω) + ε ω) P =ᵐ[
        P.map (fun ω ↦ H.toEuclideanLin (u ω) + ε ω)]
      fun g ↦ multivariateGaussian
        (m₀ + (kalmanFilterGain H R C).toEuclideanLin (g - H.toEuclideanLin m₀))
        (kalmanMeasUpdateCov H R C) := by
  filter_upwards [condDistrib_linearObs_noisy H m₀ hC hR hu hε hind] with g hg
  rw [hg, gaussianCondKernel_linearObsJointCov_of_posDef H m₀ hS g]

/-- For a square invertible observation matrix $H$ (`IsUnit H`), positive-definite prior covariance
$C \succ 0$, and zero observation noise $R = 0$, the Kalman gain collapses to $H^{-1}$. -/
theorem kalmanFilterGain_zero_of_isUnit {H : Matrix ι ι ℝ} (hH : IsUnit H)
    {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    kalmanFilterGain H 0 C = H⁻¹ := by
  have hHdet : IsUnit H.det := (H.isUnit_iff_isUnit_det).mp hH
  have hHTdet : IsUnit Hᵀ.det := by simpa only [Matrix.det_transpose] using hHdet
  have hCdet : IsUnit C.det := (C.isUnit_iff_isUnit_det).mp hC.isUnit
  rw [kalmanFilterGain_def, add_zero, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.mul_assoc C Hᵀ, ← Matrix.mul_assoc Hᵀ Hᵀ⁻¹ _,
    Matrix.mul_nonsing_inv Hᵀ hHTdet, Matrix.one_mul, ← Matrix.mul_assoc C C⁻¹ H⁻¹,
    Matrix.mul_nonsing_inv C hCdet, Matrix.one_mul]

/-- Invertible-observation covariance collapse: when $H$ is square invertible (`IsUnit H`),
$C \succ 0$, and $R = 0$, the posterior conditional covariance vanishes identically. -/
theorem gaussianCondCov_linearObsJointCov_eq_zero_of_isUnit {H : Matrix ι ι ℝ} (hH : IsUnit H)
    {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    (linearObsJointCov H C 0).gaussianCondCov = 0 := by
  have hS : (H * C * Hᵀ + 0).PosDef := by
    rw [add_zero]
    simpa only [star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hH.posDef_star_right_conjugate_iff.mpr hC
  have hHdet : IsUnit H.det := (H.isUnit_iff_isUnit_det).mp hH
  rw [gaussianCondCov_linearObsJointCov_of_posDef H hS, kalmanMeasUpdateCov_def,
    kalmanFilterGain_zero_of_isUnit hH hC, Matrix.nonsing_inv_mul H hHdet, sub_self,
    Matrix.zero_mul]

/-- Invertible-observation mean collapse: when $H$ is square invertible (`IsUnit H`),
$C \succ 0$, and $R = 0$, the conditional mean recovers $H^{-1} g$ independently of $m_0$. -/
theorem gaussianCondMean_linearObsJointCov_of_isUnit {H : Matrix ι ι ℝ} (hH : IsUnit H)
    (m₀ : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ} (hC : C.PosDef) (g : EuclideanSpace ℝ ι) :
    (linearObsJointMean H m₀).gaussianCondMean (linearObsJointCov H C 0) g =
      H⁻¹.toEuclideanLin g := by
  have hS : (H * C * Hᵀ + 0).PosDef := by
    rw [add_zero]
    simpa only [star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hH.posDef_star_right_conjugate_iff.mpr hC
  have hHdet : IsUnit H.det := (H.isUnit_iff_isUnit_det).mp hH
  rw [gaussianCondMean_linearObsJointCov_of_posDef H m₀ hS g,
    kalmanFilterGain_zero_of_isUnit hH hC, map_sub, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul H hHdet,
    Matrix.toLpLin_one, LinearMap.id_apply]
  abel

/-- Invertible-observation kernel collapse: when $H$ is square invertible (`IsUnit H`),
$C \succ 0$, and $R = 0$, the conditional Gaussian kernel is the Dirac measure at $H^{-1} g$. -/
theorem gaussianCondKernel_linearObsJointCov_of_isUnit {H : Matrix ι ι ℝ} (hH : IsUnit H)
    (m₀ : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ} (hC : C.PosDef) (g : EuclideanSpace ℝ ι) :
    (linearObsJointMean H m₀).gaussianCondKernel (linearObsJointCov H C 0) g =
      Measure.dirac (H⁻¹.toEuclideanLin g) := by
  rw [EuclideanSpace.gaussianCondKernel_apply,
    gaussianCondMean_linearObsJointCov_of_isUnit hH m₀ hC g,
    gaussianCondCov_linearObsJointCov_eq_zero_of_isUnit hH hC,
    TauCeti.Probability.multivariateGaussian_zero_right]

/-- Regular conditional distribution collapse for noiseless invertible observations:
$\mathrm{condDistrib}(u \mid H u)$ is almost surely the point mass at $H^{-1} g$. -/
theorem condDistrib_linearObs_noiseless_of_isUnit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {H : Matrix ι ι ℝ} (hH : IsUnit H) (m₀ : EuclideanSpace ℝ ι)
    {C : Matrix ι ι ℝ} (hC : C.PosDef) {u : Ω → EuclideanSpace ℝ ι}
    (hu : HasLaw u (multivariateGaussian m₀ C) P) :
    condDistrib u (fun ω ↦ H.toEuclideanLin (u ω)) P =ᵐ[
        P.map (fun ω ↦ H.toEuclideanLin (u ω))]
      fun g ↦ Measure.dirac (H⁻¹.toEuclideanLin g) := by
  filter_upwards [condDistrib_linearObs_noiseless H m₀ hC.posSemidef hu] with g hg
  rw [hg, gaussianCondKernel_linearObsJointCov_of_isUnit hH m₀ hC g]

/-- Contraction identity for noiseless conditioning: when $C \succ 0$ and
$H C H^\top \succ 0$, applying $C_{\mathrm{post}} C^{-1}$ to $\hat{u}$ gives
$\hat{u} - K^*(H, 0, C) (H \hat{u})$. -/
theorem linearObsContraction_mulVec (H : Matrix κ ι ℝ) {C : Matrix ι ι ℝ}
    (hC : C.PosDef) (hHC : (H * C * Hᵀ).PosDef) (u_hat : ι → ℝ) :
    ((linearObsJointCov H C 0).gaussianCondCov * C⁻¹) *ᵥ u_hat =
      u_hat - kalmanFilterGain H 0 C *ᵥ (H *ᵥ u_hat) := by
  have hS : (H * C * Hᵀ + 0).PosDef := by simpa only [add_zero] using hHC
  have hCdet : IsUnit C.det := (C.isUnit_iff_isUnit_det).mp hC.isUnit
  rw [gaussianCondCov_linearObsJointCov_of_posDef H hS, kalmanMeasUpdateCov_def,
    Matrix.mul_assoc, Matrix.mul_nonsing_inv C hCdet, Matrix.mul_one, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_mulVec]

end KalmanAndCollapse

section PosteriorSampling

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Prior-plus-noise posterior sampling: pushing $(u, \varepsilon) \sim
\mathcal{N}(m_0, C) \otimes \mathcal{N}(0, R)$ forward along
$(u, \varepsilon) \mapsto m_* + (I - K^* H)(u - m_0) + K^* \varepsilon$ yields
$\mathcal{N}(m_*, \mathcal{U}(H, R, C))$, where $K^* = K^*(H, R, C)$. -/
theorem map_kalmanSample_eq_multivariateGaussian (H : Matrix κ ι ℝ)
    (m₀ mStar : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ} {R : Matrix κ κ ℝ}
    (hC : C.PosSemidef) (hR : R.PosSemidef) (hS : (H * C * Hᵀ + R).PosDef) :
    ((multivariateGaussian m₀ C).prod (multivariateGaussian 0 R)).map
        (fun p ↦ mStar + (1 - kalmanFilterGain H R C * H).toEuclideanLin (p.1 - m₀) +
          (kalmanFilterGain H R C).toEuclideanLin p.2) =
      multivariateGaussian mStar (kalmanMeasUpdateCov H R C) := by
  set G : Matrix ι κ ℝ := kalmanFilterGain H R C
  let L : Matrix ι (ι ⊕ κ) ℝ := Matrix.fromCols (1 - G * H) G
  let c : EuclideanSpace ℝ ι := mStar - (1 - G * H).toEuclideanLin m₀
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := κ)
  have hcomp :
      (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
          mStar + (1 - G * H).toEuclideanLin (p.1 - m₀) + G.toEuclideanLin p.2) =
        (fun x : EuclideanSpace ℝ (ι ⊕ κ) ↦ L.toEuclideanLin x + c) ∘ e.symm := by
    funext p
    have hLapply : L.toEuclideanLin (e.symm p) =
        (1 - G * H).toEuclideanLin p.1 + G.toEuclideanLin p.2 := by
      ext i
      rw [show (L.toEuclideanLin (e.symm p)) i = (L *ᵥ (e.symm p).ofLp) i from rfl,
        Matrix.fromCols_mulVec]
      rfl
    rw [Function.comp_apply, hLapply, map_sub]
    dsimp only [c]
    abel
  have hmean : L.toEuclideanLin (e.symm (m₀, 0)) + c = mStar := by
    have h0 := congr_fun hcomp (m₀, 0)
    simp only [Function.comp_apply, sub_self, map_zero, add_zero] at h0
    exact h0.symm
  have hcov : L * Matrix.fromBlocks C 0 0 R * Lᵀ = kalmanMeasUpdateCov H R C := by
    have hInnov : IsUnit (kalmanInnovCov H R C) := by
      rw [kalmanInnovCov_def]; exact hS.isUnit
    have hJos := joseph_completion_of_squares_of_isUnit H hC.isHermitian.isSymm
      hR.isHermitian.isSymm hInnov G
    rw [sub_self, Matrix.zero_mul, Matrix.zero_mul, add_zero] at hJos
    rw [← hJos]
    simp only [L, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromBlocks, Matrix.mul_zero,
      add_zero, zero_add, Matrix.fromCols_mul_fromRows]
  rw [hcomp, ← Measure.map_map (by fun_prop) (e.symm.continuous.measurable),
    map_sumEquivProd_symm_prod_multivariateGaussian m₀ 0 hC hR,
    TauCeti.Probability.map_affine_multivariateGaussian _ (posSemidef_fromBlocks_diag hC hR) L c,
    hmean, hcov]

/-- Taking $m_* = \mathrm{gaussianCondMean}(\mathrm{linearObsJointMean}\,H\,m_0,
\mathrm{linearObsJointCov}\,H\,C\,R, g)$, prior-plus-noise sampling produces the exact
conditional Gaussian posterior kernel evaluated at $g$. -/
theorem map_kalmanSample_condMean_eq_gaussianCondKernel (H : Matrix κ ι ℝ)
    (m₀ : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ} {R : Matrix κ κ ℝ}
    (hC : C.PosSemidef) (hR : R.PosSemidef) (hS : (H * C * Hᵀ + R).PosDef)
    (g : EuclideanSpace ℝ κ) :
    ((multivariateGaussian m₀ C).prod (multivariateGaussian 0 R)).map
        (fun p ↦ (linearObsJointMean H m₀).gaussianCondMean (linearObsJointCov H C R) g +
          (1 - kalmanFilterGain H R C * H).toEuclideanLin (p.1 - m₀) +
          (kalmanFilterGain H R C).toEuclideanLin p.2) =
      (linearObsJointMean H m₀).gaussianCondKernel (linearObsJointCov H C R) g := by
  rw [map_kalmanSample_eq_multivariateGaussian H m₀ _ hC hR hS,
    ← gaussianCondCov_linearObsJointCov_of_posDef H hS,
    EuclideanSpace.gaussianCondKernel_apply]

/-- Randomized-data Kalman update: pushing $(u, \varepsilon) \sim \mathcal{N}(m_0, C) \otimes
\mathcal{N}(0, R)$ forward along $u + K^*(g - (H u + \varepsilon))$ yields the exact conditional
Gaussian posterior kernel evaluated at $g$. -/
theorem map_kalmanObsUpdate_eq_gaussianCondKernel (H : Matrix κ ι ℝ)
    (m₀ : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ} {R : Matrix κ κ ℝ}
    (hC : C.PosSemidef) (hR : R.PosSemidef) (hS : (H * C * Hᵀ + R).PosDef)
    (g : EuclideanSpace ℝ κ) :
    ((multivariateGaussian m₀ C).prod (multivariateGaussian 0 R)).map
        (fun p ↦ p.1 + (kalmanFilterGain H R C).toEuclideanLin
          (g - (H.toEuclideanLin p.1 + p.2))) =
      (linearObsJointMean H m₀).gaussianCondKernel (linearObsJointCov H C R) g := by
  set G : Matrix ι κ ℝ := kalmanFilterGain H R C
  let negL : Matrix κ κ ℝ := -1
  have hneg : (multivariateGaussian (0 : EuclideanSpace ℝ κ) R).map (fun ε ↦ -ε) =
      multivariateGaussian 0 R := by
    have hfun : (fun ε : EuclideanSpace ℝ κ ↦ -ε) = fun ε ↦ negL.toEuclideanLin ε + 0 := by
      funext ε; simp [negL]
    rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian 0 hR negL 0]
    simp [negL]
  have hprod : ((multivariateGaussian m₀ C).prod (multivariateGaussian 0 R)).map
      (fun p ↦ (p.1, -p.2)) = (multivariateGaussian m₀ C).prod (multivariateGaussian 0 R) := by
    rw [show (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ (p.1, -p.2)) =
          Prod.map id (fun ε ↦ -ε) from rfl,
      ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id, hneg]
  have hrew : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
        p.1 + G.toEuclideanLin (g - (H.toEuclideanLin p.1 + p.2))) =
      (fun p ↦ (linearObsJointMean H m₀).gaussianCondMean (linearObsJointCov H C R) g +
        (1 - G * H).toEuclideanLin (p.1 - m₀) + G.toEuclideanLin p.2) ∘
        (fun p ↦ (p.1, -p.2)) := by
    funext p
    rw [Function.comp_apply, gaussianCondMean_linearObsJointCov_of_posDef H m₀ hS g,
      show G = kalmanFilterGain H R C from rfl]
    simp only [map_sub, map_add, map_neg, Matrix.toLpLin_one, LinearMap.sub_apply,
      LinearMap.id_apply, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
    abel
  rw [hrew, ← Measure.map_map (by fun_prop) (by fun_prop), hprod]
  exact map_kalmanSample_condMean_eq_gaussianCondKernel H m₀ hC hR hS g

end PosteriorSampling

section SingularSharpness

private def witnessHSing : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, 0]

/-- Singular innovation-covariance sharpness example: for $R = 0$, $C = I_2$, and rank-deficient
$H = \mathrm{diag}(1, 0)$, the generalized conditional covariance `gaussianCondCov` remains
positive semidefinite and equals $\mathrm{diag}(0, 1)$, while the innovation covariance
$H C H^\top + 0$ fails `PosDef`. -/
theorem exists_linearObs_singular_sharpness :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ),
      H 0 0 = 1 ∧ H 0 1 = 0 ∧ H 1 0 = 0 ∧ H 1 1 = 0 ∧ C = 1 ∧
      (linearObsJointCov H C 0).PosSemidef ∧
      (linearObsJointCov H C 0).gaussianCondCov.PosSemidef ∧
      (linearObsJointCov H C 0).gaussianCondCov = Matrix.diagonal ![0, 1] ∧
      ¬ (H * C * Hᵀ + 0).PosDef := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hPSD : (linearObsJointCov witnessHSing C 0).PosSemidef :=
    posSemidef_linearObsJointCov witnessHSing Matrix.PosDef.one.posSemidef
      Matrix.PosSemidef.zero
  have hS : witnessHSing * C * witnessHSingᵀ + 0 = witnessHSing := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessHSing, C]
  have hPS : witnessHSing.PosSemidef := by
    rw [witnessHSing, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hPinv : witnessHSing.covariancePseudoInverse = witnessHSing := by
    refine (Matrix.eq_covariancePseudoInverse_of_penrose hPS ?_ ?_ ?_ ?_).symm <;>
      · ext i j; fin_cases i <;> fin_cases j <;> simp [witnessHSing]
  have hCondCov : (linearObsJointCov witnessHSing C 0).gaussianCondCov =
      Matrix.diagonal ![0, 1] := by
    rw [Matrix.gaussianCondCov_def, linearObsJointCov_submatrix_inl_inl,
      linearObsJointCov_submatrix_inl_inr, linearObsJointCov_submatrix_inr_inr,
      linearObsJointCov_submatrix_inr_inl, hS, hPinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessHSing, C]
  refine ⟨witnessHSing, C, by simp [witnessHSing], by simp [witnessHSing],
    by simp [witnessHSing], by simp [witnessHSing], rfl, hPSD, hPSD.gaussianCondCov, hCondCov,
    fun hPos ↦ ?_⟩
  have h11 := hPos.diag_pos (i := (1 : Fin 2))
  simp [witnessHSing, C] at h11

end SingularSharpness

end ProbabilityTheory
