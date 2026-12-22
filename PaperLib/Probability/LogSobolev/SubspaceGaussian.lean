module

public import PaperLib.Probability.LogSobolev.Subspace
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.CovariancePseudoInverse
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.SchurComplement
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Subspace Logarithmic Sobolev Inequalities for Multivariate Gaussians

This module proves that every multivariate Gaussian distribution on a finite-dimensional real
inner product space satisfies `MeasureTheory.Measure.SubspaceLogSobolevInequality`:

1. **Schur-complement operator-norm bound**: for any positive-semidefinite block covariance matrix
   `S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ`, the Gaussian conditional covariance satisfies
   `‖S.gaussianCondCov‖ ≤ ‖S‖` in the Euclidean `ℓ²` operator norm.
2. **Multivariate Gaussian subspace LSI**: `multivariateGaussian m S` satisfies
   `SubspaceLogSobolevInequality (multivariateGaussian m S) ‖S‖` for every `S.PosSemidef`, and
   `stdGaussian E` satisfies `SubspaceLogSobolevInequality (stdGaussian E) 1` for every
   finite-dimensional real inner product space `E`.

## Main declarations

* `Matrix.PosSemidef.l2_opNorm_gaussianCondCov_le`: `‖S.gaussianCondCov‖ ≤ ‖S‖` for
  `S.PosSemidef`.
* `ProbabilityTheory.subspaceLogSobolevInequality_multivariateGaussian`:
  `(multivariateGaussian m S).SubspaceLogSobolevInequality ‖S‖` for `S.PosSemidef`.
* `ProbabilityTheory.subspaceLogSobolevInequality_stdGaussian`:
  `(stdGaussian E).SubspaceLogSobolevInequality 1` for finite-dimensional `E`.

## References

* Arne Bouillon, Oliver R. A. Dunbar, *Likelihood-informed dimension reduction across tempered
  Bayesian posteriors*, arXiv:2605.21717 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal
  RealInnerProductSpace

namespace Matrix

/-- **Gaussian conditional covariance operator-norm contraction**: for any positive-semidefinite
block covariance matrix `S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ`, the Euclidean operator norm of the
conditional covariance matrix `S.gaussianCondCov` is bounded above by `‖S‖`. -/
theorem PosSemidef.l2_opNorm_gaussianCondCov_le {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosSemidef) :
    ‖S.gaussianCondCov‖ ≤ ‖S‖ := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · have hzero : S.gaussianCondCov = 0 := by ext i; exact hEmpty.elim i
    rw [hzero, norm_zero]
    exact norm_nonneg _
  · let B := S.gaussianCondCov
    have hB : B.PosSemidef := hS.gaussianCondCov
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    let i₀ : ι := e ⟨0, Fintype.card_pos⟩
    let u : EuclideanSpace ℝ ι := hB.isHermitian.eigenvectorBasis i₀
    have hu_norm : ‖u‖ = 1 := hB.isHermitian.eigenvectorBasis.norm_eq_one i₀
    have heig_val : ‖B‖ = hB.isHermitian.eigenvalues i₀ := by
      rw [hB.l2_opNorm_eq_eigenvalues₀_zero]
      simp [Matrix.IsHermitian.eigenvalues, e, i₀]
    have hmulVec : B *ᵥ u.ofLp = ‖B‖ • u.ofLp := by
      rw [heig_val]
      simpa [u] using hB.isHermitian.mulVec_eigenvectorBasis i₀
    have hu_dot : u.ofLp ⬝ᵥ u.ofLp = 1 := by
      calc u.ofLp ⬝ᵥ u.ofLp = star u.ofLp ⬝ᵥ u.ofLp := by simp
        _ = ⟪u, u⟫_ℝ := (EuclideanSpace.inner_eq_star_dotProduct u u).symm
        _ = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
        _ = 1 := by rw [hu_norm, one_pow]
    have hB_quad : u.ofLp ⬝ᵥ (B *ᵥ u.ofLp) = ‖B‖ := by
      rw [hmulVec, dotProduct_smul, hu_dot, smul_eq_mul, mul_one]
    have hS₂₁ : S.submatrix Sum.inr Sum.inl = (S.submatrix Sum.inl Sum.inr)ᵀ := by
      ext j i
      exact hS.isHermitian.apply (Sum.inl i) (Sum.inr j)
    have hpinv_psd : (S.submatrix Sum.inr Sum.inr).covariancePseudoInverse.PosSemidef :=
      Matrix.posSemidef_covariancePseudoInverse _
    have hschur_nonneg :
        0 ≤ u.ofLp ⬝ᵥ ((S.submatrix Sum.inl Sum.inr *
          (S.submatrix Sum.inr Sum.inr).covariancePseudoInverse *
          S.submatrix Sum.inr Sum.inl) *ᵥ u.ofLp) := by
      rw [hS₂₁, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hvec :
          u.ofLp ᵥ* (S.submatrix Sum.inl Sum.inr) = (S.submatrix Sum.inl Sum.inr)ᵀ *ᵥ u.ofLp :=
        (Matrix.mulVec_transpose _ _).symm
      rw [Matrix.dotProduct_mulVec, hvec]
      simpa using hpinv_psd.dotProduct_mulVec_nonneg ((S.submatrix Sum.inl Sum.inr)ᵀ *ᵥ u.ofLp)
    have hle_S11 : ‖B‖ ≤ u.ofLp ⬝ᵥ ((S.submatrix Sum.inl Sum.inl) *ᵥ u.ofLp) := by
      rw [← hB_quad]
      dsimp only [B]
      rw [Matrix.gaussianCondCov_def, Matrix.sub_mulVec, dotProduct_sub]
      linarith
    let w : EuclideanSpace ℝ (ι ⊕ κ) := WithLp.toLp 2 (Sum.elim u.ofLp 0)
    have hw_norm : ‖w‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [one_pow, EuclideanSpace.norm_sq_eq]
      have hu_sq : ∑ i : ι, ‖u.ofLp i‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, hu_norm, one_pow]
      simpa [w] using hu_sq
    have hS11_eq : u.ofLp ⬝ᵥ ((S.submatrix Sum.inl Sum.inl) *ᵥ u.ofLp) =
        ⟪w, S.toEuclideanLin w⟫_ℝ := by
      have hw_dot : ⟪w, S.toEuclideanLin w⟫_ℝ = w.ofLp ⬝ᵥ (S *ᵥ w.ofLp) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
        rfl
      rw [hw_dot]
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, w,
        Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
        zero_mul, Matrix.submatrix_apply]
    have hquad_le : ⟪w, S.toEuclideanLin w⟫_ℝ ≤ ‖S‖ := by
      calc ⟪w, S.toEuclideanLin w⟫_ℝ ≤ ‖w‖ * ‖S.toEuclideanLin w‖ :=
            real_inner_le_norm w (S.toEuclideanLin w)
        _ = ‖w‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S w‖ := rfl
        _ ≤ ‖w‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) S‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℝ) S).le_opNorm w)
              (norm_nonneg w)
        _ = ‖w‖ * (‖S‖ * ‖w‖) := by rw [Matrix.l2_opNorm_toEuclideanCLM]
        _ = ‖S‖ := by rw [hw_norm]; ring
    exact hle_S11.trans (hS11_eq ▸ hquad_le)

end Matrix

namespace ProbabilityTheory

private def sumOrthonormalEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {d₁ d₂ : ℕ}
    (ψ₁ : E₁ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₁))
    (ψ₂ : E₂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₂)) :
    WithLp 2 (E₁ × E₂) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₁ ⊕ Fin d₂) where
  toFun p := EuclideanSpace.sumEquivProd.symm (ψ₁ p.fst, ψ₂ p.snd)
  invFun v := WithLp.toLp 2 (ψ₁.symm (EuclideanSpace.sumEquivProd v).1,
    ψ₂.symm (EuclideanSpace.sumEquivProd v).2)
  map_add' x y := by
    ext i
    rcases i with i | i <;> simp [EuclideanSpace.sumEquivProd]
  map_smul' r x := by
    ext i
    rcases i with i | i <;> simp [EuclideanSpace.sumEquivProd]
  left_inv p := by
    apply WithLp.ofLp_injective 2
    ext <;> simp
  right_inv v := by
    ext i
    rcases i with i | i <;> simp [EuclideanSpace.sumEquivProd]
  norm_map' p := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖EuclideanSpace.sumEquivProd.symm (ψ₁ p.fst, ψ₂ p.snd)‖ ^ 2 = ‖p‖ ^ 2
    have hsum :
        ‖EuclideanSpace.sumEquivProd.symm (ψ₁ p.fst, ψ₂ p.snd)‖ ^ 2 =
          ‖ψ₁ p.fst‖ ^ 2 + ‖ψ₂ p.snd‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      simp [EuclideanSpace.sumEquivProd]
    rw [hsum, ψ₁.norm_map, ψ₂.norm_map, WithLp.prod_norm_eq_of_L2,
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]

private lemma sumOrthonormalEquiv_fst {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {d₁ d₂ : ℕ}
    (ψ₁ : E₁ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₁))
    (ψ₂ : E₂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₂))
    (p : WithLp 2 (E₁ × E₂)) :
    (EuclideanSpace.sumEquivProd (sumOrthonormalEquiv ψ₁ ψ₂ p)).1 = ψ₁ p.fst := by
  simp [sumOrthonormalEquiv]

private lemma sumOrthonormalEquiv_snd {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {d₁ d₂ : ℕ}
    (ψ₁ : E₁ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₁))
    (ψ₂ : E₂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₂))
    (p : WithLp 2 (E₁ × E₂)) :
    (EuclideanSpace.sumEquivProd (sumOrthonormalEquiv ψ₁ ψ₂ p)).2 = ψ₂ p.snd := by
  simp [sumOrthonormalEquiv]

private lemma l2_opNorm_mul_le {m n k : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (B : Matrix n k ℝ) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  classical
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  have hcomp :
      (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (A * B) =
        ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A).comp
          ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) B) := by
    ext v i
    simp [Matrix.toLpLin_mul_same (p := 2)]
  rw [hcomp]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- **Multivariate Gaussian subspace logarithmic Sobolev inequality**: for any finite index type
`ι`, mean `m : EuclideanSpace ℝ ι`, and symmetric positive-semidefinite covariance matrix
`S : Matrix ι ι ℝ`, `multivariateGaussian m S` satisfies `SubspaceLogSobolevInequality` with
constant `‖S‖`. -/
theorem subspaceLogSobolevInequality_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian m S).SubspaceLogSobolevInequality ‖S‖ := by
  classical
  rw [Measure.SubspaceLogSobolevInequality_def]
  intro E₁ E₂ _ _ _ _ _ _ _ _ _ _ _ _ Φ
  have : FiniteDimensional ℝ (WithLp 2 (E₁ × E₂)) := Φ.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℝ (E₁ × E₂) :=
    (WithLp.linearEquiv 2 ℝ (E₁ × E₂)).finiteDimensional
  have : FiniteDimensional ℝ E₁ :=
    FiniteDimensional.of_injective (LinearMap.inl ℝ E₁ E₂) LinearMap.inl_injective
  have : FiniteDimensional ℝ E₂ :=
    FiniteDimensional.of_injective (LinearMap.inr ℝ E₁ E₂) LinearMap.inr_injective
  let d₁ := Module.finrank ℝ E₁
  let d₂ := Module.finrank ℝ E₂
  let ψ₁ : E₁ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₁) := (stdOrthonormalBasis ℝ E₁).repr
  let ψ₂ : E₂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₂) := (stdOrthonormalBasis ℝ E₂).repr
  let Ψ := sumOrthonormalEquiv ψ₁ ψ₂
  let U := Φ.trans Ψ
  let Q : Matrix (Fin d₁ ⊕ Fin d₂) ι ℝ :=
    LinearMap.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis
      (EuclideanSpace.basisFun (Fin d₁ ⊕ Fin d₂) ℝ).toBasis U.toLinearMap
  have hQU : Q.toEuclideanLin = U.toLinearMap := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_toMatrix _ _ _
  have hQ_norm : ‖Q‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    change ‖Q.toEuclideanLin x‖ ≤ 1 * ‖x‖
    rw [hQU, one_mul]
    exact (U.norm_map x).le
  have hQT_norm : ‖Qᵀ‖ ≤ 1 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.l2_opNorm_conjTranspose Q).symm ▸ hQ_norm
  let m' : EuclideanSpace ℝ (Fin d₁ ⊕ Fin d₂) := Q.toEuclideanLin m
  let S' : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ := Q * S * Qᵀ
  have hS'_psd : S'.PosSemidef := hS.mul_mul_conjTranspose_same Q
  have hS'_norm : ‖S'‖ ≤ ‖S‖ := by
    calc ‖Q * S * Qᵀ‖ ≤ ‖Q * S‖ * ‖Qᵀ‖ := l2_opNorm_mul_le (Q * S) Qᵀ
      _ ≤ (‖Q‖ * ‖S‖) * ‖Qᵀ‖ := mul_le_mul_of_nonneg_right (l2_opNorm_mul_le Q S) (norm_nonneg _)
      _ ≤ (1 * ‖S‖) * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hQ_norm (norm_nonneg _)) hQT_norm
          (norm_nonneg _) (by positivity)
      _ = ‖S‖ := by ring
  have hmapU : (multivariateGaussian m S).map U = multivariateGaussian m' S' := by
    have hfun : (U : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin d₁ ⊕ Fin d₂)) =
        fun x ↦ Q.toEuclideanLin x + 0 := by
      ext x i
      have hx : U x = Q.toEuclideanLin x := by
        simpa using (LinearMap.congr_fun hQU x).symm
      simp [hx]
    rw [hfun]
    simpa [m', S'] using TauCeti.Probability.map_affine_multivariateGaussian m hS Q 0
  have hZ₁_m : Measurable (fun z : EuclideanSpace ℝ ι ↦ (Φ z).fst) :=
    ((WithLp.fstL 2 ℝ E₁ E₂).comp
      Φ.toContinuousLinearEquiv.toContinuousLinearMap).continuous.measurable
  have hZ₂_m : Measurable (fun z : EuclideanSpace ℝ ι ↦ (Φ z).snd) :=
    ((WithLp.sndL 2 ℝ E₁ E₂).comp
      Φ.toContinuousLinearEquiv.toContinuousLinearMap).continuous.measurable
  have hψ₁s_m : Measurable ψ₁.symm := ψ₁.symm.continuous.measurable
  have hψ₂_m : Measurable ψ₂ := ψ₂.continuous.measurable
  have hψ₂s_m : Measurable ψ₂.symm := ψ₂.symm.continuous.measurable
  let κ : Kernel E₂ E₁ :=
    ((m'.gaussianCondKernel S').comap ψ₂ hψ₂_m).map ψ₁.symm
  have hcomp :
      (multivariateGaussian m S).map (fun z ↦ ((Φ z).snd, (Φ z).fst)) =
        ((multivariateGaussian m S).map (fun z ↦ (Φ z).snd)) ⊗ₘ κ := by
    have h1 :
        (multivariateGaussian m S).map (fun z ↦ ((Φ z).snd, (Φ z).fst)) =
          ((multivariateGaussian m' S').map
              (fun x ↦ ((EuclideanSpace.sumEquivProd x).2,
                (EuclideanSpace.sumEquivProd x).1))).map (Prod.map ψ₂.symm ψ₁.symm) := by
      rw [← hmapU, Measure.map_map (by fun_prop) U.continuous.measurable,
        Measure.map_map (hψ₂s_m.prodMap hψ₁s_m) (by fun_prop)]
      congr 1
      funext z
      dsimp only [Function.comp_apply, Prod.map_apply, U, LinearIsometryEquiv.coe_trans, Ψ]
      rw [sumOrthonormalEquiv_fst, sumOrthonormalEquiv_snd]
      simp
    have h2 :
        (multivariateGaussian m S).map (fun z ↦ (Φ z).snd) =
          (multivariateGaussian (EuclideanSpace.sumEquivProd m').2
            (S'.submatrix Sum.inr Sum.inr)).map ψ₂.symm := by
      have hmarg :
          (multivariateGaussian m' S').map (fun x ↦ (EuclideanSpace.sumEquivProd x).2) =
            multivariateGaussian (EuclideanSpace.sumEquivProd m').2
              (S'.submatrix Sum.inr Sum.inr) := by
        have hpair_m : Measurable (fun x : EuclideanSpace ℝ (Fin d₁ ⊕ Fin d₂) ↦
            ((EuclideanSpace.sumEquivProd x).2, (EuclideanSpace.sumEquivProd x).1)) := by
          fun_prop
        have hf : (fun x : EuclideanSpace ℝ (Fin d₁ ⊕ Fin d₂) ↦ (EuclideanSpace.sumEquivProd x).2) =
            Prod.fst ∘ (fun x ↦ ((EuclideanSpace.sumEquivProd x).2,
              (EuclideanSpace.sumEquivProd x).1)) := rfl
        rw [hf, ← Measure.map_map measurable_fst hpair_m,
          EuclideanSpace.map_snd_fst_multivariateGaussian m' hS'_psd]
        exact Measure.fst_compProd _ _
      rw [← hmarg, ← hmapU, Measure.map_map (by fun_prop) U.continuous.measurable,
        Measure.map_map hψ₂s_m (by fun_prop)]
      congr 1
      funext z
      dsimp only [Function.comp_apply, U, LinearIsometryEquiv.coe_trans, Ψ]
      rw [sumOrthonormalEquiv_snd]
      simp
    rw [h1, h2, EuclideanSpace.map_snd_fst_multivariateGaussian m' hS'_psd]
    ext s hs
    rw [Measure.map_apply (hψ₂s_m.prodMap hψ₁s_m) hs,
      Measure.compProd_apply ((hψ₂s_m.prodMap hψ₁s_m) hs),
      Measure.compProd_apply hs,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hψ₂s_m]
    refine lintegral_congr fun y₂ ↦ ?_
    dsimp only [κ]
    rw [Kernel.map_apply _ hψ₁s_m, Kernel.comap_apply, ψ₂.apply_symm_apply,
      Measure.map_apply hψ₁s_m (measurable_prodMk_left hs)]
    rfl
  have hae := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hZ₂_m hZ₁_m hcomp
  filter_upwards [hae] with z₂ hz₂
  rw [hz₂]
  dsimp only [κ]
  rw [Kernel.map_apply _ hψ₁s_m, Kernel.comap_apply,
    EuclideanSpace.gaussianCondKernel_apply]
  have hlsi := logSobolevInequality_multivariateGaussian
    (m'.gaussianCondMean S' (ψ₂ z₂)) hS'_psd.gaussianCondCov
  exact (hlsi.mono (hS'_psd.l2_opNorm_gaussianCondCov_le.trans hS'_norm)).map_linearIsometryEquiv
    ψ₁.symm

/-- **Standard Gaussian subspace logarithmic Sobolev inequality**: on every finite-dimensional
real inner product space `E`, `stdGaussian E` satisfies `SubspaceLogSobolevInequality` with
constant `1`. -/
theorem subspaceLogSobolevInequality_stdGaussian (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    (stdGaussian E).SubspaceLogSobolevInequality 1 := by
  let d := Module.finrank ℝ E
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ E).repr
  have hmap : (stdGaussian E).map e = multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [stdGaussian_map e, ← map_pi_eq_stdGaussian,
      TauCeti.Probability.multivariateGaussian_one_eq_map_pi]
    simp
  have hlsi_mv :
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1).SubspaceLogSobolevInequality 1 := by
    refine (subspaceLogSobolevInequality_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      Matrix.PosSemidef.one).mono ?_
    rcases isEmpty_or_nonempty (Fin d) with hEmpty | hNonempty
    · have hzero : (1 : Matrix (Fin d) (Fin d) ℝ) = 0 := Subsingleton.elim _ _
      rw [hzero, norm_zero]
      exact zero_le_one
    · simp
  have hlsi : ((stdGaussian E).map e).SubspaceLogSobolevInequality 1 := by
    convert hlsi_mv
  exact (Measure.subspaceLogSobolevInequality_map_linearIsometryEquiv_iff
    (stdGaussian E) 1 e).mp hlsi

end ProbabilityTheory
