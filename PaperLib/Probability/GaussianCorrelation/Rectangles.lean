module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import PaperLib.Probability.GaussianCorrelation.Laplace
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Continuity
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Coordinate-Rectangle Gaussian Correlation Inequality

This module proves the coordinate-rectangle case of Royen's Gaussian correlation inequality via
the Latała--Matlak block-covariance interpolation and Laplace--CDF positivity method: for any
centered multivariate Gaussian distribution $\mathcal{N}(0, S)$ on
$\mathbb{R}^{\iota_1 \oplus \iota_2}$ with positive-semidefinite covariance $S$ (possibly
singular) and any nonnegative thresholds $a_i, b_j \ge 0$,
$$
  \mathcal{N}(0, S)\!\left(\forall i,\, |x_{\mathrm{inl}\,i}| \le a_i\right)
  \cdot
  \mathcal{N}(0, S)\!\left(\forall j,\, |x_{\mathrm{inr}\,j}| \le b_j\right)
  \le
  \mathcal{N}(0, S)\!\left(
    \forall i,\, |x_{\mathrm{inl}\,i}| \le a_i \text{ and }
    \forall j,\, |x_{\mathrm{inr}\,j}| \le b_j
  \right).
$$

## Main declarations

- `ProbabilityTheory.multivariateGaussian_rect_mul_le_inter`: coordinate-rectangle Gaussian
  correlation inequality for arbitrary positive-semidefinite covariance matrices `S`.

## References

* Volker Betz, Steffen Polzer, *A functional central limit theorem for Polaron path measures*,
  arXiv:2106.06447 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Principal-Minor Expansion and Block Covariance Interpolation -/

section BlockMinors

private lemma det_one_add_diagonal_mul_eq_sum_minors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) (M : Matrix ι ι ℝ) :
    (1 + Matrix.diagonal lam * M).det =
      ∑ J : Finset ι, (∏ j ∈ J, lam j) *
        (M.submatrix (Subtype.val : J → ι) (Subtype.val : J → ι)).det := by
  let D := (Matrix.detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ)
  have h1 : (1 + Matrix.diagonal lam * M).det =
      D ((fun i ↦ (Matrix.diagonal lam * M) i) + fun i ↦ (1 : Matrix ι ι ℝ) i) := by
    rw [add_comm]; rfl
  rw [h1, D.map_add_univ]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have h_smul : J.piecewise (fun i ↦ (Matrix.diagonal lam * M) i)
      (fun i ↦ (1 : Matrix ι ι ℝ) i) =
      fun i ↦ (if i ∈ J then lam i else 1) •
        J.piecewise M (1 : Matrix ι ι ℝ) i := by
    funext i j
    simp only [Finset.piecewise, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  change D (J.piecewise (fun i ↦ (Matrix.diagonal lam * M) i)
    (fun i ↦ (1 : Matrix ι ι ℝ) i)) = _
  rw [h_smul, D.map_smul_univ]
  have hprod : (∏ i : ι, if i ∈ J then lam i else 1) = ∏ j ∈ J, lam j := by
    simp [Finset.prod_ite_mem]
  have hdet : D (J.piecewise M (1 : Matrix ι ι ℝ)) =
      (M.submatrix (Subtype.val : J → ι) (Subtype.val : J → ι)).det :=
    Matrix.det_piecewise_one_eq_submatrix_det M J
  rw [hprod, hdet, smul_eq_mul]

private lemma det_one_add_diag_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) {mu : ι → ℝ} (hmu : ∀ i, 0 ≤ mu i) :
    0 < (1 + Matrix.diagonal mu * B).det := by
  let R := Matrix.diagonal fun i ↦ Real.sqrt (mu i)
  have hR_herm : R.conjTranspose = R := Matrix.isHermitian_diagonal _
  have hR_sq : R * R = Matrix.diagonal mu := by
    ext i j
    simp only [R, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij; simp [Real.mul_self_sqrt (hmu i)]
    · simp [hij]
  have hmul : Matrix.diagonal mu * B = R * (R * B) := by rw [← Matrix.mul_assoc, hR_sq]
  rw [hmul, Matrix.det_one_add_mul_comm]
  refine (Matrix.PosDef.one.add_posSemidef ?_).det_pos
  have h := hB.mul_mul_conjTranspose_same R
  rwa [hR_herm] at h

private def blockInterp {ι₁ ι₂ : Type*} (S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) (τ : ℝ) :
    Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ :=
  Matrix.fromBlocks S.toBlocks₁₁ (τ • S.toBlocks₁₂) (τ • S.toBlocks₂₁) S.toBlocks₂₂

private def blockDerivDir {ι₁ ι₂ : Type*} (S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) :
    Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ :=
  Matrix.fromBlocks 0 S.toBlocks₁₂ S.toBlocks₂₁ 0

private lemma blockInterp_zero_eq {ι₁ ι₂ : Type*} (S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) :
    blockInterp S 0 = Matrix.fromBlocks S.toBlocks₁₁ 0 0 S.toBlocks₂₂ := by
  simp [blockInterp]

private lemma blockInterp_one_eq {ι₁ ι₂ : Type*} (S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) :
    blockInterp S 1 = S := by
  simp [blockInterp, Matrix.fromBlocks_toBlocks]

private lemma blockInterp_eq_add_smul {ι₁ ι₂ : Type*} (S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ)
    (τ : ℝ) :
    blockInterp S τ = blockInterp S 0 + τ • blockDerivDir S := by
  ext i j
  cases i <;> cases j <;> simp [blockInterp, blockDerivDir]

private lemma blockInterp_eq_convex_comb {ι₁ ι₂ : Type*} (S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ)
    (τ : ℝ) :
    blockInterp S τ =
      ((1 - τ) / 2) •
        Matrix.fromBlocks S.toBlocks₁₁ (-S.toBlocks₁₂) (-S.toBlocks₂₁) S.toBlocks₂₂ +
      ((1 + τ) / 2) • S := by
  ext i j
  cases i <;> cases j <;>
    simp only [blockInterp, Matrix.add_apply, Matrix.smul_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂,
      Matrix.of_apply, Matrix.neg_apply, smul_eq_mul] <;> ring

private def blockFlipVec {ι₁ ι₂ : Type*} (x : ι₁ ⊕ ι₂ →₀ ℝ) : ι₁ ⊕ ι₂ →₀ ℝ :=
  { support := x.support
    toFun := fun k ↦ Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (-1 : ℝ)) k * x k
    mem_support_toFun := fun k ↦ by
      simp only [Finsupp.mem_support_iff, ne_eq, mul_eq_zero]
      cases k <;> simp }

private lemma blockFlip_quad_eq {ι₁ ι₂ : Type*} (S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ)
    (x : ι₁ ⊕ ι₂ →₀ ℝ) :
    (x.sum fun i xi ↦ x.sum fun j xj ↦
        star xi * Matrix.fromBlocks S.toBlocks₁₁ (-S.toBlocks₁₂) (-S.toBlocks₂₁) S.toBlocks₂₂ i j *
          xj) =
      ((blockFlipVec x).sum fun i xi ↦ (blockFlipVec x).sum fun j xj ↦ star xi * S i j * xj) := by
  simp only [Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  cases i <;> cases j <;> simp [blockFlipVec, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
    Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]

private lemma posSemidef_block_flip {ι₁ ι₂ : Type*} {S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ}
    (hS : S.PosSemidef) :
    (Matrix.fromBlocks S.toBlocks₁₁ (-S.toBlocks₁₂) (-S.toBlocks₂₁) S.toBlocks₂₂).PosSemidef := by
  refine ⟨?_, fun x ↦ by rw [blockFlip_quad_eq]; exact hS.2 (blockFlipVec x)⟩
  ext i j
  have hij := congrFun (congrFun hS.isHermitian.eq i) j
  cases i <;> cases j <;>
    simpa [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂] using hij

private lemma posDef_block_flip {ι₁ ι₂ : Type*} {S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ}
    (hS : S.PosDef) :
    (Matrix.fromBlocks S.toBlocks₁₁ (-S.toBlocks₁₂) (-S.toBlocks₂₁) S.toBlocks₂₂).PosDef := by
  refine ⟨(posSemidef_block_flip hS.posSemidef).1, fun x hx ↦ ?_⟩
  rw [blockFlip_quad_eq]
  refine hS.2 fun h0 ↦ hx (Finsupp.ext fun k ↦ ?_)
  have hk := congrFun (congrArg DFunLike.coe h0) k
  cases k <;> simpa [blockFlipVec] using hk

private lemma posSemidef_blockInterp {ι₁ ι₂ : Type*} {S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ}
    (hS : S.PosSemidef) {τ : ℝ} (hτ₀ : -1 ≤ τ) (hτ₁ : τ ≤ 1) :
    (blockInterp S τ).PosSemidef := by
  rw [blockInterp_eq_convex_comb]
  exact ((posSemidef_block_flip hS).smul (by linarith)).add (hS.smul (by linarith))

private lemma posDef_blockInterp {ι₁ ι₂ : Type*} {S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ}
    (hS : S.PosDef) {τ : ℝ} (hτ₀ : -1 ≤ τ) (hτ₁ : τ < 1) :
    (blockInterp S τ).PosDef := by
  rw [blockInterp_eq_convex_comb]
  exact ((posDef_block_flip hS).smul (by linarith)).add_posSemidef
    (hS.posSemidef.smul (by linarith))

private lemma deriv_det_blockInterp_nonpos {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    [DecidableEq κ₁] [DecidableEq κ₂] {T : Matrix (κ₁ ⊕ κ₂) (κ₁ ⊕ κ₂) ℝ} (hT : T.PosDef)
    {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ < 1) :
    ∃ d ≤ 0, HasDerivAt (fun t ↦ (blockInterp T t).det) d τ := by
  have hA_pd : T.toBlocks₁₁.PosDef := hT.submatrix Sum.inl_injective
  cases hA_pd.isUnit.nonempty_invertible
  let N : Matrix κ₂ κ₂ ℝ := T.toBlocks₂₁ * T.toBlocks₁₁⁻¹ * T.toBlocks₁₂
  have hT_herm : T.toBlocks₂₁ = T.toBlocks₁₂.conjTranspose := by
    ext j i
    simpa [Matrix.toBlocks₂₁, Matrix.toBlocks₁₂] using
      (congrFun (congrFun hT.isHermitian.eq (Sum.inr j)) (Sum.inl i)).symm
  have hN_psd : N.PosSemidef := by
    dsimp [N]
    rw [hT_herm]
    exact hA_pd.posSemidef.inv.conjTranspose_mul_mul_same T.toBlocks₁₂
  have hdet_eq : ∀ t : ℝ,
      (blockInterp T t).det = T.toBlocks₁₁.det * (T.toBlocks₂₂ - t ^ 2 • N).det := by
    intro t
    dsimp [blockInterp]
    rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
    congr 2
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq, N, Matrix.mul_assoc]
  have hschur_pd : (T.toBlocks₂₂ - τ ^ 2 • N).PosDef := by
    have hB_pd : (blockInterp T τ).PosDef := posDef_blockInterp hT (by linarith) hτ₁
    have hB_blocks : blockInterp T τ =
        Matrix.fromBlocks T.toBlocks₁₁ (τ • T.toBlocks₁₂)
          (τ • T.toBlocks₁₂).conjTranspose T.toBlocks₂₂ := by
      simp [blockInterp, hT_herm]
    have hsch_psd : (T.toBlocks₂₂ - τ ^ 2 • N).PosSemidef := by
      have hB_psd := hB_pd.posSemidef
      rw [hB_blocks] at hB_psd
      have hsch := hB_psd.schur_complement₁₁ hA_pd.posSemidef.inv.isHermitian (by simp)
      have heq : T.toBlocks₂₂ -
          (τ • T.toBlocks₁₂).conjTranspose * T.toBlocks₁₁⁻¹ * (τ • T.toBlocks₁₂) =
          T.toBlocks₂₂ - τ ^ 2 • N := by
        simp only [Matrix.conjTranspose_smul, star_trivial, ← hT_herm,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq, N, Matrix.mul_assoc]
      rwa [← heq]
    refine hsch_psd.posDef_iff_det_ne_zero.mpr fun h0 ↦ ?_
    have hB_det := hB_pd.det_pos.ne'
    rw [hdet_eq τ, h0, mul_zero] at hB_det
    exact hB_det rfl
  have hjac' : HasDerivAt (fun t : ℝ ↦ (blockInterp T t).det)
      (T.toBlocks₁₁.det * -(2 * τ * (T.toBlocks₂₂ - τ ^ 2 • N).det *
        Matrix.trace ((T.toBlocks₂₂ - τ ^ 2 • N)⁻¹ * N))) τ := by
    let S₂ := T.toBlocks₂₂ - τ ^ 2 • N
    have hS₂_unit : IsUnit S₂.det := isUnit_iff_ne_zero.mpr hschur_pd.det_pos.ne'
    have hfactor : ∀ t : ℝ, (T.toBlocks₂₂ - t ^ 2 • N).det =
        S₂.det * (1 + (τ ^ 2 - t ^ 2) • (S₂⁻¹ * N)).det := by
      intro t
      have hmat : T.toBlocks₂₂ - t ^ 2 • N = S₂ * (1 + (τ ^ 2 - t ^ 2) • (S₂⁻¹ * N)) := by
        rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv S₂ hS₂_unit, Matrix.one_mul]
        ext j₁ j₂
        simp only [S₂, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hmat, Matrix.det_mul]
    have hpoly : HasDerivAt (fun t : ℝ ↦ τ ^ 2 - t ^ 2) (-(2 * τ)) τ := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * τ) τ := by
        have h := hasDerivAt_pow 2 τ
        simpa [Nat.cast_ofNat, pow_one] using h
      simpa using hsq.const_sub (τ ^ 2)
    have hdet1 := (Matrix.hasDerivAt_det_one_add_smul (S₂⁻¹ * N)).comp_of_eq τ hpoly (by ring)
    have hdet2 := (hdet1.const_mul S₂.det).const_mul T.toBlocks₁₁.det
    simp only [Function.comp_def] at hdet2
    have hfun : (fun t : ℝ ↦
        T.toBlocks₁₁.det * (S₂.det * (1 + (τ ^ 2 - t ^ 2) • (S₂⁻¹ * N)).det)) =
        fun t ↦ (blockInterp T t).det := by
      ext t
      rw [← hfactor t, hdet_eq t]
    rw [hfun] at hdet2
    refine hdet2.congr_deriv ?_
    dsimp [S₂]
    ring
  refine ⟨_, ?_, hjac'⟩
  have htr_nonneg : 0 ≤ Matrix.trace ((T.toBlocks₂₂ - τ ^ 2 • N)⁻¹ * N) := by
    let S_inv := (T.toBlocks₂₂ - τ ^ 2 • N)⁻¹
    have hS_inv_psd : S_inv.PosSemidef := hschur_pd.posSemidef.inv
    let Q := CFC.sqrt S_inv
    have hQ_herm : Q.conjTranspose = Q :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S_inv)).isHermitian.eq
    have hQ_sq : Q * Q = S_inv := CFC.sqrt_mul_sqrt_self S_inv hS_inv_psd.nonneg
    have htr_eq : Matrix.trace (S_inv * N) = Matrix.trace (Q * N * Q) := by
      rw [← hQ_sq, Matrix.mul_assoc, Matrix.trace_mul_comm Q (Q * N), ← Matrix.mul_assoc]
    rw [htr_eq]
    have hQNQ_psd : (Q * N * Q).PosSemidef := by
      have h := hN_psd.mul_mul_conjTranspose_same Q
      rwa [hQ_herm] at h
    exact hQNQ_psd.trace_nonneg
  have hprod_nonneg : 0 ≤ T.toBlocks₁₁.det * (2 * τ * (T.toBlocks₂₂ - τ ^ 2 • N).det *
      Matrix.trace ((T.toBlocks₂₂ - τ ^ 2 • N)⁻¹ * N)) :=
    mul_nonneg hA_pd.det_pos.le
      (mul_nonneg (mul_nonneg (by linarith) hschur_pd.det_pos.le) htr_nonneg)
  linarith

private lemma deriv_principalMinor_blockInterp_nonpos {ι₁ ι₂ : Type*}
    [DecidableEq ι₁] [DecidableEq ι₂] {S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} (hS : S.PosDef)
    (J : Finset (ι₁ ⊕ ι₂)) {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ < 1) :
    ∃ d ≤ 0, HasDerivAt
      (fun t ↦ ((blockInterp S t).submatrix (Subtype.val : J → ι₁ ⊕ ι₂) Subtype.val).det) d τ := by
  let J₁ : Finset ι₁ := J.preimage Sum.inl Sum.inl_injective.injOn
  let J₂ : Finset ι₂ := J.preimage Sum.inr Sum.inr_injective.injOn
  let emb : J₁ ⊕ J₂ → ι₁ ⊕ ι₂ := Sum.elim (fun x ↦ Sum.inl x.val) (fun y ↦ Sum.inr y.val)
  have hemb_inj : Function.Injective emb := by
    rintro (⟨x₁, hx₁⟩ | ⟨y₁, hy₁⟩) (⟨x₂, hx₂⟩ | ⟨y₂, hy₂⟩) h
    · injection h with h'; subst h'; rfl
    · cases h
    · cases h
    · injection h with h'; subst h'; rfl
  let equivJ : J₁ ⊕ J₂ ≃ J :=
    { toFun := fun s ↦ match s with
        | Sum.inl ⟨i, hi⟩ => ⟨Sum.inl i, Finset.mem_preimage.mp hi⟩
        | Sum.inr ⟨j, hj⟩ => ⟨Sum.inr j, Finset.mem_preimage.mp hj⟩
      invFun := fun x ↦ match x with
        | ⟨Sum.inl i, hi⟩ => Sum.inl ⟨i, Finset.mem_preimage.mpr hi⟩
        | ⟨Sum.inr j, hj⟩ => Sum.inr ⟨j, Finset.mem_preimage.mpr hj⟩
      left_inv := fun s ↦ by rcases s with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
      right_inv := fun x ↦ by rcases x with ⟨_ | _, _⟩ <;> rfl }
  have hsub_eq : ∀ t : ℝ,
      ((blockInterp S t).submatrix (Subtype.val : J → ι₁ ⊕ ι₂) Subtype.val).det =
        (blockInterp (S.submatrix emb emb) t).det := by
    intro t
    have hreindex := Matrix.det_submatrix_equiv_self equivJ
      ((blockInterp S t).submatrix (Subtype.val : J → ι₁ ⊕ ι₂) Subtype.val)
    rw [← hreindex]
    congr 1
    ext r c
    rcases r with ⟨r₁, hr₁⟩ | ⟨r₂, hr₂⟩ <;> rcases c with ⟨c₁, hc₁⟩ | ⟨c₂, hc₂⟩ <;>
      simp [equivJ, emb, blockInterp, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
        Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]
  simp_rw [hsub_eq]
  exact deriv_det_blockInterp_nonpos (hS.submatrix hemb_inj) hτ₀ hτ₁

private lemma contDiff_principalMinor_blockInterp {ι₁ ι₂ : Type*}
    [DecidableEq ι₁] [DecidableEq ι₂] (S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ)
    (J : Finset (ι₁ ⊕ ι₂)) :
    ContDiff ℝ ⊤
      (fun t ↦ ((blockInterp S t).submatrix (Subtype.val : J → ι₁ ⊕ ι₂) Subtype.val).det) := by
  have hfun : (fun t ↦ ((blockInterp S t).submatrix (Subtype.val : J → ι₁ ⊕ ι₂) Subtype.val).det) =
      fun t ↦ ∑ σ : Equiv.Perm J, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ j : J, ((blockInterp S 0) (σ j).val j.val + t * (blockDerivDir S) (σ j).val j.val) := by
    ext t
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Matrix.submatrix_apply, blockInterp_eq_add_smul]
    simp
  rw [hfun]
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun j _ ↦ ?_)
  exact contDiff_const.add (contDiff_id.mul contDiff_const)

private def minorWeight {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) (J : Finset (ι₁ ⊕ ι₂)) (t : ℝ) : ℝ :=
  -(1 / 2 : ℝ) *
    deriv (fun s ↦ ((blockInterp S s).submatrix (Subtype.val : J → ι₁ ⊕ ι₂) Subtype.val).det) t

private lemma continuous_minorWeight {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) (J : Finset (ι₁ ⊕ ι₂)) :
    Continuous (minorWeight S J) :=
  continuous_const.mul ((contDiff_principalMinor_blockInterp S J).continuous_deriv (by simp))

private lemma minorWeight_nonneg {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    {S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} (hS : S.PosDef) (J : Finset (ι₁ ⊕ ι₂))
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    0 ≤ minorWeight S J t := by
  obtain ⟨d, hd, hderiv⟩ := deriv_principalMinor_blockInterp_nonpos hS J ht₀ ht₁
  rw [minorWeight, hderiv.deriv]
  linarith

private lemma hasDerivAt_det_rpow_neg_half {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] {S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} (hS : S.PosDef)
    {mu : ι₁ ⊕ ι₂ → ℝ} (hmu : ∀ i, 0 ≤ mu i) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    HasDerivAt
      (fun s ↦ (1 + Matrix.diagonal mu * blockInterp S s).det ^ (-1 / 2 : ℝ))
      ((1 + Matrix.diagonal mu * blockInterp S t).det ^ (-3 / 2 : ℝ) *
        ∑ J : Finset (ι₁ ⊕ ι₂), minorWeight S J t * ∏ j ∈ J, mu j) t := by
  have hdet_eq : (fun s ↦ (1 + Matrix.diagonal mu * blockInterp S s).det) =
      fun s ↦ ∑ J : Finset (ι₁ ⊕ ι₂), (∏ j ∈ J, mu j) *
        ((blockInterp S s).submatrix (Subtype.val : J → ι₁ ⊕ ι₂) Subtype.val).det := by
    ext s
    exact det_one_add_diagonal_mul_eq_sum_minors mu (blockInterp S s)
  have hdet_deriv : HasDerivAt
      (fun s ↦ (1 + Matrix.diagonal mu * blockInterp S s).det)
      (∑ J : Finset (ι₁ ⊕ ι₂), (∏ j ∈ J, mu j) *
        deriv (fun s ↦ ((blockInterp S s).submatrix (Subtype.val : J → ι₁ ⊕ ι₂)
          Subtype.val).det) t) t := by
    rw [hdet_eq]
    refine HasDerivAt.fun_sum fun J _ ↦ ?_
    exact ((contDiff_principalMinor_blockInterp S J).differentiable
      (by simp) t).hasDerivAt.const_mul _
  have hdet_pos : 0 < (1 + Matrix.diagonal mu * blockInterp S t).det :=
    det_one_add_diag_pos (posSemidef_blockInterp hS.posSemidef (by linarith) ht₁.le) hmu
  have hrpow := hdet_deriv.rpow_const (p := (-1 / 2 : ℝ)) (Or.inl hdet_pos.ne')
  refine hrpow.congr_deriv ?_
  have hexp : (-1 / 2 : ℝ) - 1 = -3 / 2 := by norm_num
  rw [hexp, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  simp only [minorWeight]
  ring

end BlockMinors

/-! ### Exponential-Weighted CDF Measure and Difference Measure -/

section CoordinateRectangles

private lemma lintegral_fin_nat_prod_eq_prod {n : ℕ} {E : Fin n → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : Fin n) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    {f : (i : Fin n) → E i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : Fin n) → E i, ∏ i, f i (x i) ∂(Measure.pi μ) =
      ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmp := (measurePreserving_piFinSuccAbove μ 0).symm
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove E 0).symm.measurableEmbedding]
    have hfun : ∀ p : E 0 × ((j : Fin n) → E (Fin.succAbove 0 j)),
        (∏ i : Fin (n + 1), f i (((MeasurableEquiv.piFinSuccAbove E 0).symm p) i)) =
          f 0 p.1 * ∏ j : Fin n, f (Fin.succAbove 0 j) (p.2 j) := by
      rintro ⟨a, g⟩
      rw [Fin.prod_univ_succ]
      rfl
    simp_rw [hfun]
    have htail_meas : Measurable (fun g : (j : Fin n) → E (Fin.succAbove 0 j) ↦
        ∏ j, f (Fin.succAbove 0 j) (g j)) :=
      Finset.measurable_prod _ fun j _ ↦ (hf (Fin.succAbove 0 j)).comp (measurable_pi_apply j)
    rw [lintegral_prod_mul (hf 0).aemeasurable htail_meas.aemeasurable,
      ih (fun j ↦ hf (Fin.succAbove 0 j)), Fin.prod_univ_succ]
    simp only [Fin.succAbove_zero]
    rfl

private lemma lintegral_fintype_prod_eq_prod {ι : Type*} [Fintype ι] {E : ι → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : ι) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    {f : (i : ι) → E i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : ι) → E i, ∏ i, f i (x i) ∂(Measure.pi μ) =
      ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hmp := measurePreserving_piCongrLeft μ e
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.piCongrLeft E e).measurableEmbedding]
  have hfun : ∀ x : (k : Fin (Fintype.card ι)) → E (e k),
      (∏ i : ι, f i ((MeasurableEquiv.piCongrLeft E e x) i)) =
        ∏ k : Fin (Fintype.card ι), f (e k) (x k) := fun x ↦ by
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [MeasurableEquiv.piCongrLeft]
  simp_rw [hfun]
  rw [lintegral_fin_nat_prod_eq_prod (fun k ↦ hf (e k))]
  exact e.prod_comp (fun i ↦ ∫⁻ x, f i x ∂(μ i))

private def expOneMeasure : Measure ℝ :=
  (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (Real.exp (-y))

private lemma lintegral_exp_neg_Ioi_volume {a : ℝ} (ha : 0 < a) (u : ℝ) :
    ∫⁻ r in Set.Ioi u, ENNReal.ofReal (Real.exp (-a * r)) =
      ENNReal.ofReal (Real.exp (-a * u) / a) := by
  have hint : IntegrableOn (fun r : ℝ ↦ Real.exp (-a * r)) (Set.Ioi u) :=
    integrableOn_exp_mul_Ioi (by linarith) u
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ (Real.exp_pos _).le),
    integral_exp_mul_Ioi (by linarith) u]
  congr 1
  field_simp

private lemma lintegral_exp_neg_mul_expOneMeasure {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (-a * y)) ∂expOneMeasure =
      ENNReal.ofReal ((a + 1)⁻¹) := by
  rw [expOneMeasure, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have hfun : ∀ y : ℝ,
      ENNReal.ofReal (Real.exp (-y)) * ENNReal.ofReal (Real.exp (-a * y)) =
        ENNReal.ofReal (Real.exp (-(a + 1) * y)) := fun y ↦ by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  simp only [Pi.mul_apply, hfun]
  rw [lintegral_exp_neg_Ioi_volume (by linarith) 0]
  simp

private instance isProbabilityMeasure_expOneMeasure : IsProbabilityMeasure expOneMeasure where
  measure_univ := by
    have h := lintegral_exp_neg_mul_expOneMeasure (a := 0) le_rfl
    simpa using h

private lemma ae_nonneg_expOneMeasure : ∀ᵐ y ∂expOneMeasure, (0 : ℝ) ≤ y := by
  rw [expOneMeasure, ae_withDensity_iff (by fun_prop)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy _
  exact hy.le

private lemma expOneMeasure_Icc_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < expOneMeasure (Set.Icc a b) := by
  rw [expOneMeasure, withDensity_apply _ measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc]
  have hsub : Set.Ioc a b ⊆ Set.Icc a b ∩ Set.Ioi (0 : ℝ) := fun x hx ↦
    ⟨⟨hx.1.le, hx.2⟩, lt_of_le_of_lt ha hx.1⟩
  have hmin : ENNReal.ofReal (Real.exp (-b)) * volume (Set.Ioc a b) ≤
      ∫⁻ y in Set.Icc a b ∩ Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-y)) := by
    calc
      ENNReal.ofReal (Real.exp (-b)) * volume (Set.Ioc a b)
          = ∫⁻ _ in Set.Ioc a b, ENNReal.ofReal (Real.exp (-b)) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in Set.Ioc a b, ENNReal.ofReal (Real.exp (-y)) :=
          setLIntegral_mono' measurableSet_Ioc fun y hy ↦
            ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [hy.2]))
      _ ≤ ∫⁻ y in Set.Icc a b ∩ Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-y)) :=
          lintegral_mono_set hsub
  have hpos1 : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-b)) :=
    ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hpos2 : (0 : ℝ≥0∞) < volume (Set.Ioc a b) := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact lt_of_lt_of_le (ENNReal.mul_pos hpos1.ne' hpos2.ne') hmin

private def sqRect {ι : Type*} (r : ι → ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i, x i ^ 2 / 2 ≤ r i}

private def sqRectOpen {ι : Type*} (r : ι → ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i, x i ^ 2 / 2 < r i}

private lemma isClosed_sqRect {ι : Type*} (r : ι → ℝ) : IsClosed (sqRect r) := by
  have heq : sqRect r = ⋂ i, {x : EuclideanSpace ℝ ι | x i ^ 2 / 2 ≤ r i} := by
    ext x; simp [sqRect]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le (by fun_prop) continuous_const

private lemma isOpen_sqRectOpen {ι : Type*} [Finite ι] (r : ι → ℝ) : IsOpen (sqRectOpen r) := by
  have heq : sqRectOpen r = ⋂ i, {x : EuclideanSpace ℝ ι | x i ^ 2 / 2 < r i} := by
    ext x; simp [sqRectOpen]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (by fun_prop) continuous_const

private def sqCDF {ι : Type*} (μ : Measure (EuclideanSpace ℝ ι)) (r : ι → ℝ) : ℝ≥0∞ :=
  μ (sqRect r)

private lemma measurable_sqCDF {ι : Type*} [Countable ι] (μ : Measure (EuclideanSpace ℝ ι))
    [SFinite μ] : Measurable (sqCDF μ) := by
  let S : Set ((ι → ℝ) × EuclideanSpace ℝ ι) := {p | ∀ i, p.2 i ^ 2 / 2 ≤ p.1 i}
  have hS_meas : MeasurableSet S := by
    have heq : S = ⋂ i, {p : (ι → ℝ) × EuclideanSpace ℝ ι | p.2 i ^ 2 / 2 ≤ p.1 i} := by
      ext p; simp [S]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le (by fun_prop) ((measurable_pi_apply i).comp measurable_fst)
  have hfun : sqCDF μ = fun r ↦ ∫⁻ x, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r, x) ∂μ := by
    ext r
    have hslice : (fun x ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r, x)) =
        (sqRect r).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext x
      by_cases hx : ∀ i, x i ^ 2 / 2 ≤ r i
      · rw [Set.indicator_of_mem (show (r, x) ∈ S from hx),
          Set.indicator_of_mem (show x ∈ sqRect r from hx)]
      · rw [Set.indicator_of_notMem (show (r, x) ∉ S from hx),
          Set.indicator_of_notMem (show x ∉ sqRect r from hx)]
    rw [hslice, lintegral_indicator (isClosed_sqRect r).measurableSet, setLIntegral_one]
    rfl
  rw [hfun]
  exact (measurable_const.indicator hS_meas).lintegral_prod_right'

private def cdfMeasure {ι : Type*} [Fintype ι] (μ : Measure (EuclideanSpace ℝ ι)) :
    Measure (ι → ℝ) :=
  (Measure.pi fun _ : ι ↦ expOneMeasure).withDensity (sqCDF μ)

private instance isFiniteMeasure_cdfMeasure {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] :
    IsFiniteMeasure (cdfMeasure μ) := by
  refine ⟨?_⟩
  rw [cdfMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc
    ∫⁻ r, sqCDF μ r ∂(Measure.pi fun _ : ι ↦ expOneMeasure)
        ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂(Measure.pi fun _ : ι ↦ expOneMeasure) :=
      lintegral_mono fun r ↦ by simpa [sqCDF] using prob_le_one (μ := μ) (s := sqRect r)
    _ = 1 := by simp
    _ < ⊤ := ENNReal.one_lt_top

private lemma ae_nonneg_cdfMeasure {ι : Type*} [Fintype ι] (μ : Measure (EuclideanSpace ℝ ι))
    [SFinite μ] : ∀ᵐ r ∂(cdfMeasure μ), ∀ i, (0 : ℝ) ≤ r i := by
  rw [cdfMeasure, ae_withDensity_iff (measurable_sqCDF μ)]
  have hpi : ∀ᵐ r ∂(Measure.pi fun _ : ι ↦ expOneMeasure), ∀ i, (0 : ℝ) ≤ r i := by
    rw [ae_all_iff]
    intro i
    exact (MeasureTheory.measurePreserving_eval (fun _ : ι ↦ expOneMeasure)
      i).quasiMeasurePreserving.ae ae_nonneg_expOneMeasure
  filter_upwards [hpi] with r hr _
  exact hr

private lemma lintegral_laplace_cdfMeasure {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) :
    ∫⁻ r, ENNReal.ofReal (Real.exp (- ∑ i, lam i * r i)) ∂(cdfMeasure μ) =
      ENNReal.ofReal (∏ i, (lam i + 1)⁻¹) *
        ∫⁻ x, ENNReal.ofReal (Real.exp (- ∑ i, (lam i + 1) * (x i ^ 2 / 2))) ∂μ := by
  rw [cdfMeasure, lintegral_withDensity_eq_lintegral_mul _ (measurable_sqCDF μ) (by fun_prop)]
  simp only [Pi.mul_apply]
  let S : Set ((ι → ℝ) × EuclideanSpace ℝ ι) := {p | ∀ i, p.2 i ^ 2 / 2 ≤ p.1 i}
  have hS_meas : MeasurableSet S := by
    have heq : S = ⋂ i, {p : (ι → ℝ) × EuclideanSpace ℝ ι | p.2 i ^ 2 / 2 ≤ p.1 i} := by
      ext p; simp [S]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le (by fun_prop) ((measurable_pi_apply i).comp measurable_fst)
  let F : (ι → ℝ) × EuclideanSpace ℝ ι → ℝ≥0∞ :=
    S.indicator fun p ↦ ENNReal.ofReal (Real.exp (- ∑ i, lam i * p.1 i))
  have hF_meas : Measurable F := (by fun_prop : Measurable fun p : (ι → ℝ) × EuclideanSpace ℝ ι ↦
    ENNReal.ofReal (Real.exp (- ∑ i, lam i * p.1 i))).indicator hS_meas
  have hlhs : ∫⁻ r, sqCDF μ r * ENNReal.ofReal (Real.exp (- ∑ i, lam i * r i))
      ∂(Measure.pi fun _ : ι ↦ expOneMeasure) =
      ∫⁻ r, ∫⁻ x, F (r, x) ∂μ ∂(Measure.pi fun _ : ι ↦ expOneMeasure) := by
    refine lintegral_congr fun r ↦ ?_
    have hslice : (fun x ↦ F (r, x)) =
        (sqRect r).indicator (fun _ ↦ ENNReal.ofReal (Real.exp (- ∑ i, lam i * r i))) := by
      ext x; simp [F, S, sqRect, Set.indicator_apply]
    rw [hslice, lintegral_indicator (isClosed_sqRect r).measurableSet, setLIntegral_const,
      sqCDF, mul_comm]
  rw [hlhs, lintegral_lintegral_swap (f := fun r x ↦ F (r, x)) hF_meas.aemeasurable]
  have hinner : ∀ x : EuclideanSpace ℝ ι,
      ∫⁻ r, F (r, x) ∂(Measure.pi fun _ : ι ↦ expOneMeasure) =
        ENNReal.ofReal (∏ i, (lam i + 1)⁻¹) *
          ENNReal.ofReal (Real.exp (- ∑ i, (lam i + 1) * (x i ^ 2 / 2))) := by
    intro x
    have hprod : (fun r : ι → ℝ ↦ F (r, x)) =
        fun r ↦ ∏ i, (Set.Ici (x i ^ 2 / 2)).indicator
          (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (-lam i * y))) (r i) := by
      ext r
      by_cases hx : ∀ i, x i ^ 2 / 2 ≤ r i
      · rw [show F (r, x) = ENNReal.ofReal (Real.exp (- ∑ i, lam i * r i)) from
          Set.indicator_of_mem hx _]
        have h1 : (∏ i, (Set.Ici (x i ^ 2 / 2)).indicator
            (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (-lam i * y))) (r i)) =
            ∏ i, ENNReal.ofReal (Real.exp (-lam i * r i)) :=
          Finset.prod_congr rfl fun i _ ↦ Set.indicator_of_mem (hx i) _
        rw [h1, ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le),
          ← Real.exp_sum, ← Finset.sum_neg_distrib]
        congr 2
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      · rw [show F (r, x) = 0 from Set.indicator_of_notMem hx _]
        push Not at hx
        rcases hx with ⟨i₀, hi₀⟩
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        exact Set.indicator_of_notMem (not_le.mpr hi₀) _
    rw [hprod, lintegral_fintype_prod_eq_prod fun i ↦
      (by fun_prop : Measurable fun y : ℝ ↦ ENNReal.ofReal (Real.exp (-lam i * y))).indicator
        measurableSet_Ici]
    have h1d : ∀ i : ι,
        ∫⁻ y, (Set.Ici (x i ^ 2 / 2)).indicator
          (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (-lam i * y))) y ∂expOneMeasure =
          ENNReal.ofReal (Real.exp (-(lam i + 1) * (x i ^ 2 / 2)) / (lam i + 1)) := by
      intro i
      rw [lintegral_indicator measurableSet_Ici, expOneMeasure,
        setLIntegral_withDensity_eq_setLIntegral_mul _ (by fun_prop) (by fun_prop)
          measurableSet_Ici,
        Measure.restrict_restrict measurableSet_Ici]
      have hset : Set.Ici (x i ^ 2 / 2) ∩ Set.Ioi (0 : ℝ) =ᵐ[volume] Set.Ioi (x i ^ 2 / 2) := by
        have hnn : 0 ≤ x i ^ 2 / 2 := by positivity
        have hsub : Set.Ioi (x i ^ 2 / 2) ⊆ Set.Ici (x i ^ 2 / 2) ∩ Set.Ioi (0 : ℝ) :=
          fun y hy ↦ ⟨hy.le, lt_of_le_of_lt hnn hy⟩
        exact ae_eq_set.mpr
          ⟨measure_mono_null (Set.sdiff_subset_sdiff_left Set.inter_subset_left)
            (by rw [Set.Ici_sdiff_Ioi]; simp),
           measure_mono_null (Set.sdiff_subset_sdiff_right hsub) (by simp)⟩
      rw [setLIntegral_congr hset]
      have hfun : ∀ y : ℝ, ENNReal.ofReal (Real.exp (-y)) *
          ENNReal.ofReal (Real.exp (-lam i * y)) =
          ENNReal.ofReal (Real.exp (-(lam i + 1) * y)) := fun y ↦ by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; ring
      simp only [Pi.mul_apply, hfun]
      exact lintegral_exp_neg_Ioi_volume (by linarith [hlam i]) (x i ^ 2 / 2)
    simp_rw [h1d]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ div_nonneg (Real.exp_pos _).le
        (by linarith [hlam i])),
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr (by linarith [hlam i]))]
    congr 1
    simp_rw [div_eq_inv_mul, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_neg_distrib]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hinner]
  rw [lintegral_const_mul _ (by fun_prop)]

private lemma measurable_multivariateGaussianPDF_blockInterp {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (ι₁ ⊕ ι₂) ↦
      TauCeti.Probability.multivariateGaussianPDF 0 (blockInterp S p.1) p.2) := by
  have hcont_mat : Continuous (fun t : ℝ ↦ blockInterp S t) := by
    have heq : (fun t : ℝ ↦ blockInterp S t) = fun t ↦ blockInterp S 0 + t • blockDerivDir S :=
      funext (blockInterp_eq_add_smul S)
    rw [heq]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hmeas_entry : ∀ i j, Measurable (fun t : ℝ ↦ blockInterp S t i j) := fun i j ↦
    ((continuous_apply j).comp ((continuous_apply i).comp hcont_mat)).measurable
  have hmeas_det : Measurable (fun t : ℝ ↦ (blockInterp S t).det) := by
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    exact Finset.measurable_sum _ fun σ _ ↦
      (Finset.measurable_prod _ fun j _ ↦ hmeas_entry _ _).const_mul _
  have hmeas_adj : ∀ i j, Measurable (fun t : ℝ ↦ (blockInterp S t).adjugate i j) := fun i j ↦ by
    simp only [Matrix.adjugate_apply, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    refine Finset.measurable_sum _ fun σ _ ↦ Measurable.const_mul ?_ _
    refine Finset.measurable_prod _ fun k _ ↦ ?_
    simp only [Matrix.updateRow_apply]
    by_cases hkj : σ k = j
    · simp [hkj]
    · simp only [hkj, ↓reduceIte]
      exact hmeas_entry _ _
  have hmeas_inv : ∀ i j, Measurable (fun t : ℝ ↦ (blockInterp S t)⁻¹ i j) := fun i j ↦ by
    have heq : (fun t : ℝ ↦ (blockInterp S t)⁻¹ i j) =
        fun t ↦ (blockInterp S t).det⁻¹ * (blockInterp S t).adjugate i j := by
      ext t
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rw [heq]
    exact hmeas_det.inv.mul (hmeas_adj i j)
  have hmeas_quad : Measurable (fun p : ℝ × EuclideanSpace ℝ (ι₁ ⊕ ι₂) ↦
      ⟪p.2 - 0, (blockInterp S p.1)⁻¹.toEuclideanLin (p.2 - 0)⟫) := by
    have heq : (fun p : ℝ × EuclideanSpace ℝ (ι₁ ⊕ ι₂) ↦
        ⟪p.2 - 0, (blockInterp S p.1)⁻¹.toEuclideanLin (p.2 - 0)⟫) =
        fun p ↦ ∑ i, ∑ j, p.2 i * ((blockInterp S p.1)⁻¹ i j * p.2 j) := by
      ext p
      simp only [sub_zero, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hli : (((blockInterp S p.1)⁻¹.toEuclideanLin p.2).ofLp i) =
          ∑ j, (blockInterp S p.1)⁻¹ i j * p.2.ofLp j := by
        rw [Matrix.ofLp_toLpLin]
        rfl
      rw [hli, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]
    refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
    exact ((EuclideanSpace.proj i).continuous.measurable.comp measurable_snd).mul
      (((hmeas_inv i j).comp measurable_fst).mul
        ((EuclideanSpace.proj j).continuous.measurable.comp measurable_snd))
  simp_rw [TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  exact ENNReal.measurable_ofReal.comp
    ((measurable_const.mul ((hmeas_det.comp measurable_fst).pow_const _)).mul
      (Real.continuous_exp.measurable.comp (hmeas_quad.neg.div_const 2)))

private lemma continuousOn_det_rpow_neg_three_halves {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] {S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} (hS : S.PosDef)
    {mu : ι₁ ⊕ ι₂ → ℝ} (hmu : ∀ i, 0 ≤ mu i) {t₂ : ℝ} (ht₂₁ : t₂ < 1) :
    ContinuousOn (fun t : ℝ ↦ (1 + Matrix.diagonal mu * blockInterp S t).det ^ (-3 / 2 : ℝ))
      (Set.Icc 0 t₂) := by
  have hcont_det : Continuous (fun t : ℝ ↦ (1 + Matrix.diagonal mu * blockInterp S t).det) := by
    have heq : (fun t : ℝ ↦ (1 + Matrix.diagonal mu * blockInterp S t).det) =
        fun t ↦ ∑ K : Finset (ι₁ ⊕ ι₂), (∏ j ∈ K, mu j) *
          ((blockInterp S t).submatrix (Subtype.val : K → ι₁ ⊕ ι₂) Subtype.val).det :=
      funext fun t ↦ det_one_add_diagonal_mul_eq_sum_minors mu (blockInterp S t)
    rw [heq]
    have hK : ∀ K : Finset (ι₁ ⊕ ι₂), Continuous (fun t ↦ (∏ j ∈ K, mu j) *
        ((blockInterp S t).submatrix (Subtype.val : K → ι₁ ⊕ ι₂) Subtype.val).det) := fun K ↦
      continuous_const.mul (contDiff_principalMinor_blockInterp S K).continuous
    fun_prop
  intro t ht
  have hdp : 0 < (1 + Matrix.diagonal mu * blockInterp S t).det :=
    det_one_add_diag_pos (posSemidef_blockInterp hS.posSemidef (by linarith [ht.1])
      (le_of_lt (lt_of_le_of_lt ht.2 ht₂₁))) hmu
  exact hcont_det.continuousWithinAt.rpow_const (Or.inl hdp.ne')

private def diffBaseMeasure (ι : Type*) [Fintype ι] (t₂ : ℝ) :
    Measure (ℝ × (Fin 3 → EuclideanSpace ℝ ι) × (ι → ℝ)) :=
  (volume.restrict (Set.Ioc (0 : ℝ) t₂)).prod
    ((Measure.pi fun _ : Fin 3 ↦ (volume : Measure (EuclideanSpace ℝ ι))).prod
      (Measure.pi fun _ : ι ↦ expOneMeasure))

private def diffWeight {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ)
    (J : Finset (ι₁ ⊕ ι₂)) (p : ℝ × (Fin 3 → EuclideanSpace ℝ (ι₁ ⊕ ι₂)) × (ι₁ ⊕ ι₂ → ℝ)) :
    ℝ≥0∞ :=
  ENNReal.ofReal (minorWeight S J p.1) *
    (∏ k : Fin 3, TauCeti.Probability.multivariateGaussianPDF 0 (blockInterp S p.1) (p.2.1 k)) *
    ENNReal.ofReal (Real.exp (- ∑ i : ι₁ ⊕ ι₂, ∑ k : Fin 3, (p.2.1 k i) ^ 2 / 2))

private def diffMap {ι : Type*} [DecidableEq ι] (J : Finset ι)
    (p : ℝ × (Fin 3 → EuclideanSpace ℝ ι) × (ι → ℝ)) (i : ι) : ℝ :=
  (∑ k : Fin 3, (p.2.1 k i) ^ 2 / 2) + if i ∈ J then 0 else p.2.2 i

private def diffPieceMeasure {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ)
    (t₂ : ℝ) (J : Finset (ι₁ ⊕ ι₂)) : Measure (ι₁ ⊕ ι₂ → ℝ) :=
  ((diffBaseMeasure (ι₁ ⊕ ι₂) t₂).withDensity (diffWeight S J)).map (diffMap J)

private lemma measurable_diffWeight {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ)
    (J : Finset (ι₁ ⊕ ι₂)) : Measurable (diffWeight S J) := by
  refine Measurable.mul (Measurable.mul ?_ ?_) (by fun_prop)
  · exact ENNReal.measurable_ofReal.comp
      ((continuous_minorWeight S J).measurable.comp measurable_fst)
  · exact Finset.measurable_prod _ fun k _ ↦
      (measurable_multivariateGaussianPDF_blockInterp S).comp
        (measurable_fst.prodMk ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)))

private lemma measurable_diffMap {ι : Type*} [DecidableEq ι] (J : Finset ι) :
    Measurable (diffMap J) :=
  measurable_pi_iff.mpr fun i ↦ Measurable.add (by fun_prop) (by
    by_cases hi : i ∈ J
    · simp [hi]
    · simp only [hi, ↓reduceIte]
      exact (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))

private lemma lintegral_laplace_diffPieceMeasure {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] {S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} (hS : S.PosDef)
    {t₂ : ℝ} (ht₂₁ : t₂ < 1) (J : Finset (ι₁ ⊕ ι₂))
    (lam : ι₁ ⊕ ι₂ → ℝ) (hlam : ∀ i, 0 ≤ lam i) :
    ∫⁻ u, ENNReal.ofReal (Real.exp (- ∑ i, lam i * u i)) ∂(diffPieceMeasure S t₂ J) =
      ENNReal.ofReal (∫ t in Set.Ioc (0 : ℝ) t₂,
        minorWeight S J t * (∏ i ∈ Jᶜ, (lam i + 1)⁻¹) *
          (1 + Matrix.diagonal (fun i ↦ lam i + 1) * blockInterp S t).det ^ (-3 / 2 : ℝ)) := by
  let mu : ι₁ ⊕ ι₂ → ℝ := fun i ↦ lam i + 1
  have hmu_pos : ∀ i, 0 < mu i := fun i ↦ by dsimp [mu]; linarith [hlam i]
  have hlap_meas : Measurable (fun u : ι₁ ⊕ ι₂ → ℝ ↦
      ENNReal.ofReal (Real.exp (- ∑ i, lam i * u i))) := by fun_prop
  have hcomp_meas : Measurable (fun p : ℝ × (Fin 3 → EuclideanSpace ℝ (ι₁ ⊕ ι₂)) × (ι₁ ⊕ ι₂ → ℝ) ↦
      ENNReal.ofReal (Real.exp (- ∑ i, lam i * diffMap J p i))) :=
    hlap_meas.comp (measurable_diffMap J)
  rw [diffPieceMeasure, lintegral_map hlap_meas (measurable_diffMap J),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_diffWeight S J) hcomp_meas]
  simp only [Pi.mul_apply]
  have hprod1 : ∀ p : ℝ × (Fin 3 → EuclideanSpace ℝ (ι₁ ⊕ ι₂)) × (ι₁ ⊕ ι₂ → ℝ),
      diffWeight S J p * ENNReal.ofReal (Real.exp (- ∑ i, lam i * diffMap J p i)) =
        ENNReal.ofReal (minorWeight S J p.1) *
          ((∏ k : Fin 3, TauCeti.Probability.multivariateGaussianPDF 0 (blockInterp S p.1)
              (p.2.1 k) * ENNReal.ofReal (Real.exp (- ∑ i, mu i * (p.2.1 k i) ^ 2 / 2))) *
            (∏ i : ι₁ ⊕ ι₂,
              ENNReal.ofReal (Real.exp (-(if i ∈ J then 0 else lam i) * p.2.2 i)))) := by
    intro p
    dsimp only [diffWeight, diffMap, mu]
    have hexp_eq :
        ENNReal.ofReal (Real.exp (- ∑ i : ι₁ ⊕ ι₂, ∑ k : Fin 3, (p.2.1 k i) ^ 2 / 2)) *
          ENNReal.ofReal (Real.exp (- ∑ i : ι₁ ⊕ ι₂, lam i *
            ((∑ k : Fin 3, (p.2.1 k i) ^ 2 / 2) + if i ∈ J then 0 else p.2.2 i))) =
        (∏ k : Fin 3,
            ENNReal.ofReal (Real.exp (- ∑ i : ι₁ ⊕ ι₂, (lam i + 1) * (p.2.1 k i) ^ 2 / 2))) *
          (∏ i : ι₁ ⊕ ι₂,
            ENNReal.ofReal (Real.exp (-(if i ∈ J then 0 else lam i) * p.2.2 i))) := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ (Real.exp_pos _).le),
        ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le),
        ← Real.exp_add, ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
      congr 2
      have h1 : ∑ k : Fin 3, -∑ i : ι₁ ⊕ ι₂, (lam i + 1) * (p.2.1 k i) ^ 2 / 2 =
          -(∑ i : ι₁ ⊕ ι₂, ∑ k : Fin 3, (p.2.1 k i) ^ 2 / 2) +
            -(∑ i : ι₁ ⊕ ι₂, lam i * ∑ k : Fin 3, (p.2.1 k i) ^ 2 / 2) := by
        rw [Finset.sum_neg_distrib, Finset.sum_comm, ← neg_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      have h2 : ∑ i : ι₁ ⊕ ι₂, -(if i ∈ J then 0 else lam i) * p.2.2 i =
          -∑ i : ι₁ ⊕ ι₂, lam i * if i ∈ J then 0 else p.2.2 i := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
      rw [h1, h2]
      simp_rw [mul_add, Finset.sum_add_distrib]
      ring
    calc
      ENNReal.ofReal (minorWeight S J p.1) *
          (∏ k : Fin 3,
            TauCeti.Probability.multivariateGaussianPDF 0 (blockInterp S p.1) (p.2.1 k)) *
          ENNReal.ofReal (Real.exp (- ∑ i : ι₁ ⊕ ι₂, ∑ k : Fin 3, (p.2.1 k i) ^ 2 / 2)) *
          ENNReal.ofReal (Real.exp (- ∑ i : ι₁ ⊕ ι₂, lam i *
            ((∑ k : Fin 3, (p.2.1 k i) ^ 2 / 2) + if i ∈ J then 0 else p.2.2 i)))
          = ENNReal.ofReal (minorWeight S J p.1) *
              ((∏ k : Fin 3, TauCeti.Probability.multivariateGaussianPDF 0 (blockInterp S p.1)
                (p.2.1 k)) *
              (ENNReal.ofReal (Real.exp (- ∑ i : ι₁ ⊕ ι₂, ∑ k : Fin 3, (p.2.1 k i) ^ 2 / 2)) *
                ENNReal.ofReal (Real.exp (- ∑ i : ι₁ ⊕ ι₂, lam i *
                  ((∑ k : Fin 3, (p.2.1 k i) ^ 2 / 2) + if i ∈ J then 0 else p.2.2 i))))) := by
            ring
      _ = ENNReal.ofReal (minorWeight S J p.1) *
            ((∏ k : Fin 3, TauCeti.Probability.multivariateGaussianPDF 0 (blockInterp S p.1)
              (p.2.1 k)) *
            ((∏ k : Fin 3, ENNReal.ofReal
                (Real.exp (- ∑ i : ι₁ ⊕ ι₂, (lam i + 1) * (p.2.1 k i) ^ 2 / 2))) *
              (∏ i : ι₁ ⊕ ι₂, ENNReal.ofReal
                (Real.exp (-(if i ∈ J then 0 else lam i) * p.2.2 i))))) := by
            rw [hexp_eq]
      _ = _ := by rw [← mul_assoc (∏ k : Fin 3, _), ← Finset.prod_mul_distrib]
  simp_rw [hprod1]
  have hmeas_inner : Measurable (fun p : ℝ × (Fin 3 → EuclideanSpace ℝ (ι₁ ⊕ ι₂)) × (ι₁ ⊕ ι₂ → ℝ) ↦
      ENNReal.ofReal (minorWeight S J p.1) *
        ((∏ k : Fin 3, TauCeti.Probability.multivariateGaussianPDF 0 (blockInterp S p.1)
            (p.2.1 k) * ENNReal.ofReal (Real.exp (- ∑ i, mu i * (p.2.1 k i) ^ 2 / 2))) *
          (∏ i : ι₁ ⊕ ι₂,
            ENNReal.ofReal (Real.exp (-(if i ∈ J then 0 else lam i) * p.2.2 i))))) := by
    refine Measurable.mul ?_ (Measurable.mul ?_ ?_)
    · exact ENNReal.measurable_ofReal.comp
        ((continuous_minorWeight S J).measurable.comp measurable_fst)
    · exact Finset.measurable_prod _ fun k _ ↦ Measurable.mul
        ((measurable_multivariateGaussianPDF_blockInterp S).comp
          (measurable_fst.prodMk ((measurable_pi_apply k).comp
            (measurable_fst.comp measurable_snd)))) (by fun_prop)
    · exact Finset.measurable_prod _ fun i _ ↦ ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul
          ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))))
  have : SigmaFinite (Measure.pi fun _ : Fin 3 ↦ (volume : Measure (EuclideanSpace ℝ (ι₁ ⊕ ι₂)))) :=
    Measure.pi.sigmaFinite _
  have : SigmaFinite (Measure.pi fun _ : ι₁ ⊕ ι₂ ↦ expOneMeasure) :=
    Measure.pi.sigmaFinite _
  rw [diffBaseMeasure, lintegral_prod _ hmeas_inner.aemeasurable]
  have ht_eval : ∀ t ∈ Set.Ioc (0 : ℝ) t₂,
      ∫⁻ q, ENNReal.ofReal (minorWeight S J t) *
        ((∏ k : Fin 3, TauCeti.Probability.multivariateGaussianPDF 0 (blockInterp S t) (q.1 k) *
            ENNReal.ofReal (Real.exp (- ∑ i, mu i * (q.1 k i) ^ 2 / 2))) *
          (∏ i : ι₁ ⊕ ι₂,
            ENNReal.ofReal (Real.exp (-(if i ∈ J then 0 else lam i) * q.2 i))))
        ∂((Measure.pi fun _ : Fin 3 ↦ (volume : Measure (EuclideanSpace ℝ (ι₁ ⊕ ι₂)))).prod
            (Measure.pi fun _ : ι₁ ⊕ ι₂ ↦ expOneMeasure)) =
        ENNReal.ofReal (minorWeight S J t * (∏ i ∈ Jᶜ, (mu i)⁻¹) *
          (1 + Matrix.diagonal mu * blockInterp S t).det ^ (-3 / 2 : ℝ)) := by
    intro t ht
    have hx_meas : Measurable (fun x : Fin 3 → EuclideanSpace ℝ (ι₁ ⊕ ι₂) ↦
        ∏ k : Fin 3, TauCeti.Probability.multivariateGaussianPDF 0 (blockInterp S t) (x k) *
          ENNReal.ofReal (Real.exp (- ∑ i, mu i * (x k i) ^ 2 / 2))) :=
      Finset.measurable_prod _ fun k _ ↦ Measurable.mul
        ((TauCeti.Probability.measurable_multivariateGaussianPDF 0 (blockInterp S t)).comp
          (measurable_pi_apply k)) (by fun_prop)
    have hy_meas : Measurable (fun y : ι₁ ⊕ ι₂ → ℝ ↦
        ∏ i : ι₁ ⊕ ι₂, ENNReal.ofReal (Real.exp (-(if i ∈ J then 0 else lam i) * y i))) :=
      Finset.measurable_prod _ fun i _ ↦ ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_pi_apply i)))
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_prod_mul hx_meas.aemeasurable hy_meas.aemeasurable]
    have hy_val : ∫⁻ y, ∏ i : ι₁ ⊕ ι₂,
          ENNReal.ofReal (Real.exp (-(if i ∈ J then 0 else lam i) * y i))
        ∂(Measure.pi fun _ : ι₁ ⊕ ι₂ ↦ expOneMeasure) = ENNReal.ofReal (∏ i ∈ Jᶜ, (mu i)⁻¹) := by
      rw [lintegral_fintype_prod_eq_prod
        (f := fun i (y : ℝ) ↦ ENNReal.ofReal (Real.exp (-(if i ∈ J then 0 else lam i) * y)))
        (fun i ↦ by fun_prop)]
      have hfac : ∀ i : ι₁ ⊕ ι₂,
          ∫⁻ y, ENNReal.ofReal (Real.exp (-(if i ∈ J then 0 else lam i) * y)) ∂expOneMeasure =
            ENNReal.ofReal (if i ∈ J then 1 else (mu i)⁻¹) := fun i ↦ by
        by_cases hi : i ∈ J
        · simp [hi]
        · simp only [hi, ↓reduceIte]
          exact lintegral_exp_neg_mul_expOneMeasure (hlam i)
      simp_rw [hfac]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by
        split_ifs
        · exact zero_le_one
        · exact inv_nonneg.mpr (hmu_pos i).le)]
      congr 1
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ J)]
      have h1 : ∏ i ∈ Finset.univ.filter (· ∈ J), (if i ∈ J then (1 : ℝ) else (mu i)⁻¹) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
      have h2 : ∏ i ∈ Finset.univ.filter (fun x ↦ x ∉ J),
          (if i ∈ J then (1 : ℝ) else (mu i)⁻¹) = ∏ i ∈ Jᶜ, (mu i)⁻¹ := by
        have hfilt : Finset.univ.filter (fun x ↦ x ∉ J) = Jᶜ := by ext i; simp
        rw [hfilt]
        exact Finset.prod_congr rfl fun i hi ↦ by simp [Finset.mem_compl.mp hi]
      rw [h1, one_mul, h2]
    have hpd_t : (blockInterp S t).PosDef :=
      posDef_blockInterp hS (by linarith [ht.1]) (lt_of_le_of_lt ht.2 ht₂₁)
    have hx_val : ∫⁻ x, ∏ k : Fin 3, TauCeti.Probability.multivariateGaussianPDF 0
          (blockInterp S t) (x k) * ENNReal.ofReal (Real.exp (- ∑ i, mu i * (x k i) ^ 2 / 2))
        ∂(Measure.pi fun _ : Fin 3 ↦ (volume : Measure (EuclideanSpace ℝ (ι₁ ⊕ ι₂)))) =
        ENNReal.ofReal ((1 + Matrix.diagonal mu * blockInterp S t).det ^ (-3 / 2 : ℝ)) := by
      rw [lintegral_fintype_prod_eq_prod
        (f := fun (_ : Fin 3) (v : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) ↦
          TauCeti.Probability.multivariateGaussianPDF 0 (blockInterp S t) v *
            ENNReal.ofReal (Real.exp (- ∑ i, mu i * (v i) ^ 2 / 2)))
        (fun _ ↦ (TauCeti.Probability.measurable_multivariateGaussianPDF 0 (blockInterp S t)).mul
          (by fun_prop))]
      have hone : ∫⁻ v : EuclideanSpace ℝ (ι₁ ⊕ ι₂),
          TauCeti.Probability.multivariateGaussianPDF 0 (blockInterp S t) v *
            ENNReal.ofReal (Real.exp (- ∑ i, mu i * (v i) ^ 2 / 2)) =
          ENNReal.ofReal ((1 + Matrix.diagonal mu * blockInterp S t).det ^ (-1 / 2 : ℝ)) := by
        have hmul : ∀ v : EuclideanSpace ℝ (ι₁ ⊕ ι₂),
            TauCeti.Probability.multivariateGaussianPDF 0 (blockInterp S t) v *
              ENNReal.ofReal (Real.exp (- ∑ i, mu i * (v i) ^ 2 / 2)) =
            TauCeti.Probability.multivariateGaussianPDF 0 (blockInterp S t) v *
              ENNReal.ofReal (Real.exp (- ∑ i, mu i * (v i ^ 2 / 2))) := fun v ↦ by
          congr 4; exact Finset.sum_congr rfl fun i _ ↦ by ring
        simp_rw [hmul]
        rw [show (∫⁻ v, TauCeti.Probability.multivariateGaussianPDF 0 (blockInterp S t) v *
              ENNReal.ofReal (Real.exp (- ∑ i, mu i * (v i ^ 2 / 2)))) =
            ∫⁻ v, ENNReal.ofReal (Real.exp (- ∑ i, mu i * (v i ^ 2 / 2)))
              ∂(volume.withDensity
                (TauCeti.Probability.multivariateGaussianPDF 0 (blockInterp S t))) from
          (lintegral_withDensity_eq_lintegral_mul _
            (TauCeti.Probability.measurable_multivariateGaussianPDF 0 (blockInterp S t))
            (by fun_prop)).symm,
          ← TauCeti.Probability.multivariateGaussian_eq_withDensity hpd_t 0]
        have hint_gauss : Integrable (fun v : EuclideanSpace ℝ (ι₁ ⊕ ι₂) ↦
            Real.exp (- ∑ i, mu i * (v i ^ 2 / 2)))
            (multivariateGaussian 0 (blockInterp S t)) := by
          refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
            (.of_forall fun v ↦ ?_)
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦
            mul_nonneg (hmu_pos i).le (by positivity)))
        rw [← ofReal_integral_eq_lintegral_ofReal hint_gauss
            (.of_forall fun _ ↦ (Real.exp_pos _).le),
          laplace_half_sq_multivariateGaussian hpd_t.posSemidef mu (fun i ↦ (hmu_pos i).le)]
      simp_rw [hone]
      have hdet_pos := det_one_add_diag_pos hpd_t.posSemidef (fun i ↦ (hmu_pos i).le)
      rw [Finset.prod_const, Finset.card_fin,
        ← ENNReal.ofReal_pow (Real.rpow_nonneg hdet_pos.le _),
        ← Real.rpow_natCast _ 3, ← Real.rpow_mul hdet_pos.le]
      norm_num
    rw [hx_val, hy_val]
    have hmw_nn : 0 ≤ minorWeight S J t :=
      minorWeight_nonneg hS J ht.1.le (lt_of_le_of_lt ht.2 ht₂₁)
    have hdet_nn : 0 ≤ (1 + Matrix.diagonal mu * blockInterp S t).det ^ (-3 / 2 : ℝ) :=
      Real.rpow_nonneg (det_one_add_diag_pos hpd_t.posSemidef (fun i ↦ (hmu_pos i).le)).le _
    rw [← ENNReal.ofReal_mul hdet_nn, ← ENNReal.ofReal_mul hmw_nn]
    congr 1
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioc ht_eval]
  have hint_t : IntegrableOn (fun t : ℝ ↦
      minorWeight S J t * (∏ i ∈ Jᶜ, (mu i)⁻¹) *
        (1 + Matrix.diagonal mu * blockInterp S t).det ^ (-3 / 2 : ℝ)) (Set.Ioc 0 t₂) :=
    (((continuous_minorWeight S J).continuousOn.mul continuousOn_const).mul
      (continuousOn_det_rpow_neg_three_halves hS (fun i ↦ (hmu_pos i).le)
        ht₂₁)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hnn_t : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) t₂)),
      0 ≤ minorWeight S J t * (∏ i ∈ Jᶜ, (mu i)⁻¹) *
        (1 + Matrix.diagonal mu * blockInterp S t).det ^ (-3 / 2 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    refine mul_nonneg (mul_nonneg (minorWeight_nonneg hS J ht.1.le (lt_of_le_of_lt ht.2 ht₂₁))
      (Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr (hmu_pos i).le)) ?_
    exact Real.rpow_nonneg (det_one_add_diag_pos
      (posSemidef_blockInterp hS.posSemidef (by linarith [ht.1])
        (le_of_lt (lt_of_le_of_lt ht.2 ht₂₁))) (fun i ↦ (hmu_pos i).le)).le _
  exact (ofReal_integral_eq_lintegral_ofReal hint_t hnn_t).symm

private lemma isFiniteMeasure_diffPieceMeasure {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] {S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} (hS : S.PosDef)
    {t₂ : ℝ} (ht₂₁ : t₂ < 1) (J : Finset (ι₁ ⊕ ι₂)) :
    IsFiniteMeasure (diffPieceMeasure S t₂ J) := by
  refine ⟨?_⟩
  have h := lintegral_laplace_diffPieceMeasure hS ht₂₁ J 0 (fun _ ↦ le_rfl)
  have hlhs : ∫⁻ u, ENNReal.ofReal (Real.exp (- ∑ i : ι₁ ⊕ ι₂, (0 : ι₁ ⊕ ι₂ → ℝ) i * u i))
      ∂(diffPieceMeasure S t₂ J) = diffPieceMeasure S t₂ J Set.univ := by
    simp
  rw [← hlhs, h]
  exact ENNReal.ofReal_lt_top

private lemma ae_nonneg_diffPieceMeasure {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ)
    (t₂ : ℝ) (J : Finset (ι₁ ⊕ ι₂)) :
    ∀ᵐ u ∂(diffPieceMeasure S t₂ J), ∀ i, (0 : ℝ) ≤ u i := by
  have hae_y : ∀ᵐ p ∂(diffBaseMeasure (ι₁ ⊕ ι₂) t₂), ∀ i, (0 : ℝ) ≤ p.2.2 i := by
    have h1 : ∀ᵐ y ∂(Measure.pi fun _ : ι₁ ⊕ ι₂ ↦ expOneMeasure), ∀ i, (0 : ℝ) ≤ y i := by
      rw [ae_all_iff]
      intro i
      exact (MeasureTheory.measurePreserving_eval (fun _ : ι₁ ⊕ ι₂ ↦ expOneMeasure)
        i).quasiMeasurePreserving.ae ae_nonneg_expOneMeasure
    exact (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd).ae h1
  have hae_w : ∀ᵐ p ∂((diffBaseMeasure (ι₁ ⊕ ι₂) t₂).withDensity (diffWeight S J)),
      ∀ i, (0 : ℝ) ≤ diffMap J p i := by
    rw [ae_withDensity_iff (measurable_diffWeight S J)]
    filter_upwards [hae_y] with p hp _ i
    dsimp only [diffMap]
    refine add_nonneg (Finset.sum_nonneg fun k _ ↦ by positivity) ?_
    split_ifs
    · exact le_rfl
    · exact hp i
  exact (ae_map_iff (measurable_diffMap J).aemeasurable (by
    have heq : {u : ι₁ ⊕ ι₂ → ℝ | ∀ i, (0 : ℝ) ≤ u i} = ⋂ i, {u : ι₁ ⊕ ι₂ → ℝ | 0 ≤ u i} := by
      ext u; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le measurable_const (measurable_pi_apply i))).mpr hae_w

private lemma cdfMeasure_blockInterp_eq_add_sum {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] {S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} (hS : S.PosDef)
    {t₂ : ℝ} (ht₂₀ : 0 < t₂) (ht₂₁ : t₂ < 1) :
    cdfMeasure (multivariateGaussian 0 (blockInterp S t₂)) =
      cdfMeasure (multivariateGaussian 0 (blockInterp S 0)) +
        Measure.sum (diffPieceMeasure S t₂) := by
  let σ : Measure (ι₁ ⊕ ι₂ → ℝ) := Measure.sum (diffPieceMeasure S t₂)
  have hfin_σ : IsFiniteMeasure σ := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun J _ ↦
      (isFiniteMeasure_diffPieceMeasure hS ht₂₁ J).measure_univ_lt_top
  have hsupp_σ : ∀ᵐ u ∂σ, ∀ i, (0 : ℝ) ≤ u i :=
    Measure.ae_sum_iff.mpr (ae_nonneg_diffPieceMeasure S t₂)
  have hsupp_rhs : ∀ᵐ u ∂(cdfMeasure (multivariateGaussian 0 (blockInterp S 0)) + σ),
      ∀ i, (0 : ℝ) ≤ u i :=
    ae_add_measure_iff.mpr ⟨ae_nonneg_cdfMeasure _, hsupp_σ⟩
  refine eq_of_laplace_nonneg_orthant (ae_nonneg_cdfMeasure _) hsupp_rhs fun lam hlam ↦ ?_
  let mu : ι₁ ⊕ ι₂ → ℝ := fun i ↦ lam i + 1
  have hmu_pos : ∀ i, 0 < mu i := fun i ↦ by dsimp [mu]; linarith [hlam i]
  have hint_lap : ∀ (ν : Measure (ι₁ ⊕ ι₂ → ℝ)), IsFiniteMeasure ν →
      (∀ᵐ u ∂ν, ∀ i, (0 : ℝ) ≤ u i) →
      ENNReal.ofReal (∫ u, Real.exp (- ∑ i, lam i * u i) ∂ν) =
        ∫⁻ u, ENNReal.ofReal (Real.exp (- ∑ i, lam i * u i)) ∂ν := fun ν _ hsupp ↦ by
    refine ofReal_integral_eq_lintegral_ofReal ?_ (.of_forall fun _ ↦ (Real.exp_pos _).le)
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 ?_
    filter_upwards [hsupp] with u hu
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hlam i) (hu i)))
  have hnn_int : ∀ (ν : Measure (ι₁ ⊕ ι₂ → ℝ)), 0 ≤ ∫ u, Real.exp (- ∑ i, lam i * u i) ∂ν :=
    fun ν ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le
  refine (ENNReal.ofReal_eq_ofReal_iff (hnn_int _) (hnn_int _)).mp ?_
  rw [hint_lap _ inferInstance (ae_nonneg_cdfMeasure _),
    hint_lap _ inferInstance hsupp_rhs]
  have hlap_cdf : ∀ (t : ℝ), 0 ≤ t → t < 1 →
      ∫⁻ u, ENNReal.ofReal (Real.exp (- ∑ i, lam i * u i))
          ∂(cdfMeasure (multivariateGaussian 0 (blockInterp S t))) =
        ENNReal.ofReal ((∏ i, (mu i)⁻¹) *
          (1 + Matrix.diagonal mu * blockInterp S t).det ^ (-1 / 2 : ℝ)) := fun t ht₀ ht₁ ↦ by
    rw [lintegral_laplace_cdfMeasure _ lam hlam]
    have hpsd : (blockInterp S t).PosSemidef :=
      posSemidef_blockInterp hS.posSemidef (by linarith) ht₁.le
    have hint_g : Integrable (fun x : EuclideanSpace ℝ (ι₁ ⊕ ι₂) ↦
        Real.exp (- ∑ i, mu i * (x i ^ 2 / 2))) (multivariateGaussian 0 (blockInterp S t)) := by
      refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
        (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hmu_pos i).le (by positivity)))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_g (.of_forall fun _ ↦ (Real.exp_pos _).le),
      laplace_half_sq_multivariateGaussian hpsd mu (fun i ↦ (hmu_pos i).le),
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr (hmu_pos i).le)]
  rw [hlap_cdf t₂ ht₂₀.le ht₂₁, lintegral_add_measure, hlap_cdf 0 le_rfl zero_lt_one,
    lintegral_sum_measure, tsum_fintype]
  simp_rw [lintegral_laplace_diffPieceMeasure hS ht₂₁ _ lam hlam]
  have hftc : (1 + Matrix.diagonal mu * blockInterp S t₂).det ^ (-1 / 2 : ℝ) -
      (1 + Matrix.diagonal mu * blockInterp S 0).det ^ (-1 / 2 : ℝ) =
      ∫ t in (0 : ℝ)..t₂, (1 + Matrix.diagonal mu * blockInterp S t).det ^ (-3 / 2 : ℝ) *
        ∑ J : Finset (ι₁ ⊕ ι₂), minorWeight S J t * ∏ j ∈ J, mu j := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ (1 + Matrix.diagonal mu * blockInterp S s).det ^ (-1 / 2 : ℝ))
      (fun t ht ↦ ?_) ?_).symm
    · rw [Set.uIcc_of_le ht₂₀.le] at ht
      exact hasDerivAt_det_rpow_neg_half hS (fun i ↦ (hmu_pos i).le) ht.1
        (lt_of_le_of_lt ht.2 ht₂₁)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le ht₂₀.le]
      have hsum_cont : Continuous (fun t : ℝ ↦
          ∑ J : Finset (ι₁ ⊕ ι₂), minorWeight S J t * ∏ j ∈ J, mu j) := by
        have hJ : ∀ J : Finset (ι₁ ⊕ ι₂),
            Continuous (fun t : ℝ ↦ minorWeight S J t * ∏ j ∈ J, mu j) := fun J ↦
          (continuous_minorWeight S J).mul continuous_const
        fun_prop
      exact (continuousOn_det_rpow_neg_three_halves hS (fun i ↦ (hmu_pos i).le) ht₂₁).mul
        hsum_cont.continuousOn
  have hsum_int :
      ∑ J : Finset (ι₁ ⊕ ι₂), ∫ t in Set.Ioc (0 : ℝ) t₂,
          minorWeight S J t * (∏ i ∈ Jᶜ, (mu i)⁻¹) *
            (1 + Matrix.diagonal mu * blockInterp S t).det ^ (-3 / 2 : ℝ) =
        (∏ i, (mu i)⁻¹) * ((1 + Matrix.diagonal mu * blockInterp S t₂).det ^ (-1 / 2 : ℝ) -
          (1 + Matrix.diagonal mu * blockInterp S 0).det ^ (-1 / 2 : ℝ)) := by
    rw [hftc, intervalIntegral.integral_of_le ht₂₀.le, ← integral_const_mul]
    have hterm_int : ∀ J : Finset (ι₁ ⊕ ι₂), IntegrableOn (fun t : ℝ ↦
        minorWeight S J t * (∏ i ∈ Jᶜ, (mu i)⁻¹) *
          (1 + Matrix.diagonal mu * blockInterp S t).det ^ (-3 / 2 : ℝ)) (Set.Ioc 0 t₂) :=
      fun J ↦ (((continuous_minorWeight S J).continuousOn.mul continuousOn_const).mul
        (continuousOn_det_rpow_neg_three_halves hS (fun i ↦ (hmu_pos i).le)
          ht₂₁)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rw [← integral_finsetSum _ fun J _ ↦ hterm_int J]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have hcompl : (∏ i : ι₁ ⊕ ι₂, (mu i)⁻¹) * (∏ j ∈ J, mu j) = ∏ i ∈ Jᶜ, (mu i)⁻¹ := by
      rw [← Finset.prod_mul_prod_compl J (fun i ↦ (mu i)⁻¹), mul_comm (∏ i ∈ J, _), mul_assoc]
      have hcancel : (∏ i ∈ J, (mu i)⁻¹) * (∏ j ∈ J, mu j) = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun i _ ↦ inv_mul_cancel₀ (hmu_pos i).ne'
      rw [hcancel, mul_one]
    calc
      minorWeight S J t * (∏ i ∈ Jᶜ, (mu i)⁻¹) *
          (1 + Matrix.diagonal mu * blockInterp S t).det ^ (-3 / 2 : ℝ)
          = minorWeight S J t * ((∏ i : ι₁ ⊕ ι₂, (mu i)⁻¹) * (∏ j ∈ J, mu j)) *
              (1 + Matrix.diagonal mu * blockInterp S t).det ^ (-3 / 2 : ℝ) := by rw [hcompl]
      _ = (∏ i : ι₁ ⊕ ι₂, (mu i)⁻¹) *
            ((1 + Matrix.diagonal mu * blockInterp S t).det ^ (-3 / 2 : ℝ) *
              (minorWeight S J t * ∏ j ∈ J, mu j)) := by ring
  have hnn_term : ∀ J : Finset (ι₁ ⊕ ι₂), 0 ≤ ∫ t in Set.Ioc (0 : ℝ) t₂,
      minorWeight S J t * (∏ i ∈ Jᶜ, (mu i)⁻¹) *
        (1 + Matrix.diagonal mu * blockInterp S t).det ^ (-3 / 2 : ℝ) := fun J ↦ by
    refine setIntegral_nonneg measurableSet_Ioc fun t ht ↦ ?_
    refine mul_nonneg (mul_nonneg (minorWeight_nonneg hS J ht.1.le (lt_of_le_of_lt ht.2 ht₂₁))
      (Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr (hmu_pos i).le)) ?_
    exact Real.rpow_nonneg (det_one_add_diag_pos
      (posSemidef_blockInterp hS.posSemidef (by linarith [ht.1])
        (le_of_lt (lt_of_le_of_lt ht.2 ht₂₁))) (fun i ↦ (hmu_pos i).le)).le _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun J _ ↦ hnn_term J), hsum_int,
    ← ENNReal.ofReal_add
      (mul_nonneg (Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr (hmu_pos i).le)
        (Real.rpow_nonneg (det_one_add_diag_pos
          (posSemidef_blockInterp hS.posSemidef (by norm_num) (by norm_num))
          (fun i ↦ (hmu_pos i).le)).le _))
      (by rw [← hsum_int]; exact Finset.sum_nonneg fun J _ ↦ hnn_term J)]
  congr 1
  ring

private lemma tendsto_sqCDF_add_inv {ι : Type*} [Finite ι] (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (r : ι → ℝ) :
    Tendsto (fun n : ℕ ↦ sqCDF μ (fun i ↦ r i + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (sqCDF μ r)) := by
  cases nonempty_fintype ι
  have hinter : ⋂ n : ℕ, sqRect (fun i ↦ r i + ((n : ℝ) + 1)⁻¹) = sqRect r := by
    ext x
    simp only [Set.mem_iInter, sqRect, Set.mem_ofPred_eq]
    refine ⟨fun h i ↦ ?_, fun h n i ↦ by
      linarith [h i, show (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ by positivity]⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    rw [one_div] at hn
    linarith [h n i]
  simp only [sqCDF]
  rw [← hinter]
  refine tendsto_measure_iInter_atTop
    (fun n ↦ (isClosed_sqRect _).measurableSet.nullMeasurableSet)
    (fun m n hmn x hx i ↦ (hx i).trans (by have : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ := by gcongr
                                           linarith))
    ⟨0, measure_ne_top _ _⟩

private lemma tendsto_multivariateGaussian_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Sn : ℕ → Matrix ι ι ℝ} {S : Matrix ι ι ℝ} (hSn : ∀ n, (Sn n).PosSemidef) (hS : S.PosSemidef)
    (htend : Tendsto Sn atTop (𝓝 S)) :
    Tendsto (fun n ↦ (multivariateGaussian 0 (Sn n)).toProbabilityMeasure) atTop
      (𝓝 (multivariateGaussian 0 S).toProbabilityMeasure) := by
  have hsub : Tendsto
      (fun n : ℕ ↦ ((0 : EuclideanSpace ℝ ι),
        (⟨Sn n, hSn n⟩ : {M : Matrix ι ι ℝ // M.PosSemidef}))) atTop
      (𝓝 ((0 : EuclideanSpace ℝ ι), ⟨S, hS⟩)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_subtype_rng.mpr htend)
  exact (TauCeti.Probability.continuous_multivariateGaussian.tendsto _).comp hsub

private lemma sqCDF_le_of_cdfMeasure_le {ι : Type*} [Fintype ι]
    {μ₀ μ₂ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ₂]
    (hle : ∀ B : Set (ι → ℝ), cdfMeasure μ₀ B ≤ cdfMeasure μ₂ B)
    (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    sqCDF μ₀ r ≤ sqCDF μ₂ r := by
  refine ge_of_tendsto (tendsto_sqCDF_add_inv μ₂ r) (Eventually.of_forall fun n ↦ ?_)
  let δ : ℝ := ((n : ℝ) + 1)⁻¹
  have hδ_pos : 0 < δ := by positivity
  let B : Set (ι → ℝ) := Set.univ.pi fun i ↦ Set.Icc (r i) (r i + δ)
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  let π := Measure.pi fun _ : ι ↦ expOneMeasure
  have hπB_ne_zero : π B ≠ 0 := by
    dsimp [π, B]; rw [Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (expOneMeasure_Icc_pos (hr i) (by linarith)).ne'
  have hmono : ∀ (ν : Measure (EuclideanSpace ℝ ι)) (a b : ι → ℝ), (∀ i, a i ≤ b i) →
      sqCDF ν a ≤ sqCDF ν b := fun ν a b hab ↦ measure_mono fun x hx i ↦ (hx i).trans (hab i)
  have hlhs : sqCDF μ₀ r * π B ≤ cdfMeasure μ₀ B := by
    rw [cdfMeasure, withDensity_apply _ hB_meas, ← setLIntegral_const]
    exact setLIntegral_mono' hB_meas fun y hy ↦ hmono μ₀ r y fun i ↦ (hy i (Set.mem_univ i)).1
  have hrhs : cdfMeasure μ₂ B ≤ sqCDF μ₂ (fun i ↦ r i + δ) * π B := by
    rw [cdfMeasure, withDensity_apply _ hB_meas, ← setLIntegral_const]
    exact setLIntegral_mono' hB_meas fun y hy ↦ hmono μ₂ y _ fun i ↦ (hy i (Set.mem_univ i)).2
  exact (ENNReal.mul_le_mul_iff_left hπB_ne_zero (measure_ne_top π B)).mp
    (hlhs.trans ((hle B).trans hrhs))

private lemma sqCDF_blockInterp_le_of_posDef {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] {S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} (hS : S.PosDef)
    (r : ι₁ ⊕ ι₂ → ℝ) (hr : ∀ i, 0 ≤ r i) :
    sqCDF (multivariateGaussian 0 (blockInterp S 0)) r ≤
      sqCDF (multivariateGaussian 0 S) r := by
  let tSeq : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
  have htSeq_pos : ∀ n, 0 < tSeq n := fun n ↦ by
    dsimp [tSeq]; linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < (n : ℝ) + 2)]
  have htSeq_lt : ∀ n, tSeq n < 1 := fun n ↦ by
    dsimp [tSeq]; linarith [show (0 : ℝ) < ((n : ℝ) + 2)⁻¹ by positivity]
  have htSeq_tend : Tendsto tSeq atTop (𝓝 (1 : ℝ)) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [tSeq] using tendsto_const_nhds.sub hinv
  have hmat_tend : Tendsto (fun n : ℕ ↦ blockInterp S (tSeq n)) atTop (𝓝 S) := by
    have hcont : Continuous (fun t : ℝ ↦ blockInterp S t) := by
      rw [show (fun t : ℝ ↦ blockInterp S t) = fun t ↦ blockInterp S 0 + t • blockDerivDir S from
        funext (blockInterp_eq_add_smul S)]
      exact continuous_const.add (continuous_id.smul continuous_const)
    simpa only [Function.comp_def, blockInterp_one_eq] using (hcont.tendsto 1).comp htSeq_tend
  have hprob_tend := tendsto_multivariateGaussian_zero
    (fun n ↦ posSemidef_blockInterp hS.posSemidef (by linarith [htSeq_pos n]) (htSeq_lt n).le)
    hS.posSemidef hmat_tend
  have hle_all : ∀ n : ℕ, sqCDF (multivariateGaussian 0 (blockInterp S 0)) r ≤
      sqCDF (multivariateGaussian 0 (blockInterp S (tSeq n))) r := fun n ↦
    sqCDF_le_of_cdfMeasure_le (fun B ↦ by
      rw [cdfMeasure_blockInterp_eq_add_sum hS (htSeq_pos n) (htSeq_lt n),
        FunLike.coe_add, Pi.add_apply]
      exact le_self_add) r hr
  calc
    sqCDF (multivariateGaussian 0 (blockInterp S 0)) r
        = atTop.limsup (fun _ : ℕ ↦ sqCDF (multivariateGaussian 0 (blockInterp S 0)) r) := by simp
    _ ≤ atTop.limsup fun n : ℕ ↦
          ((multivariateGaussian 0 (blockInterp S (tSeq n))).toProbabilityMeasure :
            Measure (EuclideanSpace ℝ (ι₁ ⊕ ι₂))) (sqRect r) :=
        Filter.limsup_le_limsup (Eventually.of_forall hle_all)
    _ ≤ sqCDF (multivariateGaussian 0 S) r :=
        ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hprob_tend (isClosed_sqRect r)

private lemma sqCDF_blockInterp_le_of_posSemidef {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] {S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} (hS : S.PosSemidef)
    (r : ι₁ ⊕ ι₂ → ℝ) (hr : ∀ i, 0 ≤ r i) :
    sqCDF (multivariateGaussian 0 (blockInterp S 0)) r ≤
      sqCDF (multivariateGaussian 0 S) r := by
  refine ge_of_tendsto (tendsto_sqCDF_add_inv (multivariateGaussian 0 S) r)
    (Eventually.of_forall fun m ↦ ?_)
  let r' : ι₁ ⊕ ι₂ → ℝ := fun i ↦ r i + ((m : ℝ) + 1)⁻¹
  have hr' : ∀ i, 0 ≤ r' i := fun i ↦ add_nonneg (hr i) (by positivity)
  let eps : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have heps_tend : Tendsto eps atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let Sn : ℕ → Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ := fun n ↦ S + eps n • 1
  have hSn_pd : ∀ n, (Sn n).PosDef := fun n ↦ by
    rw [show Sn n = eps n • (1 : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) + S from add_comm _ _]
    exact (Matrix.PosDef.one.smul (by dsimp [eps]; positivity)).add_posSemidef hS
  have hSn0 : ∀ n, blockInterp (Sn n) 0 = blockInterp S 0 + eps n • 1 := fun n ↦ by
    ext i j
    cases i <;> cases j <;>
      simp [Sn, blockInterp, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.one_apply]
  have hprob1 := tendsto_multivariateGaussian_zero (fun n ↦ (hSn_pd n).posSemidef) hS <| by
    simpa [Sn] using (tendsto_const_nhds (x := S)).add
      (heps_tend.smul (tendsto_const_nhds (x := (1 : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ))))
  have hprob0 := tendsto_multivariateGaussian_zero
    (Sn := fun n ↦ blockInterp (Sn n) 0) (S := blockInterp S 0)
    (fun n ↦ posSemidef_blockInterp (hSn_pd n).posSemidef (by norm_num) (by norm_num))
    (posSemidef_blockInterp hS (by norm_num) (by norm_num)) <| by
      simp_rw [hSn0]
      simpa using (tendsto_const_nhds (x := blockInterp S 0)).add
        (heps_tend.smul (tendsto_const_nhds (x := (1 : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ))))
  have hsub_open : sqRect r ⊆ sqRectOpen r' := fun x hx i ↦ by
    linarith [hx i, show (0 : ℝ) < ((m : ℝ) + 1)⁻¹ by positivity]
  have hptwise : ∀ n,
      ((multivariateGaussian 0 (blockInterp (Sn n) 0)).toProbabilityMeasure :
        Measure (EuclideanSpace ℝ (ι₁ ⊕ ι₂))) (sqRectOpen r') ≤
      ((multivariateGaussian 0 (Sn n)).toProbabilityMeasure :
        Measure (EuclideanSpace ℝ (ι₁ ⊕ ι₂))) (sqRect r') := fun n ↦
    (measure_mono (show sqRectOpen r' ⊆ sqRect r' from fun x hx i ↦ (hx i).le)).trans
      (sqCDF_blockInterp_le_of_posDef (hSn_pd n) r' hr')
  calc
    sqCDF (multivariateGaussian 0 (blockInterp S 0)) r
        ≤ multivariateGaussian 0 (blockInterp S 0) (sqRectOpen r') := measure_mono hsub_open
    _ ≤ atTop.liminf fun n ↦
          ((multivariateGaussian 0 (blockInterp (Sn n) 0)).toProbabilityMeasure :
            Measure (EuclideanSpace ℝ (ι₁ ⊕ ι₂))) (sqRectOpen r') :=
        ProbabilityMeasure.le_liminf_measure_open_of_tendsto hprob0 (isOpen_sqRectOpen r')
    _ ≤ atTop.limsup fun n ↦
          ((multivariateGaussian 0 (blockInterp (Sn n) 0)).toProbabilityMeasure :
            Measure (EuclideanSpace ℝ (ι₁ ⊕ ι₂))) (sqRectOpen r') := liminf_le_limsup
    _ ≤ atTop.limsup fun n ↦
          ((multivariateGaussian 0 (Sn n)).toProbabilityMeasure :
            Measure (EuclideanSpace ℝ (ι₁ ⊕ ι₂))) (sqRect r') :=
        limsup_le_limsup (Eventually.of_forall hptwise)
    _ ≤ sqCDF (multivariateGaussian 0 S) r' :=
        ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hprob1 (isClosed_sqRect r')

private lemma map_split_multivariateGaussian_blockInterp_zero {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian 0 (blockInterp S 0)).map
        (fun x : EuclideanSpace ℝ (ι₁ ⊕ ι₂) ↦
          (WithLp.toLp 2 (fun i : ι₁ ↦ x (Sum.inl i)),
            WithLp.toLp 2 (fun j : ι₂ ↦ x (Sum.inr j)))) =
      (multivariateGaussian 0 S.toBlocks₁₁).prod (multivariateGaussian 0 S.toBlocks₂₂) := by
  let split : EuclideanSpace ℝ (ι₁ ⊕ ι₂) →L[ℝ]
      EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ :=
    (LinearMap.prod
      { toFun := fun x ↦ WithLp.toLp 2 (fun i : ι₁ ↦ x (Sum.inl i))
        map_add' := fun x y ↦ by ext i; rfl
        map_smul' := fun c x ↦ by ext i; rfl }
      { toFun := fun x ↦ WithLp.toLp 2 (fun j : ι₂ ↦ x (Sum.inr j))
        map_add' := fun x y ↦ by ext j; rfl
        map_smul' := fun c x ↦ by ext j; rfl }).toContinuousLinearMap
  change (multivariateGaussian 0 (blockInterp S 0)).map split = _
  have hB0_psd : (blockInterp S 0).PosSemidef :=
    posSemidef_blockInterp hS (by norm_num) (by norm_num)
  have hS11_psd : S.toBlocks₁₁.PosSemidef := hS.submatrix Sum.inl
  have hS22_psd : S.toBlocks₂₂.PosSemidef := hS.submatrix Sum.inr
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  rw [charFunDual_map split, charFunDual_prod]
  let L₁ := L.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ ι₁) (EuclideanSpace ℝ ι₂))
  let L₂ := L.comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ ι₁) (EuclideanSpace ℝ ι₂))
  let v₁ : EuclideanSpace ℝ ι₁ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι₁)).symm L₁
  let v₂ : EuclideanSpace ℝ ι₂ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι₂)).symm L₂
  let v : EuclideanSpace ℝ (ι₁ ⊕ ι₂) := WithLp.toLp 2 (Sum.elim v₁.ofLp v₂.ofLp)
  have hL_split : ∀ x : EuclideanSpace ℝ (ι₁ ⊕ ι₂), L (split x) = ⟪v, x⟫ := fun x ↦ by
    have hL_eq : L (split x) = L₁ (split x).1 + L₂ (split x).2 := by
      conv_lhs => rw [show split x =
        ContinuousLinearMap.inl ℝ _ _ (split x).1 +
          ContinuousLinearMap.inr ℝ _ _ (split x).2 from by ext <;> simp]
      rw [map_add]; rfl
    rw [hL_eq, show L₁ (split x).1 = ⟪v₁, (split x).1⟫ from by simp [v₁],
      show L₂ (split x).2 = ⟪v₂, (split x).2⟫ from by simp [v₂]]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type, v, split]
    rfl
  have hcf_lhs : charFunDual (multivariateGaussian 0 (blockInterp S 0)) (L.comp split) =
      charFun (multivariateGaussian 0 (blockInterp S 0)) v := by
    rw [charFunDual_apply, charFun_apply]
    exact integral_congr_ae (.of_forall fun x ↦ by simp [hL_split x, real_inner_comm])
  have hcf1 : charFunDual (multivariateGaussian 0 S.toBlocks₁₁) L₁ =
      charFun (multivariateGaussian 0 S.toBlocks₁₁) v₁ := by
    rw [charFunDual_apply, charFun_apply]
    exact integral_congr_ae (.of_forall fun x ↦ by
      simp [show L₁ x = ⟪v₁, x⟫ from by simp [v₁], real_inner_comm])
  have hcf2 : charFunDual (multivariateGaussian 0 S.toBlocks₂₂) L₂ =
      charFun (multivariateGaussian 0 S.toBlocks₂₂) v₂ := by
    rw [charFunDual_apply, charFun_apply]
    exact integral_congr_ae (.of_forall fun x ↦ by
      simp [show L₂ x = ⟪v₂, x⟫ from by simp [v₂], real_inner_comm])
  rw [hcf_lhs, hcf1, hcf2, charFun_multivariateGaussian hB0_psd,
    charFun_multivariateGaussian hS11_psd, charFun_multivariateGaussian hS22_psd, ← Complex.exp_add]
  congr 1
  have hquad : dotProduct v.ofLp ((blockInterp S 0).mulVec v.ofLp) =
      dotProduct v₁.ofLp (S.toBlocks₁₁.mulVec v₁.ofLp) +
        dotProduct v₂.ofLp (S.toBlocks₂₂.mulVec v₂.ofLp) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, blockInterp_zero_eq, v,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      zero_add, Sum.elim_inl, Sum.elim_inr]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, hquad,
    Complex.ofReal_add]
  ring

/-- **Coordinate-rectangle Gaussian correlation inequality**: for any finite index types `ι₁`, `ι₂`,
any positive-semidefinite matrix `S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ` (possibly singular), and any
nonnegative thresholds `a : ι₁ → ℝ`, `b : ι₂ → ℝ`,
`multivariateGaussian 0 S {x | ∀ i, |x (Sum.inl i)| ≤ a i} *`
`multivariateGaussian 0 S {x | ∀ j, |x (Sum.inr j)| ≤ b j} ≤`
`multivariateGaussian 0 S {x | (∀ i, |x (Sum.inl i)| ≤ a i) ∧ (∀ j, |x (Sum.inr j)| ≤ b j)}`. -/
theorem multivariateGaussian_rect_mul_le_inter {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] {S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} (hS : S.PosSemidef)
    {a : ι₁ → ℝ} {b : ι₂ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    multivariateGaussian 0 S {x | ∀ i, |x (Sum.inl i)| ≤ a i} *
        multivariateGaussian 0 S {x | ∀ j, |x (Sum.inr j)| ≤ b j} ≤
      multivariateGaussian 0 S
        {x | (∀ i, |x (Sum.inl i)| ≤ a i) ∧ (∀ j, |x (Sum.inr j)| ≤ b j)} := by
  let r : ι₁ ⊕ ι₂ → ℝ := Sum.elim (fun i ↦ a i ^ 2 / 2) (fun j ↦ b j ^ 2 / 2)
  have hr : ∀ k, 0 ≤ r k := fun k ↦ by rcases k with i | j <;> dsimp [r] <;> positivity
  have hsq_iff : ∀ u c : ℝ, 0 ≤ c → (u ^ 2 / 2 ≤ c ^ 2 / 2 ↔ |u| ≤ c) := fun u c hc ↦ by
    have h1 : u ^ 2 / 2 ≤ c ^ 2 / 2 ↔ u ^ 2 ≤ c ^ 2 := by constructor <;> intro h <;> linarith
    rw [h1, sq_le_sq, abs_of_nonneg hc]
  have hrect_eq : sqRect r =
      {x : EuclideanSpace ℝ (ι₁ ⊕ ι₂) |
        (∀ i, |x (Sum.inl i)| ≤ a i) ∧ (∀ j, |x (Sum.inr j)| ≤ b j)} := by
    ext x
    simp only [sqRect, mem_ofPred_eq, Sum.forall, r, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ (hsq_iff _ _ (ha i)).mp (h1 i),
        fun j ↦ (hsq_iff _ _ (hb j)).mp (h2 j)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ (hsq_iff _ _ (ha i)).mpr (h1 i),
        fun j ↦ (hsq_iff _ _ (hb j)).mpr (h2 j)⟩⟩
  let A₁ : Set (EuclideanSpace ℝ ι₁) := {y | ∀ i, |y i| ≤ a i}
  let A₂ : Set (EuclideanSpace ℝ ι₂) := {z | ∀ j, |z j| ≤ b j}
  have hA₁_meas : MeasurableSet A₁ := by
    have heq : A₁ = ⋂ i, {y : EuclideanSpace ℝ ι₁ | |y i| ≤ a i} := by ext y; simp [A₁]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hA₂_meas : MeasurableSet A₂ := by
    have heq : A₂ = ⋂ j, {z : EuclideanSpace ℝ ι₂ | |z j| ≤ b j} := by ext z; simp [A₂]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦ (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hprod_eq : sqCDF (multivariateGaussian 0 (blockInterp S 0)) r =
      multivariateGaussian 0 S.toBlocks₁₁ A₁ * multivariateGaussian 0 S.toBlocks₂₂ A₂ := by
    rw [sqCDF, hrect_eq, ← Measure.prod_prod,
      ← map_split_multivariateGaussian_blockInterp_zero hS,
      Measure.map_apply (by fun_prop) (hA₁_meas.prod hA₂_meas)]
    rfl
  have hm1 : multivariateGaussian 0 S.toBlocks₁₁ A₁ =
      multivariateGaussian 0 S {x | ∀ i, |x (Sum.inl i)| ≤ a i} := by
    have hmap := TauCeti.Probability.map_comp_multivariateGaussian
      (0 : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) hS (Sum.inl : ι₁ → ι₁ ⊕ ι₂)
    have hzero :
        (WithLp.toLp 2 fun k : ι₁ ↦ (0 : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) (Sum.inl k)) = 0 := by
      ext i; rfl
    rw [hzero] at hmap
    rw [show S.toBlocks₁₁ = S.submatrix Sum.inl Sum.inl from rfl, ← hmap,
      Measure.map_apply (by fun_prop) hA₁_meas]
    rfl
  have hm2 : multivariateGaussian 0 S.toBlocks₂₂ A₂ =
      multivariateGaussian 0 S {x | ∀ j, |x (Sum.inr j)| ≤ b j} := by
    have hmap := TauCeti.Probability.map_comp_multivariateGaussian
      (0 : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) hS (Sum.inr : ι₂ → ι₁ ⊕ ι₂)
    have hzero :
        (WithLp.toLp 2 fun k : ι₂ ↦ (0 : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) (Sum.inr k)) = 0 := by
      ext j; rfl
    rw [hzero] at hmap
    rw [show S.toBlocks₂₂ = S.submatrix Sum.inr Sum.inr from rfl, ← hmap,
      Measure.map_apply (by fun_prop) hA₂_meas]
    rfl
  rw [← hm1, ← hm2, ← hprod_eq, ← hrect_eq]
  exact sqCDF_blockInterp_le_of_posSemidef hS r hr

end CoordinateRectangles

end ProbabilityTheory

