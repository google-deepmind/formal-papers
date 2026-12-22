module

public import PaperLib.Analysis.Matrix.Perturbation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Hermitian Pencil Conditioning, Propagator Perturbation, and Spectral Flooring

For Hermitian pencils $(S, H)$ on $\mathbb{C}^m$ with positive-definite overlap matrix
$S \succ 0$, Hermitian operator $H$, and reduced generator $G = S^{-1} H$, this module establishes
square-root similarity bounds for the Schrödinger propagator $e^{-i t G}$, left-preconditioned
Neumann perturbation and trajectory stability bounds under inexact overlap and Hamiltonian
estimates, sharpness counterexamples when Hermiticity is dropped, and spectral eigenvalue flooring
$A_\tau = \mathrm{cfc}(\lambda \mapsto \max(\lambda, \tau), A)$ for ill-conditioned overlap
matrices.

## Main declarations

- **Square-root similarity and condition-number propagator bounds**:
  `PaperLib.Matrix.PosSemidef.l2_opNorm_cfcSqrt`, `PaperLib.Matrix.PosDef.l2_opNorm_cfcSqrt`,
  `PaperLib.Matrix.PosDef.l2_opNorm_inv_cfcSqrt`,
  `PaperLib.Matrix.PosDef.l2_opNorm_cfcSqrt_mul_inv`,
  `PaperLib.Matrix.PosDef.cfcSqrt_pencil_similarity`,
  `PaperLib.Matrix.PosDef.inv_cfcSqrt_pencil_conj`,
  `PaperLib.Matrix.PosDef.isHermitian_inv_cfcSqrt_mul_mul`,
  `PaperLib.Matrix.PosDef.exp_neg_I_smul_inv_mul_eq_conj`,
  `PaperLib.Matrix.PosDef.l2_opNorm_exp_neg_I_smul_inv_mul_le`,
  `PaperLib.Matrix.PosDef.norm_toEuclideanLin_exp_neg_I_smul_inv_mul_le`,
  `PaperLib.Matrix.exists_l2_opNorm_exp_pencil_eq_sqrt_l2CondNumber_fin_two`.
- **Sampled-pencil perturbation and positive-definiteness persistence**:
  `PaperLib.Matrix.isUnit_add_and_l2_opNorm_inv_le_of_mul_lt_one`,
  `PaperLib.Matrix.l2_opNorm_pencilGenerator_sub_le`,
  `PaperLib.Matrix.PosDef.posDef_add_of_isHermitian_of_l2_opNorm_inv_mul_lt_one`,
  `PaperLib.Matrix.PosDef.l2_opNorm_pencilExp_sub_le`,
  `PaperLib.Matrix.PosDef.norm_pencilExp_sub_le`,
  `PaperLib.Matrix.PosDef.norm_pencilODE_sub_le`,
  `PaperLib.Matrix.exists_nonHermitian_deltaH_violates_pencilFlow_bound`,
  `PaperLib.Matrix.exists_nonHermitian_deltaS_violates_pencilFlow_bound`.
- **Spectral eigenvalue flooring**:
  `PaperLib.Matrix.hermitianFloor`, `PaperLib.Matrix.hermitianFloor_def`,
  `PaperLib.Matrix.hermitianFloor_zero`, `PaperLib.Matrix.hermitianFloor_one`,
  `PaperLib.Matrix.hermitianFloor_diagonal`, `PaperLib.Matrix.conjTranspose_hermitianFloor`,
  `PaperLib.Matrix.IsHermitian.hermitianFloor_eq_conjStarAlgAut`,
  `PaperLib.Matrix.IsHermitian.isHermitian_hermitianFloor`,
  `PaperLib.Matrix.IsHermitian.posDef_hermitianFloor`,
  `PaperLib.Matrix.IsHermitian.smul_one_le_hermitianFloor`,
  `PaperLib.Matrix.IsHermitian.le_hermitianFloor`,
  `PaperLib.Matrix.IsHermitian.hermitianFloor_eq_self_of_posSemidef`,
  `PaperLib.Matrix.IsHermitian.l2_opNorm_inv_hermitianFloor_le`,
  `PaperLib.Matrix.IsHermitian.l2CondNumber_hermitianFloor_le`,
  `PaperLib.Matrix.exists_small_frobenius_large_precond_and_floored_lt_one_fin_two`.

## References

* Jeongbin Jo, *McLachlan-projected reduced dynamics for ill-posed Schrödingerized backward
  diffusion*, arXiv:2605.17996 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

namespace PaperLib.Matrix

section ODEUniqueness

private lemma eq_exp_neg_smul_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E) {c : ℝ → E}
    (hc : ∀ s : ℝ, HasDerivAt c (-(B (c s))) s) (t : ℝ) :
    c t = NormedSpace.exp ((-t) • B) (c 0) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  let g : ℝ → E := fun s ↦ NormedSpace.exp (s • B) (c s)
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    refine ((hasDerivAt_exp_smul_const B s).clm_apply (hc s)).congr_deriv ?_
    rw [mul_apply_eq_comp, map_neg, add_neg_cancel]
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) t 0
  have hrel : NormedSpace.exp (t • B) (c t) = c 0 :=
    hconst.trans (by simp only [g, zero_smul, NormedSpace.exp_zero, one_apply_eq_self])
  have happ := congr_arg (fun y ↦ (NormedSpace.exp ((-t) • B) : E →L[ℝ] E) y) hrel
  rwa [← mul_apply_eq_comp, ← NormedSpace.exp_add_smul B (-t) t, neg_add_cancel, zero_smul,
    NormedSpace.exp_zero, one_apply_eq_self] at happ

variable {m : Type*} [Fintype m] [DecidableEq m]

private lemma exp_smul_restrictScalars_apply {B : EuclideanSpace ℂ m →L[ℝ] EuclideanSpace ℂ m}
    (A : Matrix m m ℂ) (hB : ∀ y, B y = A.toEuclideanLin y) (s : ℝ) (x : EuclideanSpace ℂ m) :
    NormedSpace.exp (s • B) x = (NormedSpace.exp ((s : ℂ) • A)).toEuclideanLin x := by
  let M : Matrix m m ℂ := (s : ℂ) • A
  have hlin_mul : ∀ (N₁ N₂ : Matrix m m ℂ) (y : EuclideanSpace ℂ m),
      (N₁ * N₂).toEuclideanLin y = N₁.toEuclideanLin (N₂.toEuclideanLin y) := fun N₁ N₂ y ↦ by
    apply WithLp.ofLp_injective 2; simp [toLpLin_apply, mulVec_mulVec]
  have hlin_smul : ∀ (z : ℂ) (N : Matrix m m ℂ) (y : EuclideanSpace ℂ m),
      (z • N).toEuclideanLin y = z • N.toEuclideanLin y := fun z N y ↦ by
    apply WithLp.ofLp_injective 2; ext i; simp [toLpLin_apply]
  have hpow : ∀ k : ℕ, ((s • B) ^ k) x = (M ^ k).toEuclideanLin x := fun k ↦ by
    induction k with
    | zero =>
        rw [pow_zero, pow_zero, one_apply_eq_self, ← toEuclideanCLM_apply, map_one,
          one_apply_eq_self]
    | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', hlin_mul, smul_apply, hB,
          show M = (s : ℂ) • A from rfl, hlin_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)]; rfl
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • B)).map
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℂ m) x).toAddMonoidHom
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℂ m) x).continuous
  have hM_sum : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℂ) • M ^ k) (NormedSpace.exp M) := by
    open scoped Matrix.Norms.Operator in exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) M
  let ev : Matrix m m ℂ →+ EuclideanSpace ℂ m :=
    (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ m) x).toAddMonoidHom.comp
      (toEuclideanCLM (n := m) (𝕜 := ℂ)).toAddMonoidHom
  have hev_apply : ∀ N : Matrix m m ℂ, ev N = N.toEuclideanLin x := fun N ↦ toEuclideanCLM_apply N x
  have h2 := hM_sum.map ev ((ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ m) x).continuous.comp
    (Matrix.continuous_toEuclideanCLM (ι := m) (𝕜 := ℂ)))
  have hcongr : ∀ k : ℕ, (ev ∘ fun k : ℕ ↦ (k.factorial⁻¹ : ℂ) • M ^ k) k =
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℂ m) x).toAddMonoidHom ∘
        fun n : ℕ ↦ (n.factorial⁻¹ : ℝ) • (s • B) ^ n) k := fun k ↦ by
    rw [Function.comp_apply, Function.comp_apply, hev_apply]
    change _ = (((k.factorial⁻¹ : ℝ) • (s • B) ^ k) x)
    rw [smul_apply, hpow k, hlin_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    congr 1; push_cast; rfl
  exact ((h1.congr_fun hcongr).unique h2).trans (hev_apply _)

private lemma neg_I_smul_toEuclideanLin (G : Matrix m m ℂ) (x : EuclideanSpace ℂ m) :
    (-Complex.I) • G.toEuclideanLin x = -((Complex.I • G).toEuclideanLin x) := by
  apply WithLp.ofLp_injective 2; ext i; simp [toLpLin_apply]

private lemma eq_exp_neg_I_smul_toEuclideanLin_of_hasDerivAt (G : Matrix m m ℂ)
    {c : ℝ → EuclideanSpace ℂ m}
    (hc : ∀ s : ℝ, ∃ dc, HasDerivAt c dc s ∧ Complex.I • dc = G.toEuclideanLin (c s))
    (t : ℝ) :
    c t = (NormedSpace.exp ((-Complex.I * t) • G)).toEuclideanLin (c 0) := by
  have hc' : ∀ s : ℝ, HasDerivAt c
      (-(((toEuclideanCLM (n := m) (𝕜 := ℂ) (Complex.I • G)).restrictScalars ℝ) (c s))) s :=
    fun s ↦ by
      obtain ⟨dc, hdc, hIdc⟩ := hc s
      have h1 := congr_arg ((-Complex.I) • ·) hIdc
      rw [smul_smul, show (-Complex.I) * Complex.I = (1 : ℂ) by simp, one_smul,
        neg_I_smul_toEuclideanLin, ← toEuclideanCLM_apply,
        ← ContinuousLinearMap.coe_restrictScalars' (R := ℝ)] at h1
      rwa [← h1]
  rw [eq_exp_neg_smul_of_hasDerivAt _ hc' t, exp_smul_restrictScalars_apply (Complex.I • G)
    (fun y ↦ by rw [ContinuousLinearMap.coe_restrictScalars', toEuclideanCLM_apply]) (-t) (c 0),
    show ((-t : ℝ) : ℂ) • (Complex.I • G) = (-Complex.I * (t : ℂ)) • G by
      rw [smul_smul]; congr 1; push_cast; ring]

end ODEUniqueness

/-! ### 1. Square-Root Similarity and Condition-Number Propagator Bound -/

section PropagatorBound

variable {m : Type*} [Fintype m] [DecidableEq m]

private lemma posDef_inv_cfcSqrt_mul_self {S : Matrix m m ℂ} (hS : S.PosDef) :
    (CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹ = S⁻¹ := by
  rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]

/-- For a positive-semidefinite complex matrix `S`, the Euclidean operator norm of its positive
square root `CFC.sqrt S` equals `√‖S‖`. -/
theorem PosSemidef.l2_opNorm_cfcSqrt {S : Matrix m m ℂ} (hS : S.PosSemidef) :
    ‖CFC.sqrt S‖ = Real.sqrt ‖S‖ := by
  have hh : (CFC.sqrt S).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  have hsq : (CFC.sqrt S)ᴴ * CFC.sqrt S = S := by
    rw [hh.eq, CFC.sqrt_mul_sqrt_self S hS.nonneg]
  have hnorm : ‖S‖ = ‖CFC.sqrt S‖ ^ 2 :=
    (congr_arg norm hsq.symm).trans (by rw [l2_opNorm_conjTranspose_mul_self, sq])
  rw [hnorm, Real.sqrt_sq (norm_nonneg _)]

/-- For a positive-definite complex matrix `S`, the Euclidean operator norm of its positive
square root `CFC.sqrt S` equals `√‖S‖`. -/
theorem PosDef.l2_opNorm_cfcSqrt {S : Matrix m m ℂ} (hS : S.PosDef) :
    ‖CFC.sqrt S‖ = Real.sqrt ‖S‖ :=
  PosSemidef.l2_opNorm_cfcSqrt hS.posSemidef

/-- For a positive-definite complex matrix `S`, the Euclidean operator norm of `(CFC.sqrt S)⁻¹`
equals `√‖S⁻¹‖`. -/
theorem PosDef.l2_opNorm_inv_cfcSqrt {S : Matrix m m ℂ} (hS : S.PosDef) :
    ‖(CFC.sqrt S)⁻¹‖ = Real.sqrt ‖S⁻¹‖ := by
  have hh : (CFC.sqrt S).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  have hh_inv : ((CFC.sqrt S)⁻¹)ᴴ = (CFC.sqrt S)⁻¹ := by rw [conjTranspose_nonsing_inv, hh.eq]
  have hsq : ((CFC.sqrt S)⁻¹)ᴴ * (CFC.sqrt S)⁻¹ = S⁻¹ := by
    rw [hh_inv, posDef_inv_cfcSqrt_mul_self hS]
  have hnorm : ‖S⁻¹‖ = ‖(CFC.sqrt S)⁻¹‖ ^ 2 :=
    (congr_arg norm hsq.symm).trans (by rw [l2_opNorm_conjTranspose_mul_self, sq])
  rw [hnorm, Real.sqrt_sq (norm_nonneg _)]

/-- For a positive-definite complex matrix `S`, the product `‖CFC.sqrt S‖ * ‖(CFC.sqrt S)⁻¹‖`
equals `√(S.l2CondNumber)`. -/
theorem PosDef.l2_opNorm_cfcSqrt_mul_inv {S : Matrix m m ℂ} (hS : S.PosDef) :
    ‖CFC.sqrt S‖ * ‖(CFC.sqrt S)⁻¹‖ = Real.sqrt S.l2CondNumber := by
  rw [PosDef.l2_opNorm_cfcSqrt hS, PosDef.l2_opNorm_inv_cfcSqrt hS, ← Real.sqrt_mul (norm_nonneg S),
    ← l2CondNumber_def]

/-- Conjugating the reduced pencil generator `S⁻¹ * H_K` by `CFC.sqrt S` yields the symmetric
sandwich `(CFC.sqrt S)⁻¹ * H_K * (CFC.sqrt S)⁻¹`. -/
theorem PosDef.cfcSqrt_pencil_similarity {S : Matrix m m ℂ} (hS : S.PosDef)
    (H_K : Matrix m m ℂ) :
    CFC.sqrt S * (S⁻¹ * H_K) * (CFC.sqrt S)⁻¹ =
      (CFC.sqrt S)⁻¹ * H_K * (CFC.sqrt S)⁻¹ := by
  have hdet := (CFC.sqrt S).isUnit_iff_isUnit_det.mp (hS.isStrictlyPositive.isUnit_cfcSqrt S)
  rw [← posDef_inv_cfcSqrt_mul_self hS, ← Matrix.mul_assoc (CFC.sqrt S),
    ← Matrix.mul_assoc (CFC.sqrt S) (CFC.sqrt S)⁻¹, mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- Inverse square-root similarity recovering the pencil generator `S⁻¹ * H_K` from
`(CFC.sqrt S)⁻¹ * H_K * (CFC.sqrt S)⁻¹`. -/
theorem PosDef.inv_cfcSqrt_pencil_conj {S : Matrix m m ℂ} (hS : S.PosDef)
    (H_K : Matrix m m ℂ) :
    (CFC.sqrt S)⁻¹ * ((CFC.sqrt S)⁻¹ * H_K * (CFC.sqrt S)⁻¹) * CFC.sqrt S = S⁻¹ * H_K := by
  have hdet := (CFC.sqrt S).isUnit_iff_isUnit_det.mp (hS.isStrictlyPositive.isUnit_cfcSqrt S)
  calc
    (CFC.sqrt S)⁻¹ * ((CFC.sqrt S)⁻¹ * H_K * (CFC.sqrt S)⁻¹) * CFC.sqrt S
        = ((CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹) * H_K * ((CFC.sqrt S)⁻¹ * CFC.sqrt S) := by
          simp only [Matrix.mul_assoc]
    _ = S⁻¹ * H_K := by rw [posDef_inv_cfcSqrt_mul_self hS, nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- When `S` is positive definite and `H_K` is Hermitian, the similarity-transformed generator
`(CFC.sqrt S)⁻¹ * H_K * (CFC.sqrt S)⁻¹` is Hermitian. -/
theorem PosDef.isHermitian_inv_cfcSqrt_mul_mul {S H_K : Matrix m m ℂ} (hS : S.PosDef)
    (hHK : H_K.IsHermitian) :
    ((CFC.sqrt S)⁻¹ * H_K * (CFC.sqrt S)⁻¹).IsHermitian := by
  rw [hS.posSemidef.inv_sqrt]; exact isHermitian_sqrt_mul_mul_sqrt S⁻¹ hHK

/-- Square-root similarity intertwining the Schrödinger pencil propagator
`exp ((-i t) • (S⁻¹ * H_K))` with the exponential of `(CFC.sqrt S)⁻¹ * H_K * (CFC.sqrt S)⁻¹`. -/
theorem PosDef.exp_neg_I_smul_inv_mul_eq_conj {S : Matrix m m ℂ} (hS : S.PosDef)
    (H_K : Matrix m m ℂ) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * t) • (S⁻¹ * H_K)) =
      (CFC.sqrt S)⁻¹ *
        NormedSpace.exp ((-Complex.I * t) • ((CFC.sqrt S)⁻¹ * H_K * (CFC.sqrt S)⁻¹)) *
        CFC.sqrt S := by
  conv_lhs => rw [← PosDef.inv_cfcSqrt_pencil_conj hS H_K]
  have hsmul : (-Complex.I * (t : ℂ)) •
      ((CFC.sqrt S)⁻¹ * ((CFC.sqrt S)⁻¹ * H_K * (CFC.sqrt S)⁻¹) * CFC.sqrt S) =
      (CFC.sqrt S)⁻¹ * ((-Complex.I * (t : ℂ)) • ((CFC.sqrt S)⁻¹ * H_K * (CFC.sqrt S)⁻¹)) *
        CFC.sqrt S := by rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hsmul, Matrix.exp_conj' (CFC.sqrt S) _ (hS.isStrictlyPositive.isUnit_cfcSqrt S)]

private lemma exp_neg_I_smul_mem_unitary_of_isHermitian {M : Matrix m m ℂ}
    (hM : M.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • M) ∈ unitary (Matrix m m ℂ) := by
  let : NormedAlgebra ℚ (Matrix m m ℂ) := .restrictScalars ℚ ℂ _
  refine NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ?_
  rw [skewAdjoint.mem_iff, star_smul, Matrix.star_eq_conjTranspose, hM.eq, ← neg_smul]
  congr 1; simp only [star_mul', Complex.star_def, map_neg, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- **Condition-number propagator bound**: for positive-definite `S`, Hermitian `H_K`, and every
`t : ℝ`, the Euclidean spectral norm of `exp ((-i t) • (S⁻¹ * H_K))` is at most
`√(S.l2CondNumber)`. -/
theorem PosDef.l2_opNorm_exp_neg_I_smul_inv_mul_le {S H_K : Matrix m m ℂ} (hS : S.PosDef)
    (hHK : H_K.IsHermitian) (t : ℝ) :
    ‖NormedSpace.exp ((-Complex.I * t) • (S⁻¹ * H_K))‖ ≤ Real.sqrt S.l2CondNumber := by
  set L := CFC.sqrt S; set M := L⁻¹ * H_K * L⁻¹
  let U : unitary (Matrix m m ℂ) := ⟨NormedSpace.exp ((-Complex.I * (t : ℂ)) • M),
    exp_neg_I_smul_mem_unitary_of_isHermitian (PosDef.isHermitian_inv_cfcSqrt_mul_mul hS hHK) t⟩
  rw [PosDef.exp_neg_I_smul_inv_mul_eq_conj hS H_K t, Matrix.mul_assoc]
  calc
    ‖L⁻¹ * ((U : Matrix m m ℂ) * L)‖ ≤ ‖L⁻¹‖ * ‖(U : Matrix m m ℂ) * L‖ := norm_mul_le _ _
    _ = ‖L‖ * ‖L⁻¹‖ := by rw [CStarRing.norm_coe_unitary_mul U L, mul_comm]
    _ = Real.sqrt S.l2CondNumber := PosDef.l2_opNorm_cfcSqrt_mul_inv hS

/-- Euclidean vector corollary of `PaperLib.Matrix.PosDef.l2_opNorm_exp_neg_I_smul_inv_mul_le`:
for every `t : ℝ` and `v : EuclideanSpace ℂ m`,
`‖(exp ((-i t) • (S⁻¹ * H_K))).toEuclideanLin v‖ ≤ √(S.l2CondNumber) * ‖v‖`. -/
theorem PosDef.norm_toEuclideanLin_exp_neg_I_smul_inv_mul_le {S H_K : Matrix m m ℂ}
    (hS : S.PosDef) (hHK : H_K.IsHermitian) (t : ℝ) (v : EuclideanSpace ℂ m) :
    ‖(NormedSpace.exp ((-Complex.I * t) • (S⁻¹ * H_K))).toEuclideanLin v‖ ≤
      Real.sqrt S.l2CondNumber * ‖v‖ := by
  rw [← toEuclideanCLM_apply]
  exact (ContinuousLinearMap.le_opNorm _ v).trans <| by
    rw [l2_opNorm_toEuclideanCLM]
    exact mul_le_mul_of_nonneg_right
      (PosDef.l2_opNorm_exp_neg_I_smul_inv_mul_le hS hHK t) (norm_nonneg v)

end PropagatorBound

section PropagatorSharpness

/-- **Sharpness of the `√(S.l2CondNumber)` propagator bound on `ℂ²`**: for every `a : ℝ` with
`1 ≤ a`, there exist a positive-definite `S : Matrix (Fin 2) (Fin 2) ℂ`, a Hermitian
`H_K : Matrix (Fin 2) (Fin 2) ℂ`, and `t > 0` such that `S.l2CondNumber = a ^ 2` and
`‖exp ((-i t) • (S⁻¹ * H_K))‖ = √(S.l2CondNumber)`. -/
theorem exists_l2_opNorm_exp_pencil_eq_sqrt_l2CondNumber_fin_two {a : ℝ} (ha : 1 ≤ a) :
    ∃ (S H_K : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ),
      0 < t ∧ S.PosDef ∧ H_K.IsHermitian ∧ S.l2CondNumber = a ^ 2 ∧
        ‖NormedSpace.exp ((-Complex.I * t) • (S⁻¹ * H_K))‖ = Real.sqrt S.l2CondNumber := by
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have ha2_ge : 1 ≤ a ^ 2 := by nlinarith
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha_pos
  have ha_c_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
  let d : Fin 2 → ℂ := fun i ↦ if i = 0 then ((a ^ 2 : ℝ) : ℂ) else 1
  let dinv : Fin 2 → ℂ := fun i ↦ if i = 0 then (((a ^ 2)⁻¹ : ℝ) : ℂ) else 1
  let S : Matrix (Fin 2) (Fin 2) ℂ := diagonal d
  let H_K : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun | 0, 0 => 0 | 0, 1 => (a : ℂ) | 1, 0 => (a : ℂ) | 1, 1 => 0
  have hS_posDef : S.PosDef := PosDef.diagonal fun i ↦ by
    fin_cases i
    · change 0 < ((a ^ 2 : ℝ) : ℂ); exact_mod_cast ha2_pos
    · simp [d]
  have hHK_herm : H_K.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [H_K]
  have hS_inv : S⁻¹ = diagonal dinv := Matrix.inv_eq_right_inv <| by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i; fin_cases i
    · change ((a ^ 2 : ℝ) : ℂ) * (((a ^ 2)⁻¹ : ℝ) : ℂ) = 1
      norm_cast; exact mul_inv_cancel₀ ha2_pos.ne'
    · simp [d, dinv]
  have hS_norm : ‖S‖ = a ^ 2 := by
    rw [l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg ha2_pos.le).mpr fun i ↦ ?_)
      (by simpa [d, abs_of_pos ha2_pos] using norm_le_pi_norm d 0)
    fin_cases i <;> simp [d, ha2_ge]
  have hSinv_norm : ‖S⁻¹‖ = 1 := by
    rw [hS_inv, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_)
      (by simpa [dinv] using norm_le_pi_norm dinv 1)
    fin_cases i
    · change ‖(((a ^ 2)⁻¹ : ℝ) : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr ha2_pos).le]
      exact inv_le_one_of_one_le₀ ha2_ge
    · simp [dinv]
  have hcond : S.l2CondNumber = a ^ 2 := by rw [l2CondNumber_def, hS_norm, hSinv_norm, mul_one]
  let G : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun | 0, 0 => 0 | 0, 1 => ((a⁻¹ : ℝ) : ℂ) | 1, 0 => (a : ℂ) | 1, 1 => 0
  have hG_eq : S⁻¹ * H_K = G := by
    rw [hS_inv]; ext i j; rw [diagonal_mul]; fin_cases i <;> fin_cases j
    · simp [dinv, H_K, G]
    · change (((a ^ 2)⁻¹ : ℝ) : ℂ) * (a : ℂ) = ((a⁻¹ : ℝ) : ℂ); norm_cast; field_simp [ha_pos.ne']
    · simp [dinv, H_K, G]
    · simp [dinv, H_K, G]
  let V : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => (a : ℂ) | 1, 1 => -(a : ℂ)
  let Vinv : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun
      | 0, 0 => 2⁻¹ | 0, 1 => 2⁻¹ * (a : ℂ)⁻¹ | 1, 0 => 2⁻¹ | 1, 1 => -(2⁻¹ * (a : ℂ)⁻¹)
  have hVVinv : V * Vinv = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]; fin_cases i <;> fin_cases j
    · norm_num [V, Vinv]
    · simp [V, Vinv]
    · simp [V, Vinv]
    · change (a : ℂ) * (2⁻¹ * (a : ℂ)⁻¹) + -(a : ℂ) * -(2⁻¹ * (a : ℂ)⁻¹) = 1
      field_simp [ha_c_ne]; ring
  have hVinvV : Vinv * V = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]; fin_cases i <;> fin_cases j
    · change (2⁻¹ : ℂ) * 1 + 2⁻¹ * (a : ℂ)⁻¹ * (a : ℂ) = 1; field_simp [ha_c_ne]; ring
    · change (2⁻¹ : ℂ) * 1 + 2⁻¹ * (a : ℂ)⁻¹ * -(a : ℂ) = 0; field_simp [ha_c_ne]; ring
    · change (2⁻¹ : ℂ) * 1 + -(2⁻¹ * (a : ℂ)⁻¹) * (a : ℂ) = 0; field_simp [ha_c_ne]; ring
    · change (2⁻¹ : ℂ) * 1 + -(2⁻¹ * (a : ℂ)⁻¹) * -(a : ℂ) = 1; field_simp [ha_c_ne]; ring
  have hV_unit : IsUnit V := Matrix.mulVec_injective_iff_isUnit.mp fun x y hxy ↦ by
    simpa [mulVec_mulVec, hVinvV] using congr_arg (Vinv *ᵥ ·) hxy
  let sgn : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else -1
  have hG_sim : G = V * diagonal sgn * V⁻¹ := by
    rw [Matrix.inv_eq_right_inv hVVinv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [G, V, Vinv, sgn, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  let t : ℝ := Real.pi / 2
  have hexp_eval : NormedSpace.exp ((-Complex.I * (t : ℂ)) • G) = (-Complex.I) • G := by
    have hsmul : (-Complex.I * (t : ℂ)) • G =
        V * diagonal (fun i ↦ (-Complex.I * (t : ℂ)) * sgn i) * V⁻¹ := by
      rw [hG_sim]; ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [hsmul, Matrix.exp_conj V _ hV_unit, Matrix.exp_diagonal]
    have hdiag : NormedSpace.exp (fun i : Fin 2 ↦ (-Complex.I * (t : ℂ)) * sgn i) =
        fun i : Fin 2 ↦ (-Complex.I) * sgn i := by
      ext i; rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]; fin_cases i
      · change Complex.exp ((-Complex.I * (t : ℂ)) * sgn 0) = (-Complex.I) * sgn 0
        have h1 : (-Complex.I * (t : ℂ)) * sgn 0 = (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
          simp only [sgn, ↓reduceIte, t, Complex.ofReal_neg]; ring
        rw [h1, Complex.exp_mul_I]; push_cast
        rw [Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
        simp [sgn]
      · change Complex.exp ((-Complex.I * (t : ℂ)) * sgn 1) = (-Complex.I) * sgn 1
        have h2 : (-Complex.I * (t : ℂ)) * sgn 1 = (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
          simp only [sgn, one_ne_zero, ↓reduceIte, t]; ring
        rw [h2, Complex.exp_mul_I]; push_cast
        rw [Complex.cos_pi_div_two, Complex.sin_pi_div_two]; simp [sgn]
    rw [hdiag]
    calc
      V * diagonal (fun i ↦ (-Complex.I) * sgn i) * V⁻¹
          = (-Complex.I) • (V * diagonal sgn * V⁻¹) := by
            ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
      _ = (-Complex.I) • G := by rw [← hG_sim]
  refine ⟨S, H_K, t, div_pos Real.pi_pos two_pos, hS_posDef, hHK_herm, hcond,
    le_antisymm (PosDef.l2_opNorm_exp_neg_I_smul_inv_mul_le hS_posDef hHK_herm t) ?_⟩
  rw [hcond, Real.sqrt_sq ha_pos.le, hG_eq, hexp_eval]
  simpa [G, abs_of_pos ha_pos] using norm_apply_le_l2_opNorm ((-Complex.I) • G) 1 0

end PropagatorSharpness

/-! ### 2. Sampled-Pencil Perturbation and Positive-Definiteness Persistence -/

section SampledPerturbation

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **Left-preconditioned Neumann perturbation stability**: if `IsUnit S` and
`‖S⁻¹ * ΔS‖ < 1` in the Euclidean spectral operator norm, then `IsUnit (S + ΔS)` and
`‖(S + ΔS)⁻¹‖ ≤ ‖S⁻¹‖ / (1 - ‖S⁻¹ * ΔS‖)`. -/
theorem isUnit_add_and_l2_opNorm_inv_le_of_mul_lt_one {S ΔS : Matrix m m ℂ}
    (hS : IsUnit S) (hΔ : ‖S⁻¹ * ΔS‖ < 1) :
    IsUnit (S + ΔS) ∧ ‖(S + ΔS)⁻¹‖ ≤ ‖S⁻¹‖ / (1 - ‖S⁻¹ * ΔS‖) := by
  have hdetS : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS
  have hu1 : IsUnit (1 - -(S⁻¹ * ΔS)) := isUnit_one_sub_of_norm_lt_one (by rwa [norm_neg])
  have hfac : S * (1 - -(S⁻¹ * ΔS)) = S + ΔS := by
    rw [sub_neg_eq_add, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
      mul_nonsing_inv S hdetS, Matrix.one_mul]
  have hunit : IsUnit (S + ΔS) := hfac ▸ hS.mul hu1
  have hdet_add : IsUnit (S + ΔS).det := (S + ΔS).isUnit_iff_isUnit_det.mp hunit
  have h1 : S⁻¹ * (S + ΔS) * (S + ΔS)⁻¹ = S⁻¹ := by
    rw [Matrix.mul_assoc, mul_nonsing_inv (S + ΔS) hdet_add, Matrix.mul_one]
  have h2 : S⁻¹ * (S + ΔS) * (S + ΔS)⁻¹ = (S + ΔS)⁻¹ + (S⁻¹ * ΔS) * (S + ΔS)⁻¹ := by
    rw [Matrix.mul_add, nonsing_inv_mul S hdetS, Matrix.add_mul, Matrix.one_mul]
  have hid : (S + ΔS)⁻¹ = S⁻¹ - (S⁻¹ * ΔS) * (S + ΔS)⁻¹ := eq_sub_of_add_eq (h2.symm.trans h1)
  refine ⟨hunit, (le_div_iff₀ (sub_pos.mpr hΔ)).mpr ?_⟩
  have htri : ‖(S + ΔS)⁻¹‖ ≤ ‖S⁻¹‖ + ‖S⁻¹ * ΔS‖ * ‖(S + ΔS)⁻¹‖ :=
    (congr_arg norm hid).le.trans
      ((norm_sub_le _ _).trans (add_le_add_right (norm_mul_le _ _) _))
  linarith

/-- **Reduced pencil generator perturbation bound**: under `IsUnit S` and `‖S⁻¹ * ΔS‖ < 1`, the
perturbed generator `(S + ΔS)⁻¹ * (H_K + ΔH)` differs from `S⁻¹ * H_K` in spectral norm by at
most `(‖S⁻¹‖ / (1 - ‖S⁻¹ * ΔS‖)) * (‖ΔH‖ + ‖ΔS‖ * ‖S⁻¹ * H_K‖)`. -/
theorem l2_opNorm_pencilGenerator_sub_le {S ΔS : Matrix m m ℂ}
    (hS : IsUnit S) (hΔ : ‖S⁻¹ * ΔS‖ < 1) (H_K ΔH : Matrix m m ℂ) :
    ‖(S + ΔS)⁻¹ * (H_K + ΔH) - S⁻¹ * H_K‖ ≤
      (‖S⁻¹‖ / (1 - ‖S⁻¹ * ΔS‖)) * (‖ΔH‖ + ‖ΔS‖ * ‖S⁻¹ * H_K‖) := by
  obtain ⟨hunit_add, hinv_le⟩ := isUnit_add_and_l2_opNorm_inv_le_of_mul_lt_one hS hΔ
  have hdetS : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS
  have hdet_add : IsUnit (S + ΔS).det := (S + ΔS).isUnit_iff_isUnit_det.mp hunit_add
  have halg : (S + ΔS)⁻¹ * (H_K + ΔH) - S⁻¹ * H_K =
      (S + ΔS)⁻¹ * (ΔH - ΔS * (S⁻¹ * H_K)) := by
    have hmul : (S + ΔS) * ((S + ΔS)⁻¹ * (H_K + ΔH) - S⁻¹ * H_K) = ΔH - ΔS * (S⁻¹ * H_K) := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, mul_nonsing_inv (S + ΔS) hdet_add, Matrix.one_mul,
        Matrix.add_mul, ← Matrix.mul_assoc S, mul_nonsing_inv S hdetS, Matrix.one_mul]; abel
    rw [← hmul, ← Matrix.mul_assoc, nonsing_inv_mul (S + ΔS) hdet_add, Matrix.one_mul]
  rw [halg]
  refine (norm_mul_le _ _).trans (mul_le_mul hinv_le ?_ (norm_nonneg _)
    (div_nonneg (norm_nonneg _) (sub_pos.mpr hΔ).le))
  linarith [norm_sub_le ΔH (ΔS * (S⁻¹ * H_K)), norm_mul_le ΔS (S⁻¹ * H_K)]

/-- **Persistence of positive definiteness under preconditioned Hermitian perturbations**: if `S`
is positive definite, `ΔS` is Hermitian, and `‖S⁻¹ * ΔS‖ < 1`, then `S + ΔS` is positive
definite. -/
theorem PosDef.posDef_add_of_isHermitian_of_l2_opNorm_inv_mul_lt_one {S ΔS : Matrix m m ℂ}
    (hS : S.PosDef) (hΔS : ΔS.IsHermitian) (hΔ : ‖S⁻¹ * ΔS‖ < 1) :
    (S + ΔS).PosDef := by
  set L := CFC.sqrt S; set B := L⁻¹ * ΔS * L⁻¹
  have hunitL : IsUnit L := hS.isStrictlyPositive.isUnit_cfcSqrt S
  have hdetL : IsUnit L.det := L.isUnit_iff_isUnit_det.mp hunitL
  have hL_herm : L.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  have hB : B.IsHermitian := PosDef.isHermitian_inv_cfcSqrt_mul_mul hS hΔS
  have hcong : S + ΔS = star L * (1 + B) * L := by
    rw [Matrix.star_eq_conjTranspose, hL_herm.eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]; congr 1
    calc
      ΔS = (L * L⁻¹) * ΔS * (L⁻¹ * L) := by
        rw [mul_nonsing_inv L hdetL, nonsing_inv_mul L hdetL, Matrix.one_mul, Matrix.mul_one]
      _ = L * B * L := by simp only [B, Matrix.mul_assoc]
  rw [hcong, Matrix.IsUnit.posDef_star_left_conjugate_iff hunitL]
  let U : unitary (Matrix m m ℂ) := hB.eigenvectorUnitary
  have h1B_eq : (1 : Matrix m m ℂ) + B = star (star U : Matrix m m ℂ) *
      diagonal (fun i ↦ ((1 + hB.eigenvalues i : ℝ) : ℂ)) * (star U : Matrix m m ℂ) := by
    rw [star_star]
    have hone : (1 : Matrix m m ℂ) =
        (U : Matrix m m ℂ) * diagonal (fun _ ↦ (1 : ℂ)) * (star U : Matrix m m ℂ) := by
      rw [diagonal_one, Matrix.mul_one]; exact (Unitary.coe_mul_star_self U).symm
    have hd_add : (diagonal fun _ : m ↦ (1 : ℂ)) + diagonal (fun i ↦ (hB.eigenvalues i : ℂ)) =
        diagonal (fun i ↦ ((1 + hB.eigenvalues i : ℝ) : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hB_spec : B = (U : Matrix m m ℂ) * diagonal (fun i ↦ (hB.eigenvalues i : ℂ)) *
        (star U : Matrix m m ℂ) := hB.spectral_theorem
    conv_lhs => rw [hone, hB_spec]
    rw [← Matrix.add_mul, ← Matrix.mul_add, hd_add]
  have hU_unit : IsUnit (star (U : Matrix m m ℂ)) := by
    rw [← Unitary.coe_star]; exact Unitary.isUnit_coe
  rw [h1B_eq, Matrix.IsUnit.posDef_star_left_conjugate_iff hU_unit]
  refine PosDef.diagonal fun i ↦ ?_
  let u : EuclideanSpace ℂ m := hB.eigenvectorBasis i
  have hu_norm : ‖u‖ = 1 := hB.eigenvectorBasis.norm_eq_one i
  let w : EuclideanSpace ℂ m := L⁻¹.toEuclideanLin u
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have hu0 : u = 0 := by
      apply WithLp.ofLp_injective 2
      have h1 : L *ᵥ w.ofLp = 0 := by rw [hw0]; simp
      have h2 : L *ᵥ w.ofLp = u.ofLp := by
        change L *ᵥ (L⁻¹ *ᵥ u.ofLp) = u.ofLp
        rw [mulVec_mulVec, mul_nonsing_inv L hdetL, one_mulVec]
      simpa [h2] using h1
    rw [hu0, norm_zero] at hu_norm; norm_num at hu_norm
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have heig_w : (S⁻¹ * ΔS).toEuclideanLin w = (hB.eigenvalues i : ℂ) • w := by
    apply WithLp.ofLp_injective 2
    have hBu : B *ᵥ u.ofLp = (hB.eigenvalues i : ℂ) • u.ofLp := by
      simpa [u, RCLike.real_smul_eq_coe_smul] using hB.mulVec_eigenvectorBasis i
    change (S⁻¹ * ΔS) *ᵥ (L⁻¹ *ᵥ u.ofLp) = (hB.eigenvalues i : ℂ) • (L⁻¹ *ᵥ u.ofLp)
    have hmul : (S⁻¹ * ΔS) * L⁻¹ = L⁻¹ * B := by
      rw [← posDef_inv_cfcSqrt_mul_self hS]; simp only [L, B, Matrix.mul_assoc]
    rw [mulVec_mulVec, hmul, ← mulVec_mulVec, hBu, mulVec_smul]
  have hbound : |hB.eigenvalues i| * ‖w‖ ≤ ‖S⁻¹ * ΔS‖ * ‖w‖ := calc
    |hB.eigenvalues i| * ‖w‖ = ‖(hB.eigenvalues i : ℂ) • w‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    _ = ‖toEuclideanCLM (𝕜 := ℂ) (S⁻¹ * ΔS) w‖ := by rw [← heig_w, ← toEuclideanCLM_apply]
    _ ≤ ‖S⁻¹ * ΔS‖ * ‖w‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [l2_opNorm_toEuclideanCLM])
  have habs_lt : |hB.eigenvalues i| < 1 :=
    lt_of_le_of_lt ((mul_le_mul_iff_left₀ hw_pos).mp hbound) hΔ
  have hpos_real : 0 < 1 + hB.eigenvalues i := by linarith [(abs_lt.mp habs_lt).1]
  exact_mod_cast hpos_real

/-- **Propagator operator-norm perturbation bound**: if `S` is positive definite, `H_K`, `ΔS`, and
`ΔH` are Hermitian, `‖S⁻¹ * ΔS‖ < 1`, and `0 ≤ t`, then for `G = S⁻¹ * H_K` and
`G_hat = (S + ΔS)⁻¹ * (H_K + ΔH)`,
`‖exp ((-i t) • G_hat) - exp ((-i t) • G)‖ ≤
  t * √(S.l2CondNumber * (S + ΔS).l2CondNumber) * ‖G_hat - G‖`. -/
theorem PosDef.l2_opNorm_pencilExp_sub_le {S H_K ΔS ΔH : Matrix m m ℂ}
    (hS : S.PosDef) (hHK : H_K.IsHermitian) (hΔS : ΔS.IsHermitian) (hΔH : ΔH.IsHermitian)
    (hΔ : ‖S⁻¹ * ΔS‖ < 1) {t : ℝ} (ht : 0 ≤ t) :
    let G := S⁻¹ * H_K
    let G_hat := (S + ΔS)⁻¹ * (H_K + ΔH)
    ‖NormedSpace.exp ((-Complex.I * t) • G_hat) -
        NormedSpace.exp ((-Complex.I * t) • G)‖ ≤
      t * Real.sqrt (S.l2CondNumber * (S + ΔS).l2CondNumber) * ‖G_hat - G‖ := by
  intro G G_hat
  let : NormedAlgebra ℝ (Matrix m m ℂ) := Matrix.l2OpNormedAlgebraReal
  have hS_hat : (S + ΔS).PosDef :=
    PosDef.posDef_add_of_isHermitian_of_l2_opNorm_inv_mul_lt_one hS hΔS hΔ
  set X : Matrix m m ℂ := (-Complex.I * (t : ℂ)) • G
  set Y : Matrix m m ℂ := (-Complex.I * (t : ℂ)) • G_hat
  have hd := TauCeti.exp_add_sub_exp_eq_integral X (Y - X)
  rw [add_sub_cancel] at hd; rw [hd]
  set C := t * Real.sqrt (S.l2CondNumber * (S + ΔS).l2CondNumber) * ‖G_hat - G‖
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun s _ ↦ ?_).trans_eq
    (by simp)
  have hsY : ((1 - s : ℝ) • Y) = (-Complex.I * (((1 - s) * t : ℝ) : ℂ)) • G_hat := by
    ext i j; simp only [Y, Matrix.smul_apply, Complex.real_smul]; push_cast; ring
  have hsX : (s • X) = (-Complex.I * ((s * t : ℝ) : ℂ)) • G := by
    ext i j; simp only [X, Matrix.smul_apply, Complex.real_smul]; push_cast; ring
  have hnorm_YX : ‖Y - X‖ = t * ‖G_hat - G‖ := by
    rw [show Y - X = (-Complex.I * (t : ℂ)) • (G_hat - G) by simp only [X, Y, smul_sub],
      norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg ht]
  have hbY : ‖NormedSpace.exp ((1 - s) • Y)‖ ≤ Real.sqrt (S + ΔS).l2CondNumber :=
    hsY ▸ PosDef.l2_opNorm_exp_neg_I_smul_inv_mul_le hS_hat (hHK.add hΔH) ((1 - s) * t)
  have hbX : ‖NormedSpace.exp (s • X)‖ ≤ Real.sqrt S.l2CondNumber :=
    hsX ▸ PosDef.l2_opNorm_exp_neg_I_smul_inv_mul_le hS hHK (s * t)
  calc
    ‖NormedSpace.exp ((1 - s) • Y) * (Y - X) * NormedSpace.exp (s • X)‖
        ≤ (‖NormedSpace.exp ((1 - s) • Y)‖ * ‖Y - X‖) * ‖NormedSpace.exp (s • X)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (Real.sqrt (S + ΔS).l2CondNumber * (t * ‖G_hat - G‖)) * Real.sqrt S.l2CondNumber := by
          rw [← hnorm_YX]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hbY (norm_nonneg _)) hbX
            (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    _ = t * (Real.sqrt S.l2CondNumber * Real.sqrt (S + ΔS).l2CondNumber) * ‖G_hat - G‖ := by ring
    _ = C := by rw [← Real.sqrt_mul (l2CondNumber_nonneg S)]

/-- **Propagated coefficient perturbation bound (exponential form)**: for positive-definite `S`,
Hermitian `H_K`, `ΔS`, `ΔH`, preconditioned perturbation `‖S⁻¹ * ΔS‖ < 1`, time `0 ≤ t`, and
initial vector `c₀`, the propagated vectors under `G = S⁻¹ * H_K` and
`G_hat = (S + ΔS)⁻¹ * (H_K + ΔH)` differ by at most
`t * √(S.l2CondNumber * (S + ΔS).l2CondNumber) * ‖G_hat - G‖ * ‖c₀‖`. -/
theorem PosDef.norm_pencilExp_sub_le {S H_K ΔS ΔH : Matrix m m ℂ}
    (hS : S.PosDef) (hHK : H_K.IsHermitian) (hΔS : ΔS.IsHermitian) (hΔH : ΔH.IsHermitian)
    (hΔ : ‖S⁻¹ * ΔS‖ < 1) {t : ℝ} (ht : 0 ≤ t) (c₀ : EuclideanSpace ℂ m) :
    let G := S⁻¹ * H_K
    let G_hat := (S + ΔS)⁻¹ * (H_K + ΔH)
    ‖(NormedSpace.exp ((-Complex.I * t) • G_hat)).toEuclideanLin c₀ -
        (NormedSpace.exp ((-Complex.I * t) • G)).toEuclideanLin c₀‖ ≤
      t * Real.sqrt (S.l2CondNumber * (S + ΔS).l2CondNumber) * ‖G_hat - G‖ * ‖c₀‖ := by
  intro G G_hat
  have hop := PosDef.l2_opNorm_pencilExp_sub_le hS hHK hΔS hΔH hΔ ht; dsimp only at hop
  rw [← toEuclideanCLM_apply, ← toEuclideanCLM_apply, ← sub_apply, ← map_sub]
  exact (ContinuousLinearMap.le_opNorm _ c₀).trans <| by
    rw [l2_opNorm_toEuclideanCLM]
    exact mul_le_mul_of_nonneg_right hop (norm_nonneg c₀)

/-- **Propagated coefficient perturbation bound (ODE form)**: if `c` and `c_hat` solve
`i c'(s) = (S⁻¹ * H_K) c(s)` and `i c_hat'(s) = ((S + ΔS)⁻¹ * (H_K + ΔH)) c_hat(s)` on `ℝ`
from a common initial value `c 0 = c_hat 0`, then for `0 ≤ t`,
`‖c_hat t - c t‖ ≤ t * √(S.l2CondNumber * (S + ΔS).l2CondNumber) *
  ‖(S + ΔS)⁻¹ * (H_K + ΔH) - S⁻¹ * H_K‖ * ‖c 0‖`. -/
theorem PosDef.norm_pencilODE_sub_le {S H_K ΔS ΔH : Matrix m m ℂ}
    (hS : S.PosDef) (hHK : H_K.IsHermitian) (hΔS : ΔS.IsHermitian) (hΔH : ΔH.IsHermitian)
    (hΔ : ‖S⁻¹ * ΔS‖ < 1) {t : ℝ} (ht : 0 ≤ t) {c c_hat : ℝ → EuclideanSpace ℂ m}
    (hc0 : c 0 = c_hat 0)
    (hc : ∀ s : ℝ, ∃ dc, HasDerivAt c dc s ∧ Complex.I • dc = (S⁻¹ * H_K).toEuclideanLin (c s))
    (hc_hat : ∀ s : ℝ, ∃ dc_hat, HasDerivAt c_hat dc_hat s ∧
      Complex.I • dc_hat = ((S + ΔS)⁻¹ * (H_K + ΔH)).toEuclideanLin (c_hat s)) :
    ‖c_hat t - c t‖ ≤ t * Real.sqrt (S.l2CondNumber * (S + ΔS).l2CondNumber) *
      ‖(S + ΔS)⁻¹ * (H_K + ΔH) - S⁻¹ * H_K‖ * ‖c 0‖ := by
  rw [eq_exp_neg_I_smul_toEuclideanLin_of_hasDerivAt (S⁻¹ * H_K) hc t,
    eq_exp_neg_I_smul_toEuclideanLin_of_hasDerivAt ((S + ΔS)⁻¹ * (H_K + ΔH)) hc_hat t, ← hc0]
  exact PosDef.norm_pencilExp_sub_le hS hHK hΔS hΔH hΔ ht (c 0)

end SampledPerturbation

section SampledPerturbationSharpness

private lemma exp_complex_smul_one_fin_two (z : ℂ) :
    NormedSpace.exp (z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      Complex.exp z • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h1 : z • (1 : Matrix (Fin 2) (Fin 2) ℂ) = diagonal (fun _ : Fin 2 ↦ z) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have h2 : NormedSpace.exp (fun _ : Fin 2 ↦ z) = fun _ : Fin 2 ↦ Complex.exp z := by
    ext i; rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  rw [h1, Matrix.exp_diagonal, h2]; ext i j; by_cases hij : i = j <;> simp [hij]

/-- **Sharpness of the `ΔH.IsHermitian` hypothesis on `ℂ²`**: with `S = 1`, `H_K = 0`, `ΔS = 0`,
and skew-Hermitian `ΔH = i • 1`, the linear-in-`t` pencil perturbation bound fails strictly for
every `t > 0`. -/
theorem exists_nonHermitian_deltaH_violates_pencilFlow_bound :
    ∃ (S H_K ΔS ΔH : Matrix (Fin 2) (Fin 2) ℂ) (c₀ : EuclideanSpace ℂ (Fin 2)),
      S.PosDef ∧ H_K.IsHermitian ∧ ΔS = 0 ∧ ¬ ΔH.IsHermitian ∧ ‖S⁻¹ * ΔS‖ < 1 ∧
        ∀ t : ℝ, 0 < t →
          let G := S⁻¹ * H_K
          let G_hat := (S + ΔS)⁻¹ * (H_K + ΔH)
          t * Real.sqrt (S.l2CondNumber * (S + ΔS).l2CondNumber) * ‖G_hat - G‖ * ‖c₀‖ <
            ‖(NormedSpace.exp ((-Complex.I * t) • G_hat)).toEuclideanLin c₀ -
              (NormedSpace.exp ((-Complex.I * t) • G)).toEuclideanLin c₀‖ := by
  let S : Matrix (Fin 2) (Fin 2) ℂ := 1; let H_K : Matrix (Fin 2) (Fin 2) ℂ := 0
  let ΔS : Matrix (Fin 2) (Fin 2) ℂ := 0; let ΔH : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • 1
  let c₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  have hone_norm : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]; simp
  have hc0_norm : ‖c₀‖ = 1 := by simp [c₀]
  have hΔH_not_herm : ¬ ΔH.IsHermitian := fun h ↦ by
    have him := congr_arg Complex.im (congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h.eq)
    simp [ΔH] at him; norm_num at him
  refine ⟨S, H_K, ΔS, ΔH, c₀, PosDef.one, isHermitian_zero, rfl, hΔH_not_herm, by simp [ΔS], ?_⟩
  intro t ht; dsimp only
  have hG : S⁻¹ * H_K = 0 := by simp [S, H_K]
  have hG_hat : (S + ΔS)⁻¹ * (H_K + ΔH) = Complex.I • 1 := by simp [S, H_K, ΔS, ΔH]
  have hcond : S.l2CondNumber * (S + ΔS).l2CondNumber = 1 := by simp [S, ΔS]
  rw [hG, hG_hat, hcond, Real.sqrt_one, mul_one, sub_zero, norm_smul, Complex.norm_I, one_mul,
    hone_norm, mul_one, hc0_norm, mul_one]
  have hsmul : (-Complex.I * (t : ℂ)) • (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [smul_smul]; congr 1; simp [mul_assoc, mul_comm Complex.I (t : ℂ)]
  rw [hsmul, exp_complex_smul_one_fin_two, smul_zero, NormedSpace.exp_zero]
  have hvec : ((Complex.exp (t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin c₀ -
      (1 : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin c₀) = (Complex.exp (t : ℂ) - 1) • c₀ := by
    simp [sub_smul]
  have h1_lt : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
  rw [hvec, (Complex.ofReal_exp t).symm, norm_smul, hc0_norm, mul_one, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr h1_lt).le]
  linarith [Real.add_one_lt_exp ht.ne']

/-- **Sharpness of the `ΔS.IsHermitian` hypothesis on `ℂ²`**: even when `S = 1`, `H_K` is
Hermitian, `ΔH = 0`, and `‖S⁻¹ * ΔS‖ < 1`, a non-Hermitian overlap perturbation `ΔS` can cause
exponential trajectory growth violating the linear-in-`t` pencil perturbation bound. -/
theorem exists_nonHermitian_deltaS_violates_pencilFlow_bound :
    ∃ (S H_K ΔS ΔH : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) (c₀ : EuclideanSpace ℂ (Fin 2)),
      0 < t ∧ S.PosDef ∧ H_K.IsHermitian ∧ ¬ ΔS.IsHermitian ∧ ΔH = 0 ∧ ‖S⁻¹ * ΔS‖ < 1 ∧
        let G := S⁻¹ * H_K; let G_hat := (S + ΔS)⁻¹ * (H_K + ΔH)
        t * Real.sqrt (S.l2CondNumber * (S + ΔS).l2CondNumber) * ‖G_hat - G‖ * ‖c₀‖ <
          ‖(NormedSpace.exp ((-Complex.I * t) • G_hat)).toEuclideanLin c₀ -
            (NormedSpace.exp ((-Complex.I * t) • G)).toEuclideanLin c₀‖ := by
  let S : Matrix (Fin 2) (Fin 2) ℂ := 1; let H_K : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • 1
  let ΔS : Matrix (Fin 2) (Fin 2) ℂ := (-Complex.I / 2) • 1
  let ΔH : Matrix (Fin 2) (Fin 2) ℂ := 0; let t : ℝ := 3
  let c₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  have hone_norm : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]; simp
  have hc0_norm : ‖c₀‖ = 1 := by simp [c₀]
  have hHK_herm : H_K.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [H_K]
  have hΔS_not_herm : ¬ ΔS.IsHermitian := fun h ↦ by
    have him := congr_arg Complex.im (congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h.eq)
    simp [ΔS] at him; norm_num at him
  have hΔ_lt : ‖S⁻¹ * ΔS‖ < 1 := by
    simp only [S, ΔS, inv_one, Matrix.one_mul, norm_smul, hone_norm, mul_one, norm_div,
      norm_neg, Complex.norm_I, Complex.norm_ofNat]; norm_num
  refine ⟨S, H_K, ΔS, ΔH, t, c₀, by norm_num, PosDef.one, hHK_herm, hΔS_not_herm, rfl, hΔ_lt, ?_⟩
  dsimp only; let α : ℂ := 1 - Complex.I / 2; let β : ℂ := 4 / 5 + 2 / 5 * Complex.I
  have hα_ne : α ≠ 0 := fun h0 ↦ by have him := congr_arg Complex.im h0; norm_num [α] at him
  have hShat_eq : S + ΔS = α • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, ΔS, α] <;> ring
  have hShat_cond : (S + ΔS).l2CondNumber = 1 := by
    rw [hShat_eq, l2CondNumber_smul_of_ne_zero 1 hα_ne, l2CondNumber_one]
  have hαβ : α * β = 1 := by apply Complex.ext <;> simp [α, β] <;> norm_num
  have hShat_inv : (S + ΔS)⁻¹ = β • 1 := hShat_eq ▸ Matrix.inv_eq_right_inv
    (by rw [smul_mul_smul_comm, hαβ, one_smul, Matrix.mul_one])
  have hG : S⁻¹ * H_K = (2 : ℂ) • 1 := by simp [S, H_K]
  have hG_hat : (S + ΔS)⁻¹ * (H_K + ΔH) = (2 * β) • 1 := by
    rw [hShat_inv, show H_K + ΔH = (2 : ℂ) • 1 by simp [H_K, ΔH], smul_mul_smul_comm,
      Matrix.mul_one, mul_comm β 2]
  have hdiff_norm : ‖(2 * β) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (2 : ℂ) • 1‖ < 1 := by
    rw [← sub_smul, norm_smul, hone_norm, mul_one,
      show 2 * β - 2 = -2 / 5 + 4 / 5 * Complex.I by apply Complex.ext <;> simp [β] <;> norm_num,
      Complex.norm_def, show Complex.normSq (-2 / 5 + 4 / 5 * Complex.I) = 4 / 5 by
        rw [Complex.normSq_apply]; norm_num]
    simpa using Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (4 / 5 : ℝ) < 1)
  have hrhs_lt : t * Real.sqrt (S.l2CondNumber * (S + ΔS).l2CondNumber) *
      ‖(S + ΔS)⁻¹ * (H_K + ΔH) - S⁻¹ * H_K‖ * ‖c₀‖ < 3 := by
    rw [show S.l2CondNumber = 1 by simp [S], hShat_cond, mul_one, Real.sqrt_one, mul_one,
      hc0_norm, mul_one, hG, hG_hat]; have : t = 3 := rfl; linarith
  have hlhs_gt : 3 <
      ‖(NormedSpace.exp ((-Complex.I * t) • ((S + ΔS)⁻¹ * (H_K + ΔH)))).toEuclideanLin c₀ -
        (NormedSpace.exp ((-Complex.I * t) • (S⁻¹ * H_K))).toEuclideanLin c₀‖ := by
    rw [hG, hG_hat]
    set z₁ : ℂ := (-Complex.I * (t : ℂ)) * (2 * β); set z₂ : ℂ := (-Complex.I * (t : ℂ)) * 2
    rw [smul_smul, smul_smul, exp_complex_smul_one_fin_two z₁, exp_complex_smul_one_fin_two z₂,
      show (Complex.exp z₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin c₀ -
        (Complex.exp z₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin c₀ =
        (Complex.exp z₁ - Complex.exp z₂) • c₀ by simp [sub_smul], norm_smul, hc0_norm, mul_one]
    have hrev := norm_sub_norm_le (Complex.exp z₁) (Complex.exp z₂)
    rw [Complex.norm_exp, show z₁.re = 12 / 5 by simp [z₁, t, β]; norm_num, Complex.norm_exp,
      show z₂.re = 0 by simp [z₂, t], Real.exp_zero] at hrev
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 12 / 5) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
  exact hrhs_lt.trans hlhs_gt

end SampledPerturbationSharpness

/-! ### 3. Spectral Eigenvalue Flooring of Ill-Conditioned Overlap Matrices -/

section SpectralFlooring

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The spectrally floored matrix `hermitianFloor A τ = cfc (fun x ↦ max x τ) A`, clamping every
real eigenvalue of a Hermitian matrix `A` below at `τ` via the continuous functional calculus. -/
noncomputable def hermitianFloor (A : Matrix m m ℂ) (τ : ℝ) : Matrix m m ℂ :=
  cfc (fun x : ℝ ↦ max x τ) A

/-- Definitional expansion of `PaperLib.Matrix.hermitianFloor` via `cfc`. -/
theorem hermitianFloor_def (A : Matrix m m ℂ) (τ : ℝ) :
    hermitianFloor A τ = cfc (fun x : ℝ ↦ max x τ) A := by rfl

/-- Spectral flooring of a real diagonal complex matrix applies `x ↦ max x τ` entrywise along the
diagonal. -/
theorem hermitianFloor_diagonal (d : m → ℝ) (τ : ℝ) :
    hermitianFloor (diagonal fun i ↦ (d i : ℂ)) τ =
      diagonal fun i ↦ ((max (d i) τ : ℝ) : ℂ) := by
  set D : Matrix m m ℂ := diagonal fun i ↦ (d i : ℂ)
  have hD : D.IsHermitian := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij, Ne.symm hij]
  have happly : ∀ (M : Matrix m m ℂ) (j k : m),
      (M.toEuclideanLin (EuclideanSpace.single k 1)).ofLp j = M j k := fun M j k ↦ by
    change (M *ᵥ (EuclideanSpace.single k (1 : ℂ)).ofLp) j = M j k
    simp [EuclideanSpace.single, PiLp.ofLp_single, mulVec_single]
  have hD_eig : ∀ k : m,
      D.toEuclideanLin (EuclideanSpace.single k 1) = (d k : ℂ) • EuclideanSpace.single k 1 :=
    fun k ↦ WithLp.ofLp_injective 2 <| funext fun j ↦ by
      rw [happly, WithLp.ofLp_smul, Pi.smul_apply, EuclideanSpace.single, PiLp.ofLp_single]
      by_cases hjk : j = k <;> simp [D, hjk]
  ext j k; rw [hermitianFloor_def]
  refine (happly _ j k).symm.trans (Eq.trans ?_ (happly _ j k))
  rw [hD.toEuclideanLin_cfc_apply_of_apply_eq_smul (fun x : ℝ ↦ max x τ) (hD_eig k),
    happly, WithLp.ofLp_smul, Pi.smul_apply, EuclideanSpace.single, PiLp.ofLp_single]
  by_cases hjk : j = k <;> simp [hjk]

@[simp, grind =]
theorem hermitianFloor_zero (τ : ℝ) :
    hermitianFloor (0 : Matrix m m ℂ) τ = ((max 0 τ : ℝ) : ℂ) • 1 := by
  have h0 : (0 : Matrix m m ℂ) = diagonal fun _ ↦ ((0 : ℝ) : ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [h0, hermitianFloor_diagonal]; ext i j; by_cases hij : i = j <;> simp [hij]

@[simp, grind =]
theorem hermitianFloor_one (τ : ℝ) :
    hermitianFloor (1 : Matrix m m ℂ) τ = ((max 1 τ : ℝ) : ℂ) • 1 := by
  have h1 : (1 : Matrix m m ℂ) = diagonal fun _ ↦ ((1 : ℝ) : ℂ) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [h1, hermitianFloor_diagonal]; ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

@[simp, grind =]
theorem conjTranspose_hermitianFloor (A : Matrix m m ℂ) (τ : ℝ) :
    (hermitianFloor A τ)ᴴ = hermitianFloor A τ := by
  rw [hermitianFloor_def, ← Matrix.star_eq_conjTranspose]
  exact IsSelfAdjoint.star_eq (cfc_predicate (fun x : ℝ ↦ max x τ) A)

/-- Spectral diagonalization of `hermitianFloor A τ` in the unitary eigenbasis of a Hermitian
matrix `A`. -/
theorem IsHermitian.hermitianFloor_eq_conjStarAlgAut {A : Matrix m m ℂ} (hA : A.IsHermitian)
    (τ : ℝ) :
    hermitianFloor A τ = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
      (diagonal (Complex.ofReal ∘ (fun x : ℝ ↦ max x τ) ∘ hA.eigenvalues)) := by
  rw [hermitianFloor_def, hA.cfc_eq]; rfl

/-- For a Hermitian matrix `A` and any threshold `τ : ℝ`, `hermitianFloor A τ` is Hermitian. -/
theorem IsHermitian.isHermitian_hermitianFloor {A : Matrix m m ℂ} (hA : A.IsHermitian)
    (τ : ℝ) : (hermitianFloor A τ).IsHermitian := by
  rw [IsHermitian.hermitianFloor_eq_conjStarAlgAut hA τ, Unitary.conjStarAlgAut_apply]
  have hdiag :
      (diagonal (Complex.ofReal ∘ (fun x : ℝ ↦ max x τ) ∘ hA.eigenvalues)).IsHermitian := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  simpa [Matrix.star_eq_conjTranspose] using
    isHermitian_conjTranspose_mul_mul (star (hA.eigenvectorUnitary : Matrix m m ℂ)) hdiag

/-- For a Hermitian matrix `A` and strictly positive floor `0 < τ`, `hermitianFloor A τ` is
positive definite. -/
theorem IsHermitian.posDef_hermitianFloor {A : Matrix m m ℂ} (hA : A.IsHermitian)
    {τ : ℝ} (hτ : 0 < τ) : (hermitianFloor A τ).PosDef := by
  let U : unitary (Matrix m m ℂ) := hA.eigenvectorUnitary
  rw [IsHermitian.hermitianFloor_eq_conjStarAlgAut hA τ, Unitary.conjStarAlgAut_apply]
  have hrew : (U : Matrix m m ℂ) *
      diagonal (Complex.ofReal ∘ (fun x : ℝ ↦ max x τ) ∘ hA.eigenvalues) *
      star (U : Matrix m m ℂ) = star (star (U : Matrix m m ℂ)) *
        diagonal (Complex.ofReal ∘ (fun x : ℝ ↦ max x τ) ∘ hA.eigenvalues) *
        star (U : Matrix m m ℂ) := by rw [star_star]
  have hU_unit : IsUnit (star (U : Matrix m m ℂ)) := by
    rw [← Unitary.coe_star]; exact Unitary.isUnit_coe
  rw [hrew, Matrix.IsUnit.posDef_star_left_conjugate_iff hU_unit]
  refine PosDef.diagonal fun i ↦ ?_; simp only [Function.comp_apply]
  exact_mod_cast lt_of_lt_of_le hτ (le_max_right (hA.eigenvalues i) τ)

/-- Loewner lower bound `hermitianFloor A τ ⪰ τ • 1` (`(hermitianFloor A τ - τ • 1).PosSemidef`)
for any Hermitian matrix `A` and `τ : ℝ`. -/
theorem IsHermitian.smul_one_le_hermitianFloor {A : Matrix m m ℂ} (hA : A.IsHermitian)
    (τ : ℝ) : (hermitianFloor A τ - (τ : ℂ) • 1).PosSemidef := by
  let U : unitary (Matrix m m ℂ) := hA.eigenvectorUnitary
  have hone : ((τ : ℂ) • (1 : Matrix m m ℂ)) =
      (U : Matrix m m ℂ) * diagonal (fun _ ↦ (τ : ℂ)) * star (U : Matrix m m ℂ) := by
    have hd : (diagonal fun _ : m ↦ (τ : ℂ)) = (τ : ℂ) • 1 := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hd, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Matrix.mul_one,
      ← Unitary.coe_star, Unitary.coe_mul_star_self U]
  have hd_sub : diagonal (Complex.ofReal ∘ (fun x : ℝ ↦ max x τ) ∘ hA.eigenvalues) -
      diagonal (fun _ ↦ (τ : ℂ)) =
      diagonal (fun i ↦ ((max (hA.eigenvalues i) τ - τ : ℝ) : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [IsHermitian.hermitianFloor_eq_conjStarAlgAut hA τ, Unitary.conjStarAlgAut_apply, hone,
    ← Matrix.sub_mul, ← Matrix.mul_sub, hd_sub]
  have hdiag : (diagonal fun i ↦ ((max (hA.eigenvalues i) τ - τ : ℝ) : ℂ)).PosSemidef :=
    PosSemidef.diagonal fun i ↦ by
      rw [Pi.zero_apply]; exact RCLike.nonneg_iff.mpr ⟨by simp, by simp⟩
  simpa [Matrix.star_eq_conjTranspose] using
    hdiag.conjTranspose_mul_mul_same (star (U : Matrix m m ℂ))

/-- Loewner dominance `hermitianFloor A τ ⪰ A` (`(hermitianFloor A τ - A).PosSemidef`) for any
Hermitian matrix `A` and `τ : ℝ`. -/
theorem IsHermitian.le_hermitianFloor {A : Matrix m m ℂ} (hA : A.IsHermitian) (τ : ℝ) :
    (hermitianFloor A τ - A).PosSemidef := by
  let U : unitary (Matrix m m ℂ) := hA.eigenvectorUnitary
  have hdiff : hermitianFloor A τ - A = (U : Matrix m m ℂ) *
      diagonal (fun i ↦ ((max (hA.eigenvalues i) τ - hA.eigenvalues i : ℝ) : ℂ)) *
      star (U : Matrix m m ℂ) := by
    have h1 := IsHermitian.hermitianFloor_eq_conjStarAlgAut hA τ
    rw [Unitary.conjStarAlgAut_apply] at h1
    have hd_sub : diagonal (Complex.ofReal ∘ (fun x : ℝ ↦ max x τ) ∘ hA.eigenvalues) -
        diagonal (Complex.ofReal ∘ hA.eigenvalues) =
        diagonal (fun i ↦ ((max (hA.eigenvalues i) τ - hA.eigenvalues i : ℝ) : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have h2 : A = (U : Matrix m m ℂ) * diagonal (Complex.ofReal ∘ hA.eigenvalues) *
        star (U : Matrix m m ℂ) := hA.spectral_theorem
    calc
      hermitianFloor A τ - A = _ - A := congr_arg (· - A) h1
      _ = _ - _ := congr_arg (_ - ·) h2
      _ = _ := by rw [← Matrix.sub_mul, ← Matrix.mul_sub, hd_sub]
  rw [hdiff]
  have hdiag :
      (diagonal fun i ↦ ((max (hA.eigenvalues i) τ - hA.eigenvalues i : ℝ) : ℂ)).PosSemidef :=
    PosSemidef.diagonal fun i ↦ by
      rw [Pi.zero_apply]; exact RCLike.nonneg_iff.mpr ⟨by simp, by simp⟩
  simpa [Matrix.star_eq_conjTranspose] using
    hdiag.conjTranspose_mul_mul_same (star (U : Matrix m m ℂ))

/-- Whenever a Hermitian matrix `A` already satisfies the Loewner bound `(A - τ • 1).PosSemidef`,
spectral flooring at `τ` acts as the identity: `hermitianFloor A τ = A`. -/
theorem IsHermitian.hermitianFloor_eq_self_of_posSemidef {A : Matrix m m ℂ}
    (hA : A.IsHermitian) {τ : ℝ} (hpsd : (A - (τ : ℂ) • 1).PosSemidef) :
    hermitianFloor A τ = A := by
  rw [IsHermitian.hermitianFloor_eq_conjStarAlgAut hA τ, Unitary.conjStarAlgAut_apply]
  conv_rhs => rw [hA.spectral_theorem]
  congr 2; ext i j; by_cases hij : i = j
  · subst hij; simp only [diagonal_apply_eq, Function.comp_apply]
    have hge : τ ≤ hA.eigenvalues i := by
      let v : EuclideanSpace ℂ m := hA.eigenvectorBasis i
      have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.norm_eq_one i
      have hAv : A *ᵥ v.ofLp = (hA.eigenvalues i : ℂ) • v.ofLp := by
        simpa [v, RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis i
      have hnonneg := (posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v.ofLp
      have hquad : star v.ofLp ⬝ᵥ (A - (τ : ℂ) • 1) *ᵥ v.ofLp =
          ((hA.eigenvalues i - τ : ℝ) : ℂ) := by
        rw [sub_mulVec, hAv, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
          dotProduct_smul]
        have hvv : star v.ofLp ⬝ᵥ v.ofLp = (1 : ℂ) := by
          have h1 : ⟪v, v⟫_ℂ = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hv_norm]; norm_num
          exact (dotProduct_comm _ _).trans
            ((EuclideanSpace.inner_eq_star_dotProduct v v).symm.trans h1)
        rw [hvv, smul_eq_mul, smul_eq_mul, mul_one, mul_one]; push_cast; ring
      rw [hquad] at hnonneg
      have h0 : (0 : ℝ) ≤ hA.eigenvalues i - τ := by exact_mod_cast hnonneg
      linarith
    rw [max_eq_left hge]; rfl
  · simp [hij]

/-- **Inverse-norm regularization of `PaperLib.Matrix.hermitianFloor`**: for Hermitian `A` and
`0 < τ`, the Euclidean spectral norm of `(hermitianFloor A τ)⁻¹` is bounded above by `τ⁻¹`. -/
theorem IsHermitian.l2_opNorm_inv_hermitianFloor_le {A : Matrix m m ℂ} (hA : A.IsHermitian)
    {τ : ℝ} (hτ : 0 < τ) : ‖(hermitianFloor A τ)⁻¹‖ ≤ τ⁻¹ := by
  let U : unitary (Matrix m m ℂ) := hA.eigenvectorUnitary
  let μ : m → ℝ := fun i ↦ max (hA.eigenvalues i) τ
  have hμ_ge : ∀ i, τ ≤ μ i := fun i ↦ le_max_right _ _
  have hμ_pos : ∀ i, 0 < μ i := fun i ↦ lt_of_lt_of_le hτ (hμ_ge i)
  have hfloor : hermitianFloor A τ =
      (U : Matrix m m ℂ) * diagonal (fun i ↦ (μ i : ℂ)) * star (U : Matrix m m ℂ) := by
    rw [IsHermitian.hermitianFloor_eq_conjStarAlgAut hA τ, Unitary.conjStarAlgAut_apply]; rfl
  have hinv : (hermitianFloor A τ)⁻¹ =
      (U : Matrix m m ℂ) * diagonal (fun i ↦ ((μ i : ℂ))⁻¹) * star (U : Matrix m m ℂ) :=
    Matrix.inv_eq_right_inv <| by
      have h1 : (fun i : m ↦ (μ i : ℂ) * (μ i : ℂ)⁻¹) = fun _ ↦ 1 := funext fun i ↦
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hμ_pos i).ne')
      rw [hfloor]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star (U : Matrix m m ℂ)), Unitary.coe_star_mul_self U,
        Matrix.one_mul, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal, h1, diagonal_one,
        Matrix.one_mul, ← Unitary.coe_star, Unitary.coe_mul_star_self U]
  rw [hinv, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (inv_pos.mpr hτ).le).mpr fun i ↦ ?_
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (hμ_pos i).le]; exact inv_anti₀ hτ (hμ_ge i)

/-- **Condition-number regularization of `PaperLib.Matrix.hermitianFloor`**: for Hermitian `A` and
`0 < τ`, `(hermitianFloor A τ).l2CondNumber ≤ τ⁻¹ * ‖hermitianFloor A τ‖`. -/
theorem IsHermitian.l2CondNumber_hermitianFloor_le {A : Matrix m m ℂ} (hA : A.IsHermitian)
    {τ : ℝ} (hτ : 0 < τ) : (hermitianFloor A τ).l2CondNumber ≤ τ⁻¹ * ‖hermitianFloor A τ‖ := by
  rw [l2CondNumber_def, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (IsHermitian.l2_opNorm_inv_hermitianFloor_le hA hτ) (norm_nonneg _)

/-- **Small-Frobenius / large-preconditioned-norm separation and floored recovery on `ℂ²`**: for
every `ε > 0`, there exist a positive-definite overlap matrix `S : Matrix (Fin 2) (Fin 2) ℂ`, a
Hermitian perturbation `ΔS : Matrix (Fin 2) (Fin 2) ℂ`, and a spectral floor `τ > 0` such that
`‖ΔS‖_F < ε * ‖S‖_F`, `1 < ‖S⁻¹ * ΔS‖`, and the spectrally floored matrices satisfy the Neumann
condition `‖(hermitianFloor S τ)⁻¹ * (hermitianFloor (S + ΔS) τ - hermitianFloor S τ)‖ < 1`. -/
theorem exists_small_frobenius_large_precond_and_floored_lt_one_fin_two {ε : ℝ} (hε : 0 < ε) :
    ∃ (S ΔS : Matrix (Fin 2) (Fin 2) ℂ) (τ : ℝ), 0 < τ ∧ S.PosDef ∧ ΔS.IsHermitian ∧
      Real.sqrt (∑ i, ∑ j, ‖ΔS i j‖ ^ 2) < ε * Real.sqrt (∑ i, ∑ j, ‖S i j‖ ^ 2) ∧
      1 < ‖S⁻¹ * ΔS‖ ∧
      ‖(hermitianFloor S τ)⁻¹ * (hermitianFloor (S + ΔS) τ - hermitianFloor S τ)‖ < 1 := by
  let δ : ℝ := min (ε / 4) (1 / 8); let τ : ℝ := 1 / 2
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le_eps : δ ≤ ε / 4 := min_le_left _ _; have hδ_le_eighth : δ ≤ 1 / 8 := min_le_right _ _
  let s_vec : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else δ
  let ds_vec : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 2 * δ
  let S : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i ↦ (s_vec i : ℂ)
  let ΔS : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i ↦ (ds_vec i : ℂ)
  have hS_posDef : S.PosDef := PosDef.diagonal fun i ↦ by
    fin_cases i
    · simp [s_vec]
    · change 0 < (δ : ℂ); exact_mod_cast hδ_pos
  have hfrob : Real.sqrt (∑ i, ∑ j, ‖ΔS i j‖ ^ 2) < ε * Real.sqrt (∑ i, ∑ j, ‖S i j‖ ^ 2) := by
    have hsum_S : 1 ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖S i j‖ ^ 2 := by
      have h00 : ‖S 0 0‖ ^ 2 = 1 := by simp [S, s_vec]
      simp only [Fin.sum_univ_two]; linarith [show 0 ≤ ‖S 0 1‖ ^ 2 + (‖S 1 0‖ ^ 2 + ‖S 1 1‖ ^ 2)
        by positivity]
    rw [show (∑ i : Fin 2, ∑ j : Fin 2, ‖ΔS i j‖ ^ 2) = (2 * δ) ^ 2 by
      simp [Fin.sum_univ_two, ΔS, ds_vec, abs_of_pos hδ_pos], Real.sqrt_sq (by positivity)]
    exact lt_of_lt_of_le (by linarith : 2 * δ < ε * 1)
      (mul_le_mul_of_nonneg_left (Real.sqrt_one ▸ Real.sqrt_le_sqrt hsum_S) hε.le)
  have hS_inv : S⁻¹ = diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else ((δ⁻¹ : ℝ) : ℂ)) :=
    Matrix.inv_eq_right_inv <| by
      rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i; fin_cases i
      · simp [s_vec]
      · change (δ : ℂ) * ((δ⁻¹ : ℝ) : ℂ) = 1; norm_cast; exact mul_inv_cancel₀ hδ_pos.ne'
  have hlarge : 1 < ‖S⁻¹ * ΔS‖ := by
    rw [show S⁻¹ * ΔS = diagonal (fun i : Fin 2 ↦ if i = 0 then (0 : ℂ) else 2) by
      rw [hS_inv, diagonal_mul_diagonal]; congr 1; ext i; fin_cases i
      · simp [ds_vec]
      · change (if (1 : Fin 2) = 0 then (1 : ℂ) else ((δ⁻¹ : ℝ) : ℂ)) * (ds_vec 1 : ℂ) = 2
        simp only [one_ne_zero, ↓reduceIte, ds_vec]; norm_cast; field_simp [hδ_pos.ne'],
      l2_opNorm_diagonal]
    linarith [show (2 : ℝ) ≤ ‖fun i : Fin 2 ↦ if i = 0 then (0 : ℂ) else 2‖ by
      simpa using norm_le_pi_norm (fun i : Fin 2 ↦ if i = 0 then (0 : ℂ) else 2) 1]
  have hfloored :
      ‖(hermitianFloor S τ)⁻¹ * (hermitianFloor (S + ΔS) τ - hermitianFloor S τ)‖ < 1 := by
    rw [show hermitianFloor (S + ΔS) τ = hermitianFloor S τ by
      rw [show S + ΔS = diagonal (fun i ↦ ((s_vec i + ds_vec i : ℝ) : ℂ)) by
        ext i j; fin_cases i <;> fin_cases j <;> simp [S, ΔS],
        hermitianFloor_diagonal, hermitianFloor_diagonal]; congr 1; ext i; fin_cases i
      · simp [s_vec, ds_vec, τ]
      · change ((max (s_vec 1 + ds_vec 1) τ : ℝ) : ℂ) = ((max (s_vec 1) τ : ℝ) : ℂ)
        simp only [s_vec, ds_vec, one_ne_zero, ↓reduceIte, τ]
        rw [max_eq_right (by linarith), max_eq_right (by linarith)],
      sub_self, Matrix.mul_zero, norm_zero]
    exact zero_lt_one
  exact ⟨S, ΔS, τ, by norm_num [τ], hS_posDef,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [ΔS], hfrob, hlarge, hfloored⟩

end SpectralFlooring

end PaperLib.Matrix
