/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.Analysis.PositiveTrace
public import TauCeti.Analysis.InnerProductSpace.Coercive

import PaperLib.Analysis.OperatorIdeal.FiniteRank

/-!
# Dominated Operator-Valued Kernels, Resolvent Antitonicity, and Spectral Variational Bounds

Reusable operator- and kernel-analytic primitives over `[RCLike 𝕜]` on complete Hilbert spaces:

1. **Positive-plus-scalar resolvents and Loewner antitonicity**: boundedly invertible resolvents
   `ContinuousLinearMap.resolventOp T hT hlam = (T + (lam : 𝕜) • 1)⁻¹` for `0 ≤ T` and `0 < lam`,
   second resolvent identity, Loewner antitonicity `S ≤ T → (T + λ 1)⁻¹ ≤ (S + λ 1)⁻¹`,
   monotonicity `S ∘L (S + λ 1)⁻¹ ≤ T ∘L (T + λ 1)⁻¹`, SOT continuity under pointwise convergence,
   and square-root conjugation and finite-range permanence.
2. **Operator-valued kernel dominance and Radon–Nikodym contraction factorization**: positive
   semidefiniteness and Loewner monotonicity of feature-conjugated kernels
   `K_R s t = (V s)† ∘L R ∘L V t`, unique positive-contraction factorization
   `RKHS.existsUnique_contraction_of_kernel_le` (`0 ≤ Q ≤ 1`, `K₁ s t = (V s)† ∘L Q ∘L V t`) for
   dominated kernels `K₁ ⪯ K₀` under a minimal feature map `V`, extended `[0, ∞]` RKHS gauge
   `RKHS.extNorm` with Aronszajn inclusion and antitonicity in the kernel order, and exact
   square-root range norm evaluation `RKHS.extNorm_featureEval_posSqrt`.
3. **Rayleigh quotient and leading-eigenvector variational principle**:
   `ContinuousLinearMap.topEigenvalue` for compact positive operators, Rayleigh upper bound
   `re ⟪x, T x⟫ ≤ topEigenvalue T · ‖x‖²`, unconditional attainment by a unit eigenvector in
   `range T` whenever `T ≠ 0`, and rank-one trace evaluation `re tr(B ∘L |w⟩⟨w|) = re ⟪w, B w⟫`.
4. **Non-vacuity and sharpness witnesses**: two-dimensional Euclidean kernel dominance factorization
   and strict extended-norm separation witnesses.

## Main declarations

* `ContinuousLinearMap.resolventEquiv`, `ContinuousLinearMap.resolventOp`,
  `ContinuousLinearMap.resolventOp_antitone`, `ContinuousLinearMap.comp_resolventOp_mono`,
  `ContinuousLinearMap.tendsto_resolventOp_of_tendsto_pointwise`.
* `ContinuousLinearMap.hasFiniteRange_posSqrt`, `ContinuousLinearMap.hasFiniteRange_conj`.
* `RKHS.posSemidef_of_featureMap`, `RKHS.posSemidef_featureConj`,
  `RKHS.featureConj_loewner_mono`, `RKHS.canonicalFeatureMap`,
  `RKHS.existsUnique_contraction_of_kernel_le`, `RKHS.extNorm`, `RKHS.extNorm_coe`,
  `RKHS.extNorm_antitone_of_kernel_le`, `RKHS.extNorm_featureEval_posSqrt`.
* `ContinuousLinearMap.topEigenvalue`, `ContinuousLinearMap.topEigenvalue_nonneg`,
  `ContinuousLinearMap.re_inner_le_topEigenvalue_mul_norm_sq`,
  `ContinuousLinearMap.exists_unit_eigenvector_topEigenvalue_of_ne_zero`,
  `ContinuousLinearMap.re_operatorTrace_comp_rankOne`.
* `RKHS.kernelDominance_finTwo_witness`, `RKHS.extNorm_sharpness_witness`.

## References

* James Tian, *Shorting Dynamics and Structured Kernel Regularization*, arXiv:2512.04874 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology InnerProductSpace
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix NNReal

/-! ### 1. Positive-plus-scalar resolvents, Loewner antitonicity, and finite-range conjugation -/

namespace ContinuousLinearMap

section Resolvent

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

omit [CompleteSpace H] in
private lemma coercive_add_smul_one {T : H →L[𝕜] H} (hT : 0 ≤ T) (lam : ℝ) :
    ∀ v : H, lam * ‖v‖ ≤ ‖(T + (lam : 𝕜) • (1 : H →L[𝕜] H)) v‖ :=
  mul_norm_le_norm_apply_of_coercive (T + (lam : 𝕜) • (1 : H →L[𝕜] H)) fun z ↦ by
    have hTz : 0 ≤ RCLike.re ⟪T z, z⟫_𝕜 := (nonneg_iff_isPositive.mp hT).re_inner_nonneg_left z
    rw [add_apply, smul_apply, one_apply_eq_self, inner_add_left, inner_smul_left,
      RCLike.conj_ofReal, map_add, RCLike.re_ofReal_mul, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow, RCLike.ofReal_re]
    linarith

omit [CompleteSpace H] in
private lemma one_comp_eq (f : H →L[𝕜] H) : (1 : H →L[𝕜] H) ∘L f = f := by
  ext v; simp

omit [CompleteSpace H] in
private lemma comp_one_eq (f : H →L[𝕜] H) : f ∘L (1 : H →L[𝕜] H) = f := by
  ext v; simp

/-- For a positive bounded operator `T : H →L[𝕜] H` and `0 < lam`, the shifted operator
`T + (lam : 𝕜) • 1` is a continuous linear equivalence `H ≃L[𝕜] H`. -/
@[expose] def resolventEquiv (T : H →L[𝕜] H) (hT : 0 ≤ T) {lam : ℝ} (hlam : 0 < lam) :
    H ≃L[𝕜] H :=
  ContinuousLinearEquiv.ofUnit <|
    (isUnit_of_coercive (T + (lam : 𝕜) • (1 : H →L[𝕜] H)) hlam fun z ↦ by
      have hTz : 0 ≤ RCLike.re ⟪T z, z⟫_𝕜 := (nonneg_iff_isPositive.mp hT).re_inner_nonneg_left z
      rw [add_apply, smul_apply, one_apply_eq_self, inner_add_left, inner_smul_left,
        RCLike.conj_ofReal, map_add, RCLike.re_ofReal_mul, inner_self_eq_norm_sq_to_K,
        ← RCLike.ofReal_pow, RCLike.ofReal_re]
      linarith).unit

/-- Definitional unfolding of `ContinuousLinearMap.resolventEquiv`. -/
theorem resolventEquiv_def (T : H →L[𝕜] H) (hT : 0 ≤ T) {lam : ℝ} (hlam : 0 < lam) :
    resolventEquiv T hT hlam =
      ContinuousLinearEquiv.ofUnit
        (isUnit_of_coercive (T + (lam : 𝕜) • (1 : H →L[𝕜] H)) hlam fun z ↦ by
          have hTz : 0 ≤ RCLike.re ⟪T z, z⟫_𝕜 :=
            (nonneg_iff_isPositive.mp hT).re_inner_nonneg_left z
          rw [add_apply, smul_apply, one_apply_eq_self, inner_add_left, inner_smul_left,
            RCLike.conj_ofReal, map_add, RCLike.re_ofReal_mul, inner_self_eq_norm_sq_to_K,
            ← RCLike.ofReal_pow, RCLike.ofReal_re]
          linarith).unit := rfl

/-- Forward application of `ContinuousLinearMap.resolventEquiv`. -/
@[simp, grind =]
theorem resolventEquiv_apply (T : H →L[𝕜] H) (hT : 0 ≤ T) {lam : ℝ} (hlam : 0 < lam) (v : H) :
    resolventEquiv T hT hlam v = T v + (lam : 𝕜) • v := by
  rfl

/-- The bounded inverse `(T + (lam : 𝕜) • 1)⁻¹` for a positive operator `T` and `0 < lam`. -/
@[expose] def resolventOp (T : H →L[𝕜] H) (hT : 0 ≤ T) {lam : ℝ} (hlam : 0 < lam) :
    H →L[𝕜] H :=
  (resolventEquiv T hT hlam).symm

/-- Definitional unfolding of `ContinuousLinearMap.resolventOp`. -/
theorem resolventOp_def (T : H →L[𝕜] H) (hT : 0 ≤ T) {lam : ℝ} (hlam : 0 < lam) :
    resolventOp T hT hlam = (resolventEquiv T hT hlam).symm := rfl

/-- Right inverse identity `(T + (lam : 𝕜) • 1) ∘L resolventOp T hT hlam = 1`. -/
theorem add_smul_comp_resolventOp (T : H →L[𝕜] H) (hT : 0 ≤ T) {lam : ℝ} (hlam : 0 < lam) :
    (T + (lam : 𝕜) • (1 : H →L[𝕜] H)) ∘L resolventOp T hT hlam = 1 := by
  ext v
  exact (resolventEquiv T hT hlam).apply_symm_apply v

/-- Left inverse identity `resolventOp T hT hlam ∘L (T + (lam : 𝕜) • 1) = 1`. -/
theorem resolventOp_comp_add_smul (T : H →L[𝕜] H) (hT : 0 ≤ T) {lam : ℝ} (hlam : 0 < lam) :
    resolventOp T hT hlam ∘L (T + (lam : 𝕜) • (1 : H →L[𝕜] H)) = 1 := by
  ext v
  exact (resolventEquiv T hT hlam).symm_apply_apply v

/-- Pointwise inverse identity
`T (resolventOp T hT hlam v) + (lam : 𝕜) • resolventOp T hT hlam v = v`. -/
@[simp]
theorem apply_add_smul_resolventOp (T : H →L[𝕜] H) (hT : 0 ≤ T) {lam : ℝ} (hlam : 0 < lam)
    (v : H) : T (resolventOp T hT hlam v) + (lam : 𝕜) • resolventOp T hT hlam v = v := by
  have h := congrArg (fun L : H →L[𝕜] H ↦ L v) (add_smul_comp_resolventOp T hT hlam)
  simpa using h

/-- Uniform operator-norm bound `‖resolventOp T hT hlam‖ ≤ lam⁻¹`. -/
theorem opNorm_resolventOp_le (T : H →L[𝕜] H) (hT : 0 ≤ T) {lam : ℝ} (hlam : 0 < lam) :
    ‖resolventOp T hT hlam‖ ≤ lam⁻¹ := by
  refine opNorm_le_bound _ (inv_nonneg.mpr hlam.le) fun v ↦ ?_
  have hco := coercive_add_smul_one hT lam (resolventOp T hT hlam v)
  have happ : (T + (lam : 𝕜) • (1 : H →L[𝕜] H)) (resolventOp T hT hlam v) = v := by
    simp
  rw [happ] at hco
  rw [inv_mul_eq_div, le_div_iff₀' hlam]
  exact hco

/-- Uniform pointwise norm bound `‖resolventOp T hT hlam v‖ ≤ lam⁻¹ * ‖v‖`. -/
theorem norm_resolventOp_apply_le (T : H →L[𝕜] H) (hT : 0 ≤ T) {lam : ℝ} (hlam : 0 < lam)
    (v : H) : ‖resolventOp T hT hlam v‖ ≤ lam⁻¹ * ‖v‖ :=
  (resolventOp T hT hlam).le_opNorm v |>.trans
    (mul_le_mul_of_nonneg_right (opNorm_resolventOp_le T hT hlam) (norm_nonneg v))

/-- The resolvent `resolventOp T hT hlam` is positive (`0 ≤ resolventOp T hT hlam`). -/
theorem resolventOp_nonneg (T : H →L[𝕜] H) (hT : 0 ≤ T) {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ resolventOp T hT hlam := by
  rw [nonneg_iff_isPositive, isPositive_def']
  set R := resolventOp T hT hlam
  set A := T + (lam : 𝕜) • (1 : H →L[𝕜] H)
  have hsymm : (R : H →ₗ[𝕜] H).IsSymmetric := fun x y ↦ by
    have hAsymm : (A : H →ₗ[𝕜] H).IsSymmetric := by
      have hTsa : IsSelfAdjoint T := (nonneg_iff_isPositive.mp hT).isSelfAdjoint
      have hAsa : IsSelfAdjoint A :=
        hTsa.add ((IsSelfAdjoint.of_nonneg (RCLike.ofReal_nonneg.mpr hlam.le)).smul
          (IsSelfAdjoint.one (H →L[𝕜] H)))
      exact isSelfAdjoint_iff_isSymmetric.mp hAsa
    have hx : A (R x) = x := by simp [A, R]
    have hy : A (R y) = y := by simp [A, R]
    calc ⟪R x, y⟫_𝕜 = ⟪R x, A (R y)⟫_𝕜 := by rw [hy]
      _ = ⟪A (R x), R y⟫_𝕜 := (hAsymm (R x) (R y)).symm
      _ = ⟪x, R y⟫_𝕜 := by rw [hx]
  refine ⟨isSelfAdjoint_iff_isSymmetric.mpr hsymm, fun x ↦ ?_⟩
  set y := R x
  have hRy : R (T y + (lam : 𝕜) • y) = y := (resolventEquiv T hT hlam).symm_apply_apply y
  have hy : x = T y + (lam : 𝕜) • y := (apply_add_smul_resolventOp T hT hlam x).symm
  change 0 ≤ RCLike.re ⟪R x, x⟫_𝕜
  rw [hy, hRy, inner_add_right, inner_smul_right, map_add,
    RCLike.re_ofReal_mul, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have h1 : 0 ≤ RCLike.re ⟪y, T y⟫_𝕜 := (nonneg_iff_isPositive.mp hT).re_inner_nonneg_right y
  have h2 : 0 ≤ lam * ‖y‖ ^ 2 := by positivity
  linarith

/-- **Second resolvent identity**:
`resolventOp S hS hlam - resolventOp T hT hlam =
  resolventOp T hT hlam ∘L (T - S) ∘L resolventOp S hS hlam`. -/
theorem resolventOp_sub_resolventOp {S T : H →L[𝕜] H} (hS : 0 ≤ S) (hT : 0 ≤ T)
    {lam : ℝ} (hlam : 0 < lam) :
    resolventOp S hS hlam - resolventOp T hT hlam =
      resolventOp T hT hlam ∘L (T - S) ∘L resolventOp S hS hlam := by
  set RS := resolventOp S hS hlam
  set RT := resolventOp T hT hlam
  set AS := S + (lam : 𝕜) • (1 : H →L[𝕜] H)
  set AT := T + (lam : 𝕜) • (1 : H →L[𝕜] H)
  have hdiff : AT - AS = T - S := by ext v; simp [AS, AT]
  calc RS - RT
      = 1 ∘L RS - RT ∘L 1 := by
          rw [one_comp_eq, comp_one_eq]
    _ = (RT ∘L AT) ∘L RS - RT ∘L (AS ∘L RS) := by
        rw [resolventOp_comp_add_smul T hT hlam, add_smul_comp_resolventOp S hS hlam]
    _ = RT ∘L (AT - AS) ∘L RS := by
        simp only [comp_sub, sub_comp, comp_assoc]
    _ = RT ∘L (T - S) ∘L RS := by rw [hdiff]

/-- Symmetric form of the second resolvent identity:
`resolventOp S hS hlam - resolventOp T hT hlam =
  resolventOp S hS hlam ∘L (T - S) ∘L resolventOp T hT hlam`. -/
theorem resolventOp_sub_resolventOp' {S T : H →L[𝕜] H} (hS : 0 ≤ S) (hT : 0 ≤ T)
    {lam : ℝ} (hlam : 0 < lam) :
    resolventOp S hS hlam - resolventOp T hT hlam =
      resolventOp S hS hlam ∘L (T - S) ∘L resolventOp T hT hlam := by
  have h := resolventOp_sub_resolventOp hT hS hlam
  rw [← neg_sub (resolventOp S hS hlam), ← neg_sub T S, neg_comp, comp_neg, neg_inj] at h
  exact h

private lemma inv_le_one_of_one_le {C : H →L[𝕜] H} (hC : 1 ≤ C) (Cinv : H →L[𝕜] H)
    (hR : C ∘L Cinv = 1) (hCsa : IsSelfAdjoint Cinv) :
    Cinv ≤ 1 := by
  rw [le_def, isPositive_def']
  refine ⟨(IsSelfAdjoint.one (H →L[𝕜] H)).sub hCsa, fun x ↦ ?_⟩
  set y := Cinv x
  have hCy : C y = x := by simpa [y] using congrArg (fun L : H →L[𝕜] H ↦ L x) hR
  have h1y : ‖y‖ ^ 2 ≤ RCLike.re ⟪C y, y⟫_𝕜 := by
    have hpos : 0 ≤ RCLike.re ⟪(C - 1) y, y⟫_𝕜 := hC.re_inner_nonneg_left y
    rw [sub_apply, one_apply_eq_self, inner_sub_left, map_sub, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow, RCLike.ofReal_re] at hpos
    linarith
  rw [hCy] at h1y
  have hy_le_x : ‖y‖ ≤ ‖x‖ := by
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hcs : RCLike.re ⟪x, y⟫_𝕜 ≤ ‖x‖ * ‖y‖ := re_inner_le_norm x y
      nlinarith
  have hre_yx : RCLike.re ⟪y, x⟫_𝕜 ≤ ‖x‖ ^ 2 := by
    calc RCLike.re ⟪y, x⟫_𝕜 ≤ ‖y‖ * ‖x‖ := re_inner_le_norm y x
      _ ≤ ‖x‖ * ‖x‖ := mul_le_mul_of_nonneg_right hy_le_x (norm_nonneg x)
      _ = ‖x‖ ^ 2 := (sq ‖x‖).symm
  change 0 ≤ RCLike.re ⟪(1 - Cinv) x, x⟫_𝕜
  rw [sub_apply, one_apply_eq_self, inner_sub_left, map_sub, inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow, RCLike.ofReal_re]
  linarith

/-- **Loewner antitonicity of the positive-plus-scalar resolvent**: if `0 ≤ S ≤ T` and `0 < lam`,
then `(T + (lam : 𝕜) • 1)⁻¹ ≤ (S + (lam : 𝕜) • 1)⁻¹`. -/
theorem resolventOp_antitone {S T : H →L[𝕜] H} (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hST : S ≤ T) {lam : ℝ} (hlam : 0 < lam) :
    resolventOp T hT hlam ≤ resolventOp S hS hlam := by
  set A := S + (lam : 𝕜) • (1 : H →L[𝕜] H)
  set B := T + (lam : 𝕜) • (1 : H →L[𝕜] H)
  set RA := resolventOp S hS hlam
  set RB := resolventOp T hT hlam
  have hone : (0 : H →L[𝕜] H) ≤ 1 := nonneg_iff_isPositive.mpr isPositive_one
  have hA0 : 0 ≤ A := add_nonneg hS (smul_nonneg (RCLike.ofReal_nonneg.mpr hlam.le) hone)
  have hRAsa : IsSelfAdjoint RA :=
    (nonneg_iff_isPositive.mp (resolventOp_nonneg S hS hlam)).isSelfAdjoint
  have hRBsa : IsSelfAdjoint RB :=
    (nonneg_iff_isPositive.mp (resolventOp_nonneg T hT hlam)).isSelfAdjoint
  have hcomm : A.posSqrt ∘L RA = RA ∘L A.posSqrt := by
    have hadj : (A.posSqrt ∘L RA).adjoint = A.posSqrt ∘L RA := by
      rw [adjoint_comp, adjoint_posSqrt, hRAsa.adjoint_eq]
      have hsq : A.posSqrt ∘L A = A ∘L A.posSqrt := by
        calc A.posSqrt ∘L A = A.posSqrt ∘L (A.posSqrt ∘L A.posSqrt) := by
              rw [posSqrt_comp_posSqrt hA0]
          _ = (A.posSqrt ∘L A.posSqrt) ∘L A.posSqrt := by simp only [comp_assoc]
          _ = A ∘L A.posSqrt := by rw [posSqrt_comp_posSqrt hA0]
      calc RA ∘L A.posSqrt = RA ∘L A.posSqrt ∘L (A ∘L RA) := by
            rw [add_smul_comp_resolventOp S hS hlam, comp_one_eq]
        _ = RA ∘L (A.posSqrt ∘L A) ∘L RA := by simp only [comp_assoc]
        _ = RA ∘L (A ∘L A.posSqrt) ∘L RA := by rw [hsq]
        _ = (RA ∘L A) ∘L A.posSqrt ∘L RA := by simp only [comp_assoc]
        _ = A.posSqrt ∘L RA := by
            rw [resolventOp_comp_add_smul S hS hlam, one_comp_eq]
    calc A.posSqrt ∘L RA = (A.posSqrt ∘L RA).adjoint := hadj.symm
      _ = RA.adjoint ∘L A.posSqrt.adjoint := adjoint_comp _ _
      _ = RA ∘L A.posSqrt := by rw [hRAsa.adjoint_eq, adjoint_posSqrt]
  set Sinv := A.posSqrt ∘L RA
  have hSinv_sa : IsSelfAdjoint Sinv := by
    rw [isSelfAdjoint_iff', adjoint_comp, adjoint_posSqrt, hRAsa.adjoint_eq, ← hcomm]
  have hSinv_A_Sinv : Sinv ∘L A ∘L Sinv = 1 := by
    calc Sinv ∘L A ∘L Sinv
        = A.posSqrt ∘L (RA ∘L A) ∘L A.posSqrt ∘L RA := by
          simp only [Sinv, comp_assoc]
      _ = A.posSqrt ∘L A.posSqrt ∘L RA := by
          rw [resolventOp_comp_add_smul S hS hlam, one_comp_eq]
      _ = (A.posSqrt ∘L A.posSqrt) ∘L RA := by simp only [comp_assoc]
      _ = A ∘L RA := by rw [posSqrt_comp_posSqrt hA0]
      _ = 1 := add_smul_comp_resolventOp S hS hlam
  set C := Sinv ∘L B ∘L Sinv
  set Cinv := A.posSqrt ∘L RB ∘L A.posSqrt
  have hCinv_sa : IsSelfAdjoint Cinv := by
    rw [isSelfAdjoint_iff', adjoint_comp, adjoint_comp, adjoint_posSqrt, hRBsa.adjoint_eq,
      comp_assoc]
  have hC_ge_one : 1 ≤ C := by
    have hAB : A ≤ B := add_le_add hST le_rfl
    have hpos : 0 ≤ Sinv ∘L (B - A) ∘L Sinv := by
      rw [nonneg_iff_isPositive]
      have h1 := (le_def.mp hAB).adjoint_conj Sinv
      rwa [hSinv_sa.adjoint_eq] at h1
    have hsub : C - 1 = Sinv ∘L (B - A) ∘L Sinv := by
      rw [← hSinv_A_Sinv]
      simp only [C, comp_sub, sub_comp]
    rwa [le_def, ← nonneg_iff_isPositive, hsub]
  have hC_Cinv : C ∘L Cinv = 1 := by
    calc C ∘L Cinv
        = Sinv ∘L B ∘L (RA ∘L A.posSqrt) ∘L (A.posSqrt ∘L RB ∘L A.posSqrt) := by
          rw [← hcomm]; simp only [C, Cinv, comp_assoc]
      _ = Sinv ∘L B ∘L (RA ∘L (A.posSqrt ∘L A.posSqrt)) ∘L RB ∘L A.posSqrt := by
          simp only [comp_assoc]
      _ = Sinv ∘L B ∘L (RA ∘L A) ∘L RB ∘L A.posSqrt := by rw [posSqrt_comp_posSqrt hA0]
      _ = Sinv ∘L (B ∘L RB) ∘L A.posSqrt := by
          rw [resolventOp_comp_add_smul S hS hlam, one_comp_eq]
          simp only [comp_assoc]
      _ = Sinv ∘L A.posSqrt := by
          rw [add_smul_comp_resolventOp T hT hlam, one_comp_eq]
      _ = RA ∘L (A.posSqrt ∘L A.posSqrt) := by
          rw [hcomm]; simp only [comp_assoc]
      _ = RA ∘L A := by rw [posSqrt_comp_posSqrt hA0]
      _ = 1 := resolventOp_comp_add_smul S hS hlam
  have hCinv_le_one : Cinv ≤ 1 := inv_le_one_of_one_le hC_ge_one Cinv hC_Cinv hCinv_sa
  have hconj_pos : 0 ≤ Sinv ∘L (1 - Cinv) ∘L Sinv := by
    rw [nonneg_iff_isPositive]
    have h1 := (nonneg_iff_isPositive.mp (sub_nonneg.mpr hCinv_le_one)).adjoint_conj Sinv
    rwa [hSinv_sa.adjoint_eq] at h1
  have hRB_eq : Sinv ∘L Cinv ∘L Sinv = RB := by
    calc Sinv ∘L Cinv ∘L Sinv
        = RA ∘L (A.posSqrt ∘L A.posSqrt) ∘L RB ∘L (A.posSqrt ∘L A.posSqrt) ∘L RA := by
          conv_lhs =>
            lhs
            rw [hcomm]
          simp only [Sinv, Cinv, comp_assoc]
      _ = (RA ∘L A) ∘L RB ∘L (A ∘L RA) := by
          rw [posSqrt_comp_posSqrt hA0]; simp only [comp_assoc]
      _ = RB := by
          rw [resolventOp_comp_add_smul S hS hlam, add_smul_comp_resolventOp S hS hlam,
            one_comp_eq, comp_one_eq]
  have hSinv_sq : Sinv ∘L Sinv = RA := by
    calc Sinv ∘L Sinv
        = RA ∘L (A.posSqrt ∘L A.posSqrt) ∘L RA := by
          conv_lhs =>
            lhs
            rw [hcomm]
          simp only [Sinv, comp_assoc]
      _ = (RA ∘L A) ∘L RA := by rw [posSqrt_comp_posSqrt hA0, comp_assoc]
      _ = RA := by rw [resolventOp_comp_add_smul S hS hlam, one_comp_eq]
  have hdiff : RA - RB = Sinv ∘L (1 - Cinv) ∘L Sinv := by
    rw [← hSinv_sq, ← hRB_eq]
    simp only [comp_sub, sub_comp, one_comp_eq]
  rwa [le_def, ← nonneg_iff_isPositive, hdiff]

private lemma comp_resolventOp_eq_one_sub (T : H →L[𝕜] H) (hT : 0 ≤ T) {lam : ℝ} (hlam : 0 < lam) :
    T ∘L resolventOp T hT hlam = 1 - (lam : 𝕜) • resolventOp T hT hlam := by
  ext v
  have h := apply_add_smul_resolventOp T hT hlam v
  simp only [comp_apply, sub_apply, one_apply_eq_self, smul_apply]
  exact eq_sub_of_add_eq h

/-- **Loewner monotonicity of Tikhonov shrinkage**: if `0 ≤ S ≤ T` and `0 < lam`, then
`S ∘L (S + (lam : 𝕜) • 1)⁻¹ ≤ T ∘L (T + (lam : 𝕜) • 1)⁻¹`. -/
theorem comp_resolventOp_mono {S T : H →L[𝕜] H} (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hST : S ≤ T) {lam : ℝ} (hlam : 0 < lam) :
    S ∘L resolventOp S hS hlam ≤ T ∘L resolventOp T hT hlam := by
  rw [comp_resolventOp_eq_one_sub S hS hlam, comp_resolventOp_eq_one_sub T hT hlam,
    le_def, ← nonneg_iff_isPositive]
  have hanti : 0 ≤ resolventOp S hS hlam - resolventOp T hT hlam :=
    sub_nonneg.mpr (resolventOp_antitone hS hT hST hlam)
  have hsmul : 0 ≤ (lam : 𝕜) • (resolventOp S hS hlam - resolventOp T hT hlam) :=
    smul_nonneg (RCLike.ofReal_nonneg.mpr hlam.le) hanti
  have hident : (1 - (lam : 𝕜) • resolventOp T hT hlam) - (1 - (lam : 𝕜) • resolventOp S hS hlam) =
      (lam : 𝕜) • (resolventOp S hS hlam - resolventOp T hT hlam) := by
    ext v; simp [smul_sub]
  rwa [hident]

/-- **SOT continuity of the positive-plus-scalar resolvent**: if `G n → G_inf` pointwise on `H`
with `0 ≤ G n` and `0 ≤ G_inf`, then `(G n + (lam : 𝕜) • 1)⁻¹ y → (G_inf + (lam : 𝕜) • 1)⁻¹ y`
for every `y : H`. -/
theorem tendsto_resolventOp_of_tendsto_pointwise {ι : Type*} {l : Filter ι}
    {G : ι → H →L[𝕜] H} (hG : ∀ n, 0 ≤ G n) {Ginf : H →L[𝕜] H} (hGinf : 0 ≤ Ginf)
    {lam : ℝ} (hlam : 0 < lam) (hlim : ∀ x, Tendsto (fun n ↦ G n x) l (𝓝 (Ginf x))) (y : H) :
    Tendsto (fun n ↦ resolventOp (G n) (hG n) hlam y) l
      (𝓝 (resolventOp Ginf hGinf hlam y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set cinf := resolventOp Ginf hGinf hlam y
  have hnorm_le (n : ι) :
      ‖resolventOp (G n) (hG n) hlam y - cinf‖ ≤ lam⁻¹ * ‖Ginf cinf - G n cinf‖ := by
    have hid := congrArg (fun L : H →L[𝕜] H ↦ L y)
      (resolventOp_sub_resolventOp' (hG n) hGinf hlam)
    simp only [sub_apply, comp_apply] at hid
    rw [hid]
    exact norm_resolventOp_apply_le (G n) (hG n) hlam ((Ginf - G n) cinf)
  have hzero : Tendsto (fun n ↦ lam⁻¹ * ‖Ginf cinf - G n cinf‖) l (𝓝 (lam⁻¹ * 0)) := by
    refine tendsto_const_nhds.mul ?_
    simpa [norm_sub_rev] using (tendsto_iff_norm_sub_tendsto_zero.mp (hlim cinf))
  rw [mul_zero] at hzero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun _ ↦ norm_nonneg _) hnorm_le

end Resolvent

section FiniteRangeSqrt

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Conjugation `A ∘L R ∘L B` preserves `LinearMap.HasFiniteRange`. -/
theorem hasFiniteRange_conj (A R B : H →L[𝕜] H) (hR : (R : H →ₗ[𝕜] H).HasFiniteRange) :
    ((A ∘L R ∘L B : H →L[𝕜] H) : H →ₗ[𝕜] H).HasFiniteRange := by
  have h1 : ((R ∘L B : H →L[𝕜] H) : H →ₗ[𝕜] H).HasFiniteRange :=
    hR.comp_right (B : H →ₗ[𝕜] H)
  exact h1.comp_left (A : H →ₗ[𝕜] H)

/-- For a positive operator `R : H →L[𝕜] H` with finite range on a complete Hilbert space `H`,
its positive square root `R.posSqrt` also has finite range. -/
theorem hasFiniteRange_posSqrt [CompleteSpace H] {R : H →L[𝕜] H} (hR : 0 ≤ R)
    (hfin : (R : H →ₗ[𝕜] H).HasFiniteRange) :
    (R.posSqrt : H →ₗ[𝕜] H).HasFiniteRange := by
  have hR_fin : FiniteDimensional 𝕜 (R : H →ₗ[𝕜] H).range := Module.Finite.iff_fg.mpr hfin
  have hRsa : IsSelfAdjoint R := (nonneg_iff_isPositive.mp hR).isSelfAdjoint
  have hclos : (R.posSqrt : H →ₗ[𝕜] H).range.topologicalClosure = (R : H →ₗ[𝕜] H).range := by
    calc (R.posSqrt : H →ₗ[𝕜] H).range.topologicalClosure
        = (LinearMap.ker (R : H →ₗ[𝕜] H)).orthogonal := topologicalClosure_range_posSqrt hR
      _ = (R.adjoint : H →ₗ[𝕜] H).range.topologicalClosure := ContinuousLinearMap.orthogonal_ker R
      _ = (R : H →ₗ[𝕜] H).range.topologicalClosure := by rw [hRsa.adjoint_eq]
      _ = (R : H →ₗ[𝕜] H).range := (R : H →ₗ[𝕜] H).range.topologicalClosure_eq_self
  have hsub : (R.posSqrt : H →ₗ[𝕜] H).range ≤ (R : H →ₗ[𝕜] H).range := by
    rw [← hclos]
    exact (R.posSqrt : H →ₗ[𝕜] H).range.le_topologicalClosure
  have hsub_fin : FiniteDimensional 𝕜 (R.posSqrt : H →ₗ[𝕜] H).range :=
    @Submodule.finiteDimensional_of_le 𝕜 H _ _ _ _ _ hR_fin hsub
  exact (Submodule.fg_top _).mp (Module.Finite.fg_top (R := 𝕜) (M := (R.posSqrt : H →ₗ[𝕜] H).range))

end FiniteRangeSqrt

end ContinuousLinearMap

/-! ### 2. Operator-valued kernel dominance, Radon–Nikodym factorization, and `extNorm` -/

namespace RKHS

private lemma exists_unit_conj_mul_eq_norm {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    ∃ β : 𝕜, ‖β‖ = 1 ∧ conj β * z = (‖z‖ : 𝕜) := by
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  · refine ⟨conj ((‖z‖ : 𝕜) / z), ?_, ?_⟩
    · rw [RCLike.norm_conj, norm_div, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg z),
        div_self (norm_ne_zero_iff.mpr hz)]
    · rw [RCLike.conj_conj, div_mul_cancel₀ _ hz]

section FeatureKernel

variable {𝕜 S H ℋ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup ℋ] [InnerProductSpace 𝕜 ℋ] [CompleteSpace ℋ]

/-- Any feature map `V : S → H →L[𝕜] ℋ` defines a positive semidefinite `H →L[𝕜] H`-valued kernel
`K s t = (V s)† ∘L V t`. -/
theorem posSemidef_of_featureMap (V : S → H →L[𝕜] ℋ) :
    (Matrix.of fun s t : S ↦ (V s).adjoint ∘L V t).PosSemidef := by
  rw [posSemidef_iff_re_sum_kernel']
  refine ⟨?_, fun vv ↦ ?_⟩
  · ext s t h
    simp [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp]
  · have hsum : (vv.sum fun s w ↦ vv.sum fun s' w' ↦
        ⟪((Matrix.of fun a b : S ↦ (V a).adjoint ∘L V b) s' s) w, w'⟫_𝕜) =
        ⟪vv.sum fun s w ↦ V s w, vv.sum fun s' w' ↦ V s' w'⟫_𝕜 := by
      rw [Finsupp.sum_inner]
      refine Finsupp.sum_congr fun s w ↦ ?_
      rw [Finsupp.inner_sum]
      refine Finsupp.sum_congr fun s' w' ↦ ?_
      simp [ContinuousLinearMap.adjoint_inner_left]
    rw [hsum, inner_self_re_eq_norm]
    positivity

/-- Conjugating a positive operator `0 ≤ R` on `ℋ` by a feature map `V : S → H →L[𝕜] ℋ` yields a
positive semidefinite `H →L[𝕜] H`-valued kernel `(s, t) ↦ (V s)† ∘L R ∘L V t`. -/
theorem posSemidef_featureConj (V : S → H →L[𝕜] ℋ) {R : ℋ →L[𝕜] ℋ} (hR : 0 ≤ R) :
    (Matrix.of fun s t : S ↦ (V s).adjoint ∘L R ∘L V t).PosSemidef := by
  have hker : (Matrix.of fun s t : S ↦ (V s).adjoint ∘L R ∘L V t) =
      Matrix.of fun s t : S ↦ (R.posSqrt ∘L V s).adjoint ∘L (R.posSqrt ∘L V t) := by
    ext s t h
    simp [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.posSqrt_posSqrt_apply hR]
  rw [hker]
  exact posSemidef_of_featureMap (fun s ↦ R.posSqrt ∘L V s)

/-- Loewner monotonicity of feature-conjugated kernels: if `R₁ ≤ R₂` on `ℋ`, then
`K_{R₂} - K_{R₁}` is positive semidefinite. -/
theorem featureConj_loewner_mono (V : S → H →L[𝕜] ℋ) {R₁ R₂ : ℋ →L[𝕜] ℋ} (hR : R₁ ≤ R₂) :
    (Matrix.of (fun s t : S ↦ (V s).adjoint ∘L R₂ ∘L V t) -
      Matrix.of (fun s t : S ↦ (V s).adjoint ∘L R₁ ∘L V t)).PosSemidef := by
  have hsub : (Matrix.of (fun s t : S ↦ (V s).adjoint ∘L R₂ ∘L V t) -
      Matrix.of (fun s t : S ↦ (V s).adjoint ∘L R₁ ∘L V t)) =
      Matrix.of fun s t : S ↦ (V s).adjoint ∘L (R₂ - R₁) ∘L V t := by
    ext s t h
    simp [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
  rw [hsub]
  exact posSemidef_featureConj V (sub_nonneg.mpr hR)

/-- Canonical feature map `s ↦ kerFun (OfKernel K) s` into Mathlib's canonical RKHS
`RKHS.OfKernel K`. -/
@[expose] def canonicalFeatureMap (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef] (s : S) :
    H →L[𝕜] RKHS.OfKernel K :=
  kerFun (RKHS.OfKernel K) s

/-- Unfolding equation for `RKHS.canonicalFeatureMap`. -/
theorem canonicalFeatureMap_def (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef] (s : S) :
    canonicalFeatureMap K s = kerFun (RKHS.OfKernel K) s := rfl

/-- Evaluating `(canonicalFeatureMap K s) h` at `t` gives `K t s h`. -/
@[simp]
theorem canonicalFeatureMap_apply (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (s : S) (h : H) (t : S) :
    canonicalFeatureMap K s h t = K t s h := by
  rw [canonicalFeatureMap_def, kerFun_apply, OfKernel.kernel_ofKernel]

/-- Feature factorization identity `(canonicalFeatureMap K s)† ∘L canonicalFeatureMap K t = K s t`.
-/
theorem canonicalFeatureMap_adjoint_comp (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (s t : S) :
    (canonicalFeatureMap K s).adjoint ∘L canonicalFeatureMap K t = K s t := by
  rw [canonicalFeatureMap_def, canonicalFeatureMap_def, ← kernel_apply, OfKernel.kernel_ofKernel]

/-- Minimality (dense span) of the canonical feature map into `RKHS.OfKernel K`. -/
theorem denseRange_finsuppLsum_canonicalFeatureMap (K : Matrix S S (H →L[𝕜] H))
    [Fact K.PosSemidef] :
    DenseRange (Finsupp.lsum 𝕜 fun s : S ↦ (canonicalFeatureMap K s).toLinearMap) := by
  let L : (S →₀ H) →ₗ[𝕜] RKHS.OfKernel K :=
    Finsupp.lsum 𝕜 fun s ↦ (canonicalFeatureMap K s).toLinearMap
  change Dense (L.range : Set (RKHS.OfKernel K))
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  have hsub : Submodule.span 𝕜
      {kerFun (RKHS.OfKernel K) s h | (s : S) (h : H)} ≤ L.range := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, h, rfl⟩
    exact ⟨Finsupp.single s h, by simp [L, canonicalFeatureMap_def]⟩
  exact top_unique ((kerFun_dense (RKHS.OfKernel K)).symm ▸ Submodule.topologicalClosure_mono hsub)

/-- **Radon–Nikodym contraction factorization for dominated operator-valued kernels**: given a
minimal feature realization `K₀ s t = (V s)† ∘L V t` on `ℋ` and any positive semidefinite kernel
`K₁` with `(K₀ - K₁).PosSemidef`, there exists a unique operator `Q : ℋ →L[𝕜] ℋ` with
`0 ≤ Q ≤ 1` such that `K₁ s t = (V s)† ∘L Q ∘L V t` for all `s, t`. -/
theorem existsUnique_contraction_of_kernel_le (V : S → H →L[𝕜] ℋ)
    (hdense : DenseRange (Finsupp.lsum 𝕜 fun s : S ↦ (V s).toLinearMap))
    {K₁ : Matrix S S (H →L[𝕜] H)} (hK₁ : K₁.PosSemidef)
    (hKle : (Matrix.of (fun s t : S ↦ (V s).adjoint ∘L V t) - K₁).PosSemidef) :
    ∃! Q : ℋ →L[𝕜] ℋ, 0 ≤ Q ∧ Q ≤ 1 ∧ ∀ s t, K₁ s t = (V s).adjoint ∘L Q ∘L V t := by
  let E : (S →₀ H) →ₗ[𝕜] ℋ := Finsupp.lsum 𝕜 fun s ↦ (V s).toLinearMap
  have hE_apply (x : S →₀ H) : E x = x.sum fun s h ↦ V s h := rfl
  have hE_norm_sq (x : S →₀ H) :
      ‖E x‖ ^ 2 = RCLike.re (x.sum fun s₁ h₁ ↦ x.sum fun s₂ h₂ ↦
        ⟪(V s₂).adjoint (V s₁ h₁), h₂⟫_𝕜) := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), hE_apply, Finsupp.sum_inner]
    congr 1
    refine Finsupp.sum_congr fun s₁ h₁ ↦ ?_
    rw [Finsupp.inner_sum]
    refine Finsupp.sum_congr fun s₂ h₂ ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
  let B : (S →₀ H) → (S →₀ H) → 𝕜 :=
    fun x y ↦ x.sum fun s₁ h₁ ↦ y.sum fun s₂ h₂ ↦ ⟪K₁ s₂ s₁ h₁, h₂⟫_𝕜
  have hB_add_right (x y₁ y₂ : S →₀ H) : B x (y₁ + y₂) = B x y₁ + B x y₂ := by
    simp only [B]
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun s₁ h₁ ↦ ?_
    exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [inner_add_right])
  have hB_smul_right (x y : S →₀ H) (r : 𝕜) : B x (r • y) = r * B x y := by
    simp only [B, Finsupp.mul_sum]
    refine Finsupp.sum_congr fun s₁ h₁ ↦ ?_
    rw [Finsupp.sum_smul_index' (fun _ ↦ by simp)]
    simp_rw [inner_smul_right]
  have hB_symm (x y : S →₀ H) : conj (B x y) = B y x := by
    simp only [B, map_finsuppSum]
    rw [Finsupp.sum_comm]
    refine Finsupp.sum_congr fun s₂ h₂ ↦ Finsupp.sum_congr fun s₁ h₁ ↦ ?_
    have hadj : (K₁ s₂ s₁).adjoint = K₁ s₁ s₂ := by
      simpa [ContinuousLinearMap.star_eq_adjoint] using hK₁.isHermitian.apply s₁ s₂
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj, ← inner_conj_symm, RCLike.conj_conj]
  have hB_add_left (x₁ x₂ y : S →₀ H) : B (x₁ + x₂) y = B x₁ y + B x₂ y := by
    calc B (x₁ + x₂) y = conj (conj (B (x₁ + x₂) y)) := (RCLike.conj_conj _).symm
      _ = conj (B y (x₁ + x₂)) := by rw [hB_symm]
      _ = conj (B y x₁ + B y x₂) := by rw [hB_add_right]
      _ = conj (B y x₁) + conj (B y x₂) := map_add _ _ _
      _ = B x₁ y + B x₂ y := by rw [hB_symm, hB_symm]
  have hB_smul_left (x y : S →₀ H) (r : 𝕜) : B (r • x) y = conj r * B x y := by
    calc B (r • x) y = conj (conj (B (r • x) y)) := (RCLike.conj_conj _).symm
      _ = conj (B y (r • x)) := by rw [hB_symm]
      _ = conj (r * B y x) := by rw [hB_smul_right]
      _ = conj r * conj (B y x) := map_mul _ _ _
      _ = conj r * B x y := by rw [hB_symm]
  have hB_diag_bounds (x : S →₀ H) : 0 ≤ RCLike.re (B x x) ∧ RCLike.re (B x x) ≤ ‖E x‖ ^ 2 := by
    have h1 : 0 ≤ RCLike.re (B x x) := hK₁.re_sum_kernel' x
    have h2 := hKle.re_sum_kernel' x
    have hentry (s₁ s₂ : S) (h₁ h₂ : H) :
        ⟪((Matrix.of (fun a b : S ↦ (V a).adjoint ∘L V b) - K₁) s₂ s₁) h₁, h₂⟫_𝕜 =
          ⟪(V s₂).adjoint (V s₁ h₁), h₂⟫_𝕜 - ⟪K₁ s₂ s₁ h₁, h₂⟫_𝕜 := by
      simp [Matrix.sub_apply, inner_sub_left]
    have hterm : (x.sum fun s₁ h₁ ↦ x.sum fun s₂ h₂ ↦
        ⟪((Matrix.of (fun a b : S ↦ (V a).adjoint ∘L V b) - K₁) s₂ s₁) h₁, h₂⟫_𝕜) =
        (x.sum fun s₁ h₁ ↦ x.sum fun s₂ h₂ ↦ ⟪(V s₂).adjoint (V s₁ h₁), h₂⟫_𝕜) - B x x := by
      simp only [B, Finsupp.sum]
      simp_rw [hentry, Finset.sum_sub_distrib]
    rw [hterm, map_sub, ← hE_norm_sq, sub_nonneg] at h2
    exact ⟨h1, h2⟩
  have hB_cs (x y : S →₀ H) : ‖B x y‖ ^ 2 ≤ RCLike.re (B x x) * RCLike.re (B y y) := by
    obtain ⟨β, hβ_norm, hβ_eq⟩ := exists_unit_conj_mul_eq_norm (B x y)
    have hquad (t : ℝ) :
        0 ≤ RCLike.re (B y y) * (t * t) + 2 * ‖B x y‖ * t + RCLike.re (B x x) := by
      set c : 𝕜 := conj β * (t : 𝕜)
      have hcB : c * B x y = (t : 𝕜) * (‖B x y‖ : 𝕜) := by
        calc (conj β * (t : 𝕜)) * B x y = (t : 𝕜) * (conj β * B x y) := by ring
          _ = (t : 𝕜) * (‖B x y‖ : 𝕜) := by rw [hβ_eq]
      have hcc : conj c * c = ((t * t : ℝ) : 𝕜) := by
        calc conj (conj β * (t : 𝕜)) * (conj β * (t : 𝕜))
            = (β * conj β) * ((t : 𝕜) * (t : 𝕜)) := by
              rw [map_mul, RCLike.conj_conj, RCLike.conj_ofReal]; ring
          _ = ((‖β‖ ^ 2 : ℝ) : 𝕜) * ((t * t : ℝ) : 𝕜) := by
              rw [RCLike.mul_conj]; push_cast; ring
          _ = ((t * t : ℝ) : 𝕜) := by rw [hβ_norm]; simp
      have h0 := (hB_diag_bounds (x + c • y)).1
      have hexp : B (x + c • y) (x + c • y) =
          B x x + c * B x y + conj c * B y x + (conj c * c) * B y y := by
        rw [hB_add_left, hB_add_right, hB_add_right, hB_smul_left, hB_smul_right,
          hB_smul_right, hB_smul_left]
        ring
      have hByx_re : RCLike.re (conj c * B y x) = t * ‖B x y‖ := by
        rw [← hB_symm x y, ← map_mul, RCLike.conj_re, hcB, ← RCLike.ofReal_mul, RCLike.ofReal_re]
      have hBxy_re : RCLike.re (c * B x y) = t * ‖B x y‖ := by
        rw [hcB, ← RCLike.ofReal_mul, RCLike.ofReal_re]
      have hByy_re : RCLike.re ((conj c * c) * B y y) = (t * t) * RCLike.re (B y y) := by
        rw [hcc, RCLike.re_ofReal_mul]
      rw [hexp, map_add, map_add, map_add, hBxy_re, hByx_re, hByy_re] at h0
      linarith
    have hd := discrim_le_zero hquad
    rw [discrim] at hd
    nlinarith
  have hB_bound (x y : S →₀ H) : ‖B x y‖ ≤ ‖E x‖ * ‖E y‖ := by
    have hsq : ‖B x y‖ ^ 2 ≤ (‖E x‖ * ‖E y‖) ^ 2 := by
      calc ‖B x y‖ ^ 2 ≤ RCLike.re (B x x) * RCLike.re (B y y) := hB_cs x y
        _ ≤ ‖E x‖ ^ 2 * ‖E y‖ ^ 2 :=
          mul_le_mul (hB_diag_bounds x).2 (hB_diag_bounds y).2 (hB_diag_bounds y).1 (sq_nonneg _)
        _ = (‖E x‖ * ‖E y‖) ^ 2 := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq
  let q₀ : (S →₀ H) → ℋ := fun x ↦
    let Fx : (S →₀ H) →ₗ[𝕜] 𝕜 :=
      { toFun := fun y ↦ B x y
        map_add' := hB_add_right x
        map_smul' := fun r y ↦ by simpa using hB_smul_right x y r }
    (InnerProductSpace.toDual 𝕜 ℋ).symm (Fx.extendOfNorm E)
  have hq₀_inner (x y : S →₀ H) : ⟪q₀ x, E y⟫_𝕜 = B x y := by
    dsimp only [q₀]
    rw [InnerProductSpace.toDual_symm_apply]
    exact LinearMap.extendOfNorm_eq hdense ⟨‖E x‖, hB_bound x⟩ y
  have hq₀_norm (x : S →₀ H) : ‖q₀ x‖ ≤ 1 * ‖E x‖ := by
    rw [one_mul]
    dsimp only [q₀]
    rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.opNorm_extendOfNorm_le hdense (norm_nonneg _) (hB_bound x)
  let qLin : (S →₀ H) →ₗ[𝕜] ℋ :=
    { toFun := q₀
      map_add' := fun x₁ x₂ ↦ hdense.eq_of_inner_left 𝕜 fun y ↦ by
        change ⟪q₀ (x₁ + x₂), E y⟫_𝕜 = ⟪q₀ x₁ + q₀ x₂, E y⟫_𝕜
        rw [hq₀_inner, inner_add_left, hq₀_inner, hq₀_inner, hB_add_left]
      map_smul' := fun r x ↦ hdense.eq_of_inner_left 𝕜 fun y ↦ by
        simp only [RingHom.id_apply]
        change ⟪q₀ (r • x), E y⟫_𝕜 = ⟪r • q₀ x, E y⟫_𝕜
        rw [hq₀_inner, inner_smul_left, hq₀_inner, hB_smul_left] }
  let Q : ℋ →L[𝕜] ℋ := qLin.extendOfNorm E
  have hQ_inner (x y : S →₀ H) : ⟪Q (E x), E y⟫_𝕜 = B x y := by
    have hqx : Q (E x) = q₀ x := LinearMap.extendOfNorm_eq hdense ⟨1, hq₀_norm⟩ x
    rw [hqx, hq₀_inner]
  have hQ_symm : (Q : ℋ →ₗ[𝕜] ℋ).IsSymmetric := by
    have h1 (x : S →₀ H) (v : ℋ) : ⟪Q (E x), v⟫_𝕜 = ⟪E x, Q v⟫_𝕜 := by
      have heq : (fun w : ℋ ↦ ⟪Q (E x), w⟫_𝕜) = (fun w : ℋ ↦ ⟪E x, Q w⟫_𝕜) :=
        hdense.equalizer (continuous_const.inner continuous_id)
          (continuous_const.inner Q.continuous)
          (funext fun y ↦ by
            change ⟪Q (E x), E y⟫_𝕜 = ⟪E x, Q (E y)⟫_𝕜
            rw [hQ_inner, ← hB_symm y x, ← hQ_inner, inner_conj_symm])
      exact congrFun heq v
    intro u v
    have heq : (fun w : ℋ ↦ ⟪Q w, v⟫_𝕜) = (fun w : ℋ ↦ ⟪w, Q v⟫_𝕜) :=
      hdense.equalizer (Q.continuous.inner continuous_const) (continuous_id.inner continuous_const)
        (funext fun x ↦ h1 x v)
    exact congrFun heq u
  have hQ_sa : IsSelfAdjoint Q := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hQ_symm
  have hQ_nonneg : 0 ≤ Q := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    refine ⟨hQ_sa, fun u ↦ ?_⟩
    have hcont : Continuous (fun w : ℋ ↦ RCLike.re ⟪Q w, w⟫_𝕜) :=
      RCLike.reCLM.continuous.comp (Q.continuous.inner continuous_id)
    exact hdense.induction_on u (isClosed_le continuous_const hcont) fun x ↦ by
      rw [ContinuousLinearMap.reApplyInnerSelf_apply, hQ_inner]
      exact (hB_diag_bounds x).1
  have hQ_le_one : Q ≤ 1 := by
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
    refine ⟨(IsSelfAdjoint.one (ℋ →L[𝕜] ℋ)).sub hQ_sa, fun u ↦ ?_⟩
    have hcont : Continuous (fun w : ℋ ↦ RCLike.re ⟪Q w, w⟫_𝕜) :=
      RCLike.reCLM.continuous.comp (Q.continuous.inner continuous_id)
    have hle : RCLike.re ⟪Q u, u⟫_𝕜 ≤ ‖u‖ ^ 2 :=
      hdense.induction_on u (isClosed_le hcont (continuous_norm.pow 2)) fun x ↦ by
        rw [hQ_inner]
        exact (hB_diag_bounds x).2
    change 0 ≤ RCLike.re ⟪(1 - Q) u, u⟫_𝕜
    rw [sub_apply, one_apply_eq_self, inner_sub_left, map_sub, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow, RCLike.ofReal_re]
    linarith
  have hQ_ker (s t : S) : K₁ s t = (V s).adjoint ∘L Q ∘L V t := by
    ext h
    refine ext_inner_right 𝕜 fun h' ↦ ?_
    have h1 := hQ_inner (Finsupp.single t h) (Finsupp.single s h')
    have hEt : E (Finsupp.single t h) = V t h := by simp [E]
    have hEs : E (Finsupp.single s h') = V s h' := by simp [E]
    have hB1 : B (Finsupp.single t h) (Finsupp.single s h') = ⟪K₁ s t h, h'⟫_𝕜 := by
      simp [B]
    rw [hEt, hEs, hB1] at h1
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left]
    exact h1.symm
  refine ⟨Q, ⟨hQ_nonneg, hQ_le_one, hQ_ker⟩, fun Q' ⟨_, _, hQ'_ker⟩ ↦ ?_⟩
  have h1 (x : S →₀ H) (v : ℋ) : ⟪Q' (E x), v⟫_𝕜 = ⟪Q (E x), v⟫_𝕜 := by
    have heq : (fun w : ℋ ↦ ⟪Q' (E x), w⟫_𝕜) = (fun w : ℋ ↦ ⟪Q (E x), w⟫_𝕜) :=
      hdense.equalizer (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
        (funext fun y ↦ by
          change ⟪Q' (E x), E y⟫_𝕜 = ⟪Q (E x), E y⟫_𝕜
          rw [hQ_inner]
          simp only [B, hE_apply, Finsupp.sum_inner, Finsupp.inner_sum, map_finsuppSum]
          rw [Finsupp.sum_comm]
          refine Finsupp.sum_congr fun s₁ h₁ ↦ Finsupp.sum_congr fun s₂ h₂ ↦ ?_
          rw [← ContinuousLinearMap.adjoint_inner_left (V s₂), ← ContinuousLinearMap.comp_apply,
            ← ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_assoc, ← hQ'_ker s₂ s₁])
    exact congrFun heq v
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right 𝕜 fun v ↦ ?_
  have heq : (fun w : ℋ ↦ ⟪Q' w, v⟫_𝕜) = (fun w : ℋ ↦ ⟪Q w, v⟫_𝕜) :=
    hdense.equalizer (Q'.continuous.inner continuous_const) (Q.continuous.inner continuous_const)
      (funext fun x ↦ h1 x v)
  exact congrFun heq u

end FeatureKernel

section ExtNorm

variable {𝕜 S H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Extended `[0, ∞]` reproducing kernel Hilbert space norm of `g : S → H` with respect to an
operator-valued kernel `K : Matrix S S (H →L[𝕜] H)`, equal to `‖f‖₊` when `g` is represented by
`f : RKHS.OfKernel K` and `⊤` otherwise. -/
@[expose] def extNorm (K : Matrix S S (H →L[𝕜] H)) (g : S → H) : ℝ≥0∞ :=
  sInf { r : ℝ≥0∞ | ∃ c : ℝ≥0, r = (c : ℝ≥0∞) ∧
    (((c : ℝ) : 𝕜) ^ 2 • K - outerKernel 𝕜 g).PosSemidef }

/-- Definitional unfolding of `RKHS.extNorm`. -/
theorem extNorm_def (K : Matrix S S (H →L[𝕜] H)) (g : S → H) :
    extNorm K g = sInf { r : ℝ≥0∞ | ∃ c : ℝ≥0, r = (c : ℝ≥0∞) ∧
      (((c : ℝ) : 𝕜) ^ 2 • K - outerKernel 𝕜 g).PosSemidef } := rfl

/-- For any `f : RKHS.OfKernel K`, `RKHS.extNorm K f` equals `(‖f‖₊ : ℝ≥0∞)`. -/
theorem extNorm_coe (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef] (f : RKHS.OfKernel K) :
    extNorm K f = (‖f‖₊ : ℝ≥0∞) := by
  have hmem : ∀ c : ℝ≥0,
      (((c : ℝ) : 𝕜) ^ 2 • K - outerKernel 𝕜 f).PosSemidef ↔ ‖f‖₊ ≤ c := fun c ↦ by
    have h := setOf_posSemidef_smul_kernel_sub_outerKernel (H := RKHS.OfKernel K) f
    rw [OfKernel.kernel_ofKernel] at h
    have hc := congrArg (fun s : Set ℝ ↦ (c : ℝ) ∈ s) h
    simpa [c.coe_nonneg, ← NNReal.coe_le_coe] using hc
  rw [extNorm_def]
  refine le_antisymm ?_ ?_
  · refine sInf_le ⟨‖f‖₊, rfl, (hmem ‖f‖₊).mpr le_rfl⟩
  · refine le_sInf ?_
    rintro r ⟨c, rfl, hpsd⟩
    exact ENNReal.coe_le_coe.mpr ((hmem c).mp hpsd)

/-- `RKHS.extNorm K g < ⊤` if and only if `g` is represented by an element of `RKHS.OfKernel K`. -/
theorem extNorm_lt_top_iff (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef] (g : S → H) :
    extNorm K g < ⊤ ↔ ∃ f : RKHS.OfKernel K, ⇑f = g := by
  constructor
  · intro hlt
    rw [extNorm_def, sInf_lt_iff] at hlt
    obtain ⟨r, ⟨c, rfl, hpsd⟩, _⟩ := hlt
    rw [← OfKernel.kernel_ofKernel (K := K)] at hpsd
    obtain ⟨f, hfg, _⟩ := (exists_coe_eq_and_norm_le_iff_posSemidef c.coe_nonneg).mpr hpsd
    exact ⟨f, funext hfg⟩
  · rintro ⟨f, rfl⟩
    rw [extNorm_coe]
    exact ENNReal.coe_lt_top

/-- **Kernel-dominance antitonicity of the extended RKHS norm**: if `(K₂ - K₁).PosSemidef`
(`K₁ ⪯ K₂`), then `extNorm K₂ g ≤ extNorm K₁ g` for every function `g : S → H`. -/
theorem extNorm_antitone_of_kernel_le {K₁ K₂ : Matrix S S (H →L[𝕜] H)}
    (hKle : (K₂ - K₁).PosSemidef) (g : S → H) :
    extNorm K₂ g ≤ extNorm K₁ g := by
  rw [extNorm_def, extNorm_def]
  refine sInf_le_sInf ?_
  rintro r ⟨c, rfl, hpsd⟩
  refine ⟨c, rfl, ?_⟩
  have hc2 : (((c : ℝ) : 𝕜) ^ 2 • (K₂ - K₁)).PosSemidef := by
    refine hKle.smul ?_
    rw [← RCLike.ofReal_pow, RCLike.ofReal_nonneg]
    exact sq_nonneg (c : ℝ)
  simpa only [smul_sub, sub_add_sub_cancel] using hc2.add hpsd

/-- **Aronszajn inclusion for dominated kernels**: if `(K₂ - K₁).PosSemidef` (`K₁ ⪯ K₂`), every
`f₁ : RKHS.OfKernel K₁` is represented by a unique `f₂ : RKHS.OfKernel K₂` with `∀ s, f₂ s = f₁ s`
and `‖f₂‖ ≤ ‖f₁‖`. -/
theorem existsUnique_coe_eq_and_norm_le_of_kernel_le {K₁ K₂ : Matrix S S (H →L[𝕜] H)}
    [Fact K₁.PosSemidef] [Fact K₂.PosSemidef] (hKle : (K₂ - K₁).PosSemidef)
    (f₁ : RKHS.OfKernel K₁) :
    ∃! f₂ : RKHS.OfKernel K₂, (∀ s, f₂ s = f₁ s) ∧ ‖f₂‖ ≤ ‖f₁‖ := by
  have hpsd1 : ((‖f₁‖ : 𝕜) ^ 2 • K₁ - outerKernel 𝕜 f₁).PosSemidef := by
    simpa [OfKernel.kernel_ofKernel] using
      posSemidef_norm_sq_smul_kernel_sub_outerKernel f₁
  have hpsd2 : ((‖f₁‖ : 𝕜) ^ 2 • K₂ - outerKernel 𝕜 f₁).PosSemidef := by
    have hc2 : ((‖f₁‖ : 𝕜) ^ 2 • (K₂ - K₁)).PosSemidef := by
      refine hKle.smul ?_
      rw [← RCLike.ofReal_pow, RCLike.ofReal_nonneg]
      exact sq_nonneg ‖f₁‖
    simpa only [smul_sub, sub_add_sub_cancel] using hc2.add hpsd1
  rw [← OfKernel.kernel_ofKernel (K := K₂)] at hpsd2
  obtain ⟨f₂, hf₂_coe, hf₂_norm⟩ :=
    (exists_coe_eq_and_norm_le_iff_posSemidef (norm_nonneg f₁)).mpr hpsd2
  exact ⟨f₂, ⟨hf₂_coe, hf₂_norm⟩, fun f₂' ⟨hf₂'_coe, _⟩ ↦
    RKHS.ext fun s ↦ (hf₂'_coe s).trans (hf₂_coe s).symm⟩

/-- **Square-root range norm evaluation**: for a minimal feature map `V : S → H →L[𝕜] ℋ`, a
positive operator `0 ≤ R` on `ℋ`, and `w ∈ R.posSqrt.range.topologicalClosure`, the function
`t ↦ (V t)† (R.posSqrt w)` has extended RKHS norm `(‖w‖₊ : ℝ≥0∞)` with respect to
`K_R s t = (V s)† ∘L R ∘L V t`. -/
theorem extNorm_featureEval_posSqrt {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace 𝕜 ℋ] [CompleteSpace ℋ] (V : S → H →L[𝕜] ℋ)
    (hdense : DenseRange (Finsupp.lsum 𝕜 fun s : S ↦ (V s).toLinearMap))
    {R : ℋ →L[𝕜] ℋ} (hR : 0 ≤ R) {w : ℋ}
    (hw : w ∈ R.posSqrt.range.topologicalClosure) :
    extNorm (Matrix.of fun s t : S ↦ (V s).adjoint ∘L R ∘L V t)
      (fun t : S ↦ (V t).adjoint (R.posSqrt w)) = (‖w‖₊ : ℝ≥0∞) := by
  let KR : Matrix S S (H →L[𝕜] H) := Matrix.of fun s t : S ↦ (V s).adjoint ∘L R ∘L V t
  let g : S → H := fun t ↦ (V t).adjoint (R.posSqrt w)
  let E : (S →₀ H) →ₗ[𝕜] ℋ := Finsupp.lsum 𝕜 fun s ↦ (V s).toLinearMap
  have hKR_pos : KR.PosSemidef := posSemidef_featureConj V hR
  have hquad (c : ℝ≥0) (vv : S →₀ H) :
      RCLike.re (vv.sum fun s₁ h₁ ↦ vv.sum fun s₂ h₂ ↦
        ⟪((((c : ℝ) : 𝕜) ^ 2 • KR - outerKernel 𝕜 g) s₂ s₁) h₁, h₂⟫_𝕜) =
        (c : ℝ) ^ 2 * ‖R.posSqrt (E vv)‖ ^ 2 - ‖⟪w, R.posSqrt (E vv)⟫_𝕜‖ ^ 2 := by
    have hentry (s₁ s₂ : S) (h₁ h₂ : H) :
        ⟪((((c : ℝ) : 𝕜) ^ 2 • KR - outerKernel 𝕜 g) s₂ s₁) h₁, h₂⟫_𝕜 =
          ((c : ℝ) : 𝕜) ^ 2 * ⟪R (V s₁ h₁), V s₂ h₂⟫_𝕜 -
            conj ⟪R.posSqrt w, V s₁ h₁⟫_𝕜 * ⟪R.posSqrt w, V s₂ h₂⟫_𝕜 := by
      simp [KR, g, Matrix.sub_apply, inner_sub_left, inner_smul_left,
        ContinuousLinearMap.adjoint_inner_left]
    have hsum_R : (vv.sum fun s₁ h₁ ↦ vv.sum fun s₂ h₂ ↦ ⟪R (V s₁ h₁), V s₂ h₂⟫_𝕜) =
        ⟪R (E vv), E vv⟫_𝕜 := by
      change (vv.sum fun s₁ h₁ ↦ vv.sum fun s₂ h₂ ↦ ⟪R (V s₁ h₁), V s₂ h₂⟫_𝕜) =
        ⟪R (vv.sum fun s₁ h₁ ↦ V s₁ h₁), vv.sum fun s₂ h₂ ↦ V s₂ h₂⟫_𝕜
      rw [map_finsuppSum, Finsupp.sum_inner]
      exact Finsupp.sum_congr fun s₁ h₁ ↦ (Finsupp.inner_sum _ _ _).symm
    have hsum_w : (vv.sum fun s₁ h₁ ↦ ⟪R.posSqrt w, V s₁ h₁⟫_𝕜) =
        ⟪R.posSqrt w, E vv⟫_𝕜 := by
      change (vv.sum fun s₁ h₁ ↦ ⟪R.posSqrt w, V s₁ h₁⟫_𝕜) =
        ⟪R.posSqrt w, vv.sum fun s₁ h₁ ↦ V s₁ h₁⟫_𝕜
      exact (Finsupp.inner_sum _ _ _).symm
    have hterm : (vv.sum fun s₁ h₁ ↦ vv.sum fun s₂ h₂ ↦
        ⟪((((c : ℝ) : 𝕜) ^ 2 • KR - outerKernel 𝕜 g) s₂ s₁) h₁, h₂⟫_𝕜) =
        ((c : ℝ) : 𝕜) ^ 2 * ⟪R (E vv), E vv⟫_𝕜 -
          conj ⟪R.posSqrt w, E vv⟫_𝕜 * ⟪R.posSqrt w, E vv⟫_𝕜 := by
      simp only [Finsupp.sum] at hsum_R hsum_w
      simp_rw [hentry, Finsupp.sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1
      · rw [hsum_R]
      · rw [← hsum_w, map_sum, Finset.sum_mul]
    have hadj_w : ⟪R.posSqrt w, E vv⟫_𝕜 = ⟪w, R.posSqrt (E vv)⟫_𝕜 := by
      simpa [ContinuousLinearMap.adjoint_posSqrt] using
        (ContinuousLinearMap.adjoint_inner_right R.posSqrt w (E vv)).symm
    rw [hterm, hadj_w, map_sub, ← RCLike.ofReal_pow, RCLike.re_ofReal_mul, RCLike.conj_mul,
      RCLike.re_ofReal_pow, ContinuousLinearMap.norm_posSqrt_apply_sq hR]
  have hpos_iff (c : ℝ≥0) :
      (((c : ℝ) : 𝕜) ^ 2 • KR - outerKernel 𝕜 g).PosSemidef ↔
        ∀ vv : S →₀ H, ‖⟪w, R.posSqrt (E vv)⟫_𝕜‖ ≤ (c : ℝ) * ‖R.posSqrt (E vv)‖ := by
    rw [posSemidef_iff_re_sum_kernel']
    have hherm : (((c : ℝ) : 𝕜) ^ 2 • KR - outerKernel 𝕜 g).IsHermitian := by
      have hcsa : IsSelfAdjoint (((c : ℝ) : 𝕜) ^ 2) := by
        rw [← RCLike.ofReal_pow]
        exact IsSelfAdjoint.of_nonneg (RCLike.ofReal_nonneg.mpr (sq_nonneg (c : ℝ)))
      exact (hKR_pos.isHermitian.smul hcsa).sub (posSemidef_outerKernel 𝕜 g).isHermitian
    refine ⟨fun ⟨_, h⟩ vv ↦ ?_, fun h ↦ ⟨hherm, fun vv ↦ ?_⟩⟩
    · have h1 := h vv
      rw [hquad c vv, sub_nonneg, ← mul_pow] at h1
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg c.coe_nonneg (norm_nonneg _))).mp h1
    · rw [hquad c vv, sub_nonneg, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h vv) 2
  rw [extNorm_def]
  refine le_antisymm ?_ ?_
  · refine sInf_le ⟨‖w‖₊, rfl, (hpos_iff ‖w‖₊).mpr fun vv ↦ ?_⟩
    exact norm_inner_le_norm w (R.posSqrt (E vv))
  · refine le_sInf ?_
    rintro r ⟨c, rfl, hpsd⟩
    have hvv := (hpos_iff c).mp hpsd
    have hcont : Continuous (fun z : ℋ ↦ ‖⟪w, R.posSqrt z⟫_𝕜‖ - (c : ℝ) * ‖R.posSqrt z‖) :=
      (continuous_const.inner R.posSqrt.continuous).norm.sub
        (continuous_const.mul R.posSqrt.continuous.norm)
    have hdense_le (z : ℋ) : ‖⟪w, R.posSqrt z⟫_𝕜‖ ≤ (c : ℝ) * ‖R.posSqrt z‖ := by
      have hle0 : ‖⟪w, R.posSqrt z⟫_𝕜‖ - (c : ℝ) * ‖R.posSqrt z‖ ≤ 0 :=
        hdense.induction_on z (isClosed_le hcont continuous_const) fun vv ↦
          sub_nonpos.mpr (hvv vv)
      linarith
    have hw_le : ‖⟪w, w⟫_𝕜‖ ≤ (c : ℝ) * ‖w‖ := by
      have hcont_y : Continuous (fun y : ℋ ↦ ‖⟪w, y⟫_𝕜‖ - (c : ℝ) * ‖y‖) :=
        (continuous_const.inner continuous_id).norm.sub (continuous_const.mul continuous_norm)
      have hle0 : ‖⟪w, w⟫_𝕜‖ - (c : ℝ) * ‖w‖ ≤ 0 :=
        closure_minimal (by rintro _ ⟨z, rfl⟩; exact sub_nonpos.mpr (hdense_le z))
          (isClosed_le hcont_y continuous_const) hw
      linarith
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.norm_ofReal,
      abs_of_nonneg (sq_nonneg ‖w‖)] at hw_le
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hc_real : ‖w‖ ≤ (c : ℝ) := by nlinarith
      exact ENNReal.coe_le_coe.mpr hc_real

end ExtNorm

end RKHS

/-! ### 3. Compact positive operator Rayleigh quotient and leading eigenvector -/

namespace ContinuousLinearMap

section Rayleigh

universe u v

variable {𝕜 : Type u} [RCLike 𝕜] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Top Rayleigh quotient (largest eigenvalue when `T` is compact and positive; `0` when `T = 0` or
`H` is subsingleton). -/
@[expose] def topEigenvalue (T : H →L[𝕜] H) : ℝ :=
  sSup (Set.range fun w : H ↦ if ‖w‖ = 1 then RCLike.re ⟪w, T w⟫_𝕜 else 0)

/-- Definitional unfolding of `ContinuousLinearMap.topEigenvalue`. -/
theorem topEigenvalue_def (T : H →L[𝕜] H) :
    topEigenvalue T =
      sSup (Set.range fun w : H ↦ if ‖w‖ = 1 then RCLike.re ⟪w, T w⟫_𝕜 else 0) := rfl

private lemma bddAbove_rayleighSet (T : H →L[𝕜] H) :
    BddAbove (Set.range fun w : H ↦ if ‖w‖ = 1 then RCLike.re ⟪w, T w⟫_𝕜 else 0) := by
  refine ⟨max ‖T‖ 0, ?_⟩
  rintro _ ⟨w, rfl⟩
  dsimp only
  split_ifs with hw
  · have h1 : RCLike.re ⟪w, T w⟫_𝕜 ≤ ‖w‖ * ‖T w‖ := re_inner_le_norm w (T w)
    have h2 : ‖T w‖ ≤ ‖T‖ * ‖w‖ := T.le_opNorm w
    have h3 : RCLike.re ⟪w, T w⟫_𝕜 ≤ ‖T‖ := by
      calc RCLike.re ⟪w, T w⟫_𝕜 ≤ ‖w‖ * (‖T‖ * ‖w‖) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg w))
        _ = ‖T‖ := by rw [hw]; ring
    exact h3.trans (le_max_left _ _)
  · exact le_max_right _ _

/-- For any operator `T`, `0 ≤ topEigenvalue T`. -/
theorem topEigenvalue_nonneg (T : H →L[𝕜] H) : 0 ≤ topEigenvalue T := by
  refine le_csSup (bddAbove_rayleighSet T) ⟨0, ?_⟩
  simp

variable [CompleteSpace H]

private lemma exists_max_of_pos_of_tendsto_cofinite' {ι : Type*} [Nonempty ι] {r : ι → ℝ}
    (hpos : ∀ i, 0 < r i) (hr : Tendsto r cofinite (𝓝 0)) :
    ∃ m : ι, ∀ i : ι, r i ≤ r m := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  have hfin : {i : ι | r i₀ ≤ r i}.Finite := by
    simpa only [Filter.eventually_cofinite, not_lt] using hr.eventually_lt_const (hpos i₀)
  have hi₀_mem : i₀ ∈ hfin.toFinset := hfin.mem_toFinset.2 (le_refl (r i₀))
  obtain ⟨m, -, hm_max⟩ := Finset.exists_max_image hfin.toFinset r ⟨i₀, hi₀_mem⟩
  refine ⟨m, fun i ↦ ?_⟩
  by_cases hi : i ∈ hfin.toFinset
  · exact hm_max i hi
  · exact (not_le.1 fun hle ↦ hi (hfin.mem_toFinset.2 hle)).le.trans (hm_max i₀ hi₀_mem)

private lemma hasSum_of_isCompact_nonneg_ne_zero {T : H →L[𝕜] H} (hT : 0 ≤ T)
    (hTc : IsCompactOperator T) (hne : T ≠ 0) :
    ∃ (ι : Type v) (_ : Nonempty ι) (u : ι → H) (ev : ι → ℝ),
      Orthonormal 𝕜 u ∧
      (∀ r, 0 < ev r) ∧
      Tendsto ev cofinite (𝓝 0) ∧
      (∀ r, T (u r) = (ev r : 𝕜) • u r) ∧
      (∀ r, u r ∈ LinearMap.range (T : H →ₗ[𝕜] H)) ∧
      (∀ x, HasSum (fun r ↦ ev r * ‖⟪x, u r⟫_𝕜‖ ^ 2) (RCLike.re ⟪x, T x⟫_𝕜)) := by
  obtain ⟨ι, u, ev, _, hu, hev_pos, hev_null, heig, hrange, hsum, hquad, _⟩ :=
    exists_countable_orthonormal_hasSum_rankOne_of_isCompact_nonneg hT hTc
  have hne_ι : Nonempty ι := by
    by_contra hnot
    rw [not_nonempty_iff] at hnot
    have h0 : HasSum (fun r : ι ↦ (ev r : 𝕜) • rankOne 𝕜 (u r) (u r)) 0 := hasSum_empty
    exact hne (hsum.unique h0)
  have hquad' (x : H) : HasSum (fun r ↦ ev r * ‖⟪x, u r⟫_𝕜‖ ^ 2) (RCLike.re ⟪x, T x⟫_𝕜) := by
    refine (hquad x).congr_fun fun r ↦ ?_
    rw [inner_smul_right, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (hev_pos r).le]
  exact ⟨ι, hne_ι, u, ev, hu, hev_pos, hev_null, heig, hrange, hquad'⟩

/-- **Rayleigh quotient variational bound**: for any compact positive operator `T` on a complete
Hilbert space `H`, `RCLike.re ⟪x, T x⟫_𝕜 ≤ topEigenvalue T * ‖x‖ ^ 2` for every `x : H`. -/
theorem re_inner_le_topEigenvalue_mul_norm_sq {T : H →L[𝕜] H} (hT : 0 ≤ T)
    (hTc : IsCompactOperator T) (x : H) :
    RCLike.re ⟪x, T x⟫_𝕜 ≤ topEigenvalue T * ‖x‖ ^ 2 := by
  by_cases hzero : T = 0
  · subst hzero
    simp only [zero_apply, inner_zero_right, map_zero]
    exact mul_nonneg (topEigenvalue_nonneg (0 : H →L[𝕜] H)) (sq_nonneg _)
  · obtain ⟨ι, _, u, ev, hu, hev_pos, hev_null, heig, _, hquad⟩ :=
      hasSum_of_isCompact_nonneg_ne_zero hT hTc hzero
    obtain ⟨m, hm_max⟩ := exists_max_of_pos_of_tendsto_cofinite' hev_pos hev_null
    have hm_le_top : ev m ≤ topEigenvalue T := by
      refine le_csSup (bddAbove_rayleighSet T) ⟨u m, ?_⟩
      simp [hu.1 m, heig m, inner_smul_right, inner_self_eq_norm_sq_to_K]
    have hbessel_sum : Summable fun r ↦ ‖⟪x, u r⟫_𝕜‖ ^ 2 := by
      simpa only [norm_inner_symm x] using (hu.inner_products_summable (x := x))
    have hbessel_le : (∑' r, ‖⟪x, u r⟫_𝕜‖ ^ 2) ≤ ‖x‖ ^ 2 := by
      simpa only [norm_inner_symm x] using (hu.tsum_inner_products_le (x := x))
    have hre_le : RCLike.re ⟪x, T x⟫_𝕜 ≤ ev m * (∑' r, ‖⟪x, u r⟫_𝕜‖ ^ 2) := by
      rw [← (hquad x).tsum_eq, ← Summable.tsum_mul_left (ev m) hbessel_sum]
      exact Summable.tsum_le_tsum (fun r ↦ mul_le_mul_of_nonneg_right (hm_max r) (sq_nonneg _))
        (hquad x).summable (hbessel_sum.mul_left (ev m))
    calc RCLike.re ⟪x, T x⟫_𝕜
        ≤ ev m * (∑' r, ‖⟪x, u r⟫_𝕜‖ ^ 2) := hre_le
      _ ≤ ev m * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hbessel_le (hev_pos m).le
      _ ≤ topEigenvalue T * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hm_le_top (sq_nonneg _)

/-- Unit-vector form of the Rayleigh quotient bound: for any compact positive operator `T` on a
complete Hilbert space `H` and any `w : H` with `‖w‖ = 1`,
`RCLike.re ⟪w, T w⟫_𝕜 ≤ topEigenvalue T`. -/
theorem re_inner_le_topEigenvalue {T : H →L[𝕜] H} (hT : 0 ≤ T)
    (hTc : IsCompactOperator T) {w : H} (hw : ‖w‖ = 1) :
    RCLike.re ⟪w, T w⟫_𝕜 ≤ topEigenvalue T := by
  simpa [hw] using re_inner_le_topEigenvalue_mul_norm_sq hT hTc w

/-- **Leading eigenvector attainment for nonzero compact positive operators**: if `T : H →L[𝕜] H`
is compact, positive, and nonzero, then `0 < topEigenvalue T` and there exists a unit eigenvector
`w ∈ LinearMap.range (T : H →ₗ[𝕜] H)` with `T w = (topEigenvalue T : 𝕜) • w` and
`RCLike.re ⟪w, T w⟫_𝕜 = topEigenvalue T`. -/
theorem exists_unit_eigenvector_topEigenvalue_of_ne_zero {T : H →L[𝕜] H} (hT : 0 ≤ T)
    (hTc : IsCompactOperator T) (hne : T ≠ 0) :
    ∃ w : H, ‖w‖ = 1 ∧ T w = (topEigenvalue T : 𝕜) • w ∧
      w ∈ LinearMap.range (T : H →ₗ[𝕜] H) ∧ 0 < topEigenvalue T ∧
      RCLike.re ⟪w, T w⟫_𝕜 = topEigenvalue T := by
  obtain ⟨ι, _, u, ev, hu, hev_pos, hev_null, heig, hrange, hquad⟩ :=
    hasSum_of_isCompact_nonneg_ne_zero hT hTc hne
  obtain ⟨m, hm_max⟩ := exists_max_of_pos_of_tendsto_cofinite' hev_pos hev_null
  have htop_eq : topEigenvalue T = ev m := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨w, rfl⟩
      dsimp only
      split_ifs with hw
      · have hbessel_sum : Summable fun r ↦ ‖⟪w, u r⟫_𝕜‖ ^ 2 := by
          simpa only [norm_inner_symm w] using (hu.inner_products_summable (x := w))
        have hbessel_le : (∑' r, ‖⟪w, u r⟫_𝕜‖ ^ 2) ≤ ‖w‖ ^ 2 := by
          simpa only [norm_inner_symm w] using (hu.tsum_inner_products_le (x := w))
        rw [hw, one_pow] at hbessel_le
        rw [← (hquad w).tsum_eq]
        calc (∑' r, ev r * ‖⟪w, u r⟫_𝕜‖ ^ 2)
            ≤ ∑' r, ev m * ‖⟪w, u r⟫_𝕜‖ ^ 2 :=
              Summable.tsum_le_tsum (fun r ↦ mul_le_mul_of_nonneg_right (hm_max r) (sq_nonneg _))
                (hquad w).summable (hbessel_sum.mul_left (ev m))
          _ = ev m * (∑' r, ‖⟪w, u r⟫_𝕜‖ ^ 2) := Summable.tsum_mul_left (ev m) hbessel_sum
          _ ≤ ev m * 1 := mul_le_mul_of_nonneg_left hbessel_le (hev_pos m).le
          _ = ev m := mul_one _
      · exact (hev_pos m).le
    · refine le_csSup (bddAbove_rayleighSet T) ⟨u m, ?_⟩
      simp [hu.1 m, heig m, inner_smul_right, inner_self_eq_norm_sq_to_K]
  refine ⟨u m, hu.1 m, ?_, hrange m, htop_eq ▸ hev_pos m, ?_⟩
  · rw [htop_eq, heig m]
  · rw [htop_eq, heig m, inner_smul_right, inner_self_eq_norm_sq_to_K, hu.1 m]
    simp

/-- Rank-one trace pairing: for any operator `B : H →L[𝕜] H` and `w : H`,
`(B ∘L rankOne 𝕜 w w).operatorTrace = ⟪w, B w⟫_𝕜`. -/
theorem operatorTrace_comp_rankOne (B : H →L[𝕜] H) (w : H) :
    (B ∘L rankOne 𝕜 w w).operatorTrace = ⟪w, B w⟫_𝕜 := by
  have hcomp : B ∘L rankOne 𝕜 w w = rankOne 𝕜 (B w) w := by
    ext x
    simp [rankOne_apply, map_smul]
  rw [hcomp, operatorTrace_rankOne]

/-- Real part of the rank-one trace pairing:
`RCLike.re (B ∘L rankOne 𝕜 w w).operatorTrace = RCLike.re ⟪w, B w⟫_𝕜`. -/
theorem re_operatorTrace_comp_rankOne (B : H →L[𝕜] H) (w : H) :
    RCLike.re (B ∘L rankOne 𝕜 w w).operatorTrace = RCLike.re ⟪w, B w⟫_𝕜 := by
  rw [operatorTrace_comp_rankOne]

end Rayleigh

end ContinuousLinearMap

/-! ### 4. Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` and `Unit` -/

namespace RKHS

section Witnesses

/-- **Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**: for the identity feature map on
`EuclideanSpace ℝ (Fin 2)` and the diagonal contraction `Q = (1 / 2) • 1`, `K₁ ⪯ K₀`,
`0 ≤ Q ≤ 1`, and `Q.topEigenvalue = 1 / 2`. -/
theorem kernelDominance_finTwo_witness :
    let V : EuclideanSpace ℝ (Fin 2) → ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) x
    let K₀ : Matrix (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) (ℝ →L[ℝ] ℝ) :=
      Matrix.of fun x y ↦ (V x).adjoint ∘L V y
    let Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
    let K₁ : Matrix (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) (ℝ →L[ℝ] ℝ) :=
      Matrix.of fun x y ↦ (V x).adjoint ∘L Q ∘L V y
    0 ≤ Q ∧ Q ≤ 1 ∧ K₁.PosSemidef ∧ (K₀ - K₁).PosSemidef ∧
      Q.topEigenvalue = 1 / 2 := by
  intro V K₀ Q K₁
  have hQ_eq : Q = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    ext x i
    simp [Q]
    ring
  have hQ0 : 0 ≤ Q := by
    rw [hQ_eq]
    exact smul_nonneg (by norm_num) zero_le_one
  have hQ1 : Q ≤ 1 := by
    rw [hQ_eq, ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
    refine ⟨(IsSelfAdjoint.one (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))).sub
      ((IsSelfAdjoint.of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).smul
        (IsSelfAdjoint.one (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))), fun x ↦ ?_⟩
    change 0 ≤ RCLike.re ⟪((1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
      (1 / 2 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) x, x⟫_ℝ
    rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real, RCLike.re_to_real, real_inner_self_eq_norm_sq]
    linarith [sq_nonneg ‖x‖]
  have hK₁ : K₁.PosSemidef := posSemidef_featureConj V hQ0
  have hKle : (K₀ - K₁).PosSemidef := by
    have hK₀_eq : K₀ = Matrix.of fun x y ↦ (V x).adjoint ∘L (1 : _ →L[ℝ] _) ∘L V y := by
      ext x y
      simp [K₀]
    rw [hK₀_eq]
    exact featureConj_loewner_mono V hQ1
  have htop : Q.topEigenvalue = 1 / 2 := by
    rw [ContinuousLinearMap.topEigenvalue_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨w, rfl⟩
      dsimp only
      split_ifs with hw
      · rw [hQ_eq, smul_apply, ContinuousLinearMap.id_apply,
          inner_smul_right, real_inner_self_eq_norm_sq, hw, RCLike.re_to_real]
        norm_num
      · norm_num
    · let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
      have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
      have hbdd : BddAbove (Set.range fun w : EuclideanSpace ℝ (Fin 2) ↦
          if ‖w‖ = 1 then RCLike.re ⟪w, Q w⟫_ℝ else 0) := by
        refine ⟨max ‖Q‖ 0, ?_⟩
        rintro _ ⟨w, rfl⟩
        dsimp only
        split_ifs with hw
        · have h1 : RCLike.re ⟪w, Q w⟫_ℝ ≤ ‖w‖ * ‖Q w‖ := re_inner_le_norm w (Q w)
          have h2 : ‖Q w‖ ≤ ‖Q‖ * ‖w‖ := Q.le_opNorm w
          have h3 : RCLike.re ⟪w, Q w⟫_ℝ ≤ ‖Q‖ := by
            calc RCLike.re ⟪w, Q w⟫_ℝ ≤ ‖w‖ * (‖Q‖ * ‖w‖) :=
                  h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg w))
              _ = ‖Q‖ := by rw [hw]; ring
          exact h3.trans (le_max_left _ _)
        · exact le_max_right _ _
      refine le_csSup hbdd ⟨e₀, ?_⟩
      simp [he₀_norm, hQ_eq, inner_smul_right]
  exact ⟨hQ0, hQ1, hK₁, hKle, htop⟩

/-- **Sharpness witness for extended RKHS norms**: on `Unit` with `H = ℝ`, the scalar kernels
`K₁ = 1` and `K₂ = 2` satisfy `K₁ ⪯ K₂`, `¬ ((1 : ℝ) • K₁ - K₂).PosSemidef`,
`extNorm K₂ (fun _ ↦ (1 : ℝ)) ≤ extNorm K₁ (fun _ ↦ (1 : ℝ))`, and
`extNorm 0 (fun _ ↦ (1 : ℝ)) = ⊤`. -/
theorem extNorm_sharpness_witness :
    let K₁ : Matrix Unit Unit (ℝ →L[ℝ] ℝ) := Matrix.of fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ
    let K₂ : Matrix Unit Unit (ℝ →L[ℝ] ℝ) :=
      Matrix.of fun _ _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let g : Unit → ℝ := fun _ ↦ 1
    (K₂ - K₁).PosSemidef ∧
      ¬ ((1 : ℝ) • K₁ - K₂).PosSemidef ∧
      extNorm K₂ g ≤ extNorm K₁ g ∧
      extNorm (0 : Matrix Unit Unit (ℝ →L[ℝ] ℝ)) g = ⊤ := by
  intro K₁ K₂ g
  have h12 : (K₂ - K₁).PosSemidef := by
    have heq : K₂ - K₁ = Matrix.of fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ := by
      ext _ _
      simp [K₁, K₂]
      ring
    rw [heq]
    have hid : (Matrix.of fun _ _ : Unit ↦ ContinuousLinearMap.id ℝ ℝ) =
        Matrix.of fun _ _ : Unit ↦ (ContinuousLinearMap.id ℝ ℝ).adjoint ∘L
          ContinuousLinearMap.id ℝ ℝ := by
      ext _ _
      simp only [Matrix.of_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_id,
        ContinuousLinearMap.id_apply]
    rw [hid]
    exact posSemidef_of_featureMap (fun _ : Unit ↦ ContinuousLinearMap.id ℝ ℝ)
  have hnot : ¬ ((1 : ℝ) • K₁ - K₂).PosSemidef := by
    intro hpsd
    have hre := hpsd.re_sum_kernel' (Finsupp.single () (1 : ℝ))
    simp [K₁, K₂] at hre
  have hmono : extNorm K₂ g ≤ extNorm K₁ g := extNorm_antitone_of_kernel_le h12 g
  have hzero : extNorm (0 : Matrix Unit Unit (ℝ →L[ℝ] ℝ)) g = ⊤ := by
    rw [extNorm_def, sInf_eq_top]
    rintro r ⟨c, rfl, hpsd⟩
    have hre := hpsd.re_sum_kernel' (Finsupp.single () (1 : ℝ))
    simp [g] at hre
    linarith
  exact ⟨h12, hnot, hmono, hzero⟩

end Witnesses

end RKHS
