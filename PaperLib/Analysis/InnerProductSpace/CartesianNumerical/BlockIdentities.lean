module

public import PaperLib.Analysis.InnerProductSpace.CartesianNumerical.Basic
public import Mathlib.Analysis.CStarAlgebra.Spectrum

import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# Off-Diagonal Block Identities, Normal Operators, and Square-Zero Numerical Radii

This module supplements `PaperLib.Analysis.InnerProductSpace.CartesianNumerical.Basic` with general
continuity, normality, square-zero, and off-diagonal `2 × 2` block-operator identities for
`ContinuousLinearMap.numericalRadius` and `ContinuousLinearMap.blockOp`:

1. `1`-Lipschitz continuity of `ContinuousLinearMap.numericalRadius` over any `RCLike` field `𝕜`.
2. Equality `T.numericalRadius = ‖T‖` for every bounded normal operator `[IsStarNormal T]` on a
   complete complex Hilbert space.
3. The sharp half-norm identity `T.numericalRadius = ‖T‖ / 2` for every square-zero bounded
   operator `T ^ 2 = 0` on a complex inner product space (without completeness or finite
   dimensionality).
4. Exact operator-norm formulas for off-diagonal `2 × 2` block operators `blockOp 0 B C 0` and
   `blockOp 0 B (B†) 0`, and exact numerical-radius symmetries for `blockOp 0 T T 0` and
   `blockOp 0 B (-C) 0`.
5. Concrete non-vacuity and separation witnesses on nontrivial spaces and
   `EuclideanSpace ℂ (Fin 2)`.

## Main results

* `PaperLib.ContinuousLinearMap.lipschitzWith_numericalRadius_rclike`,
  `PaperLib.ContinuousLinearMap.continuous_numericalRadius`: Lipschitz continuity of
  `numericalRadius`.
* `PaperLib.IsStarNormal.numericalRadius_eq_opNorm`: `T.numericalRadius = ‖T‖` for normal `T`.
* `PaperLib.ContinuousLinearMap.norm_inner_apply_self_le_half_opNorm_of_sq_eq_zero`,
  `PaperLib.ContinuousLinearMap.numericalRadius_eq_half_opNorm_of_sq_eq_zero`: square-zero
  numerical radius.
* `PaperLib.ContinuousLinearMap.opNorm_blockOp_offDiag`,
  `PaperLib.ContinuousLinearMap.opNorm_blockOp_offDiag_adjoint`: off-diagonal block operator norms.
* `PaperLib.ContinuousLinearMap.numericalRadius_blockOp_offDiag_self`,
  `PaperLib.ContinuousLinearMap.numericalRadius_blockOp_offDiag_neg_snd`,
  `PaperLib.ContinuousLinearMap.numericalRadius_blockOp_offDiag_neg`: off-diagonal numerical-radius
  symmetries.

## References

* Fuad Kittaneh, *A numerical radius inequality and an estimate for the numerical radius of the
  Frobenius companion matrix*, Studia Math. 158 (2003), no. 1, 11–17,
  DOI `10.4064/sm158-1-2`.
* Amer Abu-Omar and Fuad Kittaneh, *Numerical radius inequalities for $n \times n$ operator
  matrices*, Linear Algebra Appl. 468 (2015), 18–26, DOI `10.1016/j.laa.2013.09.049`.
* Mojtaba Bakherad and Khalid Shebrawi, *Upper bounds for numerical radius inequalities involving
  off-diagonal operator matrices*, Ann. Funct. Anal. 9 (2018), no. 3, 297–309,
  DOI `10.1215/20088752-2017-0029`.
* John B. Conway, *A Course in Functional Analysis*, Springer, 1985,
  DOI `10.1007/978-1-4757-3828-5`.
* Shiva Sheybani, Hamid Reza Moradi, Mohammad Sababheh, *Integral Numerical Radius and Operator
  Matrix Bounds*, arXiv:2602.14460 (2026) (source licensed under CC BY 4.0).
-/

public section

open ContinuousLinearMap
open scoped InnerProduct InnerProductSpace

namespace PaperLib.ContinuousLinearMap

section Continuity

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The numerical radius `T ↦ T.numericalRadius` is `1`-Lipschitz in the operator norm over any
`RCLike` scalar field `𝕜`. -/
theorem lipschitzWith_numericalRadius_rclike :
    LipschitzWith 1 (_root_.ContinuousLinearMap.numericalRadius (𝕜 := 𝕜) (E := E)) := by
  refine LipschitzWith.of_dist_le_mul fun A B ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
  constructor
  · have h := (A - B).numericalRadius_add_le B
    rw [sub_add_cancel] at h
    linarith [numericalRadius_le_opNorm (A - B)]
  · have h := (B - A).numericalRadius_add_le A
    rw [sub_add_cancel] at h
    rw [norm_sub_rev A B]
    linarith [numericalRadius_le_opNorm (B - A)]

/-- The numerical radius `T ↦ T.numericalRadius` is continuous on `E →L[𝕜] E`. -/
theorem continuous_numericalRadius :
    Continuous (_root_.ContinuousLinearMap.numericalRadius (𝕜 := 𝕜) (E := E)) :=
  lipschitzWith_numericalRadius_rclike.continuous

end Continuity

end PaperLib.ContinuousLinearMap

namespace PaperLib.IsStarNormal

/-- Every bounded normal operator `T : E →L[ℂ] E` on a complete complex Hilbert space satisfies
`T.numericalRadius = ‖T‖`. -/
theorem numericalRadius_eq_opNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] E) [IsStarNormal T] : T.numericalRadius = ‖T‖ := by
  refine le_antisymm T.numericalRadius_le_opNorm ?_
  have hsr : (spectralRadius ℂ T).toReal = ‖T‖ := by
    rw [_root_.IsStarNormal.spectralRadius_eq_nnNorm T, ENNReal.coe_toReal, coe_nnNorm]
  exact hsr ▸ T.toReal_spectralRadius_le_numericalRadius

end PaperLib.IsStarNormal

namespace PaperLib.ContinuousLinearMap

section SquareZero

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Quadratic-form bound for square-zero operators: if `T ^ 2 = 0` on a normed inner product
space over `ℝ` or `ℂ`, then `‖⟪x, T x⟫_𝕜‖ ≤ (‖T‖ / 2) * ‖x‖ ^ 2` for every `x : E`. -/
theorem norm_inner_apply_self_le_half_opNorm_of_sq_eq_zero {T : E →L[𝕜] E} (hT : T ^ 2 = 0)
    (x : E) : ‖⟪x, T x⟫_𝕜‖ ≤ (‖T‖ / 2) * ‖x‖ ^ 2 := by
  by_cases hTx : T x = 0
  · rw [hTx, inner_zero_right, norm_zero]
    positivity
  · have hT2 : T (T x) = 0 := by
      simpa [sq] using congrArg (fun f : E →L[𝕜] E ↦ f x) hT
    set d : ℝ := ‖T x‖ ^ 2
    have hd_pos : 0 < d := sq_pos_of_pos (norm_pos_iff.mpr hTx)
    have hd_ne : (d : 𝕜) ≠ 0 := by exact_mod_cast hd_pos.ne'
    set c : 𝕜 := ⟪T x, x⟫_𝕜 / (d : 𝕜)
    set y : E := x - c • T x
    have horth : ⟪T x, y⟫_𝕜 = 0 := by
      simp only [y, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
        ← RCLike.ofReal_pow]
      change ⟪T x, x⟫_𝕜 - c * (d : 𝕜) = 0
      rw [div_mul_cancel₀ _ hd_ne, sub_self]
    have hx_eq : x = c • T x + y := by simp [y]
    have hnorm_sq : ‖x‖ ^ 2 = ‖c • T x‖ ^ 2 + ‖y‖ ^ 2 := by
      conv_lhs => rw [hx_eq]
      have hperp : ⟪c • T x, y⟫_𝕜 = 0 := by
        rw [inner_smul_left, horth, mul_zero]
      simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (c • T x) y hperp
    have hTy : T y = T x := by
      simp [y, hT2]
    have hTx_le : ‖T x‖ ≤ ‖T‖ * ‖y‖ := by
      rw [← hTy]
      exact T.le_opNorm y
    have hcx_norm : ‖c • T x‖ * ‖T x‖ = ‖⟪x, T x⟫_𝕜‖ := by
      rw [norm_smul, mul_assoc, norm_div, RCLike.norm_ofReal, abs_of_pos hd_pos,
        show d = ‖T x‖ * ‖T x‖ by simp [d, sq],
        div_mul_cancel₀ _ (mul_ne_zero (norm_ne_zero_iff.mpr hTx) (norm_ne_zero_iff.mpr hTx)),
        norm_inner_symm]
    have ham : ‖c • T x‖ * ‖y‖ ≤ ‖x‖ ^ 2 / 2 := by
      nlinarith [sq_nonneg (‖c • T x‖ - ‖y‖), hnorm_sq]
    calc ‖⟪x, T x⟫_𝕜‖
        = ‖c • T x‖ * ‖T x‖ := hcx_norm.symm
      _ ≤ ‖c • T x‖ * (‖T‖ * ‖y‖) := mul_le_mul_of_nonneg_left hTx_le (norm_nonneg _)
      _ = ‖T‖ * (‖c • T x‖ * ‖y‖) := by ring
      _ ≤ ‖T‖ * (‖x‖ ^ 2 / 2) := mul_le_mul_of_nonneg_left ham (norm_nonneg T)
      _ = (‖T‖ / 2) * ‖x‖ ^ 2 := by ring

end SquareZero

section SquareZeroComplex

/-- Over `ℂ`, every square-zero bounded operator `T : E →L[ℂ] E` (`T ^ 2 = 0`) satisfies
`T.numericalRadius = ‖T‖ / 2`. -/
theorem numericalRadius_eq_half_opNorm_of_sq_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {T : E →L[ℂ] E} (hT : T ^ 2 = 0) :
    T.numericalRadius = ‖T‖ / 2 := by
  refine le_antisymm ?_ T.half_opNorm_le_numericalRadius
  rw [numericalRadius_le_iff (by positivity)]
  intro x hx
  simpa [hx] using norm_inner_apply_self_le_half_opNorm_of_sq_eq_zero hT x

end SquareZeroComplex

section OffDiagonalBlock

section Normed

open scoped ENNReal

variable {𝕜 E₁ E₂ F₁ F₂ : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
  [SeminormedAddCommGroup F₁] [SeminormedAddCommGroup F₂]
  [NormedSpace 𝕜 E₁] [NormedSpace 𝕜 E₂] [NormedSpace 𝕜 F₁] [NormedSpace 𝕜 F₂]

/-- Operator norm of an off-diagonal `2 × 2` block operator:
`‖blockOp 0 B C 0‖ = max ‖B‖ ‖C‖`. -/
@[simp] theorem opNorm_blockOp_offDiag (B : E₂ →L[𝕜] F₁) (C : E₁ →L[𝕜] F₂) :
    ‖blockOp (0 : E₁ →L[𝕜] F₁) B C (0 : E₂ →L[𝕜] F₂)‖ = max ‖B‖ ‖C‖ := by
  set M : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (F₁ × F₂) := blockOp 0 B C 0
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine opNorm_le_bound M (by positivity) fun x ↦ ?_
    let y : WithLp 2 (E₂ × E₁) := WithLp.toLp 2 (x.snd, x.fst)
    have hy_norm : ‖y‖ = ‖x‖ := by
      have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      rw [WithLp.prod_norm_eq_add hp, WithLp.prod_norm_eq_add hp]
      simp [y, add_comm]
    rw [← hy_norm, ← one_mul ‖M x‖]
    refine WithLp.prod_mul_norm_le_mul_norm ?_ ?_
    · simp only [one_mul, M, blockOp_apply, WithLp.toLp_fst, zero_apply, zero_add, y]
      exact (B.le_opNorm x.snd).trans
        (mul_le_mul_of_nonneg_right (le_max_left ‖B‖ ‖C‖) (norm_nonneg _))
    · simp only [one_mul, M, blockOp_apply, WithLp.toLp_snd, zero_apply, add_zero, y]
      exact (C.le_opNorm x.fst).trans
        (mul_le_mul_of_nonneg_right (le_max_right ‖B‖ ‖C‖) (norm_nonneg _))
  · simpa [M] using opNorm_blockEntry12_le M
  · simpa [M] using opNorm_blockEntry21_le M

end Normed

section Hilbert

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Operator norm of an off-diagonal adjoint block operator:
`‖blockOp 0 B (B†) 0‖ = ‖B‖`. -/
theorem opNorm_blockOp_offDiag_adjoint [CompleteSpace E] [CompleteSpace F]
    (B : E →L[𝕜] F) :
    ‖blockOp (0 : F →L[𝕜] F) B (B†) (0 : E →L[𝕜] E)‖ = ‖B‖ := by
  rw [opNorm_blockOp_offDiag, LinearIsometryEquiv.norm_map, max_self]

/-- Numerical radius of the symmetric off-diagonal block operator `[[0, T], [T, 0]]`:
`(blockOp 0 T T 0).numericalRadius = T.numericalRadius`. -/
@[simp] theorem numericalRadius_blockOp_offDiag_self (T : E →L[𝕜] E) :
    (blockOp (0 : E →L[𝕜] E) T T 0).numericalRadius = T.numericalRadius := by
  set M : WithLp 2 (E × E) →L[𝕜] WithLp 2 (E × E) := blockOp 0 T T 0
  have hinner : ∀ z : WithLp 2 (E × E),
      (2 : 𝕜) * ⟪z, M z⟫_𝕜 =
        ⟪z.fst + z.snd, T (z.fst + z.snd)⟫_𝕜 -
          ⟪z.fst - z.snd, T (z.fst - z.snd)⟫_𝕜 := fun z ↦ by
    rw [inner_blockOp_apply]
    simp only [zero_apply, inner_zero_right, zero_add, add_zero, map_add, map_sub,
      inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    ring
  refine le_antisymm ?_ ?_
  · rw [numericalRadius_le_iff T.numericalRadius_nonneg]
    intro z hz
    have hpar : ‖z.fst + z.snd‖ ^ 2 + ‖z.fst - z.snd‖ ^ 2 = 2 := by
      have hsq : ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 = 1 := by
        rw [← WithLp.prod_norm_sq_eq_of_L2, hz, one_pow]
      rw [parallelogram_law_with_norm 𝕜 z.fst z.snd, hsq, mul_one]
    have h2 : 2 * ‖⟪z, M z⟫_𝕜‖ ≤ 2 * T.numericalRadius := by
      calc 2 * ‖⟪z, M z⟫_𝕜‖
          = ‖(2 : 𝕜) * ⟪z, M z⟫_𝕜‖ := by rw [norm_mul, RCLike.norm_ofNat]
        _ = ‖⟪z.fst + z.snd, T (z.fst + z.snd)⟫_𝕜 -
              ⟪z.fst - z.snd, T (z.fst - z.snd)⟫_𝕜‖ := by rw [hinner z]
        _ ≤ ‖⟪z.fst + z.snd, T (z.fst + z.snd)⟫_𝕜‖ +
              ‖⟪z.fst - z.snd, T (z.fst - z.snd)⟫_𝕜‖ := norm_sub_le _ _
        _ ≤ T.numericalRadius * ‖z.fst + z.snd‖ ^ 2 +
              T.numericalRadius * ‖z.fst - z.snd‖ ^ 2 :=
            add_le_add (T.norm_inner_apply_self_le_numericalRadius _)
              (T.norm_inner_apply_self_le_numericalRadius _)
        _ = T.numericalRadius * (‖z.fst + z.snd‖ ^ 2 + ‖z.fst - z.snd‖ ^ 2) := by ring
        _ = 2 * T.numericalRadius := by rw [hpar]; ring
    linarith
  · rw [numericalRadius_le_iff M.numericalRadius_nonneg]
    intro x hx
    let z : WithLp 2 (E × E) := ((1 / Real.sqrt 2 : ℝ) : 𝕜) • WithLp.toLp 2 (x, x)
    have hz : ‖z‖ = 1 := by
      have hzsq : ‖z‖ ^ 2 = 1 := by
        rw [norm_smul, RCLike.norm_ofReal,
          abs_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg 2)),
          mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, hx]
        norm_num
      exact (sq_eq_sq₀ (norm_nonneg z) zero_le_one).mp (by rw [hzsq, one_pow])
    have hzx : ⟪z, M z⟫_𝕜 = ⟪x, T x⟫_𝕜 := by
      have hcoef : ((1 / Real.sqrt 2 : ℝ) : 𝕜) * ((1 / Real.sqrt 2 : ℝ) : 𝕜) * (2 : 𝕜) = 1 := by
        rw [← RCLike.ofReal_mul, ← sq, div_pow, one_pow, Real.sq_sqrt zero_le_two]
        push_cast
        ring
      have hquad : ⟪WithLp.toLp 2 (x, x), M (WithLp.toLp 2 (x, x))⟫_𝕜 =
          (2 : 𝕜) * ⟪x, T x⟫_𝕜 := by
        rw [inner_blockOp_apply]
        simp [two_mul]
      rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, hquad, ← mul_assoc,
        ← mul_assoc, hcoef, one_mul]
    simpa [hz, hzx] using M.norm_inner_apply_self_le_numericalRadius z

end Hilbert

section ComplexHilbert

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Over `ℂ`, negating the lower-left off-diagonal block preserves the numerical radius:
`(blockOp 0 B (-C) 0).numericalRadius = (blockOp 0 B C 0).numericalRadius`. -/
@[simp] theorem numericalRadius_blockOp_offDiag_neg_snd (B : E →L[ℂ] F) (C : F →L[ℂ] E) :
    (blockOp (0 : F →L[ℂ] F) B (-C) (0 : E →L[ℂ] E)).numericalRadius =
      (blockOp (0 : F →L[ℂ] F) B C (0 : E →L[ℂ] E)).numericalRadius := by
  let rot : WithLp 2 (F × E) → WithLp 2 (F × E) :=
    fun z ↦ WithLp.toLp 2 (z.fst, Complex.I • z.snd)
  have hrot_norm : ∀ z : WithLp 2 (F × E), ‖rot z‖ = ‖z‖ := fun z ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp [rot, norm_smul]
  have hrot_inner : ∀ z : WithLp 2 (F × E),
      ‖⟪rot z, blockOp (0 : F →L[ℂ] F) B C (0 : E →L[ℂ] E) (rot z)⟫_ℂ‖ =
        ‖⟪z, blockOp (0 : F →L[ℂ] F) B (-C) (0 : E →L[ℂ] E) z⟫_ℂ‖ := fun z ↦ by
    have heq : ⟪rot z, blockOp (0 : F →L[ℂ] F) B C (0 : E →L[ℂ] E) (rot z)⟫_ℂ =
        Complex.I * ⟪z, blockOp (0 : F →L[ℂ] F) B (-C) (0 : E →L[ℂ] E) z⟫_ℂ := by
      rw [inner_blockOp_apply, inner_blockOp_apply]
      simp only [rot, WithLp.toLp_fst, WithLp.toLp_snd, zero_apply, inner_zero_right, zero_add,
        add_zero, neg_apply, inner_neg_right, map_smul, inner_smul_left, inner_smul_right,
        Complex.conj_I]
      ring
    rw [heq, norm_mul, Complex.norm_I, one_mul]
  refine le_antisymm ?_ ?_
  · rw [numericalRadius_le_iff (numericalRadius_nonneg _)]
    intro z hz
    rw [← hrot_inner z]
    simpa [hrot_norm z, hz] using
      (blockOp (0 : F →L[ℂ] F) B C (0 : E →L[ℂ] E)).norm_inner_apply_self_le_numericalRadius
        (rot z)
  · rw [numericalRadius_le_iff (numericalRadius_nonneg _)]
    intro z hz
    have hrev : ‖⟪z, blockOp (0 : F →L[ℂ] F) B C (0 : E →L[ℂ] E) z⟫_ℂ‖ =
        ‖⟪rot z, blockOp (0 : F →L[ℂ] F) B (-C) (0 : E →L[ℂ] E) (rot z)⟫_ℂ‖ := by
      have heq : ⟪rot z, blockOp (0 : F →L[ℂ] F) B (-C) (0 : E →L[ℂ] E) (rot z)⟫_ℂ =
          Complex.I * ⟪z, blockOp (0 : F →L[ℂ] F) B C (0 : E →L[ℂ] E) z⟫_ℂ := by
        rw [inner_blockOp_apply, inner_blockOp_apply]
        simp only [rot, WithLp.toLp_fst, WithLp.toLp_snd, zero_apply, inner_zero_right, zero_add,
          add_zero, neg_apply, inner_neg_right, map_smul, inner_smul_left, inner_smul_right,
          Complex.conj_I]
        ring
      rw [heq, norm_mul, Complex.norm_I, one_mul]
    rw [hrev]
    simpa [hrot_norm z, hz] using
      (blockOp (0 : F →L[ℂ] F) B (-C) (0 : E →L[ℂ] E)).norm_inner_apply_self_le_numericalRadius
        (rot z)

/-- Over `ℂ`, the skew-symmetric off-diagonal block operator `[[0, T], [-T, 0]]` satisfies
`(blockOp 0 T (-T) 0).numericalRadius = T.numericalRadius`. -/
theorem numericalRadius_blockOp_offDiag_neg (T : E →L[ℂ] E) :
    (blockOp (0 : E →L[ℂ] E) T (-T) 0).numericalRadius = T.numericalRadius := by
  rw [numericalRadius_blockOp_offDiag_neg_snd, numericalRadius_blockOp_offDiag_self]

end ComplexHilbert

section Witnesses

/-- The `2 × 2` nilpotent Jordan shift `jordanShiftFinTwo` satisfies `jordanShiftFinTwo ^ 2 = 0`
and realizes `numericalRadius_eq_half_opNorm_of_sq_eq_zero` with `1 / 2 = 1 / 2`. -/
theorem jordanShiftFinTwo_sq_eq_zero :
    jordanShiftFinTwo ^ 2 = 0 ∧
      jordanShiftFinTwo.numericalRadius = ‖jordanShiftFinTwo‖ / 2 := by
  have hsq : jordanShiftFinTwo ^ 2 = 0 := by
    ext x
    have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
    have h10 : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℂ), EuclideanSpace.single 0 1⟫_ℂ = 0 :=
      horth.2 (by decide)
    rw [sq, _root_.ContinuousLinearMap.mul_def, comp_apply, zero_apply]
    simp only [jordanShiftFinTwo_def, InnerProductSpace.rankOne_apply, inner_smul_right, h10,
      mul_zero, zero_smul, PiLp.zero_apply]
  exact ⟨hsq, numericalRadius_eq_half_opNorm_of_sq_eq_zero hsq⟩

/-- On any nontrivial complete complex Hilbert space `E`, `I • (1 : E →L[ℂ] E)` is normal, not
self-adjoint, and satisfies `T.numericalRadius = ‖T‖ = 1`. -/
theorem exists_isStarNormal_not_isSelfAdjoint_numericalRadius_eq_opNorm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E] :
    ∃ T : E →L[ℂ] E, IsStarNormal T ∧ ¬ IsSelfAdjoint T ∧
      T.numericalRadius = ‖T‖ ∧ ‖T‖ = 1 := by
  let T : E →L[ℂ] E := Complex.I • (1 : E →L[ℂ] E)
  have hnorm : IsStarNormal T := by
    refine ⟨?_⟩
    rw [Commute, SemiconjBy, star_eq_adjoint, map_smulₛₗ, adjoint_one,
      starRingEnd_apply, Complex.star_def, Complex.conj_I]
    simp [T]
  have hnsa : ¬ IsSelfAdjoint T := by
    intro hsa
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hv' := DFunLike.congr_fun hsa.adjoint_eq v
    have hadj : T.adjoint = (-Complex.I) • (1 : E →L[ℂ] E) := by
      rw [show T = Complex.I • (1 : E →L[ℂ] E) from rfl, map_smulₛₗ, adjoint_one,
        starRingEnd_apply, Complex.star_def, Complex.conj_I, neg_smul]
    rw [hadj] at hv'
    simp only [T, smul_apply, one_apply_eq_self] at hv'
    have h2 : (2 * Complex.I) • v = 0 := by
      have : Complex.I • v + Complex.I • v = 0 := by
        calc Complex.I • v + Complex.I • v
            = -((-Complex.I) • v) + Complex.I • v := by rw [neg_smul, neg_neg]
          _ = -(Complex.I • v) + Complex.I • v := by rw [← hv']
          _ = 0 := neg_add_cancel _
      rwa [← two_smul ℂ, smul_smul] at this
    rcases smul_eq_zero.mp h2 with hI | hv0
    · exact Complex.I_ne_zero (by simp at hI)
    · exact hv hv0
  have hTnorm : ‖T‖ = 1 := by
    simp [T, norm_smul]
  exact ⟨T, hnorm, hnsa, PaperLib.IsStarNormal.numericalRadius_eq_opNorm T, hTnorm⟩

/-- Concrete off-diagonal block witness on any nontrivial complex inner product space `E`:
`blockOp 0 (I • 1) (-(I • 1)) 0` has operator norm `1` and numerical radius `1`. -/
theorem exists_opNorm_and_numericalRadius_blockOp_offDiag_neg_eq_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E] :
    ∃ T : E →L[ℂ] E,
      ‖blockOp (0 : E →L[ℂ] E) T (-T) 0‖ = 1 ∧
        (blockOp (0 : E →L[ℂ] E) T (-T) 0).numericalRadius = 1 := by
  let T : E →L[ℂ] E := Complex.I • (1 : E →L[ℂ] E)
  refine ⟨T, ?_, ?_⟩
  · simp [T, norm_smul]
  · rw [numericalRadius_blockOp_offDiag_neg]
    simp [T, numericalRadius_smul]

end Witnesses

end OffDiagonalBlock

end PaperLib.ContinuousLinearMap
