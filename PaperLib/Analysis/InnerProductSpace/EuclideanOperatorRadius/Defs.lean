module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Multivariable Euclidean Operator Radius and Norm: Definitions and Dragomir's Theorem

This module develops the foundational definitions, variational characterizations, homogeneous
scaling bounds, and Dragomir's dual unit-sphere representation for the multivariable Euclidean
operator radius `w_e(T)` and Euclidean operator norm `‖T‖_e` of finite operator families over
`RCLike 𝕜` (`ℝ` or `ℂ`), together with their binary pair specializations:

1. **Definitions, boundedness, sign invariance, and variational characterizations**:
   `ContinuousLinearMap.euclideanOpRadius`, `ContinuousLinearMap.euclideanOpNorm`,
   `ContinuousLinearMap.euclideanOpRadiusPair`, and `ContinuousLinearMap.euclideanOpNormPair`,
   together with unfolding lemmas, boundedness, nonnegativity, sign invariance, scalar-ball and
   unit-sphere `≤ r` and `^ 2 ≤ r` characterizations, and pointwise quadratic scaling bounds.
2. **Dragomir's unit-sphere representation and bilinear scaling bounds**:
   `ContinuousLinearMap.euclideanOpNorm_eq_sSup_unit_sphere` and its binary specialization
   `ContinuousLinearMap.euclideanOpNormPair_eq_sSup_unit_sphere`, handling degenerate seminormed
   inner product spaces and empty index sets uniformly, followed by unit-sphere `≤ r` and
   `^ 2 ≤ r` characterizations and pointwise bilinear scaling bounds.

## Main declarations

* `ContinuousLinearMap.euclideanOpRadius`, `ContinuousLinearMap.euclideanOpNorm`,
  `ContinuousLinearMap.euclideanOpRadiusPair`, `ContinuousLinearMap.euclideanOpNormPair`:
  Euclidean operator radius, Euclidean operator norm, and binary pair specializations.
* `ContinuousLinearMap.bddAbove_euclideanOpRadius_image`,
  `ContinuousLinearMap.bddAbove_euclideanOpNorm_image`,
  `ContinuousLinearMap.euclideanOpRadius_nonneg`, `ContinuousLinearMap.euclideanOpNorm_nonneg`,
  `ContinuousLinearMap.euclideanOpRadius_neg`, `ContinuousLinearMap.euclideanOpNorm_neg`,
  `ContinuousLinearMap.norm_sum_smul_le_euclideanOpNorm`,
  `ContinuousLinearMap.euclideanOpNorm_le_iff_of_closedBall`: boundedness, nonnegativity, sign
  invariance, and scalar-ball bounds.
* `ContinuousLinearMap.euclideanOpRadius_le_iff`,
  `ContinuousLinearMap.euclideanOpRadius_sq_le_iff`,
  `ContinuousLinearMap.euclideanOpRadiusPair_le_iff`,
  `ContinuousLinearMap.euclideanOpRadiusPair_sq_le_iff`,
  `ContinuousLinearMap.sqrt_sum_norm_inner_sq_le_euclideanOpRadius`,
  `ContinuousLinearMap.sum_norm_inner_sq_le_euclideanOpRadius_sq`,
  `ContinuousLinearMap.norm_inner_sq_add_le_euclideanOpRadiusPair_sq`: unit-sphere
  characterizations and homogeneous quadratic scaling for `euclideanOpRadius`.
* `ContinuousLinearMap.bddAbove_euclideanOpNorm_unit_sphere`,
  `ContinuousLinearMap.euclideanOpNorm_eq_sSup_unit_sphere`,
  `ContinuousLinearMap.euclideanOpNormPair_eq_sSup_unit_sphere`: Dragomir's unit-sphere
  representation of the Euclidean operator norm.
* `ContinuousLinearMap.euclideanOpNorm_le_iff`,
  `ContinuousLinearMap.euclideanOpNorm_sq_le_iff`,
  `ContinuousLinearMap.euclideanOpNormPair_le_iff`,
  `ContinuousLinearMap.euclideanOpNormPair_sq_le_iff`,
  `ContinuousLinearMap.sqrt_sum_norm_inner_sq_le_euclideanOpNorm`,
  `ContinuousLinearMap.sum_norm_inner_sq_le_euclideanOpNorm_sq`,
  `ContinuousLinearMap.norm_inner_sq_add_le_euclideanOpNormPair_sq`: unit-sphere
  characterizations and bilinear scaling bounds for `euclideanOpNorm`.

## References

* Mohammad Sababheh, Hamid Reza Moradi, *Numerical Radius Bounds via the Euclidean Operator
  Radius and Norm*, arXiv:2310.03966 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

section UnitNormalize

private noncomputable def unitVec {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (x : E) : E := ((‖x‖ : 𝕜)⁻¹) • x

private lemma norm_unitVec {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {x : E} (hx : ‖x‖ ≠ 0) : ‖unitVec (𝕜 := 𝕜) x‖ = 1 := by
  rw [unitVec, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ hx]

private lemma smul_unitVec {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {x : E} (hx : ‖x‖ ≠ 0) :
    (‖x‖ : 𝕜) • unitVec (𝕜 := 𝕜) x = x := by
  have hne : (‖x‖ : 𝕜) ≠ 0 := by exact_mod_cast hx
  rw [unitVec, smul_smul, mul_inv_cancel₀ hne, one_smul]

private lemma norm_inner_unitVec_self {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {x : E} (hx : ‖x‖ ≠ 0) :
    ‖⟪unitVec (𝕜 := 𝕜) x, x⟫_𝕜‖ = ‖x‖ := by
  rw [unitVec, inner_smul_left, RCLike.conj_inv, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K,
    norm_mul, norm_inv, RCLike.norm_ofReal, abs_norm, norm_pow, RCLike.norm_ofReal, abs_norm, sq,
    ← mul_assoc, inv_mul_cancel₀ hx, one_mul]

private lemma sum_norm_inner_sq_eq_zero_of_norm_right_eq_zero {𝕜 E F ι : Type*} [RCLike 𝕜]
    [Fintype ι] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (T : ι → E →L[𝕜] F) {x : E} (hx : ‖x‖ = 0) (y : F) :
    ∑ i : ι, ‖⟪y, T i x⟫_𝕜‖ ^ 2 = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h0 : ‖⟪y, T i x⟫_𝕜‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    calc ‖⟪y, T i x⟫_𝕜‖
        ≤ ‖y‖ * ‖T i x‖ := norm_inner_le_norm y (T i x)
      _ ≤ ‖y‖ * (‖T i‖ * ‖x‖) := mul_le_mul_of_nonneg_left ((T i).le_opNorm x) (norm_nonneg y)
      _ = 0 := by rw [hx, mul_zero, mul_zero]
  rw [h0, sq, mul_zero]

private lemma sum_norm_inner_sq_eq_zero_of_norm_left_eq_zero {𝕜 E F ι : Type*} [RCLike 𝕜]
    [Fintype ι] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (T : ι → E →L[𝕜] F) (x : E) {y : F} (hy : ‖y‖ = 0) :
    ∑ i : ι, ‖⟪y, T i x⟫_𝕜‖ ^ 2 = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h0 : ‖⟪y, T i x⟫_𝕜‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    calc ‖⟪y, T i x⟫_𝕜‖
        ≤ ‖y‖ * ‖T i x‖ := norm_inner_le_norm y (T i x)
      _ = 0 := by rw [hy, zero_mul]
  rw [h0, sq, mul_zero]

end UnitNormalize

/-! ### Definitions, Boundedness, and Variational Characterizations -/

section RadiusDef

variable {𝕜 E ι : Type*} [RCLike 𝕜] [Fintype ι]
  [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The *Euclidean operator radius* `w_e(T)` of a finite family `T : ι → E →L[𝕜] E` on a
seminormed inner product space, defined as the supremum of `√(∑ i, ‖⟪x, T i x⟫_𝕜‖ ^ 2)` over
unit vectors `x` (equal to `0` when the unit sphere is empty). -/
noncomputable def euclideanOpRadius (T : ι → E →L[𝕜] E) : ℝ :=
  sSup ((fun x : E ↦ √(∑ i : ι, ‖⟪x, T i x⟫_𝕜‖ ^ 2)) '' Metric.sphere (0 : E) 1)

/-- Definitional unfolding of `ContinuousLinearMap.euclideanOpRadius`. -/
theorem euclideanOpRadius_def (T : ι → E →L[𝕜] E) :
    euclideanOpRadius T =
      sSup ((fun x : E ↦ √(∑ i : ι, ‖⟪x, T i x⟫_𝕜‖ ^ 2)) '' Metric.sphere (0 : E) 1) := by
  rfl

/-- The binary *Euclidean operator radius* `w_e(A, B)` of a pair `(A, B)` of continuous linear
endomorphisms, defined as `euclideanOpRadius ![A, B]`. -/
noncomputable def euclideanOpRadiusPair (A B : E →L[𝕜] E) : ℝ :=
  euclideanOpRadius ![A, B]

/-- Definitional unfolding of `ContinuousLinearMap.euclideanOpRadiusPair`. -/
theorem euclideanOpRadiusPair_def (A B : E →L[𝕜] E) :
    euclideanOpRadiusPair A B = euclideanOpRadius ![A, B] := by
  rfl

/-- Unit-sphere supremum formula for the binary Euclidean operator radius. -/
theorem euclideanOpRadiusPair_eq_sSup (A B : E →L[𝕜] E) :
    euclideanOpRadiusPair A B =
      sSup ((fun x : E ↦ √(‖⟪x, A x⟫_𝕜‖ ^ 2 + ‖⟪x, B x⟫_𝕜‖ ^ 2)) '' Metric.sphere (0 : E) 1) := by
  simp [euclideanOpRadiusPair_def, euclideanOpRadius_def, Fin.sum_univ_two]

/-- The image of `x ↦ √(∑ i, ‖⟪x, T i x⟫_𝕜‖ ^ 2)` on the unit sphere is bounded above. -/
theorem bddAbove_euclideanOpRadius_image (T : ι → E →L[𝕜] E) :
    BddAbove ((fun x : E ↦ √(∑ i : ι, ‖⟪x, T i x⟫_𝕜‖ ^ 2)) '' Metric.sphere (0 : E) 1) := by
  refine ⟨√(∑ i : ι, ‖T i‖ ^ 2), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_sphere, dist_zero_right] at hx
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  calc ‖⟪x, T i x⟫_𝕜‖
      ≤ ‖x‖ * ‖T i x‖ := norm_inner_le_norm x (T i x)
    _ ≤ ‖x‖ * (‖T i‖ * ‖x‖) := mul_le_mul_of_nonneg_left ((T i).le_opNorm x) (norm_nonneg x)
    _ = ‖T i‖ := by rw [hx, mul_one, one_mul]

/-- The Euclidean operator radius of any finite operator family is nonnegative. -/
theorem euclideanOpRadius_nonneg (T : ι → E →L[𝕜] E) : 0 ≤ euclideanOpRadius T := by
  rw [euclideanOpRadius_def]
  exact Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _)

/-- The binary Euclidean operator radius `euclideanOpRadiusPair A B` is nonnegative. -/
theorem euclideanOpRadiusPair_nonneg (A B : E →L[𝕜] E) : 0 ≤ euclideanOpRadiusPair A B := by
  rw [euclideanOpRadiusPair_def]
  exact euclideanOpRadius_nonneg ![A, B]

/-- Negating an operator family preserves `euclideanOpRadius`. -/
@[simp] theorem euclideanOpRadius_neg (T : ι → E →L[𝕜] E) :
    euclideanOpRadius (-T) = euclideanOpRadius T := by
  simp only [euclideanOpRadius_def, Pi.neg_apply, neg_apply, inner_neg_right, norm_neg]

/-- Negating the left operator preserves `euclideanOpRadiusPair`. -/
@[simp] theorem euclideanOpRadiusPair_neg_left (A B : E →L[𝕜] E) :
    euclideanOpRadiusPair (-A) B = euclideanOpRadiusPair A B := by
  simp only [euclideanOpRadiusPair_eq_sSup, neg_apply, inner_neg_right, norm_neg]

/-- Negating the right operator preserves `euclideanOpRadiusPair`. -/
@[simp] theorem euclideanOpRadiusPair_neg_right (A B : E →L[𝕜] E) :
    euclideanOpRadiusPair A (-B) = euclideanOpRadiusPair A B := by
  simp only [euclideanOpRadiusPair_eq_sSup, neg_apply, inner_neg_right, norm_neg]

/-- For `0 ≤ r`, `euclideanOpRadius T ≤ r` iff `√(∑ i, ‖⟪x, T i x⟫_𝕜‖ ^ 2) ≤ r` for all unit
vectors `x : E`. -/
theorem euclideanOpRadius_le_iff {T : ι → E →L[𝕜] E} {r : ℝ} (hr : 0 ≤ r) :
    euclideanOpRadius T ≤ r ↔
      ∀ x : E, ‖x‖ = 1 → √(∑ i : ι, ‖⟪x, T i x⟫_𝕜‖ ^ 2) ≤ r := by
  rw [euclideanOpRadius_def]
  refine ⟨fun h x hx ↦ ?_, fun h ↦ Real.sSup_le ?_ hr⟩
  · exact (le_csSup (bddAbove_euclideanOpRadius_image T) ⟨x, by simpa using hx, rfl⟩).trans h
  · rintro _ ⟨x, hx, rfl⟩
    exact h x (by simpa using hx)

/-- For `0 ≤ r`, `euclideanOpRadius T ^ 2 ≤ r` iff `∑ i, ‖⟪x, T i x⟫_𝕜‖ ^ 2 ≤ r` for all unit
vectors `x : E`. -/
theorem euclideanOpRadius_sq_le_iff {T : ι → E →L[𝕜] E} {r : ℝ} (hr : 0 ≤ r) :
    euclideanOpRadius T ^ 2 ≤ r ↔
      ∀ x : E, ‖x‖ = 1 → ∑ i : ι, ‖⟪x, T i x⟫_𝕜‖ ^ 2 ≤ r := by
  rw [← Real.le_sqrt (euclideanOpRadius_nonneg T) hr,
    euclideanOpRadius_le_iff (Real.sqrt_nonneg r)]
  refine forall₂_congr fun x _ ↦ ?_
  rw [Real.sqrt_le_sqrt_iff hr]

/-- For `0 ≤ r`, `euclideanOpRadiusPair A B ≤ r` iff
`√(‖⟪x, A x⟫_𝕜‖ ^ 2 + ‖⟪x, B x⟫_𝕜‖ ^ 2) ≤ r` for all unit vectors `x : E`. -/
theorem euclideanOpRadiusPair_le_iff {A B : E →L[𝕜] E} {r : ℝ} (hr : 0 ≤ r) :
    euclideanOpRadiusPair A B ≤ r ↔
      ∀ x : E, ‖x‖ = 1 → √(‖⟪x, A x⟫_𝕜‖ ^ 2 + ‖⟪x, B x⟫_𝕜‖ ^ 2) ≤ r := by
  rw [euclideanOpRadiusPair_def, euclideanOpRadius_le_iff hr]
  simp [Fin.sum_univ_two]

/-- For `0 ≤ r`, `euclideanOpRadiusPair A B ^ 2 ≤ r` iff
`‖⟪x, A x⟫_𝕜‖ ^ 2 + ‖⟪x, B x⟫_𝕜‖ ^ 2 ≤ r` for all unit vectors `x : E`. -/
theorem euclideanOpRadiusPair_sq_le_iff {A B : E →L[𝕜] E} {r : ℝ} (hr : 0 ≤ r) :
    euclideanOpRadiusPair A B ^ 2 ≤ r ↔
      ∀ x : E, ‖x‖ = 1 → ‖⟪x, A x⟫_𝕜‖ ^ 2 + ‖⟪x, B x⟫_𝕜‖ ^ 2 ≤ r := by
  rw [euclideanOpRadiusPair_def, euclideanOpRadius_sq_le_iff hr]
  simp [Fin.sum_univ_two]

/-- Pointwise quadratic scaling bound for `euclideanOpRadius`:
`√(∑ i, ‖⟪x, T i x⟫_𝕜‖ ^ 2) ≤ euclideanOpRadius T * ‖x‖ ^ 2` for every `x : E`. -/
theorem sqrt_sum_norm_inner_sq_le_euclideanOpRadius (T : ι → E →L[𝕜] E) (x : E) :
    √(∑ i : ι, ‖⟪x, T i x⟫_𝕜‖ ^ 2) ≤ euclideanOpRadius T * ‖x‖ ^ 2 := by
  by_cases hx : ‖x‖ = 0
  · rw [sum_norm_inner_sq_eq_zero_of_norm_right_eq_zero T hx x, Real.sqrt_zero, hx, sq, mul_zero,
      mul_zero]
  · set u : E := unitVec (𝕜 := 𝕜) x
    have hu : ‖u‖ = 1 := norm_unitVec (𝕜 := 𝕜) hx
    have hxu : x = (‖x‖ : 𝕜) • u := (smul_unitVec (𝕜 := 𝕜) hx).symm
    have hinner : ∀ i : ι, ‖⟪x, T i x⟫_𝕜‖ = ‖x‖ ^ 2 * ‖⟪u, T i u⟫_𝕜‖ := fun i ↦ by
      conv_lhs => rw [hxu]
      rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
        show (‖x‖ : 𝕜) * ((‖x‖ : 𝕜) * ⟪u, T i u⟫_𝕜) = ((‖x‖ : 𝕜) ^ 2) * ⟪u, T i u⟫_𝕜 by ring,
        norm_mul, norm_pow, RCLike.norm_ofReal, abs_norm]
    have hsqrt : √(∑ i : ι, ‖⟪x, T i x⟫_𝕜‖ ^ 2) =
        ‖x‖ ^ 2 * √(∑ i : ι, ‖⟪u, T i u⟫_𝕜‖ ^ 2) := by
      simp_rw [hinner, mul_pow, ← Finset.mul_sum]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
    have hle : √(∑ i : ι, ‖⟪u, T i u⟫_𝕜‖ ^ 2) ≤ euclideanOpRadius T :=
      (euclideanOpRadius_le_iff (euclideanOpRadius_nonneg T)).mp le_rfl u hu
    rw [hsqrt, mul_comm]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- Squared pointwise quadratic scaling bound for `euclideanOpRadius`:
`∑ i, ‖⟪x, T i x⟫_𝕜‖ ^ 2 ≤ euclideanOpRadius T ^ 2 * ‖x‖ ^ 4` for every `x : E`. -/
theorem sum_norm_inner_sq_le_euclideanOpRadius_sq (T : ι → E →L[𝕜] E) (x : E) :
    ∑ i : ι, ‖⟪x, T i x⟫_𝕜‖ ^ 2 ≤ euclideanOpRadius T ^ 2 * ‖x‖ ^ 4 := by
  have h := sqrt_sum_norm_inner_sq_le_euclideanOpRadius T x
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_pow, ← pow_mul] at hsq

/-- Pointwise quadratic scaling bound for `euclideanOpRadiusPair`:
`‖⟪x, A x⟫_𝕜‖ ^ 2 + ‖⟪x, B x⟫_𝕜‖ ^ 2 ≤ euclideanOpRadiusPair A B ^ 2 * ‖x‖ ^ 4` for all `x : E`. -/
theorem norm_inner_sq_add_le_euclideanOpRadiusPair_sq (A B : E →L[𝕜] E) (x : E) :
    ‖⟪x, A x⟫_𝕜‖ ^ 2 + ‖⟪x, B x⟫_𝕜‖ ^ 2 ≤ euclideanOpRadiusPair A B ^ 2 * ‖x‖ ^ 4 := by
  simpa [euclideanOpRadiusPair_def, Fin.sum_univ_two] using
    sum_norm_inner_sq_le_euclideanOpRadius_sq ![A, B] x

end RadiusDef

section NormDef

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [Fintype ι]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The *Euclidean operator norm* `‖T‖_e` of a finite family `T : ι → E →L[𝕜] F`, defined as the
supremum of `‖∑ i, c.ofLp i • T i‖` over the closed unit ball of `EuclideanSpace 𝕜 ι`. -/
noncomputable def euclideanOpNorm (T : ι → E →L[𝕜] F) : ℝ :=
  sSup ((fun c : EuclideanSpace 𝕜 ι ↦ ‖∑ i : ι, c.ofLp i • T i‖) ''
    Metric.closedBall (0 : EuclideanSpace 𝕜 ι) 1)

/-- Definitional unfolding of `ContinuousLinearMap.euclideanOpNorm`. -/
theorem euclideanOpNorm_def (T : ι → E →L[𝕜] F) :
    euclideanOpNorm T =
      sSup ((fun c : EuclideanSpace 𝕜 ι ↦ ‖∑ i : ι, c.ofLp i • T i‖) ''
        Metric.closedBall (0 : EuclideanSpace 𝕜 ι) 1) := by
  rfl

/-- Membership in the closed unit ball of `EuclideanSpace 𝕜 ι` is equivalent to the `ℓ²` bound
`∑ i, ‖c.ofLp i‖ ^ 2 ≤ 1`. -/
theorem mem_closedBall_euclideanSpace_one_iff {c : EuclideanSpace 𝕜 ι} :
    c ∈ Metric.closedBall (0 : EuclideanSpace 𝕜 ι) 1 ↔ ∑ i : ι, ‖c.ofLp i‖ ^ 2 ≤ 1 := by
  rw [Metric.mem_closedBall, dist_zero_right,
    ← pow_le_one_iff_of_nonneg (norm_nonneg c) two_ne_zero, EuclideanSpace.norm_sq_eq]

/-- The binary *Euclidean operator norm* `‖(A, B)‖_e` of a pair `(A, B)`, defined as
`euclideanOpNorm ![A, B]`. -/
noncomputable def euclideanOpNormPair (A B : E →L[𝕜] F) : ℝ :=
  euclideanOpNorm ![A, B]

/-- Definitional unfolding of `ContinuousLinearMap.euclideanOpNormPair`. -/
theorem euclideanOpNormPair_def (A B : E →L[𝕜] F) :
    euclideanOpNormPair A B = euclideanOpNorm ![A, B] := by
  rfl

/-- Scalar-ball supremum formula for the binary Euclidean operator norm. -/
theorem euclideanOpNormPair_eq_sSup_ball (A B : E →L[𝕜] F) :
    euclideanOpNormPair A B =
      sSup {‖c₁ • A + c₂ • B‖ | (c₁ : 𝕜) (c₂ : 𝕜) (_ : ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 ≤ 1)} := by
  rw [euclideanOpNormPair_def, euclideanOpNorm_def]
  congr 1
  ext r
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [mem_closedBall_euclideanSpace_one_iff, Fin.sum_univ_two] at hc
    refine ⟨c.ofLp 0, c.ofLp 1, hc, ?_⟩
    simp [Fin.sum_univ_two]
  · rintro ⟨c₁, c₂, hc, rfl⟩
    refine ⟨WithLp.toLp 2 ![c₁, c₂], ?_, ?_⟩
    · rw [mem_closedBall_euclideanSpace_one_iff, Fin.sum_univ_two]
      simpa using hc
    · simp [Fin.sum_univ_two]

/-- The image of `c ↦ ‖∑ i, c.ofLp i • T i‖` on the closed unit ball is bounded above. -/
theorem bddAbove_euclideanOpNorm_image (T : ι → E →L[𝕜] F) :
    BddAbove ((fun c : EuclideanSpace 𝕜 ι ↦ ‖∑ i : ι, c.ofLp i • T i‖) ''
      Metric.closedBall (0 : EuclideanSpace 𝕜 ι) 1) := by
  refine ⟨√(∑ i : ι, ‖T i‖ ^ 2), ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  rw [mem_closedBall_euclideanSpace_one_iff] at hc
  refine Real.le_sqrt_of_sq_le ?_
  calc ‖∑ i : ι, c.ofLp i • T i‖ ^ 2
      ≤ (∑ i : ι, ‖c.ofLp i‖ * ‖T i‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_smul (c.ofLp i) (T i)).le)
    _ ≤ (∑ i : ι, ‖c.ofLp i‖ ^ 2) * ∑ i : ι, ‖T i‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖c.ofLp i‖) (fun i ↦ ‖T i‖)
    _ ≤ 1 * ∑ i : ι, ‖T i‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = ∑ i : ι, ‖T i‖ ^ 2 := one_mul _

/-- The Euclidean operator norm of any finite operator family is nonnegative. -/
theorem euclideanOpNorm_nonneg (T : ι → E →L[𝕜] F) : 0 ≤ euclideanOpNorm T := by
  rw [euclideanOpNorm_def]
  exact Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)

/-- The binary Euclidean operator norm `euclideanOpNormPair A B` is nonnegative. -/
theorem euclideanOpNormPair_nonneg (A B : E →L[𝕜] F) : 0 ≤ euclideanOpNormPair A B := by
  rw [euclideanOpNormPair_def]
  exact euclideanOpNorm_nonneg ![A, B]

/-- Negating an operator family preserves `euclideanOpNorm`. -/
@[simp] theorem euclideanOpNorm_neg (T : ι → E →L[𝕜] F) :
    euclideanOpNorm (-T) = euclideanOpNorm T := by
  have h : ∀ c : EuclideanSpace 𝕜 ι,
      ‖∑ i : ι, c.ofLp i • (-T) i‖ = ‖∑ i : ι, c.ofLp i • T i‖ := fun c ↦ by
    simp only [Pi.neg_apply, smul_neg, Finset.sum_neg_distrib, norm_neg]
  simp only [euclideanOpNorm_def, h]

/-- Negating the left operator preserves `euclideanOpNormPair`. -/
@[simp] theorem euclideanOpNormPair_neg_left (A B : E →L[𝕜] F) :
    euclideanOpNormPair (-A) B = euclideanOpNormPair A B := by
  rw [euclideanOpNormPair_eq_sSup_ball, euclideanOpNormPair_eq_sSup_ball]
  congr 1; ext r; constructor
  · rintro ⟨c₁, c₂, hc, rfl⟩
    refine ⟨-c₁, c₂, by simpa using hc, by simp [neg_smul, smul_neg]⟩
  · rintro ⟨c₁, c₂, hc, rfl⟩
    refine ⟨-c₁, c₂, by simpa using hc, by simp [neg_smul, smul_neg]⟩

/-- Negating the right operator preserves `euclideanOpNormPair`. -/
@[simp] theorem euclideanOpNormPair_neg_right (A B : E →L[𝕜] F) :
    euclideanOpNormPair A (-B) = euclideanOpNormPair A B := by
  rw [euclideanOpNormPair_eq_sSup_ball, euclideanOpNormPair_eq_sSup_ball]
  congr 1; ext r; constructor
  · rintro ⟨c₁, c₂, hc, rfl⟩
    refine ⟨c₁, -c₂, by simpa using hc, by simp [neg_smul, smul_neg]⟩
  · rintro ⟨c₁, c₂, hc, rfl⟩
    refine ⟨c₁, -c₂, by simpa using hc, by simp [neg_smul, smul_neg]⟩

/-- Scalar-ball bound: for `c : EuclideanSpace 𝕜 ι` satisfying `∑ i, ‖c.ofLp i‖ ^ 2 ≤ 1`,
`‖∑ i, c.ofLp i • T i‖ ≤ euclideanOpNorm T`. -/
theorem norm_sum_smul_le_euclideanOpNorm (T : ι → E →L[𝕜] F) {c : EuclideanSpace 𝕜 ι}
    (hc : ∑ i : ι, ‖c.ofLp i‖ ^ 2 ≤ 1) :
    ‖∑ i : ι, c.ofLp i • T i‖ ≤ euclideanOpNorm T := by
  rw [euclideanOpNorm_def]
  exact le_csSup (bddAbove_euclideanOpNorm_image T)
    ⟨c, mem_closedBall_euclideanSpace_one_iff.mpr hc, rfl⟩

/-- Binary scalar-ball bound: for `c₁, c₂ : 𝕜` satisfying `‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 ≤ 1`,
`‖c₁ • A + c₂ • B‖ ≤ euclideanOpNormPair A B`. -/
theorem norm_smul_add_smul_le_euclideanOpNormPair (A B : E →L[𝕜] F) {c₁ c₂ : 𝕜}
    (hc : ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 ≤ 1) :
    ‖c₁ • A + c₂ • B‖ ≤ euclideanOpNormPair A B := by
  have h := norm_sum_smul_le_euclideanOpNorm ![A, B] (c := WithLp.toLp 2 ![c₁, c₂])
    (by simpa [Fin.sum_univ_two] using hc)
  simpa [euclideanOpNormPair_def, Fin.sum_univ_two] using h

/-- Scalar-ball upper-bound characterization of `euclideanOpNorm`: for `0 ≤ r`,
`euclideanOpNorm T ≤ r` iff `‖∑ i, c.ofLp i • T i‖ ≤ r` for every `c : EuclideanSpace 𝕜 ι` with
`∑ i, ‖c.ofLp i‖ ^ 2 ≤ 1`. -/
theorem euclideanOpNorm_le_iff_of_closedBall {T : ι → E →L[𝕜] F} {r : ℝ} (hr : 0 ≤ r) :
    euclideanOpNorm T ≤ r ↔
      ∀ c : EuclideanSpace 𝕜 ι, ∑ i : ι, ‖c.ofLp i‖ ^ 2 ≤ 1 →
        ‖∑ i : ι, c.ofLp i • T i‖ ≤ r := by
  refine ⟨fun h c hc ↦ (norm_sum_smul_le_euclideanOpNorm T hc).trans h, fun h ↦ ?_⟩
  rw [euclideanOpNorm_def]
  refine Real.sSup_le ?_ hr
  rintro _ ⟨c, hc, rfl⟩
  exact h c (mem_closedBall_euclideanSpace_one_iff.mp hc)

end NormDef

/-! ### Dragomir's Unit-Sphere Representation and Bilinear Scaling Bounds -/

section DragomirUnitSphere

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [Fintype ι]
  [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The image of `(x, y) ↦ √(∑ i, ‖⟪y, T i x⟫_𝕜‖ ^ 2)` on the product of unit spheres in `E`
and `F` is bounded above. -/
theorem bddAbove_euclideanOpNorm_unit_sphere (T : ι → E →L[𝕜] F) :
    BddAbove ((fun p : E × F ↦ √(∑ i : ι, ‖⟪p.2, T i p.1⟫_𝕜‖ ^ 2)) ''
      (Metric.sphere (0 : E) 1 ×ˢ Metric.sphere (0 : F) 1)) := by
  refine ⟨√(∑ i : ι, ‖T i‖ ^ 2), ?_⟩
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  rw [Metric.mem_sphere, dist_zero_right] at hx hy
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  calc ‖⟪y, T i x⟫_𝕜‖
      ≤ ‖y‖ * ‖T i x‖ := norm_inner_le_norm y (T i x)
    _ ≤ ‖y‖ * (‖T i‖ * ‖x‖) := mul_le_mul_of_nonneg_left ((T i).le_opNorm x) (norm_nonneg y)
    _ = ‖T i‖ := by rw [hx, hy, mul_one, one_mul]

/-- **Dragomir's unit-sphere representation of the Euclidean operator norm**:
`euclideanOpNorm T = sSup ((fun p : E × F ↦ √(∑ i, ‖⟪p.2, T i p.1⟫_𝕜‖ ^ 2)) ''
  (sphere 0 1 ×ˢ sphere 0 1))`. -/
theorem euclideanOpNorm_eq_sSup_unit_sphere (T : ι → E →L[𝕜] F) :
    euclideanOpNorm T =
      sSup ((fun p : E × F ↦ √(∑ i : ι, ‖⟪p.2, T i p.1⟫_𝕜‖ ^ 2)) ''
        (Metric.sphere (0 : E) 1 ×ˢ Metric.sphere (0 : F) 1)) := by
  set R : ℝ := sSup ((fun p : E × F ↦ √(∑ i : ι, ‖⟪p.2, T i p.1⟫_𝕜‖ ^ 2)) ''
    (Metric.sphere (0 : E) 1 ×ˢ Metric.sphere (0 : F) 1))
  have hR_nn : 0 ≤ R := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _)
  have hR_bdd := bddAbove_euclideanOpNorm_unit_sphere T
  refine le_antisymm ?_ ?_
  · rw [euclideanOpNorm_le_iff_of_closedBall hR_nn]
    intro c hc
    set S : E →L[𝕜] F := ∑ i : ι, c.ofLp i • T i
    refine opNorm_le_bound S hR_nn fun x ↦ ?_
    by_cases hx : ‖x‖ = 0
    · have hSx : ‖S x‖ = 0 :=
        le_antisymm ((S.le_opNorm x).trans_eq (by rw [hx, mul_zero])) (norm_nonneg _)
      rw [hSx, hx, mul_zero]
    · set u : E := unitVec (𝕜 := 𝕜) x
      have hu : ‖u‖ = 1 := norm_unitVec (𝕜 := 𝕜) hx
      have hxu : x = (‖x‖ : 𝕜) • u := (smul_unitVec (𝕜 := 𝕜) hx).symm
      have hSu_le : ‖S u‖ ≤ R := by
        by_cases hSu : ‖S u‖ = 0
        · rw [hSu]; exact hR_nn
        · set v : F := unitVec (𝕜 := 𝕜) (S u)
          have hv : ‖v‖ = 1 := norm_unitVec (𝕜 := 𝕜) hSu
          have hinner_v : ‖⟪v, S u⟫_𝕜‖ = ‖S u‖ := norm_inner_unitVec_self (𝕜 := 𝕜) hSu
          have hsum_inner : ⟪v, S u⟫_𝕜 = ∑ i : ι, c.ofLp i * ⟪v, T i u⟫_𝕜 := by
            simp [S, sum_apply, inner_sum, inner_smul_right]
          have hcs : ‖S u‖ ^ 2 ≤ (∑ i : ι, ‖c.ofLp i‖ ^ 2) * ∑ i : ι, ‖⟪v, T i u⟫_𝕜‖ ^ 2 := by
            rw [← hinner_v, hsum_inner]
            calc ‖∑ i : ι, c.ofLp i * ⟪v, T i u⟫_𝕜‖ ^ 2
                ≤ (∑ i : ι, ‖c.ofLp i‖ * ‖⟪v, T i u⟫_𝕜‖) ^ 2 := by
                  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
                  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_mul _ _).le)
              _ ≤ (∑ i : ι, ‖c.ofLp i‖ ^ 2) * ∑ i : ι, ‖⟪v, T i u⟫_𝕜‖ ^ 2 :=
                  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
          have hle_sum : ∑ i : ι, ‖⟪v, T i u⟫_𝕜‖ ^ 2 ≤ R ^ 2 := by
            have hmem := le_csSup hR_bdd ⟨(u, v), ⟨by simpa using hu, by simpa using hv⟩, rfl⟩
            have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hmem 2
            rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
          have hsq_le : ‖S u‖ ^ 2 ≤ R ^ 2 := by
            calc ‖S u‖ ^ 2
                ≤ (∑ i : ι, ‖c.ofLp i‖ ^ 2) * ∑ i : ι, ‖⟪v, T i u⟫_𝕜‖ ^ 2 := hcs
              _ ≤ 1 * R ^ 2 := mul_le_mul hc hle_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
                  zero_le_one
              _ = R ^ 2 := one_mul _
          exact (sq_le_sq₀ (norm_nonneg _) hR_nn).mp hsq_le
      calc ‖S x‖
          = ‖x‖ * ‖S u‖ := by
            conv_lhs => rw [hxu, S.map_smul, norm_smul, RCLike.norm_ofReal, abs_norm]
        _ ≤ ‖x‖ * R := mul_le_mul_of_nonneg_left hSu_le (norm_nonneg x)
        _ = R * ‖x‖ := mul_comm _ _
  · refine Real.sSup_le ?_ (euclideanOpNorm_nonneg T)
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right] at hx hy
    set s : ℝ := √(∑ i : ι, ‖⟪y, T i x⟫_𝕜‖ ^ 2)
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    by_cases hs : s = 0
    · change s ≤ euclideanOpNorm T
      rw [hs]; exact euclideanOpNorm_nonneg T
    have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs)
    let c : EuclideanSpace 𝕜 ι := WithLp.toLp 2 (fun i ↦ ((s⁻¹ : ℝ) : 𝕜) * star ⟪y, T i x⟫_𝕜)
    have hc_le : ∑ i : ι, ‖c.ofLp i‖ ^ 2 ≤ 1 := by
      have hs_sq : s ^ 2 = ∑ i : ι, ‖⟪y, T i x⟫_𝕜‖ ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hsum : ∑ i : ι, ‖c.ofLp i‖ ^ 2 = s⁻¹ ^ 2 * s ^ 2 := by
        simp only [c, norm_mul, RCLike.norm_ofReal, norm_star,
          abs_of_nonneg (inv_nonneg.mpr hs_nn), mul_pow, ← Finset.mul_sum, hs_sq]
      rw [hsum, ← mul_pow, inv_mul_cancel₀ hs_pos.ne', one_pow]
    have hinner_eq : ⟪y, (∑ i : ι, c.ofLp i • T i) x⟫_𝕜 = (s : 𝕜) := by
      rw [sum_apply, inner_sum]
      have hterm : ∀ i : ι, ⟪y, (c.ofLp i • T i) x⟫_𝕜 =
          ((s⁻¹ : ℝ) : 𝕜) * ((‖⟪y, T i x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := fun i ↦ by
        rw [smul_apply, inner_smul_right]
        dsimp only [c]
        rw [mul_assoc, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
      simp_rw [hterm]
      rw [← Finset.mul_sum, ← RCLike.ofReal_sum]
      have hs_sq : ∑ i : ι, ‖⟪y, T i x⟫_𝕜‖ ^ 2 = s ^ 2 :=
        (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
      rw [hs_sq, ← RCLike.ofReal_mul, inv_mul_eq_div, sq, mul_div_cancel_left₀ _ hs_pos.ne']
    have hs_le_op : s ≤ ‖∑ i : ι, c.ofLp i • T i‖ := by
      calc s = ‖(s : 𝕜)‖ := by rw [RCLike.norm_ofReal, abs_of_nonneg hs_nn]
        _ = ‖⟪y, (∑ i : ι, c.ofLp i • T i) x⟫_𝕜‖ := by rw [hinner_eq]
        _ ≤ ‖y‖ * ‖(∑ i : ι, c.ofLp i • T i) x‖ := norm_inner_le_norm _ _
        _ ≤ ‖y‖ * (‖∑ i : ι, c.ofLp i • T i‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left ((∑ i : ι, c.ofLp i • T i).le_opNorm x) (norm_nonneg y)
        _ = ‖∑ i : ι, c.ofLp i • T i‖ := by rw [hx, hy, mul_one, one_mul]
    exact hs_le_op.trans (norm_sum_smul_le_euclideanOpNorm T hc_le)

/-- Binary **Dragomir unit-sphere representation** of `euclideanOpNormPair`. -/
theorem euclideanOpNormPair_eq_sSup_unit_sphere (A B : E →L[𝕜] F) :
    euclideanOpNormPair A B =
      sSup ((fun p : E × F ↦ √(‖⟪p.2, A p.1⟫_𝕜‖ ^ 2 + ‖⟪p.2, B p.1⟫_𝕜‖ ^ 2)) ''
        (Metric.sphere (0 : E) 1 ×ˢ Metric.sphere (0 : F) 1)) := by
  rw [euclideanOpNormPair_def, euclideanOpNorm_eq_sSup_unit_sphere]
  simp [Fin.sum_univ_two]

/-- For `0 ≤ r`, `euclideanOpNorm T ≤ r` iff `√(∑ i, ‖⟪y, T i x⟫_𝕜‖ ^ 2) ≤ r` for all unit
vectors `x : E` and `y : F`. -/
theorem euclideanOpNorm_le_iff {T : ι → E →L[𝕜] F} {r : ℝ} (hr : 0 ≤ r) :
    euclideanOpNorm T ≤ r ↔
      ∀ (x : E) (y : F), ‖x‖ = 1 → ‖y‖ = 1 → √(∑ i : ι, ‖⟪y, T i x⟫_𝕜‖ ^ 2) ≤ r := by
  rw [euclideanOpNorm_eq_sSup_unit_sphere]
  refine ⟨fun h x y hx hy ↦ ?_, fun h ↦ Real.sSup_le ?_ hr⟩
  · exact (le_csSup (bddAbove_euclideanOpNorm_unit_sphere T)
      ⟨(x, y), ⟨by simpa using hx, by simpa using hy⟩, rfl⟩).trans h
  · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact h x y (by simpa using hx) (by simpa using hy)

/-- For `0 ≤ r`, `euclideanOpNorm T ^ 2 ≤ r` iff `∑ i, ‖⟪y, T i x⟫_𝕜‖ ^ 2 ≤ r` for all unit
vectors `x : E` and `y : F`. -/
theorem euclideanOpNorm_sq_le_iff {T : ι → E →L[𝕜] F} {r : ℝ} (hr : 0 ≤ r) :
    euclideanOpNorm T ^ 2 ≤ r ↔
      ∀ (x : E) (y : F), ‖x‖ = 1 → ‖y‖ = 1 → ∑ i : ι, ‖⟪y, T i x⟫_𝕜‖ ^ 2 ≤ r := by
  rw [← Real.le_sqrt (euclideanOpNorm_nonneg T) hr,
    euclideanOpNorm_le_iff (Real.sqrt_nonneg r)]
  refine forall₄_congr fun x y _ _ ↦ ?_
  rw [Real.sqrt_le_sqrt_iff hr]

/-- For `0 ≤ r`, `euclideanOpNormPair A B ≤ r` iff
`√(‖⟪y, A x⟫_𝕜‖ ^ 2 + ‖⟪y, B x⟫_𝕜‖ ^ 2) ≤ r` for all unit vectors `x : E` and `y : F`. -/
theorem euclideanOpNormPair_le_iff {A B : E →L[𝕜] F} {r : ℝ} (hr : 0 ≤ r) :
    euclideanOpNormPair A B ≤ r ↔
      ∀ (x : E) (y : F), ‖x‖ = 1 → ‖y‖ = 1 → √(‖⟪y, A x⟫_𝕜‖ ^ 2 + ‖⟪y, B x⟫_𝕜‖ ^ 2) ≤ r := by
  rw [euclideanOpNormPair_def, euclideanOpNorm_le_iff hr]
  simp [Fin.sum_univ_two]

/-- For `0 ≤ r`, `euclideanOpNormPair A B ^ 2 ≤ r` iff
`‖⟪y, A x⟫_𝕜‖ ^ 2 + ‖⟪y, B x⟫_𝕜‖ ^ 2 ≤ r` for all unit vectors `x : E` and `y : F`. -/
theorem euclideanOpNormPair_sq_le_iff {A B : E →L[𝕜] F} {r : ℝ} (hr : 0 ≤ r) :
    euclideanOpNormPair A B ^ 2 ≤ r ↔
      ∀ (x : E) (y : F), ‖x‖ = 1 → ‖y‖ = 1 → ‖⟪y, A x⟫_𝕜‖ ^ 2 + ‖⟪y, B x⟫_𝕜‖ ^ 2 ≤ r := by
  rw [euclideanOpNormPair_def, euclideanOpNorm_sq_le_iff hr]
  simp [Fin.sum_univ_two]

/-- Pointwise bilinear scaling bound for `euclideanOpNorm`:
`∑ i, ‖⟪y, T i x⟫_𝕜‖ ^ 2 ≤ euclideanOpNorm T ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2` for all `x : E`, `y : F`. -/
theorem sum_norm_inner_sq_le_euclideanOpNorm_sq (T : ι → E →L[𝕜] F) (x : E) (y : F) :
    ∑ i : ι, ‖⟪y, T i x⟫_𝕜‖ ^ 2 ≤ euclideanOpNorm T ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  by_cases hx : ‖x‖ = 0
  · rw [sum_norm_inner_sq_eq_zero_of_norm_right_eq_zero T hx y, hx, sq (0 : ℝ), mul_zero,
      mul_zero, zero_mul]
  by_cases hy : ‖y‖ = 0
  · rw [sum_norm_inner_sq_eq_zero_of_norm_left_eq_zero T x hy, hy, sq (0 : ℝ), mul_zero, mul_zero]
  set u : E := unitVec (𝕜 := 𝕜) x
  set v : F := unitVec (𝕜 := 𝕜) y
  have hu : ‖u‖ = 1 := norm_unitVec (𝕜 := 𝕜) hx
  have hv : ‖v‖ = 1 := norm_unitVec (𝕜 := 𝕜) hy
  have hxu : x = (‖x‖ : 𝕜) • u := (smul_unitVec (𝕜 := 𝕜) hx).symm
  have hyv : y = (‖y‖ : 𝕜) • v := (smul_unitVec (𝕜 := 𝕜) hy).symm
  have hinner : ∀ i : ι, ‖⟪y, T i x⟫_𝕜‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 * ‖⟪v, T i u⟫_𝕜‖ ^ 2 :=
    fun i ↦ by
      conv_lhs => rw [hyv, hxu]
      rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
        show (‖y‖ : 𝕜) * ((‖x‖ : 𝕜) * ⟪v, T i u⟫_𝕜) =
          ((‖x‖ * ‖y‖ : ℝ) : 𝕜) * ⟪v, T i u⟫_𝕜 by simp only [RCLike.ofReal_mul]; ring,
        norm_mul, RCLike.norm_ofReal, abs_of_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg y)),
        mul_pow, mul_pow]
  have hunit := (euclideanOpNorm_sq_le_iff (sq_nonneg (euclideanOpNorm T))).mp le_rfl u v hu hv
  simp_rw [hinner, ← Finset.mul_sum]
  calc ‖x‖ ^ 2 * ‖y‖ ^ 2 * ∑ i : ι, ‖⟪v, T i u⟫_𝕜‖ ^ 2
      ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 * euclideanOpNorm T ^ 2 :=
        mul_le_mul_of_nonneg_left hunit (by positivity)
    _ = euclideanOpNorm T ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by ring

/-- Square-root pointwise bilinear scaling bound for `euclideanOpNorm`:
`√(∑ i, ‖⟪y, T i x⟫_𝕜‖ ^ 2) ≤ euclideanOpNorm T * ‖x‖ * ‖y‖` for all `x : E`, `y : F`. -/
theorem sqrt_sum_norm_inner_sq_le_euclideanOpNorm (T : ι → E →L[𝕜] F) (x : E) (y : F) :
    √(∑ i : ι, ‖⟪y, T i x⟫_𝕜‖ ^ 2) ≤ euclideanOpNorm T * ‖x‖ * ‖y‖ := by
  refine Real.sqrt_le_iff.mpr
    ⟨mul_nonneg (mul_nonneg (euclideanOpNorm_nonneg T) (norm_nonneg x)) (norm_nonneg y), ?_⟩
  calc ∑ i : ι, ‖⟪y, T i x⟫_𝕜‖ ^ 2
      ≤ euclideanOpNorm T ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2 :=
        sum_norm_inner_sq_le_euclideanOpNorm_sq T x y
    _ = (euclideanOpNorm T * ‖x‖ * ‖y‖) ^ 2 := by ring

/-- Pointwise bilinear scaling bound for `euclideanOpNormPair`:
`‖⟪y, A x⟫_𝕜‖ ^ 2 + ‖⟪y, B x⟫_𝕜‖ ^ 2 ≤ euclideanOpNormPair A B ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2`
for all `x : E` and `y : F`. -/
theorem norm_inner_sq_add_le_euclideanOpNormPair_sq (A B : E →L[𝕜] F) (x : E) (y : F) :
    ‖⟪y, A x⟫_𝕜‖ ^ 2 + ‖⟪y, B x⟫_𝕜‖ ^ 2 ≤ euclideanOpNormPair A B ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  simpa [euclideanOpNormPair_def, Fin.sum_univ_two] using
    sum_norm_inner_sq_le_euclideanOpNorm_sq ![A, B] x y

end DragomirUnitSphere

end ContinuousLinearMap
