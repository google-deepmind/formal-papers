/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.FilippovSignum
public import PaperLib.Dynamics.HybridSystem.BasicCondition
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Isotropic Unit-Ball Radial Signum, Finite-Time Square-Root Settling, and Linear-Growth Inclusions

This module extends `PaperLib.Analysis.ODE.FilippovSignum` with:
1. **Isotropic unit-ball radial signum** (`ODE.unitBallSgn`): normed and inner-product
   characterizations, Marchaud regularity, upper semicontinuity, compactness on proper spaces,
   norm-subdifferential identity, maximal monotonicity, and Hilbert conservative-field realization.
2. **Finite-time square-root Lyapunov settling**: compact-interval and global envelopes for
   `deriv W t ≤ -κ * √(W t)` a.e., finite-time vanishing, exact first hitting time `tf`, and
   Hilbert radial dissipation settling.
3. **Global Filippov existence under affine linear growth** on finite-dimensional real normed spaces
   and **separation, equality, and sharpness witnesses**.

## Main declarations

- `ODE.unitBallSgn`, `ODE.mem_unitBallSgn_normed_iff`, `ODE.norm_le_one_of_mem_unitBallSgn`,
  `ODE.norm_eq_one_of_mem_unitBallSgn_of_ne_zero`, `ODE.zero_mem_unitBallSgn_iff`,
  `ODE.unitBallSgn_neg`, `ODE.unitBallSgn_smul_of_pos`, `ODE.unitBallSgn_linearIsometryEquiv`,
  `ODE.isMarchaudMap_unitBallSgn`, `ODE.isCompact_unitBallSgn`,
  `ODE.isUpperSemicontinuousSetValuedAt_unitBallSgn`, `ODE.unitBallSgn_real_eq_setValuedSgn`,
  `ODE.mem_unitBallSgn_iff`, `ODE.inner_of_mem_unitBallSgn`,
  `ODE.unitBallSgn_eq_subdifferential_norm`, `ODE.isSetMonotone_unitBallSgn`,
  `ODE.isMaximalMonotone_unitBallSgn`, `ODE.isConservativeField_unitBallSgn`.
- `ODE.sqrt_le_sub_of_isAbsolutelyContinuousOn_Icc_ae_deriv_le`,
  `ODE.sqrt_le_sub_of_isAbsolutelyContinuousOn_ae_deriv_le`,
  `ODE.le_sq_sub_of_isAbsolutelyContinuousOn_ae_deriv_le`, `ODE.eq_zero_of_ge_settling_time`,
  `ODE.exists_hitting_time_eq_zero_of_ae_deriv_le_neg_mul_sqrt`,
  `ODE.norm_le_sub_of_isNonautDiffInclusionSolFrom_inner_le_neg_mul_norm`,
  `ODE.eq_zero_of_isNonautDiffInclusionSolFrom_inner_le_neg_mul_norm`.
- `ODE.exists_isNonautDiffInclusionSolOn_of_linear_growth`,
  `ODE.exists_isNonautDiffInclusionSolFrom_of_linear_growth`,
  `ODE.unitBallSgn_ne_euclideanSetValuedSgn_fin_two`, `ODE.sqrt_settling_equality_witness`,
  `ODE.sqrt_settling_sharpness_kappa_zero`,
  `ODE.exists_isNonautDiffInclusionSolFrom_linear_growth_witness`.

## References

* Samir Adly, Ba Khiet Le, *Sliding Mode Observer for Set-valued Lur'e Systems and Chattering
  Removing*, arXiv:2303.18052 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped InnerProductSpace NNReal Pointwise Topology

namespace ODE

/-! ## 1. Isotropic Unit-Ball Radial Signum -/

section UnitBallSignumNormed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Isotropic unit-ball radial set-valued signum on a real normed space `E`: `Metric.closedBall 0 1`
at `0` and `{‖x‖⁻¹ • x}` for `x ≠ 0`. -/
noncomputable def unitBallSgn (x : E) : Set E := by
  classical exact if x = 0 then Metric.closedBall 0 1 else {‖x‖⁻¹ • x}

/-- Definitional unfolding of `ODE.unitBallSgn`. -/
theorem unitBallSgn_def (x : E) [Decidable (x = 0)] :
    unitBallSgn x = if x = 0 then Metric.closedBall 0 1 else {‖x‖⁻¹ • x} := by
  unfold unitBallSgn; exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp]
theorem unitBallSgn_zero : unitBallSgn (0 : E) = Metric.closedBall 0 1 := by
  classical simp [unitBallSgn_def]

/-- Evaluation of `ODE.unitBallSgn` away from the origin. -/
theorem unitBallSgn_of_ne_zero {x : E} (hx : x ≠ 0) : unitBallSgn x = {‖x‖⁻¹ • x} := by
  classical rw [unitBallSgn_def, ite_eq_right hx]

/-- Every selection of `ODE.unitBallSgn x` at `x ≠ 0` has unit norm. -/
theorem norm_eq_one_of_mem_unitBallSgn_of_ne_zero {x η : E} (hx : x ≠ 0)
    (h : η ∈ unitBallSgn x) : ‖η‖ = 1 := by
  rw [unitBallSgn_of_ne_zero hx, mem_singleton_iff] at h; subst h
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Every element of `ODE.unitBallSgn x` has norm at most `1`. -/
theorem norm_le_one_of_mem_unitBallSgn {x η : E} (h : η ∈ unitBallSgn x) : ‖η‖ ≤ 1 := by
  by_cases hx : x = 0
  · subst hx; simpa [mem_closedBall, dist_zero_right] using h
  · exact (norm_eq_one_of_mem_unitBallSgn_of_ne_zero hx h).le

/-- Normed-space characterization of membership in `ODE.unitBallSgn`: `η ∈ unitBallSgn x` iff
`‖η‖ ≤ 1` and `‖x‖ • η = x`. -/
theorem mem_unitBallSgn_normed_iff {x η : E} :
    η ∈ unitBallSgn x ↔ ‖η‖ ≤ 1 ∧ ‖x‖ • η = x := by
  by_cases hx : x = 0
  · subst hx; simp [mem_closedBall, dist_zero_right]
  · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    rw [unitBallSgn_of_ne_zero hx, mem_singleton_iff]
    refine ⟨?_, fun ⟨_, hsmul⟩ ↦ by
      calc η = ‖x‖⁻¹ • (‖x‖ • η) := (inv_smul_smul₀ hnx η).symm
        _ = ‖x‖⁻¹ • x := by rw [hsmul]⟩
    rintro rfl
    refine ⟨?_, smul_inv_smul₀ hnx x⟩
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnx]

/-- The zero vector belongs to `ODE.unitBallSgn x` if and only if `x = 0`. -/
@[simp]
theorem zero_mem_unitBallSgn_iff {x : E} : (0 : E) ∈ unitBallSgn x ↔ x = 0 := by
  rw [mem_unitBallSgn_normed_iff]; simp [eq_comm]

/-- Every value `ODE.unitBallSgn x` is nonempty. -/
theorem nonempty_unitBallSgn (x : E) : (unitBallSgn x).Nonempty := by
  by_cases hx : x = 0
  · subst hx; exact ⟨0, by simp⟩
  · rw [unitBallSgn_of_ne_zero hx]; exact singleton_nonempty _

/-- Every value `ODE.unitBallSgn x` is convex. -/
theorem convex_unitBallSgn (x : E) : Convex ℝ (unitBallSgn x) := by
  by_cases hx : x = 0
  · subst hx; rw [unitBallSgn_zero]; exact convex_closedBall 0 1
  · rw [unitBallSgn_of_ne_zero hx]; exact convex_singleton _

/-- Every value `ODE.unitBallSgn x` is closed. -/
theorem isClosed_unitBallSgn (x : E) : IsClosed (unitBallSgn x) := by
  by_cases hx : x = 0
  · subst hx; rw [unitBallSgn_zero]; exact isClosed_closedBall
  · rw [unitBallSgn_of_ne_zero hx]; exact isClosed_singleton

/-- Oddness of `ODE.unitBallSgn`: `η ∈ unitBallSgn x` implies `-η ∈ unitBallSgn (-x)`. -/
theorem neg_mem_unitBallSgn_neg {x η : E} (h : η ∈ unitBallSgn x) : -η ∈ unitBallSgn (-x) := by
  rw [mem_unitBallSgn_normed_iff] at h ⊢
  exact ⟨by simpa using h.1, by rw [norm_neg, smul_neg, h.2]⟩

/-- Set-level oddness identity `unitBallSgn (-x) = -unitBallSgn x`. -/
@[simp]
theorem unitBallSgn_neg (x : E) : unitBallSgn (-x) = -unitBallSgn x := by
  ext η; rw [Set.mem_neg]
  exact ⟨fun h ↦ by simpa using neg_mem_unitBallSgn_neg h,
    fun h ↦ by simpa using neg_mem_unitBallSgn_neg h⟩

/-- Positive radial scaling invariance: `unitBallSgn (c • x) = unitBallSgn x` for `0 < c`. -/
theorem unitBallSgn_smul_of_pos {c : ℝ} (hc : 0 < c) (x : E) :
    unitBallSgn (c • x) = unitBallSgn x := by
  ext η
  simp only [mem_unitBallSgn_normed_iff, norm_smul, Real.norm_of_nonneg hc.le, mul_smul]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ smul_right_injective E hc.ne' h, fun h ↦ congrArg (c • ·) h⟩

/-- Equivariance of `ODE.unitBallSgn` under any linear isometric equivalence `e : E ≃ₗᵢ[ℝ] F`. -/
theorem unitBallSgn_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (x : E) :
    unitBallSgn (e x) = e '' unitBallSgn x := by
  ext η; simp only [mem_unitBallSgn_normed_iff, mem_image]
  refine ⟨fun ⟨hη, hsmul⟩ ↦ ⟨e.symm η, ⟨by simpa using hη, ?_⟩, e.apply_symm_apply η⟩,
    fun ⟨w, ⟨hw, hsmul⟩, hwe⟩ ↦ by subst hwe; exact ⟨by simpa using hw,
      by rw [e.norm_map, ← map_smul, hsmul]⟩⟩
  apply e.injective; rw [map_smul, e.apply_symm_apply, ← e.norm_map x]; exact hsmul

/-- `ODE.unitBallSgn` has a closed graph on any real normed space `E`. -/
theorem hasClosedGraphSetValued_unitBallSgn :
    HasClosedGraphSetValued (unitBallSgn (E := E)) := by
  rw [hasClosedGraphSetValued_iff]
  have heq : {p : E × E | p.2 ∈ unitBallSgn p.1} =
      {p : E × E | ‖p.2‖ ≤ 1} ∩ {p : E × E | ‖p.1‖ • p.2 = p.1} := by
    ext p; exact mem_unitBallSgn_normed_iff
  rw [heq]
  exact (isClosed_le (continuous_norm.comp continuous_snd) continuous_const).inter
    (isClosed_eq ((continuous_norm.comp continuous_fst).smul continuous_snd) continuous_fst)

/-- `ODE.unitBallSgn` is locally bounded on any real normed space `E`. -/
theorem isLocallyBoundedSetValued_unitBallSgn :
    IsLocallyBoundedSetValued (unitBallSgn (E := E)) :=
  isLocallyBoundedSetValued_iff.mpr fun _ ↦
    ⟨univ, univ_mem, 1, fun _ _ _ hv ↦ norm_le_one_of_mem_unitBallSgn hv⟩

/-- `ODE.unitBallSgn` is a Marchaud map on any real normed space `E`. -/
theorem isMarchaudMap_unitBallSgn : IsMarchaudMap (unitBallSgn (E := E)) :=
  isMarchaudMap_iff.mpr ⟨nonempty_unitBallSgn, convex_unitBallSgn,
    hasClosedGraphSetValued_unitBallSgn, isLocallyBoundedSetValued_unitBallSgn⟩

/-- On a proper real normed space, every value `ODE.unitBallSgn x` is compact. -/
theorem isCompact_unitBallSgn [ProperSpace E] (x : E) : IsCompact (unitBallSgn x) :=
  isMarchaudMap_unitBallSgn.isCompact_apply x

/-- `ODE.unitBallSgn` is upper semicontinuous at every point `x : E` of any real normed space. -/
theorem isUpperSemicontinuousSetValuedAt_unitBallSgn (x : E) :
    Dynamics.IsUpperSemicontinuousSetValuedAt unitBallSgn x := by
  rw [Dynamics.isUpperSemicontinuousSetValuedAt_iff]
  intro ν hν
  by_cases hx : x = 0
  · subst hx
    refine ⟨1, zero_lt_one, fun _ _ η hη ↦ Metric.self_subset_thickening hν _ ?_⟩
    rw [unitBallSgn_zero, mem_closedBall, dist_zero_right]
    exact norm_le_one_of_mem_unitBallSgn hη
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousAt_iff.mp
      ((continuousAt_id.norm.inv₀ hnx.ne').smul continuousAt_id) ν hν
    refine ⟨min δ₁ ‖x‖, lt_min hδ₁ hnx, fun ζ hζ η hη ↦ ?_⟩
    have hζ0 : ζ ≠ 0 := fun h0 ↦ by
      subst h0; simp only [dist_zero_left] at hζ; linarith [min_le_right δ₁ ‖x‖]
    rw [unitBallSgn_of_ne_zero hζ0, mem_singleton_iff] at hη; subst hη
    rw [unitBallSgn_of_ne_zero hx, Metric.thickening_singleton, Metric.mem_ball]
    exact hball (hζ.trans_le (min_le_left _ _))

/-- On `ℝ`, `ODE.unitBallSgn` coincides identically with `ODE.setValuedSgn`. -/
theorem unitBallSgn_real_eq_setValuedSgn : unitBallSgn (E := ℝ) = setValuedSgn := by
  funext x; ext η
  rw [mem_unitBallSgn_normed_iff, mem_setValuedSgn_iff, Real.norm_eq_abs, Real.norm_eq_abs,
    smul_eq_mul]
  refine and_congr_right fun _ ↦ ?_
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [abs_of_neg hx]; exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  · simp
  · rw [abs_of_pos hx]

end UnitBallSignumNormed

section UnitBallSignumInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner-product characterization of `ODE.unitBallSgn` on a real inner product space:
`η ∈ unitBallSgn x` iff `‖η‖ ≤ 1` and `⟪x, η⟫_ℝ = ‖x‖`. -/
@[simp, grind =]
theorem mem_unitBallSgn_iff {x η : E} :
    η ∈ unitBallSgn x ↔ ‖η‖ ≤ 1 ∧ inner ℝ x η = ‖x‖ := by
  constructor
  · intro h
    refine ⟨norm_le_one_of_mem_unitBallSgn h, ?_⟩
    by_cases hx : x = 0
    · subst hx; simp
    · rw [unitBallSgn_of_ne_zero hx, mem_singleton_iff] at h; subst h
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), one_mul]
  · rintro ⟨hη, hinner⟩
    by_cases hx : x = 0
    · subst hx; simpa [unitBallSgn_zero, mem_closedBall, dist_zero_right] using hη
    · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      rw [unitBallSgn_of_ne_zero hx, mem_singleton_iff]
      have hunit : ‖‖x‖⁻¹ • x‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnx]
      have hpair : inner ℝ η (‖x‖⁻¹ • x) = 1 := by
        rw [real_inner_smul_right, real_inner_comm x η, hinner, inv_mul_cancel₀ hnx]
      have hsq : ‖η - ‖x‖⁻¹ • x‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq_real, hpair, hunit]; nlinarith [norm_nonneg η]
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (η - ‖x‖⁻¹ • x)]))

/-- Exact radial pairing identity: if `η ∈ unitBallSgn x`, then `⟪x, η⟫_ℝ = ‖x‖`. -/
theorem inner_of_mem_unitBallSgn {x η : E} (h : η ∈ unitBallSgn x) : inner ℝ x η = ‖x‖ :=
  (mem_unitBallSgn_iff.mp h).2

/-- Identification of `ODE.unitBallSgn` with the convex subdifferential of the norm `z ↦ ‖z‖` with
respect to the real inner product pairing `innerₗ E`. -/
theorem unitBallSgn_eq_subdifferential_norm (x : E) :
    unitBallSgn x = TauCeti.subdifferential (innerₗ E) (fun z ↦ (‖z‖ : EReal)) x := by
  ext η
  rw [mem_unitBallSgn_iff, TauCeti.mem_subdifferential_coe_iff (innerₗ E) norm]
  simp only [innerₗ_apply_apply]
  refine ⟨fun ⟨hη, hxη⟩ z ↦ ?_, fun hsub ↦ ?_⟩
  · rw [inner_sub_left, hxη]
    have hcs := (real_inner_le_norm z η).trans
      ((mul_le_mul_of_nonneg_left hη (norm_nonneg z)).trans_eq (mul_one _))
    linarith
  · have h0 := hsub 0; simp only [zero_sub, inner_neg_left, norm_zero] at h0
    have h2 := hsub ((2 : ℝ) • x)
    rw [show (2 : ℝ) • x - x = x by rw [two_smul, add_sub_cancel_left], norm_smul,
      Real.norm_of_nonneg zero_le_two] at h2
    have hxη : inner ℝ x η = ‖x‖ := by linarith
    have hz := hsub η; rw [inner_sub_left, hxη, real_inner_self_eq_norm_sq] at hz
    exact ⟨by nlinarith [norm_nonneg η], hxη⟩

/-- `ODE.unitBallSgn` is a monotone set-valued operator on any real inner product space `E`. -/
theorem isSetMonotone_unitBallSgn : MonotoneOperator.IsSetMonotone (unitBallSgn (E := E)) := by
  rw [funext unitBallSgn_eq_subdifferential_norm]
  exact MonotoneOperator.isSetMonotone_subdifferential _

/-- `ODE.unitBallSgn` is maximally monotone on any real inner product space `E` (and in particular
on every real Hilbert space). -/
theorem isMaximalMonotone_unitBallSgn :
    MonotoneOperator.IsMaximalMonotone (unitBallSgn (E := E)) := by
  refine isSetMonotone_unitBallSgn.isMaximalMonotone_of_surjective_id_add fun y ↦ ?_
  by_cases hy : ‖y‖ ≤ 1
  · exact ⟨0, by simp [hy]⟩
  · push Not at hy
    have hny_pos : 0 < ‖y‖ := zero_lt_one.trans hy
    let x : E := (1 - ‖y‖⁻¹) • y
    have hcoef_pos : 0 < 1 - ‖y‖⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hy)
    refine ⟨x, ?_⟩
    rw [show y - x = ‖y‖⁻¹ • y by dsimp only [x]; rw [sub_smul, one_smul, sub_sub_cancel],
      mem_unitBallSgn_iff]
    refine ⟨by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hny_pos.ne'], ?_⟩
    dsimp only [x]
    rw [norm_smul, Real.norm_of_nonneg hcoef_pos.le, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, sq, ← mul_assoc _ ‖y‖, inv_mul_cancel₀ hny_pos.ne', one_mul]

/-- On a real Hilbert space, `ODE.unitBallSgn` is a conservative set-valued field for the norm. -/
theorem isConservativeField_unitBallSgn [CompleteSpace E] :
    IsConservativeField norm (unitBallSgn (E := E)) := by
  rw [show (unitBallSgn (E := E)) =
    fun x ↦ TauCeti.subdifferential (innerₗ E) (fun z ↦ (‖z‖ : EReal)) x from
    funext unitBallSgn_eq_subdifferential_norm]
  exact isConservativeField_subdifferential_of_convex fun _ ↦ ⟨1, zero_lt_one, 1,
    (lipschitzWith_iff_dist_le_mul.mpr fun y z ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le y z).lipschitzOnWith⟩

end UnitBallSignumInner

/-! ## 2. Finite-Time Square-Root Lyapunov Settling -/

section SqrtSettling

private lemma isAbsolutelyContinuousOn_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {a b c d : ℝ} (hγ : IsAbsolutelyContinuousOn γ a b)
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) : IsAbsolutelyContinuousOn γ c d := by
  obtain ⟨v, hv, hrep⟩ := hγ
  exact (IsNonautDiffInclusionSolOn.mono (F := fun _ _ ↦ Set.univ)
    ⟨v, hv, hrep, Eventually.of_forall fun _ ↦ mem_univ _⟩ hac hcd hdb).isAbsolutelyContinuousOn

/-- **Compact-interval finite-time square-root Lyapunov settling.**
If `W : ℝ → ℝ` is nonnegative and absolutely continuous on `[a, b]` (`a ≤ b`) with
`deriv W t ≤ -κ * Real.sqrt (W t)` almost everywhere (`0 ≤ κ`), then
`Real.sqrt (W b) ≤ max 0 (Real.sqrt (W a) - (κ / 2) * (b - a))`. -/
theorem sqrt_le_sub_of_isAbsolutelyContinuousOn_Icc_ae_deriv_le {W : ℝ → ℝ} {a b κ : ℝ}
    (hab : a ≤ b) (hκ : 0 ≤ κ) (hW_nn : ∀ t ∈ Set.Icc a b, 0 ≤ W t)
    (hW_ac : IsAbsolutelyContinuousOn W a b)
    (hderiv : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), deriv W t ≤ -κ * Real.sqrt (W t)) :
    Real.sqrt (W b) ≤ max 0 (Real.sqrt (W a) - (κ / 2) * (b - a)) := by
  have hW_nonpos : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), deriv W t ≤ 0 :=
    hderiv.mono fun t ht ↦ ht.trans (by nlinarith [Real.sqrt_nonneg (W t)])
  have hW_ge : ∀ t ∈ Set.Icc a b, W b ≤ W t := fun t ht ↦
    antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos ht.2
      (isAbsolutelyContinuousOn_mono hW_ac ht.1 ht.2 le_rfl)
      (ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_left ht.1) hW_nonpos)
  rcases (hW_nn b ⟨hab, le_rfl⟩).eq_or_lt with hWb0 | hWb_pos
  · rw [← hWb0, Real.sqrt_zero]; exact le_max_left _ _
  · obtain ⟨v, hv, hrep⟩ := hW_ac
    have hW_aci := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hv)).mpr hrep
    have hWt_pos : ∀ t ∈ Set.Icc a b, 0 < W t := fun t ht ↦ hWb_pos.trans_le (hW_ge t ht)
    have hS_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.sqrt (W t)) a b :=
      hW_aci.1.comp_of_contDiffAt (φ := Real.sqrt) fun _ ⟨t, ht, hWt⟩ ↦
        hWt ▸ Real.contDiffAt_sqrt (hWt_pos t (uIcc_of_le hab ▸ ht)).ne'
    have hS_deriv : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
        deriv (fun s ↦ Real.sqrt (W s)) t ≤ -(κ / 2) := by
      filter_upwards [hW_aci.2, hderiv, ae_restrict_mem measurableSet_Icc] with t hdt hdle htmem
      have hpos := hWt_pos t htmem
      have hsq_pos : 0 < Real.sqrt (W t) := Real.sqrt_pos.mpr hpos
      have hcomp : HasDerivAt (fun s ↦ Real.sqrt (W s))
          ((1 / (2 * Real.sqrt (W t))) * v t) t :=
        (Real.hasDerivAt_sqrt hpos.ne').comp t hdt
      rw [hcomp.deriv, ← hdt.deriv]
      have hmul := mul_le_mul_of_nonneg_left hdle (by positivity : 0 ≤ 1 / (2 * Real.sqrt (W t)))
      have hsimp : (1 / (2 * Real.sqrt (W t))) * (-κ * Real.sqrt (W t)) = -(κ / 2) := by
        field_simp [hsq_pos.ne']
      linarith
    have hint_le : Real.sqrt (W b) - Real.sqrt (W a) ≤ ∫ _s in a..b, -(κ / 2) := by
      rw [← hS_ac.integral_deriv_eq_sub]
      exact intervalIntegral.integral_mono_ae_restrict hab hS_ac.intervalIntegrable_deriv
        intervalIntegrable_const hS_deriv
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
    exact le_trans (by linarith) (le_max_right _ _)

/-- **Global finite-time square-root Lyapunov settling envelope.**
If `W : ℝ → ℝ` is nonnegative on `[t₁, ∞)` and absolutely continuous on every `[t₁, T]` (`T > t₁`)
with `deriv W t ≤ -κ * Real.sqrt (W t)` almost everywhere (`0 ≤ κ`), then
`Real.sqrt (W t) ≤ max 0 (Real.sqrt (W t₁) - (κ / 2) * (t - t₁))` for all `t ≥ t₁`. -/
theorem sqrt_le_sub_of_isAbsolutelyContinuousOn_ae_deriv_le {W : ℝ → ℝ} {t₁ κ : ℝ}
    (hκ : 0 ≤ κ) (hW_nn : ∀ t ≥ t₁, 0 ≤ W t)
    (hW_ac : ∀ T > t₁, IsAbsolutelyContinuousOn W t₁ T)
    (hderiv : ∀ T > t₁, ∀ᵐ t ∂(volume.restrict (Set.Icc t₁ T)),
      deriv W t ≤ -κ * Real.sqrt (W t)) :
    ∀ t ≥ t₁, Real.sqrt (W t) ≤ max 0 (Real.sqrt (W t₁) - (κ / 2) * (t - t₁)) := fun t ht ↦ by
  rcases ht.eq_or_lt with rfl | hlt
  · simp
  · exact sqrt_le_sub_of_isAbsolutelyContinuousOn_Icc_ae_deriv_le ht hκ
      (fun s hs ↦ hW_nn s hs.1) (hW_ac t hlt) (hderiv t hlt)

/-- Squared quadratic envelope `W t ≤ (max 0 (Real.sqrt (W t₁) - (κ / 2) * (t - t₁))) ^ 2` under
square-root Lyapunov dissipation. -/
theorem le_sq_sub_of_isAbsolutelyContinuousOn_ae_deriv_le {W : ℝ → ℝ} {t₁ κ : ℝ}
    (hκ : 0 ≤ κ) (hW_nn : ∀ t ≥ t₁, 0 ≤ W t)
    (hW_ac : ∀ T > t₁, IsAbsolutelyContinuousOn W t₁ T)
    (hderiv : ∀ T > t₁, ∀ᵐ t ∂(volume.restrict (Set.Icc t₁ T)),
      deriv W t ≤ -κ * Real.sqrt (W t)) {t : ℝ} (ht : t₁ ≤ t) :
    W t ≤ (max 0 (Real.sqrt (W t₁) - (κ / 2) * (t - t₁))) ^ 2 := by
  rw [← Real.sq_sqrt (hW_nn t ht)]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (sqrt_le_sub_of_isAbsolutelyContinuousOn_ae_deriv_le hκ hW_nn hW_ac hderiv t ht) 2

/-- **Finite-time vanishing past the settling horizon.**
When `0 < κ`, any nonnegative locally AC function `W` satisfying `deriv W t ≤ -κ * Real.sqrt (W t)`
almost everywhere vanishes identically for all `t ≥ t₁ + 2 * Real.sqrt (W t₁) / κ`. -/
theorem eq_zero_of_ge_settling_time {W : ℝ → ℝ} {t₁ κ : ℝ}
    (hκ : 0 < κ) (hW_nn : ∀ t ≥ t₁, 0 ≤ W t)
    (hW_ac : ∀ T > t₁, IsAbsolutelyContinuousOn W t₁ T)
    (hderiv : ∀ T > t₁, ∀ᵐ t ∂(volume.restrict (Set.Icc t₁ T)),
      deriv W t ≤ -κ * Real.sqrt (W t))
    {t : ℝ} (ht : t₁ + 2 * Real.sqrt (W t₁) / κ ≤ t) :
    W t = 0 := by
  have ht₁ : t₁ ≤ t := by
    linarith [div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg (W t₁))) hκ.le]
  have hsq_le := sqrt_le_sub_of_isAbsolutelyContinuousOn_ae_deriv_le hκ.le hW_nn hW_ac hderiv t ht₁
  have hsub_le : Real.sqrt (W t₁) - (κ / 2) * (t - t₁) ≤ 0 := by
    have hmul : Real.sqrt (W t₁) ≤ (κ / 2) * (t - t₁) := by
      calc Real.sqrt (W t₁) = (κ / 2) * (2 * Real.sqrt (W t₁) / κ) := by field_simp [hκ.ne']
        _ ≤ (κ / 2) * (t - t₁) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  rw [max_eq_left hsub_le] at hsq_le
  exact (Real.sqrt_eq_zero (hW_nn t ht₁)).mp (le_antisymm hsq_le (Real.sqrt_nonneg _))

/-- **Existence of the exact first hitting time.**
When `0 < κ`, there exists a first hitting time `tf ∈ [t₁, t₁ + 2 * Real.sqrt (W t₁) / κ]` such
that `W t = 0` for all `t ≥ tf` and `0 < W t` for all `t ∈ [t₁, tf)`. -/
theorem exists_hitting_time_eq_zero_of_ae_deriv_le_neg_mul_sqrt {W : ℝ → ℝ} {t₁ κ : ℝ}
    (hκ : 0 < κ) (hW_nn : ∀ t ≥ t₁, 0 ≤ W t)
    (hW_ac : ∀ T > t₁, IsAbsolutelyContinuousOn W t₁ T)
    (hderiv : ∀ T > t₁, ∀ᵐ t ∂(volume.restrict (Set.Icc t₁ T)),
      deriv W t ≤ -κ * Real.sqrt (W t)) :
    ∃ tf ∈ Set.Icc t₁ (t₁ + 2 * Real.sqrt (W t₁) / κ),
      (∀ t ≥ tf, W t = 0) ∧ ∀ t ∈ Set.Ico t₁ tf, 0 < W t := by
  let Tmax : ℝ := t₁ + 2 * Real.sqrt (W t₁) / κ
  have hTmax_ge : t₁ ≤ Tmax :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hκ.le)
  let Z : Set ℝ := {s : ℝ | t₁ ≤ s ∧ W s = 0}
  have hTmax_mem : Tmax ∈ Z :=
    ⟨hTmax_ge, eq_zero_of_ge_settling_time hκ hW_nn hW_ac hderiv le_rfl⟩
  have hZ_ne : Z.Nonempty := ⟨Tmax, hTmax_mem⟩
  have hZ_bdd : BddBelow Z := ⟨t₁, fun _ hs ↦ hs.1⟩
  let tf : ℝ := sInf Z
  have htf_ge : t₁ ≤ tf := le_csInf hZ_ne fun _ hs ↦ hs.1
  have htf_le : tf ≤ Tmax := csInf_le hZ_bdd hTmax_mem
  have hW_anti : ∀ s t, t₁ ≤ s → s ≤ t → W t ≤ W s := fun s t hs hst ↦ by
    have hT : t₁ < t + 1 := by linarith
    exact antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos hst
      (isAbsolutelyContinuousOn_mono (hW_ac (t + 1) hT) hs hst (by linarith))
      ((ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc hs (by linarith : t ≤ t + 1))
        (hderiv (t + 1) hT)).mono fun u hu ↦ hu.trans (by nlinarith [Real.sqrt_nonneg (W u)]))
  have hzero_gt : ∀ u > tf, W u = 0 := fun u hu ↦ by
    obtain ⟨s, hsZ, hsu⟩ := exists_lt_of_csInf_lt hZ_ne hu
    exact le_antisymm ((hW_anti s u hsZ.1 hsu.le).trans_eq hsZ.2) (hW_nn u (htf_ge.trans hu.le))
  have hWtf : W tf = 0 := by
    have hT : t₁ < tf + 1 := by linarith
    let u : ℕ → ℝ := fun n ↦ tf + 1 / ((n : ℝ) + 1)
    have hu_mem : ∀ n, u n ∈ Set.Icc t₁ (tf + 1) := fun n ↦ by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      exact ⟨htf_ge.trans (le_add_of_nonneg_right (by positivity)), by dsimp only [u]; linarith⟩
    have hu_lim : Tendsto u atTop (𝓝 tf) := by
      simpa only [u, add_zero] using tendsto_const_nhds.add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hWu_lim : Tendsto (W ∘ u) atTop (𝓝 (W tf)) :=
      (((hW_ac (tf + 1) hT).continuousOn hT.le) tf ⟨htf_ge, by linarith⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Eventually.of_forall hu_mem⟩)
    have hWu_zero : W ∘ u = fun _ ↦ 0 := funext fun n ↦
      hzero_gt (u n) (by dsimp only [u]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    rw [hWu_zero] at hWu_lim
    exact tendsto_nhds_unique hWu_lim tendsto_const_nhds
  refine ⟨tf, ⟨htf_ge, htf_le⟩, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases ht.eq_or_lt with rfl | hlt
    · exact hWtf
    · exact hzero_gt t hlt
  · exact (hW_nn t ht.1).lt_of_ne' fun h0 ↦ not_le_of_gt ht.2 (csInf_le hZ_bdd ⟨ht.1, h0⟩)

section HilbertRadialSettling

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma norm_sq_lyapunov_hypotheses {F : ℝ → H → Set H} {t₁ c : ℝ} {γ : ℝ → H}
    (hγ : IsNonautDiffInclusionSolFrom F t₁ γ)
    (hdiss : ∀ t ≥ t₁, ∀ x : H, ∀ v ∈ F t x, inner ℝ x v ≤ -c * ‖x‖) :
    (∀ T > t₁, IsAbsolutelyContinuousOn (fun t ↦ ‖γ t‖ ^ 2) t₁ T) ∧
      ∀ T > t₁, ∀ᵐ t ∂(volume.restrict (Set.Icc t₁ T)),
        deriv (fun s ↦ ‖γ s‖ ^ 2) t ≤ -(2 * c) * Real.sqrt (‖γ t‖ ^ 2) := by
  refine ⟨fun T hT ↦ ?_, fun T hT ↦ ?_⟩
  · obtain ⟨v, hv, hrep, _⟩ := hγ.2 T hT
    obtain ⟨⟨w, hw, hrep_w⟩, _⟩ := norm_sq_sub_eq_intervalIntegral hT.le hv hrep
    exact ⟨fun s ↦ 2 * w s, hw.const_mul 2, fun t ht ↦ by
      rw [intervalIntegral.integral_const_mul]; linarith [hrep_w t ht]⟩
  · obtain ⟨v, hv, hrep, hae_mem⟩ := hγ.2 T hT
    filter_upwards [IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hv hrep, hae_mem,
      ae_restrict_mem measurableSet_Icc] with t hdt hmem htmem
    have hp : HasDerivAt (fun r ↦ inner ℝ (γ r) (γ r))
        (inner ℝ (v t) (γ t) + inner ℝ (γ t) (v t)) t :=
      ((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hdt).clm_apply hdt
    have hself : HasDerivAt (fun r ↦ ‖γ r‖ ^ 2) (2 * inner ℝ (γ t) (v t)) t := by
      simp_rw [← real_inner_self_eq_norm_sq]
      exact hp.congr_deriv (by rw [real_inner_comm (v t) (γ t), two_mul])
    rw [hself.deriv, Real.sqrt_sq (norm_nonneg (γ t))]
    linarith [hdiss t htmem.1 (γ t) (v t) hmem]

/-- **Hilbert radial dissipation norm envelope**: `⟪x, v⟫_ℝ ≤ -c * ‖x‖` (`0 ≤ c`) implies
`‖γ t‖ ≤ max 0 (‖γ t₁‖ - c * (t - t₁))` for all `t ≥ t₁`. -/
theorem norm_le_sub_of_isNonautDiffInclusionSolFrom_inner_le_neg_mul_norm
    {F : ℝ → H → Set H} {t₁ c : ℝ} (hc : 0 ≤ c) {γ : ℝ → H}
    (hγ : IsNonautDiffInclusionSolFrom F t₁ γ)
    (hdiss : ∀ t ≥ t₁, ∀ x : H, ∀ v ∈ F t x, inner ℝ x v ≤ -c * ‖x‖) {t : ℝ} (ht : t₁ ≤ t) :
    ‖γ t‖ ≤ max 0 (‖γ t₁‖ - c * (t - t₁)) := by
  obtain ⟨hac, hder⟩ := norm_sq_lyapunov_hypotheses hγ hdiss
  simpa only [Real.sqrt_sq (norm_nonneg _), mul_div_cancel_left₀ c (two_ne_zero : (2 : ℝ) ≠ 0)]
    using sqrt_le_sub_of_isAbsolutelyContinuousOn_ae_deriv_le (by positivity : 0 ≤ 2 * c)
      (fun s _ ↦ sq_nonneg ‖γ s‖) hac hder t ht

/-- **Hilbert finite-time radial settling**: `⟪x, v⟫_ℝ ≤ -c * ‖x‖` (`0 < c`) implies `γ t = 0`
for all `t ≥ t₁ + ‖γ t₁‖ / c`. -/
theorem eq_zero_of_isNonautDiffInclusionSolFrom_inner_le_neg_mul_norm
    {F : ℝ → H → Set H} {t₁ c : ℝ} (hc : 0 < c) {γ : ℝ → H}
    (hγ : IsNonautDiffInclusionSolFrom F t₁ γ)
    (hdiss : ∀ t ≥ t₁, ∀ x : H, ∀ v ∈ F t x, inner ℝ x v ≤ -c * ‖x‖)
    {t : ℝ} (ht : t₁ + ‖γ t₁‖ / c ≤ t) : γ t = 0 := by
  obtain ⟨hac, hder⟩ := norm_sq_lyapunov_hypotheses hγ hdiss
  have htime : t₁ + 2 * Real.sqrt (‖γ t₁‖ ^ 2) / (2 * c) ≤ t := by
    rwa [Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (eq_zero_of_ge_settling_time
    (by positivity : 0 < 2 * c) (fun s _ ↦ sq_nonneg ‖γ s‖) hac hder htime))

end HilbertRadialSettling

end SqrtSettling

/-! ## 3. Global Filippov Existence under Linear Growth -/

section LinearGrowthExistence

section NormedGrowthHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def radialRetract (R : ℝ) (x : E) : E := (R / max R ‖x‖) • x

private lemma continuous_radialRetract {R : ℝ} (hR : 0 < R) :
    Continuous (radialRetract R : E → E) :=
  (continuous_const.div (continuous_const.max continuous_norm)
    fun x ↦ (hR.trans_le (le_max_left R ‖x‖)).ne').smul continuous_id

private lemma radialRetract_eq_self {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ ≤ R) :
    radialRetract R x = x := by simp [radialRetract, max_eq_left hx, div_self hR.ne']

private lemma norm_radialRetract_le_radius {R : ℝ} (hR : 0 < R) (x : E) :
    ‖radialRetract R x‖ ≤ R := by
  have hmax_pos : 0 < max R ‖x‖ := hR.trans_le (le_max_left R ‖x‖)
  have hdiv_nn : 0 ≤ R / max R ‖x‖ := div_nonneg hR.le hmax_pos.le
  rw [radialRetract, norm_smul, Real.norm_of_nonneg hdiv_nn]
  exact (mul_le_mul_of_nonneg_left (le_max_right R ‖x‖) hdiv_nn).trans_eq
    (div_mul_cancel₀ R hmax_pos.ne')

private lemma norm_radialRetract_le_norm {R : ℝ} (hR : 0 < R) (x : E) :
    ‖radialRetract R x‖ ≤ ‖x‖ := by
  have hmax_pos : 0 < max R ‖x‖ := hR.trans_le (le_max_left R ‖x‖)
  rw [radialRetract, norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hmax_pos.le)]
  exact (mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (le_max_left R ‖x‖) hmax_pos.le)
    (norm_nonneg x)).trans_eq (one_mul ‖x‖)

private lemma norm_le_exp_of_bochner_linear_growth {γ v : ℝ → E} {a b α β : ℝ}
    (hab : a ≤ b) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hv : IntervalIntegrable v volume a b)
    (hrep : ∀ t ∈ Set.Icc a b, γ t = γ a + ∫ s in a..t, v s)
    (hgrowth : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), ‖v s‖ ≤ α + β * ‖γ s‖) :
    ∀ t ∈ Set.Icc a b, ‖γ t‖ ≤ (‖γ a‖ + α * (b - a)) * Real.exp (β * (b - a)) := by
  have hβγ_int : IntervalIntegrable (fun s ↦ β * ‖γ s‖) volume a b := by
    have hc : ContinuousOn (fun s ↦ β * ‖γ s‖) (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact continuousOn_const.mul (IsAbsolutelyContinuousOn.continuousOn hab ⟨v, hv, hrep⟩).norm
    exact hc.intervalIntegrable
  let C₀ : ℝ := ‖γ a‖ + α * (b - a)
  have hC₀ : 0 ≤ C₀ := add_nonneg (norm_nonneg _) (mul_nonneg hα (sub_nonneg.mpr hab))
  let Φ : ℝ → ℝ := fun t ↦ C₀ + ∫ s in a..t, β * ‖γ s‖
  have hγ_le_Φ : ∀ t ∈ Set.Icc a b, ‖γ t‖ ≤ Φ t := fun t ht ↦ by
    have hsub : Set.uIcc a t ⊆ Set.uIcc a b := by
      rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Set.Icc_subset_Icc_right ht.2
    have hβ_sub := hβγ_int.mono_set hsub
    have hmono := intervalIntegral.integral_mono_ae_restrict ht.1 (hv.mono_set hsub).norm
      (intervalIntegrable_const.add hβ_sub)
      (ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right ht.2) hgrowth)
    rw [intervalIntegral.integral_add intervalIntegrable_const hβ_sub,
      intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hα_le : (t - a) * α ≤ α * (b - a) := by
      rw [mul_comm (t - a) α]; exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hα
    rw [hrep t ht]; dsimp only [Φ, C₀]
    linarith [norm_add_le (γ a) (∫ s in a..t, v s),
      intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := v) ht.1]
  have hΦ_ac : IsAbsolutelyContinuousOn Φ a b := ⟨_, hβγ_int, fun _ _ ↦ by simp [Φ]⟩
  have hΦ_deriv : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), deriv Φ s ≤ -(-β) * Φ s := by
    filter_upwards [IsAbsolutelyContinuousOn.ae_hasDerivAt (γ := Φ) hab hβγ_int
      (fun _ _ ↦ by simp [Φ]), ae_restrict_mem measurableSet_Icc] with s hds hsmem
    rw [hds.deriv, neg_neg]; exact mul_le_mul_of_nonneg_left (hγ_le_Φ s hsmem) hβ
  intro t ht
  have hΦ_t : Φ t ≤ C₀ * Real.exp (β * (t - a)) := by
    simpa only [show Φ a = C₀ by simp [Φ], neg_neg] using
      le_mul_exp_of_isAbsolutelyContinuousOn_Icc_ae_deriv_le ht.1
        (isAbsolutelyContinuousOn_mono hΦ_ac le_rfl ht.1 ht.2)
        (ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right ht.2) hΦ_deriv)
  exact (hγ_le_Φ t ht).trans (hΦ_t.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hβ)) hC₀))

private lemma exists_isNonautDiffInclusionSolFrom_of_unit_steps {F : ℝ → E → Set E} {t₀ : ℝ}
    (hex_unit : ∀ (k : ℕ) (y : E), ∃ σ : ℝ → E,
      σ (t₀ + k) = y ∧ IsNonautDiffInclusionSolOn F (t₀ + k) (t₀ + (k + 1 : ℕ)) σ) (x₀ : E) :
    ∃ γ : ℝ → E, γ t₀ = x₀ ∧ IsNonautDiffInclusionSolFrom F t₀ γ := by
  classical
  let step : ℕ → (E × (ℝ → E)) := Nat.rec (x₀, (hex_unit 0 x₀).choose) fun k p ↦
    (p.2 (t₀ + (k + 1 : ℕ)), (hex_unit (k + 1) (p.2 (t₀ + (k + 1 : ℕ)))).choose)
  let σ (k : ℕ) : ℝ → E := (step k).2
  have hσ_sol (k : ℕ) : IsNonautDiffInclusionSolOn F (t₀ + k) (t₀ + (k + 1 : ℕ)) (σ k) := by
    cases k <;> exact (hex_unit _ _).choose_spec.2
  have hσ_init_zero : σ 0 t₀ = x₀ := by
    change (hex_unit 0 x₀).choose t₀ = x₀
    simpa only [Nat.cast_zero, add_zero] using (hex_unit 0 x₀).choose_spec.1
  have hσ_match (k : ℕ) : σ (k + 1) (t₀ + (k + 1 : ℕ)) = σ k (t₀ + (k + 1 : ℕ)) :=
    (hex_unit (k + 1) ((step k).2 (t₀ + (k + 1 : ℕ)))).choose_spec.1
  let γ : ℝ → E := fun t ↦ if t ≤ t₀ then x₀ else σ ⌊t - t₀⌋₊ t
  have hγ_nat (k : ℕ) : γ (t₀ + (k + 1 : ℕ)) = σ (k + 1) (t₀ + (k + 1 : ℕ)) := by
    have hgt : t₀ < t₀ + (k + 1 : ℕ) := by push_cast; linarith
    dsimp only [γ]; rw [ite_eq_right (not_le_of_gt hgt), add_sub_cancel_left, Nat.floor_natCast]
  have hγ_on_cell (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (t₀ + k) (t₀ + (k + 1 : ℕ))) :
      γ t = σ k t := by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt1
    · cases k with | zero => simp [γ, hσ_init_zero] | succ k => exact hγ_nat k
    · have hgt : t₀ < t := lt_of_le_of_lt (by linarith) hlt1
      rcases eq_or_lt_of_le ht.2 with rfl | hlt2
      · rw [hγ_nat k, hσ_match k]
      · have hfl : ⌊t - t₀⌋₊ = k := (Nat.floor_eq_iff (sub_nonneg.mpr hgt.le)).mpr
          ⟨by linarith, by push_cast at hlt2; linarith⟩
        dsimp only [γ]; rw [ite_eq_right (not_le_of_gt hgt), hfl]
  have hγ_cell_sol (k : ℕ) : IsNonautDiffInclusionSolOn F (t₀ + k) (t₀ + (k + 1 : ℕ)) γ := by
    obtain ⟨v, hv, hrep, hae⟩ := hσ_sol k
    refine ⟨v, hv, fun t ht ↦ ?_, ?_⟩
    · rw [hγ_on_cell k ht, hγ_on_cell k (left_mem_Icc.mpr (by push_cast; linarith))]
      exact hrep t ht
    · filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
      rwa [hγ_on_cell k htmem]
  have hγ_N : ∀ N : ℕ, IsNonautDiffInclusionSolOn F t₀ (t₀ + (N + 1 : ℕ)) γ := fun N ↦ by
    induction N with
    | zero => simpa only [Nat.cast_zero, add_zero] using hγ_cell_sol 0
    | succ N ih =>
      simpa only [ite_self] using
        ih.concat (by push_cast; linarith) (by push_cast; linarith) (hγ_cell_sol (N + 1)) rfl
  have hsol_all : ∀ T > t₀, IsNonautDiffInclusionSolOn F t₀ T γ := fun T hT ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (T - t₀)
    exact (hγ_N N).mono le_rfl hT.le (by push_cast; linarith)
  refine ⟨γ, ite_eq_left le_rfl, fun t ht ↦ ?_, hsol_all⟩
  exact ((hsol_all (t + 1) (by linarith [mem_Ici.mp ht])).isAbsolutelyContinuousOn.continuousOn
    (by linarith [mem_Ici.mp ht]) t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Set.Iio (t + 1), isOpen_Iio, by change t < t + 1; linarith,
        fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩⟩)

end NormedGrowthHelpers

section FiniteDimLinearGrowth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Finite-horizon Filippov existence under affine linear growth.**
On a finite-dimensional real normed space `E`, if `F : ℝ → E → Set E` has nonempty convex values on
`[a, b] × E` (`a < b`), a closed restricted graph over `[a, b]`, and satisfies
`‖v‖ ≤ α + β * ‖x‖` (`0 ≤ α`, `0 ≤ β`) on `[a, b]`, then every initial state `x₀ : E` admits a
finite-horizon solution `γ` on `[a, b]` with `γ a = x₀`. -/
theorem exists_isNonautDiffInclusionSolOn_of_linear_growth
    {F : ℝ → E → Set E} {a b α β : ℝ} (hab : a < b) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hne : ∀ t ∈ Set.Icc a b, ∀ x : E, (F t x).Nonempty)
    (hconv : ∀ t ∈ Set.Icc a b, ∀ x : E, Convex ℝ (F t x))
    (hclosed : IsClosed {p : (ℝ × E) × E | p.1.1 ∈ Set.Icc a b ∧ p.2 ∈ F p.1.1 p.1.2})
    (hgrowth : ∀ t ∈ Set.Icc a b, ∀ x : E, ∀ v ∈ F t x, ‖v‖ ≤ α + β * ‖x‖) (x₀ : E) :
    ∃ γ : ℝ → E, γ a = x₀ ∧ IsNonautDiffInclusionSolOn F a b γ := by
  let C₀ : ℝ := ‖x₀‖ + α * (b - a)
  have hC₀ : 0 ≤ C₀ := add_nonneg (norm_nonneg _) (mul_nonneg hα (sub_nonneg.mpr hab.le))
  let R : ℝ := C₀ * Real.exp (β * (b - a)) + 1
  have hR_pos : 0 < R := by positivity
  let clamp : ℝ → ℝ := fun t ↦ max a (min b t)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Set.Icc a b := fun t ↦
    ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hclamp_eq : ∀ t ∈ Set.Icc a b, clamp t = t := fun t ht ↦ by
    simp only [clamp, min_eq_right ht.2, max_eq_right ht.1]
  let K : ℝ × E → Set (ℝ × E) := fun p ↦ {(1 : ℝ)} ×ˢ F (clamp p.1) (radialRetract R p.2)
  let Rk : ℝ := max 1 (α + β * R)
  have hK_bdd : ∀ p : ℝ × E, ∀ w ∈ K p, ‖w‖ ≤ Rk := by
    rintro p ⟨w₁, w₂⟩ ⟨hw₁, hw₂⟩
    rw [mem_singleton_iff] at hw₁; subst hw₁; rw [Prod.norm_def, norm_one]
    have h1 := hgrowth (clamp p.1) (hclamp_mem p.1) (radialRetract R p.2) w₂ hw₂
    have h2 := mul_le_mul_of_nonneg_left (norm_radialRetract_le_radius hR_pos p.2) hβ
    exact max_le (le_max_left _ _) ((by linarith : ‖w₂‖ ≤ α + β * R).trans (le_max_right _ _))
  have hK_marchaud : IsMarchaudMap K := by
    rw [isMarchaudMap_iff]
    refine ⟨fun p ↦ (singleton_nonempty (1 : ℝ)).prod (hne _ (hclamp_mem p.1) _),
      fun p ↦ (convex_singleton (1 : ℝ)).prod (hconv _ (hclamp_mem p.1) _), ?_,
      isLocallyBoundedSetValued_iff.mpr fun _ ↦ ⟨univ, univ_mem, Rk, fun p _ w hw ↦ hK_bdd p w hw⟩⟩
    rw [hasClosedGraphSetValued_iff]
    let Φ : (ℝ × E) × (ℝ × E) → (ℝ × E) × E :=
      fun q ↦ ((clamp q.1.1, radialRetract R q.1.2), q.2.2)
    have hΦ_cont : Continuous Φ := ((hclamp_cont.comp (continuous_fst.comp continuous_fst)).prodMk
      ((continuous_radialRetract hR_pos).comp (continuous_snd.comp continuous_fst))).prodMk
        (continuous_snd.comp continuous_snd)
    have heq : {q : (ℝ × E) × (ℝ × E) | q.2 ∈ K q.1} = {q : (ℝ × E) × (ℝ × E) | q.2.1 = 1} ∩
        Φ ⁻¹' {p : (ℝ × E) × E | p.1.1 ∈ Set.Icc a b ∧ p.2 ∈ F p.1.1 p.1.2} := by
      ext q; simp only [K, Φ, mem_ofPred_eq, mem_prod, mem_singleton_iff, mem_inter_iff,
        mem_preimage, hclamp_mem q.1.1, true_and]
    rw [heq]
    exact (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const).inter
      (hclosed.preimage hΦ_cont)
  obtain ⟨Γ, hΓa, W, hW_int, hΓ_rep, hW_ae⟩ :=
    exists_isNonautDiffInclusionSolOn_affine_marchaud (0 : (ℝ × E) →L[ℝ] ℝ × E) hK_marchaud
      (zero_le_one.trans (le_max_left _ _)) hK_bdd hab (g := fun _ : ℝ ↦ (0 : ℝ × E))
      aestronglyMeasurable_const le_rfl (Eventually.of_forall fun _ ↦ by simp) (a, x₀)
  let fstL : ℝ × E →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ E
  let sndL : ℝ × E →L[ℝ] E := ContinuousLinearMap.snd ℝ ℝ E
  let τ : ℝ → ℝ := fun t ↦ (Γ t).1
  let γ : ℝ → E := fun t ↦ (Γ t).2
  let w₁ : ℝ → ℝ := fun s ↦ (W s).1
  let v : ℝ → E := fun s ↦ (W s).2
  have hv_int : IntervalIntegrable v volume a b :=
    ⟨sndL.integrable_comp hW_int.1, sndL.integrable_comp hW_int.2⟩
  have hγa : γ a = x₀ := congrArg Prod.snd hΓa
  have hsub_at : ∀ {t : ℝ}, t ∈ Set.Icc a b → Set.uIcc a t ⊆ Set.uIcc a b := fun ht ↦ by
    rw [uIcc_of_le ht.1, uIcc_of_le hab.le]; exact Set.Icc_subset_Icc_right ht.2
  have hτ_rep : ∀ t ∈ Set.Icc a b, τ t = a + ∫ s in a..t, w₁ s := fun t ht ↦ by
    have h1 := congrArg fstL (hΓ_rep t ht)
    rw [map_add, ← fstL.intervalIntegral_comp_comm (hW_int.mono_set (hsub_at ht))] at h1
    simpa [τ, w₁, fstL, congrArg Prod.fst hΓa] using h1
  have hγ_rep : ∀ t ∈ Set.Icc a b, γ t = γ a + ∫ s in a..t, v s := fun t ht ↦ by
    have h2 := congrArg sndL (hΓ_rep t ht)
    rw [map_add, ← sndL.intervalIntegral_comp_comm (hW_int.mono_set (hsub_at ht))] at h2
    simpa [γ, v, sndL] using h2
  have hW_mem : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)),
      w₁ s = 1 ∧ v s ∈ F (clamp (τ s)) (radialRetract R (γ s)) := by
    filter_upwards [hW_ae] with s ⟨w, hwK, hw_eq⟩
    simp only [zero_apply, zero_add] at hw_eq; subst hw_eq
    simpa only [K, mem_prod, mem_singleton_iff] using hwK
  have hτ_eq : ∀ t ∈ Set.Icc a b, τ t = t := fun t ht ↦ by
    have hcongr : ∫ s in a..t, w₁ s = ∫ _s in a..t, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hW_mem] with s hs hsmem
      rw [uIoc_of_le ht.1] at hsmem; exact (hs ⟨hsmem.1.le, hsmem.2.trans ht.2⟩).1
    rw [hτ_rep t ht, hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one, add_sub_cancel]
  have hv_growth : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), ‖v s‖ ≤ α + β * ‖γ s‖ :=
    hW_mem.mono fun s ⟨_, hvF⟩ ↦ by
      have h1 := hgrowth (clamp (τ s)) (hclamp_mem (τ s)) (radialRetract R (γ s)) (v s) hvF
      linarith [mul_le_mul_of_nonneg_left (norm_radialRetract_le_norm hR_pos (γ s)) hβ]
  have hγ_le_R : ∀ t ∈ Set.Icc a b, ‖γ t‖ ≤ R := fun t ht ↦ by
    have hbd := norm_le_exp_of_bochner_linear_growth hab.le hα hβ hv_int hγ_rep hv_growth t ht
    rw [hγa] at hbd; dsimp only [R, C₀]; linarith
  refine ⟨γ, hγa, v, hv_int, hγ_rep, ?_⟩
  filter_upwards [hW_mem, ae_restrict_mem measurableSet_Icc] with t ⟨_, hvF⟩ htmem
  rwa [hτ_eq t htmem, hclamp_eq t htmem, radialRetract_eq_self hR_pos (hγ_le_R t htmem)] at hvF

/-- **Global Filippov existence under local affine linear growth.**
On a finite-dimensional real normed space `E`, if `F : ℝ → E → Set E` has nonempty convex values on
`[t₀, ∞) × E`, and on every compact horizon `[t₀, T]` (`T > t₀`) has a closed restricted graph and
satisfies `‖v‖ ≤ α + β * ‖x‖` for some `α, β ≥ 0`, then every initial state `x₀ : E` admits a
global forward solution `γ` from `t₀` with `γ t₀ = x₀`. -/
theorem exists_isNonautDiffInclusionSolFrom_of_linear_growth {F : ℝ → E → Set E} {t₀ : ℝ}
    (hne : ∀ t ≥ t₀, ∀ x : E, (F t x).Nonempty)
    (hconv : ∀ t ≥ t₀, ∀ x : E, Convex ℝ (F t x))
    (hclosed : ∀ T > t₀, IsClosed {p : (ℝ × E) × E | p.1.1 ∈ Set.Icc t₀ T ∧ p.2 ∈ F p.1.1 p.1.2})
    (hgrowth : ∀ T > t₀, ∃ α ≥ 0, ∃ β ≥ 0,
      ∀ t ∈ Set.Icc t₀ T, ∀ x : E, ∀ v ∈ F t x, ‖v‖ ≤ α + β * ‖x‖) (x₀ : E) :
    ∃ γ : ℝ → E, γ t₀ = x₀ ∧ IsNonautDiffInclusionSolFrom F t₀ γ := by
  refine exists_isNonautDiffInclusionSolFrom_of_unit_steps (fun k y ↦ ?_) x₀
  have hT : t₀ < t₀ + (k + 1 : ℕ) := by push_cast; linarith
  have hsub : Set.Icc (t₀ + k) (t₀ + (k + 1 : ℕ)) ⊆ Set.Icc t₀ (t₀ + (k + 1 : ℕ)) :=
    Set.Icc_subset_Icc_left (by linarith)
  obtain ⟨α, hα, β, hβ, hgr⟩ := hgrowth (t₀ + (k + 1 : ℕ)) hT
  have hcl_sub : IsClosed
      {p : (ℝ × E) × E | p.1.1 ∈ Set.Icc (t₀ + k) (t₀ + (k + 1 : ℕ)) ∧ p.2 ∈ F p.1.1 p.1.2} := by
    have heq :
        {p : (ℝ × E) × E | p.1.1 ∈ Set.Icc (t₀ + k) (t₀ + (k + 1 : ℕ)) ∧ p.2 ∈ F p.1.1 p.1.2} =
          ((fun p : (ℝ × E) × E ↦ p.1.1) ⁻¹' Set.Icc (t₀ + k) (t₀ + (k + 1 : ℕ))) ∩
            {p : (ℝ × E) × E | p.1.1 ∈ Set.Icc t₀ (t₀ + (k + 1 : ℕ)) ∧ p.2 ∈ F p.1.1 p.1.2} := by
      ext p; simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hsub h1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [heq]; exact (isClosed_Icc.preimage (continuous_fst.comp continuous_fst)).inter
      (hclosed (t₀ + (k + 1 : ℕ)) hT)
  exact exists_isNonautDiffInclusionSolOn_of_linear_growth (by push_cast; linarith) hα hβ
    (fun t ht x ↦ hne t (hsub ht).1 x) (fun t ht x ↦ hconv t (hsub ht).1 x) hcl_sub
    (fun t ht x v hv ↦ hgr t (hsub ht) x v hv) y

end FiniteDimLinearGrowth

end LinearGrowthExistence

/-! ## 4. Separation, Equality, and Sharpness Witnesses -/

section Witnesses

/-- Geometric separation between isotropic `ODE.unitBallSgn` and coordinatewise
`ODE.euclideanSetValuedSgn` on `EuclideanSpace ℝ (Fin 2)` both away from and at `0`. -/
theorem unitBallSgn_ne_euclideanSetValuedSgn_fin_two :
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    (v ∈ euclideanSetValuedSgn v ∧ v ∉ unitBallSgn v) ∧
      (v ∈ euclideanSetValuedSgn 0 ∧ v ∉ unitBallSgn (0 : EuclideanSpace ℝ (Fin 2))) := by
  dsimp only
  set v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hv_sq : ‖v‖ ^ 2 = 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [v]
  have hv_gt_one : ¬ ‖v‖ ≤ 1 := fun hle ↦ by nlinarith [norm_nonneg v]
  refine ⟨⟨fun i ↦ by fin_cases i <;> simp [v],
      fun h ↦ hv_gt_one (norm_le_one_of_mem_unitBallSgn h)⟩,
    ⟨fun i ↦ by fin_cases i <;> simp [v],
      fun h ↦ hv_gt_one (norm_le_one_of_mem_unitBallSgn h)⟩⟩

/-- Exact equality witness `W t = (max 0 (1 - t)) ^ 2` for finite-time square-root Lyapunov
settling (`κ = 2`, `t₁ = 0`), attaining exact equality and exact hitting time `tf = 1`. -/
theorem sqrt_settling_equality_witness :
    let W : ℝ → ℝ := fun t ↦ (max 0 (1 - t)) ^ 2
    (∀ t ≥ (0 : ℝ), 0 ≤ W t) ∧ (∀ T > (0 : ℝ), IsAbsolutelyContinuousOn W 0 T) ∧
      (∀ T > (0 : ℝ), ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), deriv W t ≤ -2 * Real.sqrt (W t)) ∧
      (∀ t ≥ (0 : ℝ), Real.sqrt (W t) = max 0 (Real.sqrt (W 0) - t)) ∧
      (∀ t ≥ (1 : ℝ), W t = 0) ∧ ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < W t := by
  dsimp only
  let v : ℝ → ℝ := fun s ↦ -2 * max 0 (1 - s)
  have hv_cont : Continuous v :=
    continuous_const.mul (continuous_const.max (continuous_const.sub continuous_id))
  have hderiv_all : ∀ s : ℝ, HasDerivAt (fun t ↦ (max 0 (1 - t)) ^ 2) (v s) s := fun s ↦ by
    rcases lt_trichotomy s 1 with hs | rfl | hs
    · have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
      rw [show v s = -2 * (1 - s) by dsimp only [v]; rw [max_eq_right (by linarith)]]
      exact ((h1.pow 2).congr_deriv (by ring)).congr_of_eventuallyEq
        (mem_of_superset (Iio_mem_nhds hs) fun u hu ↦ by
          change (max 0 (1 - u)) ^ 2 = (1 - u) ^ 2
          rw [max_eq_right (by linarith [mem_Iio.mp hu])])
    · rw [show v 1 = 0 by simp [v], hasDerivAt_iff_tendsto_slope_zero]
      have habs0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] 0) (𝓝 0) := by
        simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm (fun h ↦ ?_) habs0
      rw [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_inv]
      have h1 : max 0 (1 - (1 + h)) ≤ |h| := max_le (abs_nonneg h) (by linarith [neg_abs_le h])
      have hsq : |(max 0 (1 - (1 + h))) ^ 2 - (max 0 (1 - 1)) ^ 2| ≤ |h| ^ 2 := by
        simp only [sub_self, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          sub_zero, abs_pow]
        rw [abs_of_nonneg (le_max_left _ _)]; exact pow_le_pow_left₀ (le_max_left _ _) h1 2
      by_cases hh0 : h = 0
      · subst hh0; simp
      · calc |h|⁻¹ * |(max 0 (1 - (1 + h))) ^ 2 - (max 0 (1 - 1)) ^ 2|
            ≤ |h|⁻¹ * |h| ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = |h| := by rw [sq, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh0), one_mul]
    · rw [show v s = 0 by dsimp only [v]; rw [max_eq_left (by linarith)]; ring]
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
        (mem_of_superset (Ioi_mem_nhds hs) fun u hu ↦ by
          change (max 0 (1 - u)) ^ 2 = 0; rw [max_eq_left (by linarith [mem_Ioi.mp hu])]; ring)
  have hrep_all : ∀ t : ℝ, (max 0 (1 - t)) ^ 2 = (max 0 (1 - 0)) ^ 2 + ∫ s in (0 : ℝ)..t, v s :=
    fun t ↦ by
      linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ (max 0 (1 - s)) ^ 2) (f' := v) (fun s _ ↦ hderiv_all s)
        (hv_cont.intervalIntegrable 0 t)]
  refine ⟨fun _ _ ↦ sq_nonneg _,
    fun T _ ↦ ⟨v, hv_cont.intervalIntegrable 0 T, fun t _ ↦ hrep_all t⟩,
    fun _ _ ↦ Eventually.of_forall fun s ↦ by
      rw [(hderiv_all s).deriv, Real.sqrt_sq (le_max_left 0 (1 - s))],
    fun t _ ↦ by simp [Real.sqrt_sq (le_max_left 0 (1 - t))],
    fun t ht ↦ by rw [max_eq_left (by linarith)]; ring,
    fun t ht ↦ by rw [max_eq_right (by linarith [ht.2])]; exact sq_pos_of_pos (by linarith [ht.2])⟩

/-- Sharpness witness for `0 < κ` in `ODE.eq_zero_of_ge_settling_time`: for `κ = 0`, `W ≡ 1`
satisfies `deriv W t ≤ -0 * Real.sqrt (W t)` everywhere without ever hitting `0`. -/
theorem sqrt_settling_sharpness_kappa_zero :
    ∃ W : ℝ → ℝ, (∀ t ≥ (0 : ℝ), 0 ≤ W t) ∧ (∀ T > (0 : ℝ), IsAbsolutelyContinuousOn W 0 T) ∧
      (∀ T > (0 : ℝ), ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
        deriv W t ≤ -(0 : ℝ) * Real.sqrt (W t)) ∧ ∀ t ≥ (0 : ℝ), W t ≠ 0 :=
  ⟨fun _ ↦ 1, fun _ _ ↦ zero_le_one, fun _ _ ↦ ⟨0, intervalIntegrable_const, fun _ _ ↦ by simp⟩,
    fun _ _ ↦ Eventually.of_forall fun _ ↦ by simp, fun _ _ ↦ one_ne_zero⟩

/-- Active 2D non-autonomous witness for `ODE.exists_isNonautDiffInclusionSolFrom_of_linear_growth`
with linear state feedback, oscillatory forcing, and isotropic `ODE.unitBallSgn` feedback. -/
theorem exists_isNonautDiffInclusionSolFrom_linear_growth_witness :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), γ 0 = WithLp.toLp 2 ![2, -1] ∧
      IsNonautDiffInclusionSolFrom (fun t x ↦ {y | ∃ η ∈ unitBallSgn x,
        y = -x + WithLp.toLp 2 ![Real.cos t, Real.sin t] - η}) 0 γ := by
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![Real.cos t, Real.sin t]
  have hg_cont : Continuous g :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp <| continuous_pi fun i ↦ by
      fin_cases i
      · exact Real.continuous_cos
      · exact Real.continuous_sin
  let F : ℝ → EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun t x ↦ {y | ∃ η ∈ unitBallSgn x, y = -x + g t - η}
  refine exists_isNonautDiffInclusionSolFrom_of_linear_growth
    (F := F) (t₀ := 0) (fun t _ x ↦ ?_) (fun t _ x ↦ ?_) (fun T _ ↦ ?_) (fun T _ ↦ ?_)
    (WithLp.toLp 2 ![2, -1])
  · obtain ⟨η, hη⟩ := nonempty_unitBallSgn x; exact ⟨-x + g t - η, η, hη, rfl⟩
  · rintro _ ⟨η₁, h₁, rfl⟩ _ ⟨η₂, h₂, rfl⟩ a b ha hb hab
    refine ⟨a • η₁ + b • η₂, convex_unitBallSgn x h₁ h₂ ha hb hab, ?_⟩
    calc a • (-x + g t - η₁) + b • (-x + g t - η₂)
        = (a + b) • (-x + g t) - (a • η₁ + b • η₂) := by simp only [smul_sub, add_smul]; abel
      _ = -x + g t - (a • η₁ + b • η₂) := by rw [hab, one_smul]
  · let Ψ : (ℝ × EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ (p.1.2, -p.1.2 + g p.1.1 - p.2)
    have hΨ_cont : Continuous Ψ := (continuous_snd.comp continuous_fst).prodMk
      (((continuous_snd.comp continuous_fst).neg.add
        (hg_cont.comp (continuous_fst.comp continuous_fst))).sub continuous_snd)
    have heq : {p : (ℝ × EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2) |
        p.1.1 ∈ Set.Icc 0 T ∧ p.2 ∈ F p.1.1 p.1.2} =
        ((fun p : (ℝ × EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2) ↦ p.1.1) ⁻¹'
          Set.Icc 0 T) ∩
          Ψ ⁻¹' {q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
            q.2 ∈ unitBallSgn q.1} := by
      ext p; simp only [F, Ψ, mem_ofPred_eq, mem_inter_iff, mem_preimage]
      refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨-p.1.2 + g p.1.1 - p.2, h, by abel⟩⟩
      rintro ⟨η, hη, hpeq⟩; rw [hpeq]; simpa only [sub_sub_cancel] using hη
    rw [heq]
    exact (isClosed_Icc.preimage (continuous_fst.comp continuous_fst)).inter
      (hasClosedGraphSetValued_unitBallSgn.preimage hΨ_cont)
  · refine ⟨2, zero_le_two, 1, zero_le_one, fun t _ x y ⟨η, hη, hy⟩ ↦ ?_⟩
    subst hy
    have hsq : ‖g t‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      nlinarith [Real.cos_sq_add_sin_sq t]
    have hgn : ‖g t‖ ≤ 1 := by nlinarith [norm_nonneg (g t)]
    have htri1 := norm_sub_le (-x + g t) η
    have htri2 := norm_add_le (-x) (g t); rw [norm_neg] at htri2
    linarith [norm_le_one_of_mem_unitBallSgn hη]

end Witnesses

end ODE
