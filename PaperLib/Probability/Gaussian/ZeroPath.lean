/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.FunctionalLimit.Donsker
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.UnitInterval

/-!
# Pointed Continuous Path Spaces and Wiener Measure on `C₀([0, 1], ℝ)`

This module constructs the pointed continuous-path Banach space `ProbabilityTheory.ZeroPath T t₀`
of continuous real-valued paths on a topological space `T` vanishing at a basepoint `t₀ : T`,
together with the projection `ProbabilityTheory.toZeroPathUnitInterval` and the standard Wiener
probability measure `ProbabilityTheory.stdWienerZeroMeasure` on
`ProbabilityTheory.ZeroPathUnitInterval = ZeroPath unitInterval 0`.

## Main declarations

* `ProbabilityTheory.zeroPathSubmodule`, `ProbabilityTheory.ZeroPath`: the closed subspace of
  `C(T, ℝ)` vanishing at `t₀ : T`, complete whenever `T` is compact.
* `ProbabilityTheory.ZeroPath.coeCLM`, `ProbabilityTheory.ZeroPath.evalCLM`,
  `ProbabilityTheory.ZeroPath.precomp`: continuous linear inclusion, point evaluation, and
  basepoint-preserving precomposition maps on `ZeroPath`.
* `ProbabilityTheory.ZeroPathUnitInterval`, `ProbabilityTheory.toZeroPathUnitInterval`: the
  pointed unit-interval path space `C₀([0, 1], ℝ)` and the canonical projection `γ ↦ γ - γ 0`.
* `ProbabilityTheory.stdWienerZeroMeasure`, `ProbabilityTheory.map_coe_stdWienerZeroMeasure`,
  `ProbabilityTheory.hasLaw_eval_stdWienerZeroMeasure`,
  `ProbabilityTheory.hasLaw_sub_eval_stdWienerZeroMeasure`,
  `ProbabilityTheory.indepFun_sub_eval_evalFinset_stdWienerZeroMeasure`,
  `ProbabilityTheory.hasLaw_toZeroPathUnitInterval_unitIntervalRestrict_stdWienerZeroMeasure`: the
  standard Wiener measure on `ZeroPathUnitInterval` and its Gaussian law, independent increment, and
  pathwise restriction properties.

## References

* Rémi Lassalle, *Contraction criteria for Brownian filtrations samplings*, arXiv:2103.12093
  (2021) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Real
open scoped MeasureTheory ProbabilityTheory ENNReal NNReal Topology unitInterval

namespace ProbabilityTheory

/-! ### General Pointed Continuous Path Banach Space -/

section ZeroPath

variable (T : Type*) [TopologicalSpace T] (t₀ : T)

/-- The closed subspace of continuous real-valued functions on a topological space `T` vanishing
at the basepoint `t₀ : T`. -/
def zeroPathSubmodule : Submodule ℝ C(T, ℝ) :=
  LinearMap.ker (ContinuousMap.evalCLM ℝ (M := ℝ) t₀ : C(T, ℝ) →ₗ[ℝ] ℝ)

/-- Definitional formula for `zeroPathSubmodule`. -/
theorem zeroPathSubmodule_def :
    zeroPathSubmodule T t₀ =
      LinearMap.ker (ContinuousMap.evalCLM ℝ (M := ℝ) t₀ : C(T, ℝ) →ₗ[ℝ] ℝ) := by
  rfl

/-- Membership in `zeroPathSubmodule T t₀` is equivalent to vanishing at `t₀`. -/
@[simp, grind =]
theorem mem_zeroPathSubmodule_iff {γ : C(T, ℝ)} :
    γ ∈ zeroPathSubmodule T t₀ ↔ γ t₀ = 0 := by
  rfl

/-- The space of continuous real-valued paths on a topological space `T` vanishing at `t₀`. -/
abbrev ZeroPath : Type _ := ↥(zeroPathSubmodule T t₀)

instance instCompleteSpaceZeroPath [CompactSpace T] : CompleteSpace (ZeroPath T t₀) :=
  ContinuousLinearMap.completeSpace_ker (ContinuousMap.evalCLM ℝ (M := ℝ) t₀)

variable {T t₀}

namespace ZeroPath

/-- Every pointed path vanishes at the basepoint `t₀`. -/
@[simp, grind =]
theorem coe_apply_base (ω : ZeroPath T t₀) : (ω : C(T, ℝ)) t₀ = 0 :=
  ω.property

/-- Extensionality for `ZeroPath T t₀`: two pointed paths are equal if they agree pointwise. -/
@[ext]
theorem ext {ω₁ ω₂ : ZeroPath T t₀} (h : ∀ t : T, (ω₁ : C(T, ℝ)) t = (ω₂ : C(T, ℝ)) t) :
    ω₁ = ω₂ :=
  Subtype.ext (ContinuousMap.ext h)

/-- The norm on `ZeroPath T t₀` is the uniform norm on `C(T, ℝ)`. -/
theorem norm_def [CompactSpace T] (ω : ZeroPath T t₀) : ‖ω‖ = ‖(ω : C(T, ℝ))‖ := by
  rfl

variable (T t₀)

/-- Continuous linear inclusion `ZeroPath T t₀ →L[ℝ] C(T, ℝ)`. -/
def coeCLM : ZeroPath T t₀ →L[ℝ] C(T, ℝ) :=
  (zeroPathSubmodule T t₀).subtypeL

/-- Pointwise evaluation formula for `ZeroPath.coeCLM`. -/
@[simp, grind =]
theorem coeCLM_apply (ω : ZeroPath T t₀) : coeCLM T t₀ ω = (ω : C(T, ℝ)) := by
  rfl

/-- Continuous linear point evaluation at `t : T` on `ZeroPath T t₀`. -/
def evalCLM (t : T) : ZeroPath T t₀ →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ (M := ℝ) t).comp (coeCLM T t₀)

/-- Pointwise evaluation formula for `ZeroPath.evalCLM`. -/
@[simp, grind =]
theorem evalCLM_apply (t : T) (ω : ZeroPath T t₀) : evalCLM T t₀ t ω = (ω : C(T, ℝ)) t := by
  rfl

variable {T t₀}

/-- Precomposition of pointed paths along a basepoint-preserving continuous map `φ : C(S, T)`. -/
noncomputable def precomp {S : Type*} [TopologicalSpace S] [CompactSpace S] [CompactSpace T]
    {s₀ : S} (φ : C(S, T)) (hφ : φ s₀ = t₀) : ZeroPath T t₀ →L[ℝ] ZeroPath S s₀ :=
  LinearMap.mkContinuous
    { toFun := fun ω ↦ ⟨(ω : C(T, ℝ)).comp φ, by
        rw [mem_zeroPathSubmodule_iff, ContinuousMap.comp_apply, hφ, ω.coe_apply_base]⟩
      map_add' := fun ω₁ ω₂ ↦ by ext s; rfl
      map_smul' := fun c ω ↦ by ext s; rfl }
    1
    (fun ω ↦ by
      rw [one_mul]
      change ‖(ω : C(T, ℝ)).comp φ‖ ≤ ‖(ω : C(T, ℝ))‖
      refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun s ↦ ?_
      exact ContinuousMap.norm_coe_le_norm (ω : C(T, ℝ)) (φ s))

/-- Evaluation formula for `ZeroPath.precomp`. -/
@[simp, grind =]
theorem precomp_apply {S : Type*} [TopologicalSpace S] [CompactSpace S] [CompactSpace T]
    {s₀ : S} (φ : C(S, T)) (hφ : φ s₀ = t₀) (ω : ZeroPath T t₀) (s : S) :
    (precomp φ hφ ω : C(S, ℝ)) s = (ω : C(T, ℝ)) (φ s) := by
  rfl

/-- Precomposition of pointed paths is a contraction. -/
theorem norm_precomp_le {S : Type*} [TopologicalSpace S] [CompactSpace S] [CompactSpace T]
    {s₀ : S} (φ : C(S, T)) (hφ : φ s₀ = t₀) (ω : ZeroPath T t₀) :
    ‖precomp φ hφ ω‖ ≤ ‖ω‖ := by
  rw [norm_def, norm_def]
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun s ↦ ?_
  exact ContinuousMap.norm_coe_le_norm (ω : C(T, ℝ)) (φ s)

end ZeroPath

end ZeroPath

/-! ### Unit-Interval Path Space and Standard Wiener Measure -/

section UnitIntervalWiener

/-- The Banach space `C₀([0, 1], ℝ)` of continuous real paths on `[0, 1]` vanishing at `0`. -/
abbrev ZeroPathUnitInterval : Type := ZeroPath unitInterval 0

/-- Continuous linear projection `C([0, 1], ℝ) →L[ℝ] C₀([0, 1], ℝ)` sending `γ` to
`t ↦ γ t - γ 0`. -/
noncomputable def toZeroPathUnitInterval : C(unitInterval, ℝ) →L[ℝ] ZeroPathUnitInterval :=
  LinearMap.mkContinuous
    { toFun := fun γ ↦ ⟨γ - ContinuousMap.const unitInterval (γ 0), by
        rw [mem_zeroPathSubmodule_iff, sub_apply, ContinuousMap.const_apply,
          sub_self]⟩
      map_add' := fun γ₁ γ₂ ↦ by
        ext t
        change (γ₁ t + γ₂ t) - (γ₁ 0 + γ₂ 0) = (γ₁ t - γ₁ 0) + (γ₂ t - γ₂ 0)
        ring
      map_smul' := fun c γ ↦ by
        ext t
        change c * γ t - c * γ 0 = c * (γ t - γ 0)
        ring }
    2
    (fun γ ↦ by
      change ‖γ - ContinuousMap.const unitInterval (γ 0)‖ ≤ 2 * ‖γ‖
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun t ↦ ?_
      change ‖γ t - γ 0‖ ≤ 2 * ‖γ‖
      calc
        ‖γ t - γ 0‖ ≤ ‖γ t‖ + ‖γ 0‖ := norm_sub_le _ _
        _ ≤ ‖γ‖ + ‖γ‖ := add_le_add (ContinuousMap.norm_coe_le_norm γ t)
            (ContinuousMap.norm_coe_le_norm γ 0)
        _ = 2 * ‖γ‖ := by ring)

/-- Pointwise evaluation formula for `toZeroPathUnitInterval`. -/
@[simp, grind =]
theorem toZeroPathUnitInterval_apply (γ : C(unitInterval, ℝ)) (t : unitInterval) :
    (toZeroPathUnitInterval γ : C(unitInterval, ℝ)) t = γ t - γ 0 := by
  rfl

/-- `toZeroPathUnitInterval` acts as the identity on paths already vanishing at `0`. -/
@[simp, grind =]
theorem toZeroPathUnitInterval_coe (ω : ZeroPathUnitInterval) :
    toZeroPathUnitInterval (ω : C(unitInterval, ℝ)) = ω := by
  ext t
  rw [toZeroPathUnitInterval_apply, ω.coe_apply_base, sub_zero]

/-- Operator-norm bound `‖toZeroPathUnitInterval γ‖ ≤ 2 * ‖γ‖`. -/
theorem norm_toZeroPathUnitInterval_le (γ : C(unitInterval, ℝ)) :
    ‖toZeroPathUnitInterval γ‖ ≤ 2 * ‖γ‖ := by
  rw [ZeroPath.norm_def]
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun t ↦ ?_
  rw [toZeroPathUnitInterval_apply]
  calc
    ‖γ t - γ 0‖ ≤ ‖γ t‖ + ‖γ 0‖ := norm_sub_le _ _
    _ ≤ ‖γ‖ + ‖γ‖ := add_le_add (ContinuousMap.norm_coe_le_norm γ t)
        (ContinuousMap.norm_coe_le_norm γ 0)
    _ = 2 * ‖γ‖ := by ring

/-- The standard Wiener probability measure on the pointed path Banach space
`ZeroPathUnitInterval = C₀([0, 1], ℝ)`. -/
noncomputable def stdWienerZeroMeasure : Measure ZeroPathUnitInterval :=
  (stdWienerMeasure : Measure C(unitInterval, ℝ)).map toZeroPathUnitInterval

/-- Definitional formula for `stdWienerZeroMeasure`. -/
theorem stdWienerZeroMeasure_def :
    stdWienerZeroMeasure =
      (stdWienerMeasure : Measure C(unitInterval, ℝ)).map toZeroPathUnitInterval := by
  rfl

instance isProbabilityMeasure_stdWienerZeroMeasure :
    IsProbabilityMeasure stdWienerZeroMeasure :=
  (Measure.isProbabilityMeasure_map_iff
    toZeroPathUnitInterval.continuous.measurable.aemeasurable).2 inferInstance

/-- Pushing `stdWienerZeroMeasure` forward along the inclusion `Subtype.val` recovers
`stdWienerMeasure` on `C(unitInterval, ℝ)`. -/
theorem map_coe_stdWienerZeroMeasure :
    stdWienerZeroMeasure.map (Subtype.val : ZeroPathUnitInterval → C(unitInterval, ℝ)) =
      (stdWienerMeasure : Measure C(unitInterval, ℝ)) := by
  rw [stdWienerZeroMeasure_def,
    Measure.map_map continuous_subtypeVal.measurable toZeroPathUnitInterval.continuous.measurable]
  have h_ae : (Subtype.val ∘ toZeroPathUnitInterval) =ᵐ[(stdWienerMeasure : Measure _)] id := by
    filter_upwards [ae_eval_zero_wienerMeasure 1] with γ hγ
    ext t
    simp [hγ]
  rw [Measure.map_congr h_ae, Measure.map_id]

/-- Under `stdWienerZeroMeasure`, point evaluation at `t : unitInterval` has law
`gaussianReal 0 ⟨t, t.2.1⟩`. -/
theorem hasLaw_eval_stdWienerZeroMeasure (t : unitInterval) :
    HasLaw (fun ω : ZeroPathUnitInterval ↦ (ω : C(unitInterval, ℝ)) t)
      (gaussianReal 0 ⟨t.val, t.property.1⟩) stdWienerZeroMeasure where
  aemeasurable := (ZeroPath.evalCLM unitInterval 0 t).continuous.measurable.aemeasurable
  map_eq := by
    have h_comp : (fun ω : ZeroPathUnitInterval ↦ (ω : C(unitInterval, ℝ)) t) =
        (fun γ : C(unitInterval, ℝ) ↦ γ t) ∘ Subtype.val := rfl
    have hmeas : Measurable (fun γ : C(unitInterval, ℝ) ↦ γ t) :=
      (ContinuousMap.evalCLM ℝ (M := ℝ) t).continuous.measurable
    rw [h_comp, ← Measure.map_map hmeas continuous_subtypeVal.measurable,
      map_coe_stdWienerZeroMeasure]
    have h := (hasLaw_eval_wienerMeasure 1 t).map_eq
    have h1 : (1 : ℝ≥0) * ⟨t.val, t.property.1⟩ = ⟨t.val, t.property.1⟩ := one_mul _
    rw [h1] at h
    exact h

/-- Under `stdWienerZeroMeasure`, for `s ≤ t` in `unitInterval`, the increment `ω t - ω s` has
centered Gaussian law of variance `t - s`. -/
theorem hasLaw_sub_eval_stdWienerZeroMeasure {s t : unitInterval} (hst : s ≤ t) :
    HasLaw (fun ω : ZeroPathUnitInterval ↦ (ω : C(unitInterval, ℝ)) t - (ω : C(unitInterval, ℝ)) s)
      (gaussianReal 0 ⟨(t : ℝ) - (s : ℝ), sub_nonneg.mpr (Subtype.coe_le_coe.mpr hst)⟩)
      stdWienerZeroMeasure where
  aemeasurable :=
    ((ZeroPath.evalCLM unitInterval 0 t).continuous.sub
      (ZeroPath.evalCLM unitInterval 0 s).continuous).measurable.aemeasurable
  map_eq := by
    have h_comp : (fun ω : ZeroPathUnitInterval ↦
          (ω : C(unitInterval, ℝ)) t - (ω : C(unitInterval, ℝ)) s) =
        (fun γ : C(unitInterval, ℝ) ↦ γ t - γ s) ∘ Subtype.val := rfl
    have hmeas : Measurable (fun γ : C(unitInterval, ℝ) ↦ γ t - γ s) :=
      ((ContinuousMap.evalCLM ℝ (M := ℝ) t).continuous.sub
        (ContinuousMap.evalCLM ℝ (M := ℝ) s).continuous).measurable
    rw [h_comp, ← Measure.map_map hmeas continuous_subtypeVal.measurable,
      map_coe_stdWienerZeroMeasure]
    have h := (hasLaw_sub_eval_wienerMeasure 1 hst).map_eq
    have h1 : (1 : ℝ≥0) * ⟨(t : ℝ) - (s : ℝ), sub_nonneg.mpr (Subtype.coe_le_coe.mpr hst)⟩ =
        ⟨(t : ℝ) - (s : ℝ), sub_nonneg.mpr (Subtype.coe_le_coe.mpr hst)⟩ := one_mul _
    rw [h1] at h
    exact h

/-- Under `stdWienerZeroMeasure`, for `s ≤ t` and `J ⊆ [0, s]`, the increment `ω t - ω s` is
independent of `ContinuousMap.evalFinset J (ω : C(unitInterval, ℝ))`. -/
theorem indepFun_sub_eval_evalFinset_stdWienerZeroMeasure {s t : unitInterval} (hst : s ≤ t)
    (J : Finset unitInterval) (hJs : ∀ u ∈ J, u ≤ s) :
    IndepFun
      (fun ω : ZeroPathUnitInterval ↦ (ω : C(unitInterval, ℝ)) t - (ω : C(unitInterval, ℝ)) s)
      (fun ω : ZeroPathUnitInterval ↦ ContinuousMap.evalFinset J (ω : C(unitInterval, ℝ)))
      stdWienerZeroMeasure := by
  have h1 : Measurable (fun γ : C(unitInterval, ℝ) ↦ γ t - γ s) :=
    ((ContinuousMap.evalCLM ℝ (M := ℝ) t).continuous.sub
      (ContinuousMap.evalCLM ℝ (M := ℝ) s).continuous).measurable
  have h2 : Measurable (ContinuousMap.evalFinset J : C(unitInterval, ℝ) → J → ℝ) := by
    refine Continuous.measurable (continuous_pi fun u ↦ ?_)
    have heq : (fun γ : C(unitInterval, ℝ) ↦ ContinuousMap.evalFinset J γ u) =
        fun γ ↦ γ u.val := by
      ext γ
      exact ContinuousMap.evalFinset_apply J γ u
    rw [heq]
    exact (ContinuousMap.evalCLM ℝ (M := ℝ) u.val).continuous
  have hind := indepFun_sub_eval_evalFinset_wienerMeasure 1 hst J hJs
  change ((fun γ ↦ γ t - γ s) ∘ Subtype.val) ⟂ᵢ[stdWienerZeroMeasure]
    (ContinuousMap.evalFinset J ∘ Subtype.val)
  rw [indepFun_iff_map_prod_eq_prod_map_map (h1.comp continuous_subtypeVal.measurable).aemeasurable
    (h2.comp continuous_subtypeVal.measurable).aemeasurable]
  rw [indepFun_iff_map_prod_eq_prod_map_map h1.aemeasurable h2.aemeasurable] at hind
  have hprod : (fun ω : ZeroPathUnitInterval ↦
        (((fun γ : C(unitInterval, ℝ) ↦ γ t - γ s) ∘ Subtype.val) ω,
          (ContinuousMap.evalFinset J ∘ Subtype.val) ω)) =
      (fun γ : C(unitInterval, ℝ) ↦ (γ t - γ s, ContinuousMap.evalFinset J γ)) ∘ Subtype.val := rfl
  rw [hprod, ← Measure.map_map (h1.prodMk h2) continuous_subtypeVal.measurable,
    ← Measure.map_map h1 continuous_subtypeVal.measurable,
    ← Measure.map_map h2 continuous_subtypeVal.measurable,
    map_coe_stdWienerZeroMeasure]
  exact hind

/-- Restricting any pathwise-continuous pre-Brownian motion `B` to `unitInterval` and projecting
into `ZeroPathUnitInterval` induces `stdWienerZeroMeasure`. -/
theorem hasLaw_toZeroPathUnitInterval_unitIntervalRestrict_stdWienerZeroMeasure
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {B : ℝ≥0 → Ω' → ℝ}
    (hB : IsPreBrownianReal B P') (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) :
    HasLaw (fun ω ↦ toZeroPathUnitInterval (unitIntervalRestrict B hcont ω))
      stdWienerZeroMeasure P' := by
  have hlaw := hasLaw_unitIntervalRestrict_stdWienerMeasure hB hcont
  refine ⟨toZeroPathUnitInterval.continuous.measurable.comp_aemeasurable hlaw.aemeasurable, ?_⟩
  change Measure.map (toZeroPathUnitInterval ∘ unitIntervalRestrict B hcont) P' =
    stdWienerZeroMeasure
  rw [← AEMeasurable.map_map_of_aemeasurable
    toZeroPathUnitInterval.continuous.measurable.aemeasurable hlaw.aemeasurable,
    hlaw.map_eq, stdWienerZeroMeasure_def]

end UnitIntervalWiener

end ProbabilityTheory
