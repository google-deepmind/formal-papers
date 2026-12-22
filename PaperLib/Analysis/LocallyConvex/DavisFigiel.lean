/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.BanachDisk
public import TauCeti.Analysis.Normed.Operator.WeaklyCompact.Basic

import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Module.Dual.Goldstine

/-!
# Davis–Figiel–Johnson–Pełczyński Interpolation Factorization

This module formalizes the Davis–Figiel–Johnson–Pełczyński (DFJP) interpolation space and
factorization theorem over `ℝ`: for every bounded balanced convex subset `W` containing `0` in a
real Banach space `E`, the interpolation space `DavisFigielSpace W` is a real Banach space
embedding continuously and injectively into `E`, containing `W` inside the image of its closed
ball of radius `2`, and is reflexive whenever `W` is weakly compact. Consequently, every weakly
compact (and in particular every compact) bounded linear operator into a real Banach space factors
injectively through a reflexive real Banach space.

## Main declarations

- `NormedSpace.davisFigielSet`, `NormedSpace.davisFigielGauge`, `NormedSpace.DavisFigielStep`,
  `NormedSpace.DavisFigielStep.toStepEquiv`: the DFJP gauge neighborhoods
  `U_n = 2^n • W + closedBall 0 (2^{-n})`, their Minkowski gauges `‖·‖_n`, and the equivalent
  Banach spaces `E_n = NormedSpace.DavisFigielStep W n`.
- `NormedSpace.DavisFigielSpace`, `NormedSpace.DavisFigielSpace.toLp`,
  `NormedSpace.DavisFigielSpace.toLpLi`, `NormedSpace.DavisFigielSpace.instCompleteSpace`,
  `NormedSpace.davisFigielInclusion`,
  `NormedSpace.subset_image_davisFigielInclusion_closedBall_two`: the DFJP interpolation Banach
  space `Y` with norm `√(∑' n, (‖x‖_n)^2)`, its linear isometry onto the closed diagonal subspace
  of `lp (fun n : ℕ ↦ NormedSpace.DavisFigielStep W n) 2`, and the injective inclusion
  `J : Y →L[ℝ] E`.
- `NormedSpace.DavisFigielSpace.denseRange_precomp_inclusion`,
  `NormedSpace.DavisFigielSpace.surjective_inclusionInDoubleDual`:
  norm density of `range J*`, injectivity of `J**`, and reflexivity of `Y` when `W` is weakly
  compact.
- `NormedSpace.davisFigiel_factorization_of_isWeaklyCompact`,
  `NormedSpace.davisFigiel_factorization_of_isCompactOperator`,
  `NormedSpace.davisFigiel_compact_witness_lp_one`: DFJP factorization for weakly compact and
  compact operators, together with a concrete witness on a nonzero compact operator on `ℓ¹`.

## References

* Arkady Leiderman, Vladimir Uspenskij, *Is the free locally convex space $L(X)$ nuclear?*,
  arXiv:2106.13413 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Function Metric NormedSpace Set Topology
open scoped ENNReal NNReal Pointwise

namespace NormedSpace

/-! ### Level neighborhoods, Minkowski gauges, and equivalent Banach steps -/

section DavisFigielSteps

variable {E : Type*}

/-- The `n`-th DFJP neighborhood `U_n := (2 : ℝ) ^ n • W + closedBall 0 (2 ^ (-(n : ℤ)))`
associated to a subset `W` of a normed space `E`. -/
noncomputable def davisFigielSet [NormedAddCommGroup E] [SMul ℝ E] (W : Set E) (n : ℕ) : Set E :=
  (2 : ℝ) ^ n • W + Metric.closedBall (0 : E) ((2 : ℝ) ^ (-(n : ℤ)))

/-- Definitional unfolding of `davisFigielSet`. -/
theorem davisFigielSet_def [NormedAddCommGroup E] [SMul ℝ E] (W : Set E) (n : ℕ) :
    davisFigielSet W n = (2 : ℝ) ^ n • W + Metric.closedBall (0 : E) ((2 : ℝ) ^ (-(n : ℤ))) :=
  rfl

/-- The `n`-th DFJP Minkowski gauge functional `‖·‖_n = gauge (davisFigielSet W n)`. -/
noncomputable def davisFigielGauge [NormedAddCommGroup E] [Module ℝ E] (W : Set E) (n : ℕ)
    (x : E) : ℝ :=
  gauge (davisFigielSet W n) x

/-- Definitional unfolding of `davisFigielGauge`. -/
theorem davisFigielGauge_def [NormedAddCommGroup E] [Module ℝ E] (W : Set E) (n : ℕ) (x : E) :
    davisFigielGauge W n x = gauge (davisFigielSet W n) x := rfl

section GaugeProperties

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Set E}

private theorem zero_mem_davisFigielSet [hW : IsBoundedDisk W] (n : ℕ) :
    (0 : E) ∈ davisFigielSet W n :=
  ⟨0, ⟨0, hW.zero_mem, smul_zero _⟩, 0, mem_closedBall_self (by positivity), zero_add 0⟩

private theorem balanced_davisFigielSet [hW : IsBoundedDisk W] (n : ℕ) :
    Balanced ℝ (davisFigielSet W n) := by
  refine (hW.balanced.smul ((2 : ℝ) ^ n)).add (balanced_iff_smul_mem.mpr fun c hc y hy ↦ ?_)
  rw [mem_closedBall_zero_iff] at hy ⊢
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg y) hc).trans hy

private theorem convex_davisFigielSet [hW : IsBoundedDisk W] (n : ℕ) :
    Convex ℝ (davisFigielSet W n) :=
  (hW.convex.smul ((2 : ℝ) ^ n)).add (convex_closedBall 0 _)

private theorem closedBall_subset_davisFigielSet [hW : IsBoundedDisk W] (n : ℕ) :
    Metric.closedBall (0 : E) ((2 : ℝ) ^ (-(n : ℤ))) ⊆ davisFigielSet W n := by
  intro x hx
  exact ⟨0, ⟨0, hW.zero_mem, smul_zero _⟩, x, hx, zero_add x⟩

private theorem absorbent_davisFigielSet [hW : IsBoundedDisk W] (n : ℕ) :
    Absorbent ℝ (davisFigielSet W n) :=
  (absorbent_nhds_zero (Metric.closedBall_mem_nhds 0 (by positivity))).mono
    (closedBall_subset_davisFigielSet n)

private theorem exists_davisFigielSet_subset_closedBall [hW : IsBoundedDisk W] (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ davisFigielSet W n ⊆ Metric.closedBall (0 : E) C := by
  obtain ⟨M, hM⟩ := ((NormedSpace.isVonNBounded_iff ℝ).1 hW.isVonNBounded).subset_closedBall 0
  let M' := max M 0
  have hM' : W ⊆ Metric.closedBall (0 : E) M' :=
    hM.trans (closedBall_subset_closedBall (le_max_left _ _))
  let C : ℝ := (2 : ℝ) ^ n * M' + (2 : ℝ) ^ (-(n : ℤ))
  have hC : 0 < C := by positivity
  refine ⟨C, hC, ?_⟩
  rintro _ ⟨w, ⟨v, hv, rfl⟩, b, hb, rfl⟩
  rw [mem_closedBall_zero_iff] at hb ⊢
  have hv_norm : ‖v‖ ≤ M' := mem_closedBall_zero_iff.1 (hM' hv)
  calc ‖(2 : ℝ) ^ n • v + b‖
      ≤ ‖(2 : ℝ) ^ n • v‖ + ‖b‖ := norm_add_le _ _
    _ = (2 : ℝ) ^ n * ‖v‖ + ‖b‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    _ ≤ (2 : ℝ) ^ n * M' + (2 : ℝ) ^ (-(n : ℤ)) := add_le_add
        (mul_le_mul_of_nonneg_left hv_norm (by positivity)) hb

/-- Upper norm comparison `davisFigielGauge W n x ≤ 2^n * ‖x‖`. -/
theorem davisFigielGauge_le_two_pow_mul_norm [IsBoundedDisk W] (n : ℕ) (x : E) :
    davisFigielGauge W n x ≤ (2 : ℝ) ^ n * ‖x‖ := by
  have hsub : Metric.ball (0 : E) ((2 : ℝ) ^ (-(n : ℤ))) ⊆ davisFigielSet W n :=
    Metric.ball_subset_closedBall.trans (closedBall_subset_davisFigielSet n)
  have hmul := mul_gauge_le_norm hsub (x := x)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  calc davisFigielGauge W n x
      = (2 : ℝ) ^ n * ((2 : ℝ) ^ (-(n : ℤ)) * gauge (davisFigielSet W n) x) := by
          rw [davisFigielGauge_def, ← mul_assoc, zpow_neg, zpow_natCast, mul_inv_cancel₀ hpos.ne',
            one_mul]
    _ ≤ (2 : ℝ) ^ n * ‖x‖ := mul_le_mul_of_nonneg_left hmul hpos.le

/-- Lower norm comparison: for every `n`, there exists `C > 0` with
`‖x‖ ≤ C * davisFigielGauge W n x` for all `x : E`. -/
theorem exists_pos_mul_norm_le_davisFigielGauge [IsBoundedDisk W] (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E, ‖x‖ ≤ C * davisFigielGauge W n x := by
  obtain ⟨C, hC, hsub⟩ := exists_davisFigielSet_subset_closedBall (W := W) n
  refine ⟨C, hC, fun x ↦ ?_⟩
  have hle := le_gauge_of_subset_closedBall (absorbent_davisFigielSet n) hC.le hsub (x := x)
  exact (div_le_iff₀ hC).1 hle |>.trans_eq (mul_comm _ _)

/-- Subadditivity of `davisFigielGauge`. -/
theorem davisFigielGauge_add_le [IsBoundedDisk W] (n : ℕ) (x y : E) :
    davisFigielGauge W n (x + y) ≤ davisFigielGauge W n x + davisFigielGauge W n y :=
  gauge_add_le (convex_davisFigielSet n) (absorbent_davisFigielSet n) x y

/-- Absolute homogeneity of `davisFigielGauge`. -/
theorem davisFigielGauge_smul [IsBoundedDisk W] (n : ℕ) (c : ℝ) (x : E) :
    davisFigielGauge W n (c • x) = |c| * davisFigielGauge W n x :=
  gauge_smul (balanced_davisFigielSet n) c x

/-- Nonnegativity of `davisFigielGauge`. -/
theorem davisFigielGauge_nonneg (n : ℕ) (x : E) : 0 ≤ davisFigielGauge W n x :=
  gauge_nonneg x

/-- `davisFigielGauge` at `0` vanishes. -/
@[simp]
theorem davisFigielGauge_zero (n : ℕ) : davisFigielGauge W n 0 = 0 :=
  gauge_zero

/-- Definiteness of `davisFigielGauge`. -/
@[simp]
theorem davisFigielGauge_eq_zero_iff [IsBoundedDisk W] (n : ℕ) (x : E) :
    davisFigielGauge W n x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ davisFigielGauge_zero n⟩
  obtain ⟨C, _, hC⟩ := exists_pos_mul_norm_le_davisFigielGauge (W := W) n
  have hnorm : ‖x‖ ≤ 0 := by simpa [h] using hC x
  exact norm_le_zero_iff.1 hnorm

/-- Every `w ∈ W` satisfies `‖w‖_n ≤ 2^{-n}`. -/
theorem davisFigielGauge_le_two_pow_neg_of_mem [IsBoundedDisk W] (n : ℕ) {w : E}
    (hw : w ∈ W) : davisFigielGauge W n w ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
  have hmem : (2 : ℝ) ^ n • w ∈ davisFigielSet W n :=
    ⟨(2 : ℝ) ^ n • w, ⟨w, hw, rfl⟩, 0, mem_closedBall_self (by positivity), add_zero _⟩
  have hle : davisFigielGauge W n ((2 : ℝ) ^ n • w) ≤ 1 := gauge_le_one_of_mem hmem
  rw [davisFigielGauge_smul, abs_of_nonneg (by positivity)] at hle
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  calc davisFigielGauge W n w = (2 : ℝ) ^ (-(n : ℤ)) * ((2 : ℝ) ^ n * davisFigielGauge W n w) := by
        rw [← mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ hpos.ne', one_mul]
    _ ≤ (2 : ℝ) ^ (-(n : ℤ)) * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (2 : ℝ) ^ (-(n : ℤ)) := mul_one _

/-- If `davisFigielGauge W n x ≤ 1`, then `x` lies in the norm closure of `davisFigielSet W n`. -/
theorem mem_closure_davisFigielSet_of_gauge_le_one [IsBoundedDisk W] {n : ℕ} {x : E}
    (hx : davisFigielGauge W n x ≤ 1) : x ∈ closure (davisFigielSet W n) :=
  mem_closure_of_gauge_le_one (convex_davisFigielSet n) (zero_mem_davisFigielSet n)
    (absorbent_davisFigielSet n) hx

end GaugeProperties

/-- Type copy of `E` equipped with the `n`-th DFJP gauge norm `davisFigielGauge W n`. -/
@[ext]
structure DavisFigielStep {E : Type*} (W : Set E) (n : ℕ) where
  /-- The underlying vector in `E`. -/
  toCarrier : E

namespace DavisFigielStep

section AddCommGroup

variable {E : Type*} [AddCommGroup E] {W : Set E} {n : ℕ}

instance instAddCommGroup : AddCommGroup (DavisFigielStep W n) :=
  Equiv.addCommGroup
    (show DavisFigielStep W n ≃ E from ⟨toCarrier, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩)

@[simp] theorem toCarrier_zero : (0 : DavisFigielStep W n).toCarrier = 0 := rfl

@[simp] theorem toCarrier_add (x y : DavisFigielStep W n) :
    (x + y).toCarrier = x.toCarrier + y.toCarrier := rfl

@[simp] theorem toCarrier_neg (x : DavisFigielStep W n) : (-x).toCarrier = -x.toCarrier := rfl

@[simp] theorem toCarrier_sub (x y : DavisFigielStep W n) :
    (x - y).toCarrier = x.toCarrier - y.toCarrier := rfl

end AddCommGroup

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {W : Set E} {n : ℕ}

instance instModule : Module ℝ (DavisFigielStep W n) where
  smul c x := ⟨c • x.toCarrier⟩
  one_smul x := DavisFigielStep.ext (one_smul ℝ x.toCarrier)
  mul_smul c₁ c₂ x := DavisFigielStep.ext (mul_smul c₁ c₂ x.toCarrier)
  smul_zero c := DavisFigielStep.ext (smul_zero c)
  smul_add c x y := DavisFigielStep.ext (smul_add c x.toCarrier y.toCarrier)
  add_smul c₁ c₂ x := DavisFigielStep.ext (add_smul c₁ c₂ x.toCarrier)
  zero_smul x := DavisFigielStep.ext (zero_smul ℝ x.toCarrier)

@[simp] theorem toCarrier_smul (c : ℝ) (x : DavisFigielStep W n) :
    (c • x).toCarrier = c • x.toCarrier := rfl

end Module

section Normed

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Set E}

noncomputable instance instNorm (n : ℕ) : Norm (DavisFigielStep W n) :=
  ⟨fun x ↦ davisFigielGauge W n x.toCarrier⟩

/-- The norm on `DavisFigielStep W n` is `davisFigielGauge W n`. -/
@[simp]
theorem norm_def (n : ℕ) (x : DavisFigielStep W n) : ‖x‖ = davisFigielGauge W n x.toCarrier := rfl

noncomputable instance instNormedAddCommGroup [IsBoundedDisk W] (n : ℕ) :
    NormedAddCommGroup (DavisFigielStep W n) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x ↦ davisFigielGauge W n x.toCarrier
      map_zero' := davisFigielGauge_zero n
      neg' := fun x ↦ by
        rw [toCarrier_neg, ← neg_one_smul ℝ x.toCarrier, davisFigielGauge_smul]
        simp
      add_le' := fun x y ↦ davisFigielGauge_add_le n x.toCarrier y.toCarrier
      eq_zero_of_map_eq_zero' := fun {x} h ↦
        DavisFigielStep.ext ((davisFigielGauge_eq_zero_iff n x.toCarrier).1 h) }

noncomputable instance instNormedSpace [IsBoundedDisk W] (n : ℕ) :
    NormedSpace ℝ (DavisFigielStep W n) where
  norm_smul_le c x := by
    rw [norm_def, toCarrier_smul, davisFigielGauge_smul, norm_def, Real.norm_eq_abs]

variable (W) in
/-- The canonical topological linear equivalence `E ≃L[ℝ] DavisFigielStep W n`. -/
noncomputable def toStepEquiv [IsBoundedDisk W] (n : ℕ) : E ≃L[ℝ] DavisFigielStep W n :=
  let C := (exists_pos_mul_norm_le_davisFigielGauge (W := W) n).choose
  have hC := (exists_pos_mul_norm_le_davisFigielGauge (W := W) n).choose_spec
  let fwd : E →L[ℝ] DavisFigielStep W n :=
    ({ toFun := mk
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : E →ₗ[ℝ] DavisFigielStep W n).mkContinuous ((2 : ℝ) ^ n)
      fun x ↦ davisFigielGauge_le_two_pow_mul_norm n x
  let inv : DavisFigielStep W n →L[ℝ] E :=
    ({ toFun := toCarrier
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : DavisFigielStep W n →ₗ[ℝ] E).mkContinuous C
      fun x ↦ hC.2 x.toCarrier
  ContinuousLinearEquiv.ofContinuousLinearMap fwd inv
    (ContinuousLinearMap.ext fun _ ↦ rfl) (ContinuousLinearMap.ext fun _ ↦ rfl)

@[simp]
theorem toStepEquiv_apply [IsBoundedDisk W] (n : ℕ) (x : E) :
    (toStepEquiv W n x).toCarrier = x := rfl

@[simp]
theorem toStepEquiv_symm_apply [IsBoundedDisk W] (n : ℕ) (x : DavisFigielStep W n) :
    (toStepEquiv W n).symm x = x.toCarrier := rfl

noncomputable instance instCompleteSpace [CompleteSpace E] [IsBoundedDisk W] (n : ℕ) :
    CompleteSpace (DavisFigielStep W n) := by
  let K : ℝ≥0 := ⟨(2 : ℝ) ^ n, by positivity⟩
  have hbound : ∀ x : DavisFigielStep W n, ‖x‖ ≤ K * ‖(toStepEquiv W n).symm x‖ := fun x ↦ by
    rw [norm_def, toStepEquiv_symm_apply]
    exact davisFigielGauge_le_two_pow_mul_norm n x.toCarrier
  have he : IsUniformInducing (toStepEquiv W n).symm :=
    ((toStepEquiv W n).symm.toContinuousLinearMap.isUniformEmbedding_of_bound
      hbound).isUniformInducing
  exact (he.completeSpace_congr (toStepEquiv W n).symm.surjective).2 inferInstance

end Normed

end DavisFigielStep

end DavisFigielSteps

/-! ### The DFJP interpolation Banach space and canonical inclusion -/

section DavisFigielInterpolation

/-- The **Davis–Figiel–Johnson–Pełczyński interpolation space** `Y` associated to a subset
`W ⊆ E`: vectors `x : E` for which `∑ n, (davisFigielGauge W n x)^2 < ∞`, equipped with norm
`‖x‖_Y = √(∑' n, (davisFigielGauge W n x)^2)`. -/
@[ext]
structure DavisFigielSpace {E : Type*} [NormedAddCommGroup E] [Module ℝ E] (W : Set E) where
  /-- The underlying vector in `E`. -/
  toCarrier : E
  /-- Square-summability of the gauge norms `‖toCarrier‖_n`. -/
  summable_sq_gauge : Summable fun n : ℕ ↦ davisFigielGauge W n toCarrier ^ 2

namespace DavisFigielSpace

section Instances

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Set E}

instance instZero : Zero (DavisFigielSpace W) where
  zero := ⟨0, by simp [summable_zero]⟩

instance instAdd [IsBoundedDisk W] : Add (DavisFigielSpace W) where
  add x y := ⟨x.toCarrier + y.toCarrier, by
    refine ((x.summable_sq_gauge.add y.summable_sq_gauge).mul_left 2).of_nonneg_of_le
      (fun _ ↦ sq_nonneg _) fun n ↦ ?_
    have h1 : davisFigielGauge W n (x.toCarrier + y.toCarrier) ≤
        davisFigielGauge W n x.toCarrier + davisFigielGauge W n y.toCarrier :=
      davisFigielGauge_add_le n _ _
    have h2 : davisFigielGauge W n (x.toCarrier + y.toCarrier) ^ 2 ≤
        (davisFigielGauge W n x.toCarrier + davisFigielGauge W n y.toCarrier) ^ 2 :=
      pow_le_pow_left₀ (davisFigielGauge_nonneg n _) h1 2
    have h3 : (davisFigielGauge W n x.toCarrier + davisFigielGauge W n y.toCarrier) ^ 2 ≤
        2 * (davisFigielGauge W n x.toCarrier ^ 2 + davisFigielGauge W n y.toCarrier ^ 2) := by
      nlinarith [sq_nonneg (davisFigielGauge W n x.toCarrier - davisFigielGauge W n y.toCarrier)]
    exact h2.trans h3⟩

instance instNeg [IsBoundedDisk W] : Neg (DavisFigielSpace W) where
  neg x := ⟨-x.toCarrier, by
    refine x.summable_sq_gauge.congr fun n ↦ ?_
    rw [← neg_one_smul ℝ x.toCarrier, davisFigielGauge_smul]
    simp⟩

instance instSub [IsBoundedDisk W] : Sub (DavisFigielSpace W) where
  sub x y := ⟨x.toCarrier - y.toCarrier, by
    rw [sub_eq_add_neg]
    have hy : Summable fun n : ℕ ↦ davisFigielGauge W n (-y.toCarrier) ^ 2 := by
      refine y.summable_sq_gauge.congr fun n ↦ ?_
      rw [← neg_one_smul ℝ y.toCarrier, davisFigielGauge_smul]
      simp
    refine ((x.summable_sq_gauge.add hy).mul_left 2).of_nonneg_of_le
      (fun _ ↦ sq_nonneg _) fun n ↦ ?_
    have h1 := davisFigielGauge_add_le (W := W) n x.toCarrier (-y.toCarrier)
    have h2 := pow_le_pow_left₀ (davisFigielGauge_nonneg n _) h1 2
    have h3 : (davisFigielGauge W n x.toCarrier + davisFigielGauge W n (-y.toCarrier)) ^ 2 ≤
        2 * (davisFigielGauge W n x.toCarrier ^ 2 + davisFigielGauge W n (-y.toCarrier) ^ 2) := by
      nlinarith [sq_nonneg (davisFigielGauge W n x.toCarrier - davisFigielGauge W n (-y.toCarrier))]
    exact h2.trans h3⟩

@[simp] theorem toCarrier_zero : (0 : DavisFigielSpace W).toCarrier = 0 := rfl

@[simp] theorem toCarrier_add [IsBoundedDisk W] (x y : DavisFigielSpace W) :
    (x + y).toCarrier = x.toCarrier + y.toCarrier := rfl

@[simp] theorem toCarrier_neg [IsBoundedDisk W] (x : DavisFigielSpace W) :
    (-x).toCarrier = -x.toCarrier := rfl

@[simp] theorem toCarrier_sub [IsBoundedDisk W] (x y : DavisFigielSpace W) :
    (x - y).toCarrier = x.toCarrier - y.toCarrier := rfl

instance instAddCommGroup [IsBoundedDisk W] : AddCommGroup (DavisFigielSpace W) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := DavisFigielSpace.ext (add_assoc _ _ _)
  zero_add _ := DavisFigielSpace.ext (zero_add _)
  add_zero _ := DavisFigielSpace.ext (add_zero _)
  neg_add_cancel _ := DavisFigielSpace.ext (neg_add_cancel _)
  add_comm _ _ := DavisFigielSpace.ext (add_comm _ _)
  sub_eq_add_neg _ _ := DavisFigielSpace.ext (sub_eq_add_neg _ _)

instance instSMul [IsBoundedDisk W] : SMul ℝ (DavisFigielSpace W) where
  smul c x := ⟨c • x.toCarrier, by
    refine (x.summable_sq_gauge.mul_left (c ^ 2)).congr fun n ↦ ?_
    rw [davisFigielGauge_smul, mul_pow, sq_abs]⟩

@[simp] theorem toCarrier_smul [IsBoundedDisk W] (c : ℝ) (x : DavisFigielSpace W) :
    (c • x).toCarrier = c • x.toCarrier := rfl

instance instModule [IsBoundedDisk W] : Module ℝ (DavisFigielSpace W) where
  one_smul x := DavisFigielSpace.ext (one_smul ℝ x.toCarrier)
  mul_smul c₁ c₂ x := DavisFigielSpace.ext (mul_smul c₁ c₂ x.toCarrier)
  smul_zero c := DavisFigielSpace.ext (smul_zero c)
  smul_add c x y := DavisFigielSpace.ext (smul_add c x.toCarrier y.toCarrier)
  add_smul c₁ c₂ x := DavisFigielSpace.ext (add_smul c₁ c₂ x.toCarrier)
  zero_smul x := DavisFigielSpace.ext (zero_smul ℝ x.toCarrier)

noncomputable instance instNorm : Norm (DavisFigielSpace W) :=
  ⟨fun x ↦ √(∑' n : ℕ, davisFigielGauge W n x.toCarrier ^ 2)⟩

/-- The DFJP norm on `DavisFigielSpace W` is `√(∑' n, (davisFigielGauge W n x.toCarrier)^2)`. -/
@[simp]
theorem norm_def (x : DavisFigielSpace W) :
    ‖x‖ = √(∑' n : ℕ, davisFigielGauge W n x.toCarrier ^ 2) := rfl

variable (W) in
/-- The canonical diagonal linear map
`DavisFigielSpace W →ₗ[ℝ] lp (fun n : ℕ ↦ DavisFigielStep W n) 2`. -/
def toLp [IsBoundedDisk W] :
    DavisFigielSpace W →ₗ[ℝ] lp (fun n : ℕ ↦ DavisFigielStep W n) 2 where
  toFun x := ⟨fun n ↦ (⟨x.toCarrier⟩ : DavisFigielStep W n), by
    change Memℓp (fun n : ℕ ↦ (⟨x.toCarrier⟩ : DavisFigielStep W n)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, DavisFigielStep.norm_def] using
      x.summable_sq_gauge⟩
  map_add' _ _ := by
    apply lp.ext
    funext n
    rfl
  map_smul' _ _ := by
    apply lp.ext
    funext n
    rfl

@[simp]
theorem toLp_apply [IsBoundedDisk W] (x : DavisFigielSpace W) (n : ℕ) :
    toLp W x n = ⟨x.toCarrier⟩ := rfl

/-- The diagonal map `toLp W` preserves the norm. -/
theorem norm_toLp [IsBoundedDisk W] (x : DavisFigielSpace W) : ‖toLp W x‖ = ‖x‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal), norm_def,
    Real.sqrt_eq_rpow]
  simp

private theorem toLp_injective [IsBoundedDisk W] : Function.Injective (toLp W) := by
  intro x y hxy
  have h0 := congrArg (fun z : lp (fun n : ℕ ↦ DavisFigielStep W n) 2 ↦ (z 0).toCarrier) hxy
  exact DavisFigielSpace.ext h0

noncomputable instance instNormedAddCommGroup [IsBoundedDisk W] :
    NormedAddCommGroup (DavisFigielSpace W) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := norm
      map_zero' := by simp [norm_def]
      neg' := fun x ↦ by
        rw [← norm_toLp, ← norm_toLp, map_neg, norm_neg]
      add_le' := fun x y ↦ by
        rw [← norm_toLp, ← norm_toLp, ← norm_toLp, map_add]
        exact norm_add_le _ _
      eq_zero_of_map_eq_zero' := fun {x} hx ↦ by
        rw [← norm_toLp, norm_eq_zero] at hx
        exact toLp_injective (hx.trans (map_zero (toLp W)).symm) }

noncomputable instance instNormedSpace [IsBoundedDisk W] :
    NormedSpace ℝ (DavisFigielSpace W) where
  norm_smul_le c x := by
    rw [← norm_toLp, ← norm_toLp, map_smul, norm_smul]

variable (W) in
/-- The diagonal linear isometry
`DavisFigielSpace W →ₗᵢ[ℝ] lp (fun n : ℕ ↦ DavisFigielStep W n) 2`. -/
noncomputable def toLpLi [IsBoundedDisk W] :
    DavisFigielSpace W →ₗᵢ[ℝ] lp (fun n : ℕ ↦ DavisFigielStep W n) 2 where
  toLinearMap := toLp W
  norm_map' := norm_toLp

@[simp]
theorem toLpLi_apply [IsBoundedDisk W] (x : DavisFigielSpace W) (n : ℕ) :
    toLpLi W x n = ⟨x.toCarrier⟩ := rfl

private theorem range_toLpLi_eq_diag [IsBoundedDisk W] :
    Set.range (toLpLi W) =
      ⋂ n : ℕ, {f : lp (fun n : ℕ ↦ DavisFigielStep W n) 2 |
        (DavisFigielStep.toStepEquiv W n).symm (lp.evalCLM ℝ _ 2 n f) =
          (DavisFigielStep.toStepEquiv W 0).symm (lp.evalCLM ℝ _ 2 0 f)} := by
  ext f
  simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq,
    DavisFigielStep.toStepEquiv_symm_apply, lp.evalCLM_apply]
  constructor
  · rintro ⟨x, rfl⟩ n
    rfl
  · intro hf
    have hsum : Summable fun n : ℕ ↦ davisFigielGauge W n (f 0).toCarrier ^ 2 := by
      have hf2 := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).1 (lp.memℓp f)
      refine hf2.congr fun n ↦ ?_
      simp [hf n]
    refine ⟨⟨(f 0).toCarrier, hsum⟩, lp.ext (funext fun n ↦ ?_)⟩
    exact DavisFigielStep.ext (hf n).symm

/-- The range of `toLpLi W` is closed in `lp (fun n : ℕ ↦ DavisFigielStep W n) 2`. -/
theorem isClosed_range_toLpLi [IsBoundedDisk W] :
    IsClosed (Set.range (toLpLi W)) := by
  rw [range_toLpLi_eq_diag]
  refine isClosed_iInter fun n ↦ isClosed_eq ?_ ?_
  · exact (DavisFigielStep.toStepEquiv W n).symm.continuous.comp
      (lp.evalCLM ℝ (fun n : ℕ ↦ DavisFigielStep W n) 2 n).continuous
  · exact (DavisFigielStep.toStepEquiv W 0).symm.continuous.comp
      (lp.evalCLM ℝ (fun n : ℕ ↦ DavisFigielStep W n) 2 0).continuous

noncomputable instance instCompleteSpace [CompleteSpace E] [IsBoundedDisk W] :
    CompleteSpace (DavisFigielSpace W) := by
  have hcompl : CompleteSpace (Set.range (toLpLi W)) :=
    completeSpace_coe_iff_isComplete.2 (isClosed_range_toLpLi (W := W)).isComplete
  let e : DavisFigielSpace W ≃ₗᵢ[ℝ] LinearMap.range (toLpLi W).toLinearMap :=
    LinearIsometryEquiv.ofSurjective
      { toLinearMap := (toLpLi W).toLinearMap.codRestrict _ (fun x ↦ LinearMap.mem_range_self _ x)
        norm_map' := fun x ↦ (toLpLi W).norm_map x }
      fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
  have he : IsUniformInducing e := e.isometry.isUniformInducing
  exact (he.completeSpace_congr e.surjective).2 hcompl

end Instances

end DavisFigielSpace

section Inclusion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (W : Set E) [IsBoundedDisk W]

omit [IsBoundedDisk W] in
/-- For every `x : DavisFigielSpace W` and `n : ℕ`, `‖x.toCarrier‖_n ≤ ‖x‖`. -/
theorem DavisFigielSpace.gauge_le_norm (x : DavisFigielSpace W) (n : ℕ) :
    davisFigielGauge W n x.toCarrier ≤ ‖x‖ := by
  have h1 : davisFigielGauge W n x.toCarrier ^ 2 ≤
      ∑' k : ℕ, davisFigielGauge W k x.toCarrier ^ 2 :=
    x.summable_sq_gauge.le_tsum n fun _ _ ↦ sq_nonneg _
  rw [DavisFigielSpace.norm_def, Real.le_sqrt (davisFigielGauge_nonneg n _)
    (tsum_nonneg fun _ ↦ sq_nonneg _)]
  exact h1

/-- The canonical continuous linear inclusion `J : DavisFigielSpace W →L[ℝ] E`. -/
noncomputable def davisFigielInclusion : DavisFigielSpace W →L[ℝ] E :=
  let C := (exists_pos_mul_norm_le_davisFigielGauge (W := W) 0).choose
  have hC := (exists_pos_mul_norm_le_davisFigielGauge (W := W) 0).choose_spec
  ({ toFun := DavisFigielSpace.toCarrier
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : DavisFigielSpace W →ₗ[ℝ] E).mkContinuous C fun x ↦
    (hC.2 x.toCarrier).trans
      (mul_le_mul_of_nonneg_left (DavisFigielSpace.gauge_le_norm W x 0) hC.1.le)

@[simp]
theorem davisFigielInclusion_apply (x : DavisFigielSpace W) :
    davisFigielInclusion W x = x.toCarrier := by
  simp [davisFigielInclusion]

/-- The canonical inclusion `davisFigielInclusion W : DavisFigielSpace W →L[ℝ] E` is injective. -/
theorem davisFigielInclusion_injective : Function.Injective (davisFigielInclusion W) :=
  fun _ _ h ↦ DavisFigielSpace.ext (by simpa [davisFigielInclusion_apply] using h)

/-- Every element of `W` belongs to `DavisFigielSpace W` with norm at most `2`, so
`W ⊆ davisFigielInclusion W '' Metric.closedBall 0 2`. -/
theorem subset_image_davisFigielInclusion_closedBall_two :
    W ⊆ davisFigielInclusion W '' Metric.closedBall (0 : DavisFigielSpace W) 2 := by
  intro w hw
  have hcongr : (fun n : ℕ ↦ ((2 : ℝ) ^ (-(n : ℤ))) ^ 2) = fun n : ℕ ↦ (1 / 4 : ℝ) ^ n := by
    ext n
    rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm n 2, pow_mul, one_div, inv_pow]
    norm_num
  have hsum_geom : Summable fun n : ℕ ↦ ((2 : ℝ) ^ (-(n : ℤ))) ^ 2 := by
    rw [hcongr]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : Summable fun n : ℕ ↦ davisFigielGauge W n w ^ 2 :=
    hsum_geom.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦
      pow_le_pow_left₀ (davisFigielGauge_nonneg n w)
        (davisFigielGauge_le_two_pow_neg_of_mem n hw) 2
  refine ⟨⟨w, hsum⟩, ?_, davisFigielInclusion_apply W ⟨w, hsum⟩⟩
  rw [Metric.mem_closedBall, dist_zero_right, DavisFigielSpace.norm_def, Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  have htsum_geom : ∑' n : ℕ, ((2 : ℝ) ^ (-(n : ℤ))) ^ 2 = (4 / 3 : ℝ) := by
    rw [hcongr, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hle : ∑' n : ℕ, davisFigielGauge W n w ^ 2 ≤ ∑' n : ℕ, ((2 : ℝ) ^ (-(n : ℤ))) ^ 2 :=
    hsum.tsum_le_tsum (fun n ↦ pow_le_pow_left₀ (davisFigielGauge_nonneg n w)
      (davisFigielGauge_le_two_pow_neg_of_mem n hw) 2) hsum_geom
  linarith

end Inclusion

end DavisFigielInterpolation

/-! ### DFJP reflexivity theorem -/

section DavisFigielReflexivity

namespace DavisFigielSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (W : Set E) [hW : IsBoundedDisk W]

private theorem sum_norm_comp_single_sq_le
    (Ψ : StrongDual ℝ (lp (fun n : ℕ ↦ DavisFigielStep W n) 2)) (s : Finset ℕ) :
    ∑ n ∈ s, ‖Ψ.comp (lp.singleContinuousLinearMap ℝ _ 2 n)‖ ^ 2 ≤ ‖Ψ‖ ^ 2 := by
  let ψ : ∀ n : ℕ, StrongDual ℝ (DavisFigielStep W n) :=
    fun n ↦ Ψ.comp (lp.singleContinuousLinearMap ℝ _ 2 n)
  have hε : ∀ ε : ℝ, 0 < ε → ∑ n ∈ s, (max (‖ψ n‖ - ε) 0) ^ 2 ≤ ‖Ψ‖ ^ 2 := by
    intro ε hε_pos
    have hex : ∀ n : ℕ, ∃ v : DavisFigielStep W n,
        max (‖ψ n‖ - ε) 0 ≤ ‖v‖ ∧ ψ n v = ‖v‖ ^ 2 := fun n ↦ by
      by_cases hlt : ε < ‖ψ n‖
      · have hpos : 0 < ‖ψ n‖ - ε := sub_pos.2 hlt
        obtain ⟨u, hu⟩ := (ψ n).exists_mul_lt_of_lt_opNorm hpos.le (by linarith)
        have hu_ne : ‖u‖ ≠ 0 := by
          intro hu0
          rw [hu0, mul_zero] at hu
          have h0 : ψ n u = 0 := by
            have := (ψ n).le_opNorm u
            rw [hu0, mul_zero] at this
            exact norm_le_zero_iff.1 this
          rw [h0, norm_zero] at hu
          linarith
        let w : DavisFigielStep W n := ‖u‖⁻¹ • u
        have hw_norm : ‖w‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg u)),
            inv_mul_cancel₀ hu_ne]
        have hψw : ‖ψ n‖ - ε < |ψ n w| := by
          change ‖ψ n‖ - ε < ‖ψ n (‖u‖⁻¹ • u)‖
          rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg u)),
            lt_inv_mul_iff₀ ((norm_nonneg u).lt_of_ne' hu_ne)]
          simpa only [mul_comm] using hu
        obtain ⟨c, hc1, hcw⟩ := RCLike.exists_norm_eq_mul_self (ψ n w)
        let w' : DavisFigielStep W n := c • w
        have hw'_norm : ‖w'‖ = 1 := by rw [norm_smul, hc1, one_mul, hw_norm]
        have hψw' : ψ n w' = |ψ n w| := by
          have : ψ n w' = c * ψ n w := by simp [w', smul_eq_mul]
          rw [this, ← hcw]
          simp
        have hψw'_pos : 0 < ψ n w' := by rw [hψw']; exact lt_trans hpos hψw
        let v : DavisFigielStep W n := (ψ n w') • w'
        have hv_norm : ‖v‖ = ψ n w' := by
          rw [norm_smul, Real.norm_of_nonneg hψw'_pos.le, hw'_norm, mul_one]
        refine ⟨v, ?_, ?_⟩
        · rw [hv_norm, hψw']
          exact max_le hψw.le (abs_nonneg _)
        · simp [v, hv_norm, sq]
      · refine ⟨0, ?_, by simp⟩
        have hle : ‖ψ n‖ - ε ≤ 0 := sub_nonpos.2 (not_lt.1 hlt)
        rw [max_eq_right hle, norm_zero]
    choose v hv_ge hv_sq using hex
    let z : lp (fun n : ℕ ↦ DavisFigielStep W n) 2 := ∑ n ∈ s, lp.single 2 n (v n)
    have hz_sq : ‖z‖ ^ 2 = ∑ n ∈ s, ‖v n‖ ^ 2 := lp.norm_sum_single_sq v s
    have hΨz : Ψ z = ‖z‖ ^ 2 := by
      simp only [z, map_sum, hz_sq]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      exact hv_sq n
    have hnorm_z : ‖z‖ ≤ ‖Ψ‖ := by
      rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hz_pos
      · rw [← hz0]; exact norm_nonneg Ψ
      · have hle : ‖z‖ ^ 2 ≤ ‖Ψ‖ * ‖z‖ := by
          have := Ψ.le_opNorm z
          rw [hΨz, Real.norm_of_nonneg (sq_nonneg ‖z‖)] at this
          exact this
        rw [sq] at hle
        exact le_of_mul_le_mul_right hle hz_pos
    calc ∑ n ∈ s, (max (‖ψ n‖ - ε) 0) ^ 2
        ≤ ∑ n ∈ s, ‖v n‖ ^ 2 := Finset.sum_le_sum fun n _ ↦
          pow_le_pow_left₀ (le_max_right _ _) (hv_ge n) 2
      _ = ‖z‖ ^ 2 := hz_sq.symm
      _ ≤ ‖Ψ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hnorm_z 2
  have htend : Tendsto (fun ε : ℝ ↦ ∑ n ∈ s, (max (‖ψ n‖ - ε) 0) ^ 2)
      (𝓝[>] 0) (𝓝 (∑ n ∈ s, ‖ψ n‖ ^ 2)) := by
    have hcont : Continuous fun ε : ℝ ↦ ∑ n ∈ s, (max (‖ψ n‖ - ε) 0) ^ 2 := by fun_prop
    have h0 : (∑ n ∈ s, (max (‖ψ n‖ - 0) 0) ^ 2) = ∑ n ∈ s, ‖ψ n‖ ^ 2 := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [sub_zero, max_eq_left (norm_nonneg _)]
    rw [← h0]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε_pos ↦ hε ε hε_pos)

/-- The adjoint `(davisFigielInclusion W)*` has norm-dense range in
`StrongDual ℝ (DavisFigielSpace W)`. -/
theorem denseRange_precomp_inclusion :
    DenseRange (ContinuousLinearMap.precomp ℝ (davisFigielInclusion W) :
      StrongDual ℝ E →L[ℝ] StrongDual ℝ (DavisFigielSpace W)) := by
  let Y := DavisFigielSpace W
  let Z := lp (fun n : ℕ ↦ DavisFigielStep W n) 2
  let ι : Y →ₗᵢ[ℝ] Z := toLpLi W
  let S : Submodule ℝ Z := LinearMap.range ι.toLinearMap
  let e : Y ≃ₗᵢ[ℝ] S := LinearIsometryEquiv.ofSurjective
    { toLinearMap := ι.toLinearMap.codRestrict S (fun x ↦ LinearMap.mem_range_self _ x)
      norm_map' := fun x ↦ ι.norm_map x }
    fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
  rw [Metric.denseRange_iff]
  intro Φ ε hε
  let Φ_S : StrongDual ℝ S := Φ.comp e.symm.toLinearIsometry.toContinuousLinearMap
  obtain ⟨Ψ, hΨ, -⟩ := exists_extension_norm_eq S Φ_S
  have hΨ_res : ∀ y : Y, Ψ (ι y) = Φ y := fun y ↦ by
    have h1 := hΨ (e y)
    have h2 : ((e y : S) : Z) = ι y := rfl
    simpa [Φ_S, h2] using h1
  let ψ : ∀ n : ℕ, StrongDual ℝ (DavisFigielStep W n) :=
    fun n ↦ Ψ.comp (lp.singleContinuousLinearMap ℝ _ 2 n)
  have hsum_ψ : Summable fun n : ℕ ↦ ‖ψ n‖ ^ 2 :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) fun s ↦ sum_norm_comp_single_sq_le W Ψ s
  have htail : Tendsto (fun N : ℕ ↦ √(∑' k : ℕ, ‖ψ (k + N)‖ ^ 2)) atTop (𝓝 0) := by
    have h0 := (tendsto_sum_nat_add (fun n ↦ ‖ψ n‖ ^ 2)).sqrt
    simpa only [Real.sqrt_zero] using h0
  obtain ⟨N, hN⟩ := (htail.eventually (gt_mem_nhds hε)).exists
  let g : StrongDual ℝ E :=
    ∑ n ∈ Finset.range N, (ψ n).comp (DavisFigielStep.toStepEquiv W n).toContinuousLinearMap
  refine ⟨g, ?_⟩
  rw [dist_eq_norm]
  let Ψ_N : StrongDual ℝ Z :=
    ∑ n ∈ Finset.range N, (ψ n).comp (lp.evalCLM ℝ (fun n : ℕ ↦ DavisFigielStep W n) 2 n)
  have hg_eq : ContinuousLinearMap.precomp ℝ (davisFigielInclusion W) g =
      Ψ_N.comp ι.toContinuousLinearMap := by
    ext y
    simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, g, Ψ_N,
      FunLike.coe_sum, Finset.sum_apply, ContinuousLinearEquiv.coe_coe, davisFigielInclusion_apply,
      LinearIsometry.coe_toContinuousLinearMap]
    rfl
  rw [hg_eq]
  have hdiff : ∀ y : Y, Φ y - Ψ_N (ι y) = (Ψ - Ψ_N) (ι y) := fun y ↦ by
    simp [hΨ_res y]
  have hnorm_op : ‖Ψ - Ψ_N‖ ≤ √(∑' k : ℕ, ‖ψ (k + N)‖ ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ ?_
    have hu_has : HasSum (fun n : ℕ ↦ ψ n (u n)) (Ψ u) :=
      (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) u).map Ψ Ψ.continuous
    have htail_has : HasSum (fun k : ℕ ↦ ψ (k + N) (u (k + N))) ((Ψ - Ψ_N) u) := by
      have h1 := (hasSum_nat_add_iff' N).mpr hu_has
      convert h1 using 2
      simp only [Ψ_N, sub_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply]
      rfl
    have htend_abs : Tendsto (fun M : ℕ ↦ |∑ k ∈ Finset.range M, ψ (k + N) (u (k + N))|)
        atTop (𝓝 |(Ψ - Ψ_N) u|) :=
      htail_has.tendsto_sum_nat.abs
    refine le_of_tendsto htend_abs (Eventually.of_forall fun M ↦ ?_)
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range M)
      (fun k ↦ ‖ψ (k + N)‖) (fun k ↦ ‖u (k + N)‖)
    have hψ_part : √(∑ k ∈ Finset.range M, ‖ψ (k + N)‖ ^ 2) ≤ √(∑' k : ℕ, ‖ψ (k + N)‖ ^ 2) := by
      refine Real.sqrt_le_sqrt ?_
      exact ((summable_nat_add_iff N).2 hsum_ψ).sum_le_tsum (Finset.range M)
        fun _ _ ↦ sq_nonneg _
    have hu_part : √(∑ k ∈ Finset.range M, ‖u (k + N)‖ ^ 2) ≤ ‖u‖ := by
      refine Real.sqrt_le_iff.2 ⟨norm_nonneg u, ?_⟩
      have hinj : Function.Injective (· + N) := fun a b h ↦ Nat.add_right_cancel h
      have hsum_img : ∑ m ∈ (Finset.range M).image (· + N), ‖u m‖ ^ 2 =
          ∑ k ∈ Finset.range M, ‖u (k + N)‖ ^ 2 :=
        Finset.sum_image (fun a _ b _ h ↦ hinj h)
      rw [← hsum_img]
      simpa [Real.rpow_two] using lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) u
        ((Finset.range M).image (· + N))
    calc |∑ k ∈ Finset.range M, ψ (k + N) (u (k + N))|
        ≤ ∑ k ∈ Finset.range M, |ψ (k + N) (u (k + N))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range M, ‖ψ (k + N)‖ * ‖u (k + N)‖ :=
          Finset.sum_le_sum fun k _ ↦ (ψ (k + N)).le_opNorm (u (k + N))
      _ ≤ √(∑ k ∈ Finset.range M, ‖ψ (k + N)‖ ^ 2) * √(∑ k ∈ Finset.range M, ‖u (k + N)‖ ^ 2) :=
          hcs
      _ ≤ √(∑' k : ℕ, ‖ψ (k + N)‖ ^ 2) * ‖u‖ :=
          mul_le_mul hψ_part hu_part (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hΦ_le : ‖Φ - Ψ_N.comp ι.toContinuousLinearMap‖ ≤ ‖Ψ - Ψ_N‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    rw [sub_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, hdiff y]
    calc ‖(Ψ - Ψ_N) (ι y)‖ ≤ ‖Ψ - Ψ_N‖ * ‖ι y‖ := (Ψ - Ψ_N).le_opNorm (ι y)
      _ = ‖Ψ - Ψ_N‖ * ‖y‖ := by rw [ι.norm_map]
  exact hΦ_le.trans_lt (hnorm_op.trans_lt hN)

/-- Injectivity of the bidual adjoint `(davisFigielInclusion W)**`. -/
theorem injective_precomp_precomp_inclusion :
    Function.Injective
      ((ContinuousLinearMap.precomp ℝ
        (ContinuousLinearMap.precomp ℝ (davisFigielInclusion W) :
          StrongDual ℝ E →L[ℝ] StrongDual ℝ (DavisFigielSpace W))) :
        StrongDual ℝ (StrongDual ℝ (DavisFigielSpace W)) →L[ℝ]
          StrongDual ℝ (StrongDual ℝ E)) := by
  intro z₁ z₂ hz
  ext f
  have hagree : Set.EqOn z₁ z₂
      (Set.range (ContinuousLinearMap.precomp ℝ (davisFigielInclusion W))) := by
    rintro _ ⟨g, rfl⟩
    exact congrArg (fun Φ : StrongDual ℝ (StrongDual ℝ E) ↦ Φ g) hz
  have hclosed : IsClosed {f : StrongDual ℝ (DavisFigielSpace W) | z₁ f = z₂ f} :=
    isClosed_eq z₁.continuous z₂.continuous
  have huniv : ({f : StrongDual ℝ (DavisFigielSpace W) | z₁ f = z₂ f} : Set _) = Set.univ := by
    rw [← Set.univ_subset_iff, ← (denseRange_precomp_inclusion W).closure_range]
    exact closure_minimal hagree hclosed
  have hf : f ∈ ({f : StrongDual ℝ (DavisFigielSpace W) | z₁ f = z₂ f} : Set _) := by
    rw [huniv]; trivial
  exact hf

private theorem sum_gauge_sq_le_norm_sq_of_bidual_eq
    {z : StrongDual ℝ (StrongDual ℝ (DavisFigielSpace W))} {x : E}
    (hx : ContinuousLinearMap.precomp ℝ
        (ContinuousLinearMap.precomp ℝ (davisFigielInclusion W)) z =
      inclusionInDoubleDual ℝ E x) (N : ℕ) :
    ∑ n ∈ Finset.range N, davisFigielGauge W n x ^ 2 ≤ ‖z‖ ^ 2 := by
  have hstep : ∀ n : ℕ, ∃ h : StrongDual ℝ (DavisFigielStep W n),
      ‖h‖ ≤ 1 ∧ h (DavisFigielStep.toStepEquiv W n x) = davisFigielGauge W n x := fun n ↦
    exists_dual_vector'' ℝ (DavisFigielStep.toStepEquiv W n x)
  choose h hh_norm hh_val using hstep
  let f : ∀ n : ℕ, StrongDual ℝ (DavisFigielStep W n) :=
    fun n ↦ davisFigielGauge W n x • h n
  let g : StrongDual ℝ E :=
    ∑ n ∈ Finset.range N, (f n).comp (DavisFigielStep.toStepEquiv W n).toContinuousLinearMap
  have hgx : g x = ∑ n ∈ Finset.range N, davisFigielGauge W n x ^ 2 := by
    simp only [g, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, f, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, hh_val, sq]
  have hjg : ‖ContinuousLinearMap.precomp ℝ (davisFigielInclusion W) g‖ ≤
      √(∑ n ∈ Finset.range N, davisFigielGauge W n x ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun y ↦ ?_
    have hval : ContinuousLinearMap.precomp ℝ (davisFigielInclusion W) g y =
        ∑ n ∈ Finset.range N, f n (DavisFigielStep.toStepEquiv W n y.toCarrier) := by
      simp [g]
    rw [hval]
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range N)
      (fun n ↦ ‖f n‖) (fun n ↦ davisFigielGauge W n y.toCarrier)
    have hf_le : ∀ n : ℕ, ‖f n‖ ≤ davisFigielGauge W n x := fun n ↦ by
      rw [show f n = davisFigielGauge W n x • h n from rfl, norm_smul,
        Real.norm_of_nonneg (davisFigielGauge_nonneg n x)]
      exact mul_le_of_le_one_right (davisFigielGauge_nonneg n x) (hh_norm n)
    have hf_sum : √(∑ n ∈ Finset.range N, ‖f n‖ ^ 2) ≤
        √(∑ n ∈ Finset.range N, davisFigielGauge W n x ^ 2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun n _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (hf_le n) 2)
    have hy_sum : √(∑ n ∈ Finset.range N, davisFigielGauge W n y.toCarrier ^ 2) ≤ ‖y‖ := by
      refine Real.sqrt_le_iff.2 ⟨norm_nonneg y, ?_⟩
      rw [norm_def, Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)]
      exact y.summable_sq_gauge.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _
    calc ‖∑ n ∈ Finset.range N, f n (DavisFigielStep.toStepEquiv W n y.toCarrier)‖
        ≤ ∑ n ∈ Finset.range N, ‖f n (DavisFigielStep.toStepEquiv W n y.toCarrier)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range N, ‖f n‖ * davisFigielGauge W n y.toCarrier :=
          Finset.sum_le_sum fun n _ ↦ (f n).le_opNorm _
      _ ≤ √(∑ n ∈ Finset.range N, ‖f n‖ ^ 2) *
            √(∑ n ∈ Finset.range N, davisFigielGauge W n y.toCarrier ^ 2) := hcs
      _ ≤ √(∑ n ∈ Finset.range N, davisFigielGauge W n x ^ 2) * ‖y‖ :=
          mul_le_mul hf_sum hy_sum (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsum_le : ∑ n ∈ Finset.range N, davisFigielGauge W n x ^ 2 ≤
      ‖z‖ * √(∑ n ∈ Finset.range N, davisFigielGauge W n x ^ 2) := by
    have hz_eq : inclusionInDoubleDual ℝ E x g = z (ContinuousLinearMap.precomp ℝ
        (davisFigielInclusion W) g) := by
      simpa using (congrArg (fun Φ : StrongDual ℝ (StrongDual ℝ E) ↦ Φ g) hx).symm
    rw [dual_def, hgx] at hz_eq
    have hnonneg : 0 ≤ ∑ n ∈ Finset.range N, davisFigielGauge W n x ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc ∑ n ∈ Finset.range N, davisFigielGauge W n x ^ 2
        = ‖z (ContinuousLinearMap.precomp ℝ (davisFigielInclusion W) g)‖ := by
          rw [← hz_eq, Real.norm_of_nonneg hnonneg]
      _ ≤ ‖z‖ * ‖ContinuousLinearMap.precomp ℝ (davisFigielInclusion W) g‖ := z.le_opNorm _
      _ ≤ ‖z‖ * √(∑ n ∈ Finset.range N, davisFigielGauge W n x ^ 2) :=
          mul_le_mul_of_nonneg_left hjg (norm_nonneg z)
  set S := ∑ n ∈ Finset.range N, davisFigielGauge W n x ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hS_nonneg.eq_or_lt with hS0 | hS_pos
  · rw [← hS0]; exact sq_nonneg _
  · have hsqrt_pos : 0 < √S := Real.sqrt_pos.2 hS_pos
    have hsqrt_le : √S ≤ ‖z‖ := by
      rw [← mul_le_mul_iff_left₀ hsqrt_pos, Real.mul_self_sqrt hS_pos.le, mul_comm]
      exact hsum_le.trans_eq (mul_comm _ _)
    calc S = (√S) ^ 2 := (Real.sq_sqrt hS_pos.le).symm
      _ ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg S) hsqrt_le 2

/-- **DFJP Reflexivity**: if `W` is weakly compact in `E`, then the DFJP interpolation space
`DavisFigielSpace W` is reflexive. -/
theorem surjective_inclusionInDoubleDual [CompleteSpace E]
    (hWc : IsCompact (toWeakSpace ℝ E '' W)) :
    Function.Surjective (inclusionInDoubleDual ℝ (DavisFigielSpace W)) := by
  let Y := DavisFigielSpace W
  let J := davisFigielInclusion W
  let κE := inclusionInDoubleDual ℝ E
  let κY := inclusionInDoubleDual ℝ Y
  have hball : ∀ z : StrongDual ℝ (StrongDual ℝ Y), ‖z‖ ≤ 1 → z ∈ Set.range κY := by
    intro z hz
    let Jdd : StrongDual ℝ (StrongDual ℝ Y) →L[ℝ] StrongDual ℝ (StrongDual ℝ E) :=
      ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.precomp ℝ J)
    let A : WeakDual ℝ (StrongDual ℝ Y) → WeakDual ℝ (StrongDual ℝ E) := fun Φ ↦
      StrongDual.toWeakDual
        (ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.precomp ℝ J)
          (WeakDual.toStrongDual Φ))
    have hA_cont : Continuous A := WeakDual.continuous_precomp (ContinuousLinearMap.precomp ℝ J)
    have hz_mem : StrongDual.toWeakDual z ∈
        closure (inclusionInDoubleDualWeak ℝ Y '' (toWeakSpace ℝ Y '' closedBall 0 1)) := by
      rw [closure_image_inclusionInDoubleDualWeak_closedBall_zero_one]
      simpa [mem_closedBall_zero_iff (E := StrongDual ℝ (StrongDual ℝ Y))] using hz
    have hstep : ∀ n : ℕ, ∃ x : E, ‖Jdd z - κE x‖ ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
      intro n
      let KW : Set (WeakDual ℝ (StrongDual ℝ E)) :=
        inclusionInDoubleDualWeak ℝ E '' (toWeakSpace ℝ E '' ((2 : ℝ) ^ n • W))
      have hKW_comp : IsCompact KW := by
        have hsmul : toWeakSpace ℝ E '' ((2 : ℝ) ^ n • W) =
            (2 : ℝ) ^ n • (toWeakSpace ℝ E '' W) := by
          ext u
          simp only [Set.mem_image, Set.mem_smul_set]
          constructor
          · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
            exact ⟨toWeakSpace ℝ E w, ⟨w, hw, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
            exact ⟨(2 : ℝ) ^ n • w, ⟨w, hw, rfl⟩, rfl⟩
        dsimp only [KW]
        rw [hsmul]
        exact (hWc.image (continuous_const_smul ((2 : ℝ) ^ n))).image
          (inclusionInDoubleDualWeak ℝ E).continuous
      let KB : Set (WeakDual ℝ (StrongDual ℝ E)) :=
        WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 ((2 : ℝ) ^ (-(n : ℤ)))
      have hKB_comp : IsCompact KB := WeakDual.isCompact_closedBall 0 ((2 : ℝ) ^ (-(n : ℤ)))
      let Kn : Set (WeakDual ℝ (StrongDual ℝ E)) := KW + KB
      have hKn_closed : IsClosed Kn := (hKW_comp.add hKB_comp).isClosed
      let Sn : Set (StrongDual ℝ (StrongDual ℝ E)) := StrongDual.toWeakDual ⁻¹' Kn
      have hSn_closed : IsClosed Sn := hKn_closed.preimage Dual.toWeakDual_continuous
      have hU_sub : davisFigielSet W n ⊆ κE ⁻¹' Sn := by
        rintro _ ⟨_, ⟨w, hw, rfl⟩, b, hb, rfl⟩
        rw [Set.mem_preimage, map_add]
        refine ⟨inclusionInDoubleDualWeak ℝ E (toWeakSpace ℝ E ((2 : ℝ) ^ n • w)),
          ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩,
          StrongDual.toWeakDual (κE b), ?_, ?_⟩
        · rw [Set.mem_preimage, StrongDual.toStrongDual_toWeakDual,
            mem_closedBall_zero_iff (E := StrongDual ℝ (StrongDual ℝ E))]
          exact (double_dual_bound ℝ E b).trans (mem_closedBall_zero_iff.1 hb)
        · apply DFunLike.ext
          intro f
          rfl
      have hcl_sub : closure (davisFigielSet W n) ⊆ κE ⁻¹' Sn :=
        closure_minimal hU_sub (hSn_closed.preimage κE.continuous)
      have himg_sub : A '' (inclusionInDoubleDualWeak ℝ Y '' (toWeakSpace ℝ Y '' closedBall 0 1)) ⊆
          Kn := by
        rintro _ ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
        dsimp only [A]
        rw [ContinuousLinearMap.toWeakDual_precomp_precomp_inclusionInDoubleDualWeak]
        have hy1 : davisFigielGauge W n (J y) ≤ 1 := by
          rw [davisFigielInclusion_apply]
          exact (gauge_le_norm W y n).trans (mem_closedBall_zero_iff.1 hy)
        exact hcl_sub (mem_closure_davisFigielSet_of_gauge_le_one hy1)
      have hJdd_mem : StrongDual.toWeakDual (Jdd z) ∈ Kn :=
        closure_minimal himg_sub hKn_closed
          (image_closure_subset_closure_image hA_cont ⟨_, hz_mem, rfl⟩)
      obtain ⟨_, ⟨_, ⟨x, -, rfl⟩, rfl⟩, b, hb, hsum_eq⟩ := hJdd_mem
      refine ⟨x, ?_⟩
      have hsub_eq : Jdd z - κE x = WeakDual.toStrongDual b := by
        apply StrongDual.toWeakDual.injective
        apply DFunLike.ext
        intro f
        have := congrArg (fun Φ : WeakDual ℝ (StrongDual ℝ E) ↦ Φ f) hsum_eq
        have hadd : κE x f + b f = Jdd z f := this
        change Jdd z f - κE x f = b f
        linarith
      rw [hsub_eq]
      rw [Set.mem_preimage, mem_closedBall_zero_iff (E := StrongDual ℝ (StrongDual ℝ E))] at hb
      exact hb
    have hmem_cl : Jdd z ∈ closure (Set.range κE) := by
      choose x hx using hstep
      refine mem_closure_of_tendsto (b := (atTop : Filter ℕ)) ?_
        (Eventually.of_forall fun n ↦ ⟨x n, rfl⟩)
      refine (tendsto_iff_norm_sub_tendsto_zero (E := StrongDual ℝ (StrongDual ℝ E))).2 ?_
      refine squeeze_zero (fun n ↦ norm_nonneg (κE (x n) - Jdd z)) (fun n ↦ ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
      rw [norm_sub_rev (κE (x n)) (Jdd z)]
      have h2 : ((2 : ℝ) ^ (-(n : ℤ))) = (1 / 2 : ℝ) ^ n := by
        rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      exact h2 ▸ hx n
    have hclosed_range : IsClosed (Set.range κE) :=
      (inclusionInDoubleDualLi ℝ (E := E)).isometry.isUniformInducing.isComplete_range.isClosed
    have hmem_range : Jdd z ∈ Set.range κE := hclosed_range.closure_eq ▸ hmem_cl
    obtain ⟨x, hx⟩ := hmem_range
    have hsum_x : Summable fun n : ℕ ↦ davisFigielGauge W n x ^ 2 :=
      summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
        (sum_gauge_sq_le_norm_sq_of_bidual_eq W hx.symm)
    refine ⟨⟨x, hsum_x⟩, injective_precomp_precomp_inclusion W ?_⟩
    change Jdd (κY ⟨x, hsum_x⟩) = Jdd z
    rw [← hx]
    ext f
    rfl
  intro z
  let c : ℝ := ‖z‖ + 1
  have hc : 0 < c := by positivity
  have hz' : ‖c⁻¹ • z‖ ≤ 1 := by
    have hle_one : c⁻¹ * ‖z‖ ≤ 1 := by
      rw [inv_mul_le_iff₀ hc]
      dsimp [c]
      linarith
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ ?_
    rw [smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (inv_nonneg.2 hc.le), one_mul]
    calc c⁻¹ * |z φ| ≤ c⁻¹ * (‖z‖ * ‖φ‖) :=
          mul_le_mul_of_nonneg_left (z.le_opNorm φ) (inv_nonneg.2 hc.le)
      _ = (c⁻¹ * ‖z‖) * ‖φ‖ := by ring
      _ ≤ 1 * ‖φ‖ := mul_le_mul_of_nonneg_right hle_one (norm_nonneg φ)
      _ = ‖φ‖ := one_mul _
  obtain ⟨y, hy⟩ := hball (c⁻¹ • z) hz'
  refine ⟨c • y, ?_⟩
  rw [map_smul, hy, smul_inv_smul₀ hc.ne']

end DavisFigielSpace

end DavisFigielReflexivity

/-! ### DFJP factorization theorems and concrete witness -/

section DavisFigielFactorization

universe u

/-- **Davis–Figiel–Johnson–Pełczyński (DFJP) factorization theorem for weakly compact operators**:
every weakly compact continuous linear operator `T : X →L[ℝ] E` from a real seminormed space `X`
into a real Banach space `E` factors as `T = J.comp A` through a reflexive real Banach space `Y`
with `J : Y →L[ℝ] E` injective. -/
theorem davisFigiel_factorization_of_isWeaklyCompact {X : Type*} {E : Type u}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : X →L[ℝ] E} (hT : T.IsWeaklyCompact) :
    ∃ (Y : Type u) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y)
      (J : Y →L[ℝ] E) (A : X →L[ℝ] Y),
      Function.Surjective (inclusionInDoubleDual ℝ Y) ∧ Function.Injective J ∧ T = J.comp A := by
  let W₀ : Set E := T '' Metric.closedBall (0 : X) 1
  let W : Set E := closure W₀
  have hW₀_conv : Convex ℝ W₀ := (convex_closedBall (0 : X) 1).linear_image T.toLinearMap
  have hW₀_bal : Balanced ℝ W₀ := by
    rw [balanced_iff_smul_mem]
    rintro c hc _ ⟨x, hx, rfl⟩
    refine ⟨c • x, ?_, map_smul T c x⟩
    rw [mem_closedBall_zero_iff] at hx ⊢
    calc ‖c • x‖ = ‖c‖ * ‖x‖ := norm_smul c x
      _ ≤ 1 * 1 := mul_le_mul hc hx (norm_nonneg x) zero_le_one
      _ = 1 := one_mul 1
  have hW_disk : IsBoundedDisk W :=
    { zero_mem := subset_closure ⟨0, mem_closedBall_self zero_le_one, map_zero T⟩
      balanced := hW₀_bal.closure
      convex := hW₀_conv.closure
      isVonNBounded :=
        ((NormedSpace.isVonNBounded_iff ℝ).2
          (T.lipschitzWith.isBounded_image isBounded_closedBall)).closure }
  have hW_comp : IsCompact (toWeakSpace ℝ E '' W) := by
    rw [Convex.toWeakSpace_closure ℝ hW₀_conv]
    exact ContinuousLinearMap.isWeaklyCompact_def.1 hT
  let Y := DavisFigielSpace W
  have hcongr : (fun n : ℕ ↦ ((2 : ℝ) ^ (-(n : ℤ))) ^ 2) = fun n : ℕ ↦ (1 / 4 : ℝ) ^ n := by
    ext n
    rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm n 2, pow_mul, one_div, inv_pow]
    norm_num
  have hsum_A : ∀ x : X, Summable fun n : ℕ ↦ davisFigielGauge W n (T x) ^ 2 := fun x ↦ by
    have hsum_geom : Summable fun n : ℕ ↦ (‖x‖ * (2 : ℝ) ^ (-(n : ℤ))) ^ 2 := by
      have hg : Summable fun n : ℕ ↦ ((1 / 4 : ℝ) ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      refine (hg.mul_left (‖x‖ ^ 2)).congr fun n ↦ ?_
      have hn : ((2 : ℝ) ^ (-(n : ℤ))) ^ 2 = (1 / 4 : ℝ) ^ n := congrFun hcongr n
      rw [mul_pow, hn]
    refine hsum_geom.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ ?_
    refine pow_le_pow_left₀ (davisFigielGauge_nonneg n _) ?_ 2
    by_cases hx0 : ‖x‖ = 0
    · have hTx : T x = 0 := by
        have := T.le_opNorm x
        rw [hx0, mul_zero] at this
        exact norm_le_zero_iff.1 this
      simp [hTx, hx0]
    · have hmem : ‖x‖⁻¹ • T x ∈ W := by
        refine subset_closure ⟨‖x‖⁻¹ • x, ?_, map_smul T ‖x‖⁻¹ x⟩
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg x)),
          inv_mul_cancel₀ hx0]
      have hg := davisFigielGauge_le_two_pow_neg_of_mem n hmem
      rw [davisFigielGauge_smul, abs_of_nonneg (inv_nonneg.2 (norm_nonneg x))] at hg
      have hx_pos : 0 < ‖x‖ := (norm_nonneg x).lt_of_ne' hx0
      rwa [inv_mul_le_iff₀ hx_pos] at hg
  let A_lin : X →ₗ[ℝ] Y :=
    { toFun := fun x ↦ ⟨T x, hsum_A x⟩
      map_add' := fun x y ↦ DavisFigielSpace.ext (map_add T x y)
      map_smul' := fun c x ↦ DavisFigielSpace.ext (map_smul T c x) }
  let A : X →L[ℝ] Y := A_lin.mkContinuous 2 fun x ↦ by
    rw [DavisFigielSpace.norm_def, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsum_geom : Summable fun n : ℕ ↦ (‖x‖ * (2 : ℝ) ^ (-(n : ℤ))) ^ 2 := by
      have hg : Summable fun n : ℕ ↦ ((1 / 4 : ℝ) ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      refine (hg.mul_left (‖x‖ ^ 2)).congr fun n ↦ ?_
      have hn : ((2 : ℝ) ^ (-(n : ℤ))) ^ 2 = (1 / 4 : ℝ) ^ n := congrFun hcongr n
      rw [mul_pow, hn]
    have htsum_geom : ∑' n : ℕ, (‖x‖ * (2 : ℝ) ^ (-(n : ℤ))) ^ 2 = ‖x‖ ^ 2 * (4 / 3 : ℝ) := by
      have hcongr2 : (fun n : ℕ ↦ (‖x‖ * (2 : ℝ) ^ (-(n : ℤ))) ^ 2) =
          fun n : ℕ ↦ ‖x‖ ^ 2 * (1 / 4 : ℝ) ^ n := by
        ext n
        have hn : ((2 : ℝ) ^ (-(n : ℤ))) ^ 2 = (1 / 4 : ℝ) ^ n := congrFun hcongr n
        rw [mul_pow, hn]
      rw [hcongr2, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hbound : ∑' n : ℕ, davisFigielGauge W n (T x) ^ 2 ≤
        ∑' n : ℕ, (‖x‖ * (2 : ℝ) ^ (-(n : ℤ))) ^ 2 := by
      refine (hsum_A x).tsum_le_tsum (fun n ↦ ?_) hsum_geom
      refine pow_le_pow_left₀ (davisFigielGauge_nonneg n _) ?_ 2
      by_cases hx0 : ‖x‖ = 0
      · have hTx : T x = 0 := by
          have := T.le_opNorm x
          rw [hx0, mul_zero] at this
          exact norm_le_zero_iff.1 this
        simp [hTx, hx0]
      · have hmem : ‖x‖⁻¹ • T x ∈ W := by
          refine subset_closure ⟨‖x‖⁻¹ • x, ?_, map_smul T ‖x‖⁻¹ x⟩
          rw [mem_closedBall_zero_iff, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg x)), inv_mul_cancel₀ hx0]
        have hg := davisFigielGauge_le_two_pow_neg_of_mem n hmem
        rw [davisFigielGauge_smul, abs_of_nonneg (inv_nonneg.2 (norm_nonneg x))] at hg
        rwa [inv_mul_le_iff₀ ((norm_nonneg x).lt_of_ne' hx0)] at hg
    have hsq : ‖x‖ ^ 2 * (4 / 3 : ℝ) ≤ (2 * ‖x‖) ^ 2 := by
      have h0 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
      nlinarith
    exact hbound.trans (htsum_geom.symm ▸ hsq)
  refine ⟨Y, inferInstance, inferInstance, inferInstance, davisFigielInclusion W, A,
    DavisFigielSpace.surjective_inclusionInDoubleDual W hW_comp,
    davisFigielInclusion_injective W, ?_⟩
  ext x
  change T x = davisFigielInclusion W (A x)
  rw [davisFigielInclusion_apply]
  rfl

/-- **DFJP factorization theorem for compact operators**: every compact linear operator
`T : X →L[ℝ] E` from a real seminormed space `X` into a real Banach space `E` factors as
`T = J.comp A` through a reflexive real Banach space `Y` with `J : Y →L[ℝ] E` injective. -/
theorem davisFigiel_factorization_of_isCompactOperator {X : Type*} {E : Type u}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : X →L[ℝ] E} (hT : IsCompactOperator T) :
    ∃ (Y : Type u) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y)
      (J : Y →L[ℝ] E) (A : X →L[ℝ] Y),
      Function.Surjective (inclusionInDoubleDual ℝ Y) ∧ Function.Injective J ∧ T = J.comp A :=
  davisFigiel_factorization_of_isWeaklyCompact hT.isWeaklyCompact

/-- Concrete nontrivial DFJP factorization witness: the nonzero rank-one projection
`T(x) = x₀ e₀` on the non-reflexive Banach space `ℓ¹(ℕ; ℝ)` is compact and factors injectively
through a reflexive real Banach space `Y`. -/
theorem davisFigiel_compact_witness_lp_one :
    let L := lp (fun _ : ℕ ↦ ℝ) 1
    let T : L →L[ℝ] L := (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 0).smulRight (lp.single 1 0 (1 : ℝ))
    T ≠ 0 ∧ ¬ Function.Surjective (inclusionInDoubleDual ℝ L) ∧ IsCompactOperator T ∧
      ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y)
        (J : Y →L[ℝ] L) (A : L →L[ℝ] Y),
        Function.Surjective (inclusionInDoubleDual ℝ Y) ∧ Function.Injective J ∧ T = J.comp A := by
  intro L T
  have hT_ne : T ≠ 0 := by
    intro h0
    have h1 : (T (lp.single 1 0 (1 : ℝ))) 0 = 0 := by
      simpa using congrArg (fun f : L →L[ℝ] L ↦ (f (lp.single 1 0 (1 : ℝ)) : ℕ → ℝ) 0) h0
    have h2 : (T (lp.single 1 0 (1 : ℝ))) 0 = (1 : ℝ) := by
      change ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 0 (lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 (1 : ℝ))) •
        lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 (1 : ℝ)) 0 = 1
      rw [lp.evalCLM_apply, lp.single_apply_self, one_smul, lp.single_apply_self]
    exact one_ne_zero (h2.symm.trans h1)
  have hT_comp : IsCompactOperator T := by
    refine (isCompactOperator_iff_image_closedBall_subset_compact T.toLinearMap zero_lt_one).2 ?_
    let e0 : L := lp.single 1 0 (1 : ℝ)
    let K : Set L := (fun t : ℝ ↦ t • e0) '' Metric.closedBall 0 ‖lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 0‖
    refine ⟨K, (isCompact_closedBall _ _).image (continuous_id.smul continuous_const), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 0 x, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    exact ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 0).le_opNorm x).trans
      (mul_le_of_le_one_right (norm_nonneg _) hx)
  exact ⟨hT_ne, lp.not_surjective_inclusionInDoubleDual_one, hT_comp,
    davisFigiel_factorization_of_isCompactOperator hT_comp⟩

end DavisFigielFactorization

end NormedSpace
