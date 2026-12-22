/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Interpolation.MixedLp
public import Mathlib.Analysis.Convex.Uniform.Function
public import Mathlib.Analysis.Convex.Uniform.Space
public import Mathlib.Analysis.Normed.Module.DoubleDual

import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.MeasureTheory.Measure.ProdApproximation

/-!
# Mixed-Norm `L^q(ν₁; L^r(ν₂))` Banach Spaces, Iterated Identification, and Dual Representation

Constructs the mixed-norm Banach space `MeasureTheory.MixedLp E q r ν₁ ν₂`, identifies it
isometrically with `Lp (Lp E r ν₂) q ν₁` (`1 ≤ q, r < ∞`), proves reflexivity (`1 < q, r < ∞`),
and proves `MixedLp 𝕜 q' r' ν₁ ν₂ ≃ₗᵢ[𝕜] StrongDual 𝕜 (MixedLp 𝕜 q r ν₁ ν₂)` (`σ`-finite).

## Main declarations

- `eProdLpNorm_neg`, `eProdLpNorm_add_le`, `eProdLpNorm_add_le'`, `eProdLpNorm_sub_le`,
  `eProdLpNorm_const_smul_le`, `eProdLpNorm_add_lt_top`: Minkowski & quasi-triangle bounds.
- `MemProdLp`, `MixedLp` (`toMixedLp`, `coeFn_toMixedLp`, `ext`, `enorm_def`, `norm_def`,
  `instNormedAddCommGroup`, `instNormedSpace`, `instCompleteSpace`): mixed-norm Banach spaces.
- `IsProductSimpleFunc.memProdLp`, `MemProdLp.exists_isProductSimpleFunc_eProdLpNorm_sub_lt`,
  `MixedLp.toLpLp`, `MixedLp.surjective_inclusionInDoubleDual`: product-simple density, iterated
  `Lp (Lp)` equivalence (`1 ≤ q, r < ∞`), and reflexivity (`1 < q, r < ∞`).
- `MixedLp.toDual`, `toDual_surjective`, `dualEquiv`, `integral_dualEquiv_symm_mul`: dual
  representation.
- `exists_mixedLp_fin2_witness`, `exists_mixedLp_fin2_asymmetric_witness`: `Fin 2` witnesses.

## References

* Jean-Marcel Tanoh Dje, Felix Ofori, Benoit F. Sehba, *Boundedness of the Bergman projection on
  some weighted mixed norm Lebesgue spaces of the upper-half space*, arXiv:2401.02507 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Complex Set Function
open scoped ENNReal NNReal Topology symmDiff
namespace MeasureTheory

/-! ### 1. Triangle Inequality and `MemProdLp` Calculus -/
section TriangleAndMemProdLp
variable {β₁ β₂ ε E : Type*} [MeasurableSpace β₁] [MeasurableSpace β₂]

/-- Negation invariance of `eProdLpNorm`. -/
@[simp] theorem eProdLpNorm_neg [NormedAddCommGroup E] (f : β₁ × β₂ → E) (q r : ℝ≥0∞)
    (ν₁ : Measure β₁) (ν₂ : Measure β₂) :
    eProdLpNorm (-f) q r ν₁ ν₂ = eProdLpNorm f q r ν₁ ν₂ := by
  rw [eProdLpNorm_def, eProdLpNorm_def]; congr 1; ext x; exact eLpNorm_neg (fun y ↦ f (x, y)) r ν₂

/-- Minkowski triangle inequality for `eProdLpNorm` when `1 ≤ q` and `1 ≤ r`. -/
theorem eProdLpNorm_add_le [TopologicalSpace ε] [ESeminormedAddMonoid ε] [ContinuousAdd ε]
    {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SFinite ν₂] {f g : β₁ × β₂ → ε} {q r : ℝ≥0∞}
    (hq : 1 ≤ q) (hr : 1 ≤ r) (hfg : AEStronglyMeasurable (f + g) (ν₁.prod ν₂)) :
    eProdLpNorm (f + g) q r ν₁ ν₂ ≤ eProdLpNorm f q r ν₁ ν₂ + eProdLpNorm g q r ν₁ ν₂ := by
  rw [eProdLpNorm_def, eProdLpNorm_def, eProdLpNorm_def]
  refine (eLpNorm_mono_eNorm hfg.eLpNorm_prod_right fun x ↦ ?_).trans (eLpNorm_add_le hq)
  rw [eNorm_eq_self]; exact eLpNorm_add_le (f := fun y ↦ f (x, y)) (g := fun y ↦ g (x, y)) hr

/-- General quasi-triangle inequality for `eProdLpNorm` across all exponents `q, r : ℝ≥0∞`. -/
theorem eProdLpNorm_add_le' [TopologicalSpace ε] [ESeminormedAddMonoid ε] [ContinuousAdd ε]
    {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SFinite ν₂] {f g : β₁ × β₂ → ε} (q r : ℝ≥0∞)
    (hfg : AEStronglyMeasurable (f + g) (ν₁.prod ν₂)) :
    eProdLpNorm (f + g) q r ν₁ ν₂ ≤ ENNReal.LpAddConst r * ENNReal.LpAddConst q *
      (eProdLpNorm f q r ν₁ ν₂ + eProdLpNorm g q r ν₁ ν₂) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [eProdLpNorm_def, eLpNorm_exponent_zero hfg.eLpNorm_prod_right]; exact zero_le
  rw [eProdLpNorm_def, eProdLpNorm_def, eProdLpNorm_def]
  calc eLpNorm (fun x ↦ eLpNorm (fun y ↦ (f + g) (x, y)) r ν₂) q ν₁
      ≤ eLpNorm (fun x ↦ ENNReal.LpAddConst r *
          (eLpNorm (fun y ↦ f (x, y)) r ν₂ + eLpNorm (fun y ↦ g (x, y)) r ν₂)) q ν₁ :=
        eLpNorm_mono_eNorm hfg.eLpNorm_prod_right fun x ↦ by
          rw [eNorm_eq_self]
          exact eLpNorm_add_le' (f := fun y ↦ f (x, y)) (g := fun y ↦ g (x, y)) r
    _ = ENNReal.LpAddConst r * eLpNorm (fun x ↦
          eLpNorm (fun y ↦ f (x, y)) r ν₂ + eLpNorm (fun y ↦ g (x, y)) r ν₂) q ν₁ :=
        eLpNorm_const_mul_ennreal_of_pos (pos_iff_ne_zero.2 hq0)
    _ ≤ ENNReal.LpAddConst r * ENNReal.LpAddConst q *
          (eLpNorm (fun x ↦ eLpNorm (fun y ↦ f (x, y)) r ν₂) q ν₁ +
            eLpNorm (fun x ↦ eLpNorm (fun y ↦ g (x, y)) r ν₂) q ν₁) := by
        rw [mul_assoc]; gcongr; exact eLpNorm_add_le' q

/-- Triangle inequality for differences in `eProdLpNorm` when `1 ≤ q` and `1 ≤ r`. -/
theorem eProdLpNorm_sub_le [NormedAddCommGroup E] {ν₁ : Measure β₁} {ν₂ : Measure β₂}
    [SFinite ν₂] {f g : β₁ × β₂ → E} {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hfg : AEStronglyMeasurable (f - g) (ν₁.prod ν₂)) :
    eProdLpNorm (f - g) q r ν₁ ν₂ ≤ eProdLpNorm f q r ν₁ ν₂ + eProdLpNorm g q r ν₁ ν₂ := by
  rw [sub_eq_add_neg] at hfg ⊢; simpa only [eProdLpNorm_neg] using eProdLpNorm_add_le hq hr hfg

/-- Scalar multiplication bound for `eProdLpNorm` over a normed ring. -/
theorem eProdLpNorm_const_smul_le {𝕜 E : Type*} [NormedRing 𝕜] [NormedAddCommGroup E]
    [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SFinite ν₂]
    (c : 𝕜) {f : β₁ × β₂ → E} (hf : AEStronglyMeasurable f (ν₁.prod ν₂)) (q r : ℝ≥0∞) :
    eProdLpNorm (c • f) q r ν₁ ν₂ ≤ ‖c‖ₑ * eProdLpNorm f q r ν₁ ν₂ := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [eProdLpNorm_def, eLpNorm_exponent_zero (hf.const_smul c).eLpNorm_prod_right]; exact zero_le
  rw [eProdLpNorm_def, eProdLpNorm_def]
  calc eLpNorm (fun x ↦ eLpNorm (fun y ↦ (c • f) (x, y)) r ν₂) q ν₁
      ≤ eLpNorm (fun x ↦ ‖c‖ₑ * eLpNorm (fun y ↦ f (x, y)) r ν₂) q ν₁ :=
        eLpNorm_mono_eNorm (hf.const_smul c).eLpNorm_prod_right fun x ↦ by
          rw [eNorm_eq_self]; exact eLpNorm_const_smul_le (c := c) (f := fun y ↦ f (x, y))
    _ = ‖c‖ₑ * eLpNorm (fun x ↦ eLpNorm (fun y ↦ f (x, y)) r ν₂) q ν₁ :=
        eLpNorm_const_mul_ennreal_of_pos (pos_iff_ne_zero.2 hq0)

/-- The `eProdLpNorm` of an `AEEqFun.mk` class equals that of its representative. -/
@[simp] theorem eProdLpNorm_aeeqFun [NormedAddCommGroup E] {ν₁ : Measure β₁} {ν₂ : Measure β₂}
    [SFinite ν₂] {f : β₁ × β₂ → E} (hf : AEStronglyMeasurable f (ν₁.prod ν₂)) (q r : ℝ≥0∞) :
    eProdLpNorm (AEEqFun.mk f hf) q r ν₁ ν₂ = eProdLpNorm f q r ν₁ ν₂ :=
  eProdLpNorm_congr_ae (AEEqFun.coeFn_mk _ _)

/-- Membership predicate for `L^q(ν₁; L^r(ν₂))`: jointly `(ν₁.prod ν₂)`-a.e.-strongly measurable
with finite `eProdLpNorm f q r ν₁ ν₂`. -/
def MemProdLp [NormedAddCommGroup E] (f : β₁ × β₂ → E) (q r : ℝ≥0∞)
    (ν₁ : Measure β₁) (ν₂ : Measure β₂) : Prop :=
  AEStronglyMeasurable f (ν₁.prod ν₂) ∧ eProdLpNorm f q r ν₁ ν₂ < ∞

/-- Definitional unfolding of `MemProdLp`. -/
theorem memProdLp_def [NormedAddCommGroup E] (f : β₁ × β₂ → E) (q r : ℝ≥0∞)
    (ν₁ : Measure β₁) (ν₂ : Measure β₂) : MemProdLp f q r ν₁ ν₂ ↔
      AEStronglyMeasurable f (ν₁.prod ν₂) ∧ eProdLpNorm f q r ν₁ ν₂ < ∞ := Iff.rfl
@[simp, grind =] theorem memProdLp_iff [NormedAddCommGroup E] {f : β₁ × β₂ → E} {q r : ℝ≥0∞}
    {ν₁ : Measure β₁} {ν₂ : Measure β₂} : MemProdLp f q r ν₁ ν₂ ↔
      AEStronglyMeasurable f (ν₁.prod ν₂) ∧ eProdLpNorm f q r ν₁ ν₂ < ∞ := Iff.rfl
theorem MemProdLp.aestronglyMeasurable [NormedAddCommGroup E] {f : β₁ × β₂ → E} {q r : ℝ≥0∞}
    {ν₁ : Measure β₁} {ν₂ : Measure β₂} (hf : MemProdLp f q r ν₁ ν₂) :
    AEStronglyMeasurable f (ν₁.prod ν₂) := hf.1
theorem MemProdLp.eProdLpNorm_lt_top [NormedAddCommGroup E] {f : β₁ × β₂ → E} {q r : ℝ≥0∞}
    {ν₁ : Measure β₁} {ν₂ : Measure β₂} (hf : MemProdLp f q r ν₁ ν₂) :
    eProdLpNorm f q r ν₁ ν₂ < ∞ := hf.2
theorem MemProdLp.eProdLpNorm_ne_top [NormedAddCommGroup E] {f : β₁ × β₂ → E} {q r : ℝ≥0∞}
    {ν₁ : Measure β₁} {ν₂ : Measure β₂} (hf : MemProdLp f q r ν₁ ν₂) :
    eProdLpNorm f q r ν₁ ν₂ ≠ ∞ := hf.2.ne

/-- Finiteness of `eProdLpNorm (f + g)` for `MemProdLp` functions across all `q, r : ℝ≥0∞`. -/
theorem eProdLpNorm_add_lt_top [NormedAddCommGroup E] {ν₁ : Measure β₁} {ν₂ : Measure β₂}
    [SFinite ν₂] {f g : β₁ × β₂ → E} {q r : ℝ≥0∞}
    (hf : MemProdLp f q r ν₁ ν₂) (hg : MemProdLp g q r ν₁ ν₂) :
    eProdLpNorm (f + g) q r ν₁ ν₂ < ∞ :=
  (eProdLpNorm_add_le' q r (hf.aestronglyMeasurable.add hg.aestronglyMeasurable)).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top r)
      (ENNReal.LpAddConst_lt_top q))
      (ENNReal.add_lt_top.2 ⟨hf.eProdLpNorm_lt_top, hg.eProdLpNorm_lt_top⟩))

namespace MemProdLp
variable [NormedAddCommGroup E] {f g : β₁ × β₂ → E} {q r : ℝ≥0∞} {ν₁ : Measure β₁}
  {ν₂ : Measure β₂}

theorem zero : MemProdLp (0 : β₁ × β₂ → E) q r ν₁ ν₂ :=
  ⟨aestronglyMeasurable_zero, by simp⟩
theorem zero' : MemProdLp (fun _ : β₁ × β₂ ↦ (0 : E)) q r ν₁ ν₂ := zero
theorem add [SFinite ν₂] (hf : MemProdLp f q r ν₁ ν₂) (hg : MemProdLp g q r ν₁ ν₂) :
    MemProdLp (f + g) q r ν₁ ν₂ :=
  ⟨hf.aestronglyMeasurable.add hg.aestronglyMeasurable, eProdLpNorm_add_lt_top hf hg⟩
theorem neg (hf : MemProdLp f q r ν₁ ν₂) : MemProdLp (-f) q r ν₁ ν₂ :=
  ⟨hf.aestronglyMeasurable.neg, by rw [eProdLpNorm_neg]; exact hf.eProdLpNorm_lt_top⟩
theorem sub [SFinite ν₂] (hf : MemProdLp f q r ν₁ ν₂) (hg : MemProdLp g q r ν₁ ν₂) :
    MemProdLp (f - g) q r ν₁ ν₂ := by rw [sub_eq_add_neg]; exact hf.add hg.neg
theorem smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (hf : MemProdLp f q r ν₁ ν₂) (c : 𝕜) : MemProdLp (c • f) q r ν₁ ν₂ :=
  ⟨hf.aestronglyMeasurable.const_smul c, by
    rw [eProdLpNorm_smul]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eProdLpNorm_lt_top⟩
theorem congr_ae [SFinite ν₂] (hf : MemProdLp f q r ν₁ ν₂) (hfg : f =ᵐ[ν₁.prod ν₂] g) :
    MemProdLp g q r ν₁ ν₂ := ⟨hf.aestronglyMeasurable.congr hfg,
  by rw [← eProdLpNorm_congr_ae hfg]; exact hf.eProdLpNorm_lt_top⟩

/-- For `q ≠ 0` and `r ≠ 0`, almost every first-coordinate slice of a `MemProdLp` function lies in
`MemLp _ r ν₂`. -/
theorem ae_memLp_prod_right [SFinite ν₂] (hf : MemProdLp f q r ν₁ ν₂) (hq : q ≠ 0) (hr : r ≠ 0) :
    ∀ᵐ x ∂ν₁, MemLp (fun y ↦ f (x, y)) r ν₂ := by
  have hout : eLpNorm (fun x ↦ eLpNorm (fun y ↦ f (x, y)) r ν₂) q ν₁ ≠ ∞ := by
    rw [← eProdLpNorm_def]; exact hf.eProdLpNorm_ne_top
  filter_upwards [TauCeti.ae_lt_top_of_eLpNorm_ne_top hq hout] with x hxlt
  exact (memLp_iff_eLpNorm_of_ne_zero hr).2 hxlt
end MemProdLp
end TriangleAndMemProdLp

/-! ### 2. The Mixed-Norm Space `MixedLp` and Banach Structure -/

section MixedLpSpace

/-- The mixed-norm Lebesgue space `L^q(ν₁; L^r(ν₂))` of `(ν₁.prod ν₂)`-a.e. equivalence classes
of functions with finite `eProdLpNorm`. -/
@[expose] def MixedLp (E : Type*) {β₁ β₂ : Type*} [MeasurableSpace β₁] [MeasurableSpace β₂]
    [NormedAddCommGroup E] (q r : ℝ≥0∞) (ν₁ : Measure β₁) (ν₂ : Measure β₂) [SFinite ν₂] :
    AddSubgroup ((β₁ × β₂) →ₘ[ν₁.prod ν₂] E) where
  carrier := { f | eProdLpNorm f q r ν₁ ν₂ < ∞ }
  zero_mem' := by
    rw [Set.mem_ofPred_eq, eProdLpNorm_congr_ae AEEqFun.coeFn_zero, eProdLpNorm_zero]
    exact ENNReal.zero_lt_top
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq, eProdLpNorm_congr_ae (AEEqFun.coeFn_add f g)]
    exact eProdLpNorm_add_lt_top ⟨f.aestronglyMeasurable, hf⟩ ⟨g.aestronglyMeasurable, hg⟩
  neg_mem' {f} hf := by
    rwa [Set.mem_ofPred_eq, eProdLpNorm_congr_ae (AEEqFun.coeFn_neg f), eProdLpNorm_neg]

variable {β₁ β₂ E : Type*} [MeasurableSpace β₁] [MeasurableSpace β₂] [NormedAddCommGroup E]

instance MixedLp.instCoeFun {q r : ℝ≥0∞} {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SFinite ν₂] :
    CoeFun (MixedLp E q r ν₁ ν₂) (fun _ ↦ β₁ × β₂ → E) :=
  ⟨fun f ↦ ((f : (β₁ × β₂) →ₘ[ν₁.prod ν₂] E) : β₁ × β₂ → E)⟩

namespace MemProdLp
variable {q r : ℝ≥0∞} {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SFinite ν₂]

/-- Construct an element of `MixedLp E q r ν₁ ν₂` from a function satisfying `MemProdLp`. -/
@[expose] def toMixedLp (f : β₁ × β₂ → E) (hf : MemProdLp f q r ν₁ ν₂) : MixedLp E q r ν₁ ν₂ :=
  ⟨AEEqFun.mk f hf.aestronglyMeasurable, by
    change eProdLpNorm (AEEqFun.mk f hf.aestronglyMeasurable) q r ν₁ ν₂ < ∞
    rw [eProdLpNorm_aeeqFun]; exact hf.eProdLpNorm_lt_top⟩

/-- The representative of `hf.toMixedLp f` agrees `(ν₁.prod ν₂)`-a.e. with `f`. -/
theorem coeFn_toMixedLp {f : β₁ × β₂ → E} (hf : MemProdLp f q r ν₁ ν₂) :
    hf.toMixedLp f =ᵐ[ν₁.prod ν₂] f := AEEqFun.coeFn_mk _ _
@[simp] theorem toMixedLp_eq_toMixedLp_iff {f g : β₁ × β₂ → E} (hf : MemProdLp f q r ν₁ ν₂)
    (hg : MemProdLp g q r ν₁ ν₂) : hf.toMixedLp f = hg.toMixedLp g ↔ f =ᵐ[ν₁.prod ν₂] g :=
  ⟨fun h ↦ AEEqFun.mk_eq_mk.1 (congrArg Subtype.val h), fun h ↦ Subtype.ext (AEEqFun.mk_eq_mk.2 h)⟩
@[simp] theorem toMixedLp_zero (h : MemProdLp (0 : β₁ × β₂ → E) q r ν₁ ν₂) :
    h.toMixedLp 0 = 0 := rfl
end MemProdLp

namespace MixedLp

variable {q r : ℝ≥0∞} {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SFinite ν₂]

@[ext] theorem ext {f g : MixedLp E q r ν₁ ν₂} (h : f =ᵐ[ν₁.prod ν₂] g) : f = g :=
  Subtype.ext (AEEqFun.ext h)
theorem mem_mixedLp_iff_eProdLpNorm_lt_top {f : (β₁ × β₂) →ₘ[ν₁.prod ν₂] E} :
    f ∈ MixedLp E q r ν₁ ν₂ ↔ eProdLpNorm f q r ν₁ ν₂ < ∞ := Iff.rfl
@[simp] theorem toMixedLp_coeFn (f : MixedLp E q r ν₁ ν₂) (hf : MemProdLp f q r ν₁ ν₂) :
    hf.toMixedLp f = f := ext hf.coeFn_toMixedLp
theorem eProdLpNorm_lt_top (f : MixedLp E q r ν₁ ν₂) : eProdLpNorm f q r ν₁ ν₂ < ∞ := f.prop
theorem eProdLpNorm_ne_top (f : MixedLp E q r ν₁ ν₂) : eProdLpNorm f q r ν₁ ν₂ ≠ ∞ := f.prop.ne
@[fun_prop] protected theorem stronglyMeasurable (f : MixedLp E q r ν₁ ν₂) :
    StronglyMeasurable f := f.val.stronglyMeasurable
@[fun_prop] protected theorem aestronglyMeasurable (f : MixedLp E q r ν₁ ν₂) :
    AEStronglyMeasurable f (ν₁.prod ν₂) := f.val.aestronglyMeasurable
protected theorem memProdLp (f : MixedLp E q r ν₁ ν₂) : MemProdLp f q r ν₁ ν₂ :=
  ⟨MixedLp.aestronglyMeasurable f, f.prop⟩
theorem coeFn_zero : ⇑(0 : MixedLp E q r ν₁ ν₂) =ᵐ[ν₁.prod ν₂] 0 := AEEqFun.coeFn_zero
theorem coeFn_neg (f : MixedLp E q r ν₁ ν₂) : ⇑(-f) =ᵐ[ν₁.prod ν₂] -f := AEEqFun.coeFn_neg _
theorem coeFn_add (f g : MixedLp E q r ν₁ ν₂) : ⇑(f + g) =ᵐ[ν₁.prod ν₂] f + g :=
  AEEqFun.coeFn_add _ _
theorem coeFn_sub (f g : MixedLp E q r ν₁ ν₂) : ⇑(f - g) =ᵐ[ν₁.prod ν₂] f - g :=
  AEEqFun.coeFn_sub _ _
instance instNorm : Norm (MixedLp E q r ν₁ ν₂) :=
  ⟨fun f ↦ ENNReal.toReal (eProdLpNorm f q r ν₁ ν₂)⟩
instance instNNNorm : NNNorm (MixedLp E q r ν₁ ν₂) := ⟨fun f ↦ .mk ‖f‖ ENNReal.toReal_nonneg⟩
instance instDist : Dist (MixedLp E q r ν₁ ν₂) := ⟨fun f g ↦ ‖-f + g‖⟩
instance instEDist : EDist (MixedLp E q r ν₁ ν₂) :=
  ⟨fun f g ↦ eProdLpNorm (-⇑f + ⇑g) q r ν₁ ν₂⟩
/-- Real-valued norm characterization for `MixedLp`. -/
theorem norm_def (f : MixedLp E q r ν₁ ν₂) : ‖f‖ = ENNReal.toReal (eProdLpNorm f q r ν₁ ν₂) := rfl
/-- Extended norm characterization for `MixedLp`. -/
theorem enorm_def (f : MixedLp E q r ν₁ ν₂) : ‖f‖ₑ = eProdLpNorm f q r ν₁ ν₂ :=
  ENNReal.coe_toNNReal (eProdLpNorm_ne_top f)
@[simp] theorem norm_toMixedLp (f : β₁ × β₂ → E) (hf : MemProdLp f q r ν₁ ν₂) :
    ‖hf.toMixedLp f‖ = ENNReal.toReal (eProdLpNorm f q r ν₁ ν₂) := by
  rw [norm_def, eProdLpNorm_congr_ae hf.coeFn_toMixedLp]
@[simp] theorem enorm_toMixedLp {f : β₁ × β₂ → E} (hf : MemProdLp f q r ν₁ ν₂) :
    ‖hf.toMixedLp f‖ₑ = eProdLpNorm f q r ν₁ ν₂ := by
  rw [enorm_def, eProdLpNorm_congr_ae hf.coeFn_toMixedLp]
theorem dist_def (f g : MixedLp E q r ν₁ ν₂) :
    dist f g = (eProdLpNorm (⇑f - ⇑g) q r ν₁ ν₂).toReal := by
  change ‖-f + g‖ = _; rw [norm_def, ← eProdLpNorm_neg]
  exact congrArg ENNReal.toReal (eProdLpNorm_congr_ae (by
    filter_upwards [coeFn_add (-f) g, coeFn_neg f] with z hz1 hz2
    rw [Pi.neg_apply, hz1, Pi.add_apply, hz2, Pi.neg_apply, Pi.sub_apply]; abel))
theorem edist_def (f g : MixedLp E q r ν₁ ν₂) : edist f g = eProdLpNorm (⇑f - ⇑g) q r ν₁ ν₂ := by
  change eProdLpNorm (-⇑f + ⇑g) q r ν₁ ν₂ = _; rw [← eProdLpNorm_neg]; congr 1; abel
protected theorem edist_dist (f g : MixedLp E q r ν₁ ν₂) : edist f g = .ofReal (dist f g) := by
  rw [edist_def, dist_def, ← eProdLpNorm_congr_ae (coeFn_sub f g),
    ENNReal.ofReal_toReal (eProdLpNorm_ne_top (f - g))]
@[simp] theorem norm_zero : ‖(0 : MixedLp E q r ν₁ ν₂)‖ = 0 := by
  rw [norm_def, ZeroMemClass.coe_zero, eProdLpNorm_congr_ae AEEqFun.coeFn_zero,
    eProdLpNorm_zero, ENNReal.toReal_zero]
theorem eq_zero_iff_ae_eq_zero {f : MixedLp E q r ν₁ ν₂} : f = 0 ↔ f =ᵐ[ν₁.prod ν₂] 0 := by
  rw [MixedLp.ext_iff]; exact EventuallyEq.congr_right AEEqFun.coeFn_zero
theorem norm_eq_zero_iff {f : MixedLp E q r ν₁ ν₂} (hq : 0 < q) (hr : 0 < r) : ‖f‖ = 0 ↔ f = 0 := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ by simp [hf]⟩
  rw [norm_def, ENNReal.toReal_eq_zero_iff] at hf; rw [eq_zero_iff_ae_eq_zero]
  exact (eProdLpNorm_eq_zero_iff hq.ne' hr.ne' (MixedLp.aestronglyMeasurable f)).1
    (hf.resolve_right (eProdLpNorm_ne_top f))
@[simp] theorem norm_neg (f : MixedLp E q r ν₁ ν₂) : ‖-f‖ = ‖f‖ := by
  rw [norm_def, norm_def, eProdLpNorm_congr_ae (coeFn_neg f), eProdLpNorm_neg]

instance instAddCommGroup : AddCommGroup (MixedLp E q r ν₁ ν₂) := inferInstance
instance instNormedAddCommGroup [hq : Fact (1 ≤ q)] [hr : Fact (1 ≤ r)] :
    NormedAddCommGroup (MixedLp E q r ν₁ ν₂) :=
  fast_instance%
  { AddGroupNorm.toNormedAddCommGroup
      { toFun := (norm : MixedLp E q r ν₁ ν₂ → ℝ), map_zero' := norm_zero, neg' := norm_neg
        add_le' := fun f g ↦ by
          have hle : ‖f + g‖ₑ ≤ ‖f‖ₑ + ‖g‖ₑ := by
            simp only [MixedLp.enorm_def]
            exact (eProdLpNorm_congr_ae (AEEqFun.coeFn_add _ _)).trans_le (eProdLpNorm_add_le
              hq.out hr.out ((MixedLp.aestronglyMeasurable f).add (MixedLp.aestronglyMeasurable g)))
          exact NNReal.coe_le_coe.2 (ENNReal.coe_le_coe.1
            (by simpa only [eNorm, ← ENNReal.coe_add] using hle))
        eq_zero_of_map_eq_zero' := fun f ↦
          (norm_eq_zero_iff (zero_lt_one.trans_le hq.out) (zero_lt_one.trans_le hr.out)).1 } with
    edist := edist, edist_dist := MixedLp.edist_dist }

theorem const_smul_mem_mixedLp {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (c : 𝕜) (f : MixedLp E q r ν₁ ν₂) :
    c • (f : (β₁ × β₂) →ₘ[ν₁.prod ν₂] E) ∈ MixedLp E q r ν₁ ν₂ := by
  rw [mem_mixedLp_iff_eProdLpNorm_lt_top, eProdLpNorm_congr_ae (AEEqFun.coeFn_smul _ _)]
  exact (eProdLpNorm_const_smul_le c (MixedLp.aestronglyMeasurable f) q r).trans_lt
    (ENNReal.mul_lt_top eNorm_lt_top (eProdLpNorm_lt_top f))

end MixedLp

end MixedLpSpace

/-- The `𝕜`-submodule of `AEEqFun` classes with finite mixed norm `eProdLpNorm`. -/
@[expose] def MixedLp.mixedLpSubmodule (𝕜 : Type*) {E β₁ β₂ : Type*} [MeasurableSpace β₁]
    [MeasurableSpace β₂] [NormedAddCommGroup E] [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (q r : ℝ≥0∞) (ν₁ : Measure β₁) (ν₂ : Measure β₂) [SFinite ν₂] :
    Submodule 𝕜 ((β₁ × β₂) →ₘ[ν₁.prod ν₂] E) :=
  { MixedLp E q r ν₁ ν₂ with
    smul_mem' := fun c f hf ↦ by simpa using MixedLp.const_smul_mem_mixedLp c ⟨f, hf⟩ }

section MixedLpModule

variable {β₁ β₂ E 𝕜 𝕜' : Type*} [MeasurableSpace β₁] [MeasurableSpace β₂] [NormedAddCommGroup E]
  [NormedRing 𝕜] [NormedRing 𝕜'] [Module 𝕜 E] [Module 𝕜' E] [IsBoundedSMul 𝕜 E]
  [IsBoundedSMul 𝕜' E] {q r : ℝ≥0∞} {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SFinite ν₂]

namespace MixedLp

instance instModule : Module 𝕜 (MixedLp E q r ν₁ ν₂) :=
  fast_instance% (mixedLpSubmodule 𝕜 q r ν₁ ν₂).module
theorem coeFn_smul (c : 𝕜) (f : MixedLp E q r ν₁ ν₂) : ⇑(c • f) =ᵐ[ν₁.prod ν₂] c • ⇑f :=
  AEEqFun.coeFn_smul _ _
instance instIsScalarTower [SMul 𝕜 𝕜'] [IsScalarTower 𝕜 𝕜' E] :
    IsScalarTower 𝕜 𝕜' (MixedLp E q r ν₁ ν₂) where
  smul_assoc k k' f := Subtype.ext (smul_assoc k k' (f : (β₁ × β₂) →ₘ[ν₁.prod ν₂] E))
instance instIsBoundedSMul [Fact (1 ≤ q)] [Fact (1 ≤ r)] :
    IsBoundedSMul 𝕜 (MixedLp E q r ν₁ ν₂) :=
  IsBoundedSMul.of_eNorm_smul_le fun c f ↦ by
    simpa only [eProdLpNorm_congr_ae (coeFn_smul c f), enorm_def] using
      eProdLpNorm_const_smul_le c (MixedLp.aestronglyMeasurable f) q r

end MixedLp

end MixedLpModule

section MixedLpNormedSpace

variable {β₁ β₂ E : Type*} [MeasurableSpace β₁] [MeasurableSpace β₂] [NormedAddCommGroup E]

instance MixedLp.instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    {q r : ℝ≥0∞} {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SFinite ν₂] [Fact (1 ≤ q)] [Fact (1 ≤ r)] :
    NormedSpace 𝕜 (MixedLp E q r ν₁ ν₂) := ⟨fun _ _ ↦ norm_smul_le _ _⟩

namespace MemProdLp

theorem toMixedLp_smul {𝕜' : Type*} [NormedField 𝕜'] [NormedSpace 𝕜' E]
    {q r : ℝ≥0∞} {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SFinite ν₂]
    {f : β₁ × β₂ → E} (c : 𝕜') (hf : MemProdLp f q r ν₁ ν₂) :
    (hf.smul c).toMixedLp (c • f) = c • hf.toMixedLp f :=
  MixedLp.ext ((coeFn_toMixedLp _).trans ((hf.coeFn_toMixedLp.const_smul c).symm.trans
    (MixedLp.coeFn_smul c _).symm))

end MemProdLp

namespace MixedLp

section CompleteSpace

private theorem eProdLpNorm_finsetSum_le {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SFinite ν₂]
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r) {ι : Type*} (s : Finset ι)
    (u : ι → β₁ × β₂ → ℝ≥0∞) (hu : ∀ i ∈ s, AEMeasurable (u i) (ν₁.prod ν₂)) :
    eProdLpNorm (fun z ↦ ∑ i ∈ s, u i z) q r ν₁ ν₂ ≤
      ∑ i ∈ s, eProdLpNorm (u i) q r ν₁ ν₂ := by
  classical
  revert hu
  refine Finset.induction_on s (fun _ ↦ by simp) fun i s his ih hu ↦ ?_
  simp only [Finset.sum_insert his]
  exact (eProdLpNorm_add_le hq hr ((hu i (Finset.mem_insert_self i s)).aestronglyMeasurable.add
    (Finset.aemeasurable_fun_sum s fun j hj ↦
      hu j (Finset.mem_insert_of_mem hj)).aestronglyMeasurable)).trans
    (add_le_add le_rfl (ih fun j hj ↦ hu j (Finset.mem_insert_of_mem hj)))

/-- `MixedLp E q r ν₁ ν₂` is complete whenever `E` is complete and `1 ≤ q, r ≤ ∞`. -/
instance instCompleteSpace [CompleteSpace E] {q r : ℝ≥0∞} [hq : Fact (1 ≤ q)] [hr : Fact (1 ≤ r)]
    {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SFinite ν₂] : CompleteSpace (MixedLp E q r ν₁ ν₂) := by
  let B : ℕ → ℝ := fun n ↦ ((1 : ℝ) / 2) ^ n
  have hB_pos : ∀ n, 0 < B n := fun n ↦ pow_pos (by norm_num) n
  refine Metric.complete_of_convergent_controlled_sequences B hB_pos fun f hf_cau ↦ ?_
  let u : ℕ → β₁ × β₂ → ℝ≥0∞ := fun n z ↦ ‖f (n + 1) z - f n z‖ₑ
  have hu_meas : ∀ n, AEMeasurable (u n) (ν₁.prod ν₂) := fun n ↦
    ((MixedLp.aestronglyMeasurable (f (n + 1))).sub (MixedLp.aestronglyMeasurable (f n))).eNorm
  have hu_le : ∀ n, eProdLpNorm (u n) q r ν₁ ν₂ ≤ ENNReal.ofReal (B n) := fun n ↦ by
    have hne : eProdLpNorm (⇑(f (n + 1)) - ⇑(f n)) q r ν₁ ν₂ ≠ ∞ := by
      rw [← eProdLpNorm_congr_ae (coeFn_sub (f (n + 1)) (f n))]; exact eProdLpNorm_ne_top _
    refine le_trans (by rw [← eProdLpNorm_enorm ((MixedLp.aestronglyMeasurable (f (n + 1))).sub
      (MixedLp.aestronglyMeasurable (f n)))]; rfl) ((ENNReal.lt_ofReal_iff_toReal_lt hne).2
      (by simpa only [dist_def] using hf_cau n (n + 1) n (Nat.le_succ n) le_rfl)).le
  let S : β₁ × β₂ → ℝ≥0∞ := fun z ↦ ∑' n, u n z
  have hS_meas : AEMeasurable S (ν₁.prod ν₂) := AEMeasurable.tsum hu_meas
  have hS_norm : eProdLpNorm S q r ν₁ ν₂ ≤ 2 := by
    rw [show S = fun z ↦ ⨆ N, ∑ n ∈ Finset.range N, u n z from
        funext fun _ ↦ ENNReal.tsum_eq_iSup_nat,
      eProdLpNorm_iSup_eq (fun N ↦ Finset.aemeasurable_fun_sum _ fun k _ ↦ hu_meas k)
        (Eventually.of_forall fun z M N hMN ↦ Finset.sum_le_sum_of_subset (Finset.range_mono hMN))]
    refine iSup_le fun N ↦ (eProdLpNorm_finsetSum_le hq.out hr.out _ u fun k _ ↦ hu_meas k).trans ?_
    exact (Finset.sum_le_sum fun n _ ↦ hu_le n).trans ((sum_le_tsum _).trans_eq (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (hB_pos n).le) summable_geometric_two,
        tsum_geometric_two]; norm_num))
  have hS_ae_lt : ∀ᵐ z ∂(ν₁.prod ν₂), S z < ∞ := by
    have hout : eLpNorm (fun x ↦ eLpNorm (fun y ↦ S (x, y)) r ν₂) q ν₁ ≠ ∞ := by
      rw [← eProdLpNorm_def]; exact (hS_norm.trans_lt (by norm_num)).ne
    filter_upwards [(Measure.ae_prod_iff_ae_ae
      (measurableSet_lt hS_meas.measurable_mk measurable_const)).2 (by
        filter_upwards [TauCeti.ae_lt_top_of_eLpNorm_ne_top (zero_lt_one.trans_le hq.out).ne' hout,
          hS_meas.aestronglyMeasurable.prodMk_left,
          Measure.ae_ae_of_ae_prod hS_meas.ae_eq_mk] with x hxlt _ hxeq
        exact TauCeti.ae_lt_top_of_eLpNorm_ne_top (zero_lt_one.trans_le hr.out).ne'
          (by rw [← eLpNorm_congr_ae hxeq]; exact hxlt.ne)),
      hS_meas.ae_eq_mk] with z hz hmk
    rwa [hmk]
  obtain ⟨g, hg_sm, h_lim⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae
    (fun n ↦ MixedLp.aestronglyMeasurable (f n)) (by
      filter_upwards [hS_ae_lt] with z hz
      have ht := (Summable.of_nnNorm
        (ENNReal.tsum_coe_ne_top_iff_summable.1 hz.ne)).hasSum.tendsto_sum_nat
      rw [funext fun n ↦ Finset.sum_range_sub (fun m ↦ f m z) n] at ht
      exact ⟨(∑' n, (f (n + 1) z - f n z)) + f 0 z, by simpa using ht.add_const (f 0 z)⟩)
  have h_tail : ∀ N n, N ≤ n → eProdLpNorm (⇑(f n) - g) q r ν₁ ν₂ ≤ ENNReal.ofReal (B N) := by
    intro N n hn
    refine (eProdLpNorm_le_liminf_of_ae_tendsto (fun m ↦ (MixedLp.aestronglyMeasurable (f n)).sub
      (MixedLp.aestronglyMeasurable (f m))) ((MixedLp.aestronglyMeasurable (f n)).sub
      hg_sm.aestronglyMeasurable) (h_lim.mono fun z hz ↦ tendsto_const_nhds.sub hz) q r).trans
      (liminf_le_of_frequently_le' (frequently_atTop.2 fun M ↦ ⟨max N M, le_max_right N M, ?_⟩))
    have hne : eProdLpNorm (⇑(f n) - ⇑(f (max N M))) q r ν₁ ν₂ ≠ ∞ := by
      rw [← eProdLpNorm_congr_ae (coeFn_sub (f n) (f (max N M)))]; exact eProdLpNorm_ne_top _
    exact ((ENNReal.lt_ofReal_iff_toReal_lt hne).2
      (by simpa only [dist_def] using hf_cau N n (max N M) hn (le_max_left N M))).le
  have hg_mem : MemProdLp g q r ν₁ ν₂ := ⟨hg_sm.aestronglyMeasurable, by
    rw [show g = ⇑(f 0) - (⇑(f 0) - g) by ext z; simp]
    exact (eProdLpNorm_sub_le hq.out hr.out ((MixedLp.aestronglyMeasurable (f 0)).sub
      ((MixedLp.aestronglyMeasurable (f 0)).sub hg_sm.aestronglyMeasurable))).trans_lt
      (ENNReal.add_lt_top.2 ⟨eProdLpNorm_lt_top (f 0),
        (h_tail 0 0 le_rfl).trans_lt ENNReal.ofReal_lt_top⟩)⟩
  refine ⟨hg_mem.toMixedLp g, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 : ℝ) / 2 < 1)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_def,
    eProdLpNorm_congr_ae (EventuallyEq.rfl.sub hg_mem.coeFn_toMixedLp)]
  exact (ENNReal.toReal_le_of_le_ofReal (hB_pos N).le (h_tail N n hn)).trans_lt hN
end CompleteSpace
end MixedLp
end MixedLpNormedSpace

/-! ### 3. Product-Simple Density, Iterated `Lp (Lp)` Equivalence, and Reflexivity -/
section DensityAndIteratedLp
variable {β₁ β₂ E : Type*} [MeasurableSpace β₁] [MeasurableSpace β₂] [NormedAddCommGroup E]

private noncomputable def prodRectPart {m n : ℕ} (A : Fin m → Set β₁) (B : Fin n → Set β₂)
    (c : Fin m → Fin n → E) (z : β₁ × β₂) : E :=
  ∑ i, ∑ j, (A i ×ˢ B j).indicator (fun _ ↦ c i j) z

omit [MeasurableSpace β₁] [MeasurableSpace β₂] in
private theorem prodRectPart_apply_of_mem {m n : ℕ} {A : Fin m → Set β₁} {B : Fin n → Set β₂}
    (hAdisj : Pairwise (Disjoint on A)) (hBdisj : Pairwise (Disjoint on B))
    (c : Fin m → Fin n → E) {i₀ : Fin m} {j₀ : Fin n} {x : β₁} {y : β₂}
    (hx : x ∈ A i₀) (hy : y ∈ B j₀) : prodRectPart A B c (x, y) = c i₀ j₀ := by
  rw [prodRectPart, Finset.sum_eq_single i₀ (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦
      Set.indicator_of_notMem (fun h ↦ Disjoint.notMem_of_mem_left (hAdisj hi.symm) hx
        (Set.mem_prod.1 h).1) _) (by simp),
    Finset.sum_eq_single j₀ (fun j _ hj ↦ Set.indicator_of_notMem
      (fun h ↦ Disjoint.notMem_of_mem_left (hBdisj hj.symm) hy (Set.mem_prod.1 h).2) _) (by simp)]
  simp [hx, hy]

omit [MeasurableSpace β₁] [MeasurableSpace β₂] in
private theorem prodRectPart_apply_of_notMem {m n : ℕ} {A : Fin m → Set β₁} {B : Fin n → Set β₂}
    (c : Fin m → Fin n → E) {x : β₁} {y : β₂} (hxy : (∀ i, x ∉ A i) ∨ (∀ j, y ∉ B j)) :
    prodRectPart A B c (x, y) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem
    (fun h ↦ hxy.elim (fun hx ↦ hx i (Set.mem_prod.1 h).1) (fun hy ↦ hy j (Set.mem_prod.1 h).2)) _

/-- Every finite-measure product-simple function lies in `MemProdLp` for all `q, r : ℝ≥0∞`. -/
theorem IsProductSimpleFunc.memProdLp {ν₁ : Measure β₁} {ν₂ : Measure β₂}
    {g : β₁ × β₂ → E} (hg : IsProductSimpleFunc ν₁ ν₂ g) (q r : ℝ≥0∞) :
    MemProdLp g q r ν₁ ν₂ := by
  obtain ⟨m, n, A, B, c, hAm, hAfin, hAdisj, hBm, hBfin, _, hg_eq⟩ :=
    (isProductSimpleFunc_def ν₁ ν₂ g).1 hg
  refine ⟨hg.aestronglyMeasurable _, ?_⟩
  rw [show g = prodRectPart A B c from funext hg_eq, eProdLpNorm_def]
  let w : Fin m → ℝ := fun i ↦
    (eLpNorm (fun y ↦ ∑ j, (B j).indicator (fun _ ↦ c i j) y) r ν₂).toReal
  have hsec : (fun x ↦ eLpNorm (fun y ↦ prodRectPart A B c (x, y)) r ν₂) =
      fun x ↦ ‖∑ i, (A i).indicator (fun _ ↦ w i) x‖ₑ := by
    ext x; by_cases hx : ∃ i, x ∈ A i
    · obtain ⟨i₀, hxi₀⟩ := hx
      have hw_lt : eLpNorm (fun y ↦ ∑ j, (B j).indicator (fun _ ↦ c i₀ j) y) r ν₂ < ∞ :=
        (memLp_finsetSum Finset.univ fun j _ ↦
          memLp_indicator_const r (hBm j).nullMeasurableSet (c i₀ j)
            (Or.inr (hBfin j).ne)).eLpNorm_lt_top
      rw [show (fun y ↦ prodRectPart A B c (x, y)) =
            fun y ↦ ∑ j, (B j).indicator (fun _ ↦ c i₀ j) y from by
          ext y; rw [prodRectPart, Finset.sum_eq_single i₀ (fun i _ hi ↦ Finset.sum_eq_zero
            fun j _ ↦ Set.indicator_of_notMem (fun h ↦ Disjoint.notMem_of_mem_left
              (hAdisj hi.symm) hxi₀ (Set.mem_prod.1 h).1) _) (by simp)]
          exact Finset.sum_congr rfl fun j _ ↦ by by_cases hy : y ∈ B j <;> simp [hxi₀, hy],
        Finset.sum_eq_single i₀ (fun i _ hi ↦ Set.indicator_of_notMem
          (Disjoint.notMem_of_mem_left (hAdisj hi.symm) hxi₀) _) (by simp),
        Set.indicator_of_mem hxi₀]
      simp [w, ← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hw_lt.ne]
    · push Not at hx
      rw [show (fun y ↦ prodRectPart A B c (x, y)) = 0 from
          funext fun y ↦ prodRectPart_apply_of_notMem c (Or.inl hx), eLpNorm_zero,
        Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hx i) _, eNorm_zero]
  rw [hsec, eLpNorm_eNorm _ (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    aestronglyMeasurable_const.indicator (hAm i))]
  exact (memLp_finsetSum Finset.univ fun i _ ↦
    memLp_indicator_const q (hAm i).nullMeasurableSet (w i) (Or.inr (hAfin i).ne)).eLpNorm_lt_top

private def refinePartList {γ : Type*} (S : Set γ) : List (Set γ) → List (Set γ)
  | [] => [S]
  | X :: Xs => (refinePartList S Xs).map (· ∩ X) ++ (refinePartList S Xs).map (· \ X)

private theorem refinePartList_spec {γ : Type*} [MeasurableSpace γ] {S : Set γ}
    (hS : MeasurableSet S) : ∀ {L : List (Set γ)}, (∀ X ∈ L, MeasurableSet X) →
      (∀ p ∈ refinePartList S L, MeasurableSet p ∧ p ⊆ S) ∧
      List.Pairwise Disjoint (refinePartList S L) ∧
      (∀ x ∈ S, ∃ p ∈ refinePartList S L, x ∈ p) ∧
      (∀ Y ∈ L, ∀ p ∈ refinePartList S L, p ⊆ Y ∨ Disjoint p Y)
  | [], _ => ⟨fun p hp ↦ by
      simp only [refinePartList, List.mem_singleton] at hp; exact ⟨hp ▸ hS, hp.le⟩,
      by simp [refinePartList], fun x hx ↦ ⟨S, by simp [refinePartList], hx⟩,
      fun _ hY ↦ by simp at hY⟩
  | X :: Xs, hL => by
    have hX := hL X List.mem_cons_self
    obtain ⟨hsub, hdisj, hcov, hdich⟩ :=
      refinePartList_spec hS fun Y hY ↦ hL Y (List.mem_cons_of_mem _ hY)
    refine ⟨fun p hp ↦ ?_, ?_, fun x hx ↦ ?_, fun Y hY p hp ↦ ?_⟩
    · simp only [refinePartList, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      exacts [⟨(hsub q hq).1.inter hX, Set.inter_subset_left.trans (hsub q hq).2⟩,
        ⟨(hsub q hq).1.diff hX, Set.sdiff_subset.trans (hsub q hq).2⟩]
    · rw [refinePartList, List.pairwise_append]
      refine ⟨hdisj.map _ (fun _ _ h ↦ h.mono Set.inter_subset_left Set.inter_subset_left),
        hdisj.map _ (fun _ _ h ↦ h.mono Set.sdiff_subset Set.sdiff_subset), fun a ha b hb ↦ ?_⟩
      simp only [List.mem_map] at ha hb; obtain ⟨_, _, rfl⟩ := ha; obtain ⟨_, _, rfl⟩ := hb
      exact disjoint_iff_inf_le.2 fun _ hy ↦ hy.2.2 hy.1.2
    · obtain ⟨q, hq, hxq⟩ := hcov x hx; by_cases hxX : x ∈ X
      exacts [⟨q ∩ X, List.mem_append_left _ (List.mem_map_of_mem hq), hxq, hxX⟩,
        ⟨q \ X, List.mem_append_right _ (List.mem_map_of_mem hq), hxq, hxX⟩]
    · simp only [refinePartList, List.mem_append, List.mem_map] at hp
      rcases List.mem_cons.1 hY with rfl | hYXs
      · rcases hp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
        exacts [Or.inl Set.inter_subset_right, Or.inr disjoint_sdiff_self_left]
      · rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
        exacts [(hdich Y hYXs q hq).imp (Set.inter_subset_left.trans ·)
            (·.mono_left Set.inter_subset_left),
          (hdich Y hYXs q hq).imp (Set.sdiff_subset.trans ·) (·.mono_left Set.sdiff_subset)]

private theorem pairwise_get_of_listPairwise {γ : Type*} {L : List (Set γ)}
    (h : List.Pairwise Disjoint L) : Pairwise (Disjoint on L.get) := fun i j hij ↦ by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  exacts [List.pairwise_iff_get.1 h i j hlt, (List.pairwise_iff_get.1 h j i hgt).symm]

private theorem exists_bounded_prodRectPart_l1_sub_lt {ν₁ : Measure β₁} {ν₂ : Measure β₂}
    [SFinite ν₂] {S₁ : Set β₁} {S₂ : Set β₂} (hS₁m : MeasurableSet S₁) (hS₁fin : ν₁ S₁ < ∞)
    (hS₂m : MeasurableSet S₂) (hS₂fin : ν₂ S₂ < ∞) {h : β₁ × β₂ → E}
    (hh_sm : StronglyMeasurable h) {N : ℝ} (hN_nn : 0 ≤ N) (hh_bd : ∀ z, ‖h z‖ ≤ N)
    (hh_supp : ∀ z ∉ S₁ ×ˢ S₂, h z = 0) {ε : ℝ≥0∞} (hε0 : ε ≠ 0) (hε_top : ε ≠ ∞) :
    ∃ (m n : ℕ) (A : Fin m → Set β₁) (B : Fin n → Set β₂) (b : Fin m → Fin n → E),
      (∀ i, MeasurableSet (A i)) ∧ (∀ i, A i ⊆ S₁) ∧ Pairwise (Disjoint on A) ∧
      (∀ j, MeasurableSet (B j)) ∧ (∀ j, B j ⊆ S₂) ∧ Pairwise (Disjoint on B) ∧
      (∀ z, ‖prodRectPart A B b z‖ ≤ N) ∧
      eLpNorm (fun z ↦ h z - prodRectPart A B b z) 1 (ν₁.prod ν₂) < ε := by
  classical
  borelize E
  let R : Set (β₁ × β₂) := S₁ ×ˢ S₂; have hRm : MeasurableSet R := hS₁m.prod hS₂m
  have hR_fin : (ν₁.prod ν₂) R < ∞ := by
    rw [Measure.prod_prod]; exact ENNReal.mul_lt_top hS₁fin hS₂fin
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε0).ne'
  have hh_mem : MemLp h 1 (ν₁.prod ν₂) := by
    rw [memLp_iff_eLpNorm_of_ne_zero one_ne_zero, ← eLpNorm_restrict_eq_of_support_subset
      hh_sm.aestronglyMeasurable fun z hz ↦ by_contra fun hzR ↦ hz (hh_supp z hzR)]
    have : IsFiniteMeasure ((ν₁.prod ν₂).restrict R) :=
      ⟨by simpa [Measure.restrict_apply_univ] using hR_fin⟩
    exact (MemLp.of_bound hh_sm.aestronglyMeasurable.restrict N
      (Eventually.of_forall hh_bd)).eLpNorm_lt_top
  have : TopologicalSpace.SeparableSpace (range h ∪ {0} : Set E) :=
    hh_sm.separableSpace_range_union_singleton
  obtain ⟨k, hk_lt⟩ := ((SimpleFunc.tendsto_approxOn_range_Lp_eLpNorm (f := h) (p := 1)
    ENNReal.one_ne_top hh_sm.measurable hh_mem.eLpNorm_lt_top).eventually
    (gt_mem_nhds (ENNReal.half_pos hε0))).exists
  let s₀ := SimpleFunc.approxOn h hh_sm.measurable (range h ∪ {0}) 0
    (Set.mem_union_right _ (Set.mem_singleton 0)) k
  let s : SimpleFunc (β₁ × β₂) E := s₀.restrict R
  have hs_bd : ∀ z, ‖s z‖ ≤ N := fun z ↦ by
    by_cases hz : z ∈ R
    · dsimp only [s]; rw [SimpleFunc.restrict_apply _ hRm, Set.indicator_of_mem hz]
      rcases SimpleFunc.approxOn_mem hh_sm.measurable (s := range h ∪ {0}) (y₀ := (0 : E))
        (Set.mem_union_right _ (Set.mem_singleton 0)) k z with ⟨w, hw⟩ | hw0
      exacts [hw ▸ hh_bd w, by rw [Set.mem_singleton_iff.1 hw0, norm_zero]; exact hN_nn]
    · simp [s, SimpleFunc.restrict_apply _ hRm, hz, hN_nn]
  have hs_lt : eLpNorm (fun z ↦ h z - s z) 1 (ν₁.prod ν₂) < ε / 2 := by
    refine (eLpNorm_mono_eNorm (hh_sm.aestronglyMeasurable.sub s.aestronglyMeasurable)
      fun z ↦ ?_).trans_lt ((eLpNorm_sub_comm h (⇑s₀) 1 (ν₁.prod ν₂)).trans_lt hk_lt)
    simp only [Pi.sub_apply]; by_cases hz : z ∈ R
    · dsimp only [s]; rw [SimpleFunc.restrict_apply _ hRm, Set.indicator_of_mem hz]
    · simp [s, SimpleFunc.restrict_apply _ hRm, hz, hh_supp z hz]
  let ρ : Measure (β₁ × β₂) := (ν₁.prod ν₂).restrict R
  have : IsFiniteMeasure ρ := ⟨by simpa [ρ, Measure.restrict_apply_univ] using hR_fin⟩
  let M : ℝ≥0∞ := ENNReal.ofReal (2 * N + 1) * (s.range.card + 1); let δ : ℝ≥0∞ := (ε / 2) / M
  have hM0 : M ≠ 0 := by positivity
  have hMtop : M ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
  have hex_rect : ∀ v : E, ∃ I : Finset (Set (β₁ × β₂)), (∀ r : Set (β₁ × β₂), ∃ a : Set β₁,
      MeasurableSet a ∧ ∃ b : Set β₂, MeasurableSet b ∧ (r ∈ I → r = a ×ˢ b)) ∧
      ρ (⋃₀ (I : Set (Set (β₁ × β₂))) ∆ (s ⁻¹' {v})) < δ := fun v ↦ by
    obtain ⟨I, hIr, _, _, hIlt⟩ := TauCeti.MeasureTheory.exists_finset_prod_measure_symmDiff_lt ρ
      (s.measurableSet_fiber v) (ENNReal.div_pos hε2 hMtop)
    refine ⟨I, fun r ↦ ?_, hIlt⟩; by_cases hr : r ∈ I
    · obtain ⟨a, ha, b, hb, hr_eq⟩ := hIr r hr; exact ⟨a, ha, b, hb, fun _ ↦ hr_eq⟩
    · exact ⟨∅, .empty, ∅, .empty, fun h ↦ absurd h hr⟩
  choose I hI_sides hI_lt using hex_rect; choose side₁ hside₁m side₂ hside₂m hside_eq using hI_sides
  let U : E → Set (β₁ × β₂) → Set β₁ := fun v r ↦ side₁ v r ∩ S₁
  let V : E → Set (β₁ × β₂) → Set β₂ := fun v r ↦ side₂ v r ∩ S₂
  let P₁ := refinePartList S₁ (s.range.toList.flatMap fun v ↦ (I v).toList.map (U v))
  let P₂ := refinePartList S₂ (s.range.toList.flatMap fun v ↦ (I v).toList.map (V v))
  obtain ⟨hP₁sub, hP₁disj, hP₁cov, hP₁dich⟩ := refinePartList_spec hS₁m fun X hX ↦ by
    rcases List.mem_flatMap.1 hX with ⟨v, _, hX'⟩; rcases List.mem_map.1 hX' with ⟨r, _, rfl⟩
    exact (hside₁m v r).inter hS₁m
  obtain ⟨hP₂sub, hP₂disj, hP₂cov, hP₂dich⟩ := refinePartList_spec hS₂m fun Y hY ↦ by
    rcases List.mem_flatMap.1 hY with ⟨v, _, hY'⟩; rcases List.mem_map.1 hY' with ⟨r, _, rfl⟩
    exact (hside₂m v r).inter hS₂m
  let A := P₁.get; let B := P₂.get
  let b : Fin P₁.length → Fin P₂.length → E := fun i j ↦
    if hex : ∃ v ∈ s.range, ∃ r ∈ I v, A i ⊆ U v r ∧ B j ⊆ V v r then hex.choose else 0
  have hAm := fun i ↦ (hP₁sub _ (List.get_mem P₁ i)).1
  have hAsub := fun i ↦ (hP₁sub _ (List.get_mem P₁ i)).2
  have hBm := fun j ↦ (hP₂sub _ (List.get_mem P₂ j)).1
  have hBsub := fun j ↦ (hP₂sub _ (List.get_mem P₂ j)).2
  have hAdisj := pairwise_get_of_listPairwise hP₁disj
  have hBdisj := pairwise_get_of_listPairwise hP₂disj
  have hψ_bd : ∀ z, ‖prodRectPart A B b z‖ ≤ N := fun ⟨x, y⟩ ↦ by
    by_cases hx : ∃ i, x ∈ A i
    · obtain ⟨i, hxi⟩ := hx; by_cases hy : ∃ j, y ∈ B j
      · obtain ⟨j, hyj⟩ := hy; rw [prodRectPart_apply_of_mem hAdisj hBdisj b hxi hyj]
        dsimp only [b]; split_ifs with hex
        · obtain ⟨z, hz⟩ := SimpleFunc.mem_range.1 hex.choose_spec.1; rw [← hz]; exact hs_bd z
        · rw [norm_zero]; exact hN_nn
      · push Not at hy; rw [prodRectPart_apply_of_notMem b (Or.inr hy), norm_zero]; exact hN_nn
    · push Not at hx; rw [prodRectPart_apply_of_notMem b (Or.inl hx), norm_zero]; exact hN_nn
  let E_err := ⋃ v ∈ s.range, (⋃₀ (I v : Set (Set (β₁ × β₂))) ∆ (s ⁻¹' {v})) ∩ R
  have hE_meas : MeasurableSet E_err := Finset.measurableSet_biUnion _ fun v _ ↦
    ((Set.Finite.measurableSet_sUnion (I v).finite_toSet fun r hr ↦ by
      rw [hside_eq v r hr]; exact (hside₁m v r).prod (hside₂m v r)).symmDiff
      (s.measurableSet_fiber v)).inter hRm
  have h_eq_off : ∀ z ∉ E_err, prodRectPart A B b z = s z := fun ⟨x, y⟩ hzE ↦ by
    by_cases hzR : (x, y) ∈ R
    · obtain ⟨p₁, hp₁, hxp₁⟩ := hP₁cov x hzR.1; obtain ⟨p₂, hp₂, hyp₂⟩ := hP₂cov y hzR.2
      obtain ⟨i₀, rfl⟩ := List.mem_iff_get.1 hp₁; obtain ⟨j₀, rfl⟩ := List.mem_iff_get.1 hp₂
      rw [prodRectPart_apply_of_mem hAdisj hBdisj b hxp₁ hyp₂]
      let v₀ := s (x, y); have hv₀_mem : v₀ ∈ s.range := s.mem_range_self (x, y)
      have hnot_symm : ∀ v ∈ s.range, (x, y) ∉ ⋃₀ (I v : Set (Set (β₁ × β₂))) ∆ (s ⁻¹' {v}) :=
        fun v hv hmem ↦ hzE (Set.mem_biUnion hv ⟨hmem, hzR⟩)
      obtain ⟨r₀, hr₀, hzr₀⟩ := Set.mem_sUnion.1 (show (x, y) ∈ ⋃₀ (I v₀ : Set (Set (β₁ × β₂))) from
        by_contra fun hnot ↦ hnot_symm v₀ hv₀_mem (Set.mem_symmDiff.2 (Or.inr ⟨rfl, hnot⟩)))
      have hzUV₀ : (x, y) ∈ U v₀ r₀ ×ˢ V v₀ r₀ := by
        rw [show U v₀ r₀ = side₁ v₀ r₀ ∩ S₁ from rfl, show V v₀ r₀ = side₂ v₀ r₀ ∩ S₂ from rfl,
          ← Set.prod_inter_prod, ← hside_eq v₀ r₀ hr₀]; exact ⟨hzr₀, hzR⟩
      have hex : ∃ v ∈ s.range, ∃ r ∈ I v, A i₀ ⊆ U v r ∧ B j₀ ⊆ V v r := ⟨v₀, hv₀_mem, r₀, hr₀,
        (hP₁dich _ (List.mem_flatMap.2 ⟨v₀, Finset.mem_toList.2 hv₀_mem,
          List.mem_map_of_mem (Finset.mem_toList.2 hr₀)⟩) _ (List.get_mem P₁ i₀)).resolve_right
          fun hd ↦ Disjoint.notMem_of_mem_left hd hxp₁ hzUV₀.1,
        (hP₂dich _ (List.mem_flatMap.2 ⟨v₀, Finset.mem_toList.2 hv₀_mem,
          List.mem_map_of_mem (Finset.mem_toList.2 hr₀)⟩) _ (List.get_mem P₂ j₀)).resolve_right
          fun hd ↦ Disjoint.notMem_of_mem_left hd hyp₂ hzUV₀.2⟩
      have hb_eq : b i₀ j₀ = hex.choose := by dsimp only [b]; exact dite_eq_left hex
      obtain ⟨hv₁_mem, r₁, hr₁, hsubA₁, hsubB₁⟩ := hex.choose_spec
      have hz_in_r₁ : (x, y) ∈ r₁ := by
        have h1 : (x, y) ∈ U hex.choose r₁ ×ˢ V hex.choose r₁ := ⟨hsubA₁ hxp₁, hsubB₁ hyp₂⟩
        rw [show U hex.choose r₁ = side₁ hex.choose r₁ ∩ S₁ from rfl, show V hex.choose r₁ =
          side₂ hex.choose r₁ ∩ S₂ from rfl, ← Set.prod_inter_prod,
          ← hside_eq hex.choose r₁ hr₁] at h1; exact h1.1
      have h_in_s : (x, y) ∈ s ⁻¹' {hex.choose} := by
        by_contra hnot; exact hnot_symm hex.choose hv₁_mem
          (Set.mem_symmDiff.2 (Or.inl ⟨Set.mem_sUnion.2 ⟨r₁, hr₁, hz_in_r₁⟩, hnot⟩))
      exact hb_eq.trans (Set.mem_singleton_iff.1 h_in_s).symm
    · rw [show prodRectPart A B b (x, y) = 0 from Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero
        fun j _ ↦ Set.indicator_of_notMem (fun h ↦ hzR
          ⟨hAsub i (Set.mem_prod.1 h).1, hBsub j (Set.mem_prod.1 h).2⟩) _]
      simp [s, SimpleFunc.restrict_apply _ hRm, hzR]
  have hdiff_le : eLpNorm (fun z ↦ s z - prodRectPart A B b z) 1 (ν₁.prod ν₂) ≤ ε / 2 := by
    change eLpNorm (⇑s - prodRectPart A B b) 1 (ν₁.prod ν₂) ≤ ε / 2
    rw [eLpNorm_one_eq_lintegral_eNorm (s.aestronglyMeasurable.sub
      (show AEStronglyMeasurable (prodRectPart A B b) (ν₁.prod ν₂) from
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
          Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
            aestronglyMeasurable_const.indicator ((hAm i).prod (hBm j))))]
    calc ∫⁻ z, ‖(⇑s - prodRectPart A B b) z‖ₑ ∂(ν₁.prod ν₂)
        ≤ ∫⁻ z, E_err.indicator (fun _ ↦ ENNReal.ofReal (2 * N + 1)) z ∂(ν₁.prod ν₂) := by
          refine lintegral_mono fun z ↦ ?_; by_cases hz : z ∈ E_err
          · rw [Set.indicator_of_mem hz, Pi.sub_apply, ← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal
              ((norm_sub_le (s z) (prodRectPart A B b z)).trans (by linarith [hs_bd z, hψ_bd z]))
          · rw [Set.indicator_of_notMem hz, Pi.sub_apply, h_eq_off z hz, sub_self, eNorm_zero]
      _ = ENNReal.ofReal (2 * N + 1) * (ν₁.prod ν₂) E_err := lintegral_indicator_const hE_meas _
      _ ≤ ENNReal.ofReal (2 * N + 1) * ((s.range.card : ℝ≥0∞) * δ) := by
          gcongr; refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum
            (g := fun _ ↦ δ) fun v _ ↦ by
              rw [← Measure.restrict_apply' hRm]; exact (hI_lt v).le).trans_eq (by simp))
      _ ≤ M * δ := by rw [← mul_assoc]; dsimp only [M]; gcongr; exact le_self_add
      _ = ε / 2 := ENNReal.mul_div_cancel hM0 hMtop
  refine ⟨P₁.length, P₂.length, A, B, b, hAm, hAsub, hAdisj, hBm, hBsub, hBdisj, hψ_bd, ?_⟩
  rw [show (fun z ↦ h z - prodRectPart A B b z) =
      (fun z ↦ h z - s z) + fun z ↦ s z - prodRectPart A B b z by ext z; simp]
  exact (eLpNorm_add_le le_rfl).trans_lt ((ENNReal.add_lt_add_of_lt_of_le
    (hdiff_le.trans_lt (ENNReal.div_lt_top hε_top (by norm_num : (2 : ℝ≥0∞) ≠ 0))).ne hs_lt
    hdiff_le).trans_eq (ENNReal.add_halves ε))

private theorem eProdLpNorm_sub_prodRectPart_le_of_supported {ν₁ : Measure β₁} {ν₂ : Measure β₂}
    [SigmaFinite ν₁] [SigmaFinite ν₂] {q r : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ∞)
    (hr_top : r ≠ ∞) {S₁ : Set β₁} {S₂ : Set β₂} (hS₁m : MeasurableSet S₁)
    (hS₁fin : ν₁ S₁ < ∞) (hS₂fin : ν₂ S₂ < ∞) {h g : β₁ × β₂ → E} (hh_sm : StronglyMeasurable h)
    (hg_sm : StronglyMeasurable g) (hh_supp : ∀ z ∉ S₁ ×ˢ S₂, h z = 0)
    (hg_supp : ∀ z ∉ S₁ ×ˢ S₂, g z = 0) {N : ℝ} (hbd : ∀ z, ‖h z - g z‖ ≤ N) :
    let p := max q r
    eProdLpNorm (h - g) q r ν₁ ν₂ ≤
      ν₁ S₁ ^ (1 / q.toReal - 1 / p.toReal) * ν₂ S₂ ^ (1 / r.toReal - 1 / p.toReal) *
        ENNReal.ofReal N ^ (1 - 1 / p.toReal) *
        eLpNorm (h - g) 1 (ν₁.prod ν₂) ^ (1 / p.toReal) := by
  intro p; let u : β₁ × β₂ → E := h - g; have hu_sm : StronglyMeasurable u := hh_sm.sub hg_sm
  have hu_supp : ∀ z ∉ S₁ ×ˢ S₂, u z = 0 := fun z hz ↦ by simp [u, hh_supp z hz, hg_supp z hz]
  let μ₁ := ν₁.restrict S₁; let μ₂ := ν₂.restrict S₂
  have : IsFiniteMeasure μ₁ := ⟨by simpa [μ₁] using hS₁fin⟩
  have : IsFiniteMeasure μ₂ := ⟨by simpa [μ₂] using hS₂fin⟩
  have hp1 : 1 ≤ p := le_max_of_le_left hq1; have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_top : p ≠ ∞ := (max_lt_iff.2 ⟨hq_top.lt_top, hr_top.lt_top⟩).ne
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hp1_real : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1
  have heq_mix : eProdLpNorm u q r ν₁ ν₂ = eProdLpNorm u q r μ₁ μ₂ := by
    rw [eProdLpNorm_def, eProdLpNorm_def]
    simp_rw [fun x ↦ show eLpNorm (fun y ↦ u (x, y)) r ν₂ =
        S₁.indicator (fun x ↦ eLpNorm (fun y ↦ u (x, y)) r μ₂) x by
      by_cases hx : x ∈ S₁
      · rw [Set.indicator_of_mem hx]
        exact (eLpNorm_restrict_eq_of_support_subset
          (hu_sm.comp_measurable measurable_prodMk_left).aestronglyMeasurable
          fun y hy ↦ by_contra fun hyS₂ ↦ hy (hu_supp (x, y) fun hxy ↦ hyS₂ hxy.2)).symm
      · rw [Set.indicator_of_notMem hx, show (fun y ↦ u (x, y)) = 0 from
          funext fun y ↦ hu_supp (x, y) fun hxy ↦ hx hxy.1, eLpNorm_zero]]
    exact eLpNorm_indicator_eq_eLpNorm_restrict hS₁m.nullMeasurableSet
  have h2 : eProdLpNorm u p r μ₁ μ₂ ≤
      μ₂ Set.univ ^ (1 / r.toReal - 1 / p.toReal) * eLpNorm u p (μ₁.prod μ₂) := by
    rw [← eProdLpNorm_diag hu_sm.aestronglyMeasurable, eProdLpNorm_def, eProdLpNorm_def]
    calc eLpNorm (fun x ↦ eLpNorm (fun y ↦ u (x, y)) r μ₂) p μ₁
        ≤ eLpNorm (fun x ↦ eLpNorm (fun y ↦ u (x, y)) p μ₂ *
            μ₂ Set.univ ^ (1 / r.toReal - 1 / p.toReal)) p μ₁ := by
          refine eLpNorm_mono_eNorm hu_sm.aestronglyMeasurable.eLpNorm_prod_right fun x ↦ ?_
          rw [eNorm_eq_self]; exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ (le_max_right q r)
            (hu_sm.comp_measurable measurable_prodMk_left).aestronglyMeasurable
      _ = μ₂ Set.univ ^ (1 / r.toReal - 1 / p.toReal) *
            eLpNorm (fun x ↦ eLpNorm (fun y ↦ u (x, y)) p μ₂) p μ₁ := by
          simp_rw [mul_comm _ (μ₂ Set.univ ^ (1 / r.toReal - 1 / p.toReal))]
          exact eLpNorm_const_mul_ennreal hu_sm.aestronglyMeasurable.eLpNorm_prod_right
  have h4 : eLpNorm u p (μ₁.prod μ₂) ≤
      ENNReal.ofReal N ^ (1 - 1 / p.toReal) * eLpNorm u 1 (μ₁.prod μ₂) ^ (1 / p.toReal) := by
    have hexp1 : (1 - 1 / p.toReal) * p.toReal = p.toReal - 1 := by field_simp
    rw [← ENNReal.rpow_le_rpow_iff hp_pos, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp_pos.ne', ENNReal.rpow_one,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hu_sm.aestronglyMeasurable,
      one_div, ENNReal.rpow_inv_rpow hp_pos.ne', eLpNorm_one_eq_lintegral_eNorm
      hu_sm.aestronglyMeasurable, ← lintegral_const_mul'' _ hu_sm.aestronglyMeasurable.eNorm,
      ← one_div, hexp1]
    refine lintegral_mono fun z ↦ ?_
    have hz_le : ‖u z‖ₑ ≤ ENNReal.ofReal N := by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hbd z)
    rcases eq_or_ne ‖u z‖ₑ 0 with hz0 | hz0
    · simp [hz0, hp_pos]
    · calc ‖u z‖ₑ ^ p.toReal = ‖u z‖ₑ ^ ((p.toReal - 1) + 1) := by ring_nf
        _ = ‖u z‖ₑ ^ (p.toReal - 1) * ‖u z‖ₑ ^ (1 : ℝ) := ENNReal.rpow_add _ _ hz0 eNorm_ne_top
        _ = ‖u z‖ₑ ^ (p.toReal - 1) * ‖u z‖ₑ := by rw [ENNReal.rpow_one]
        _ ≤ ENNReal.ofReal N ^ (p.toReal - 1) * ‖u z‖ₑ := by gcongr
  calc eProdLpNorm u q r ν₁ ν₂ = eProdLpNorm u q r μ₁ μ₂ := heq_mix
    _ ≤ μ₁ Set.univ ^ (1 / q.toReal - 1 / p.toReal) *
          (μ₂ Set.univ ^ (1 / r.toReal - 1 / p.toReal) * eLpNorm u p (μ₁.prod μ₂)) :=
        (eProdLpNorm_mono_fst_of_le (le_max_left q r) hu_sm.aestronglyMeasurable).trans
          (mul_le_mul_right h2 _)
    _ ≤ μ₁ Set.univ ^ (1 / q.toReal - 1 / p.toReal) * (μ₂ Set.univ ^ (1 / r.toReal - 1 / p.toReal) *
          (ENNReal.ofReal N ^ (1 - 1 / p.toReal) * eLpNorm u 1 (μ₁.prod μ₂) ^ (1 / p.toReal))) :=
        by gcongr
    _ = ν₁ S₁ ^ (1 / q.toReal - 1 / p.toReal) * ν₂ S₂ ^ (1 / r.toReal - 1 / p.toReal) *
          ENNReal.ofReal N ^ (1 - 1 / p.toReal) * eLpNorm u 1 (ν₁.prod ν₂) ^ (1 / p.toReal) := by
        simp only [μ₁, μ₂, Measure.restrict_apply_univ, Measure.prod_restrict,
          eLpNorm_restrict_eq_of_support_subset hu_sm.aestronglyMeasurable
            fun z hz ↦ by_contra fun hzR ↦ hz (hu_supp z hzR)]; ring

private theorem tendsto_eLpNorm_of_dominated_enorm {γ ε : Type*} [MeasurableSpace γ]
    {μ : Measure γ} [TopologicalSpace ε] [ContinuousENorm ε] {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) {u : ℕ → γ → ε}
    (hu_meas : ∀ N, AEStronglyMeasurable (u N) μ) {bound : γ → ℝ≥0∞}
    (h_bd : ∀ N, ∀ᵐ x ∂μ, ‖u N x‖ₑ ≤ bound x) (h_fin : eLpNorm bound p μ < ∞)
    (h_lim : ∀ᵐ x ∂μ, Tendsto (fun N ↦ ‖u N x‖ₑ) atTop (𝓝 0)) :
    Tendsto (fun N ↦ eLpNorm (u N) p μ) atTop (𝓝 0) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hfin_int : ∫⁻ x, bound x ^ p.toReal ∂μ ≠ ∞ := by
    simpa only [eNorm_eq_self] using
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp_top h_fin).ne
  have h_int_tend : Tendsto (fun N ↦ ∫⁻ x, ‖u N x‖ₑ ^ p.toReal ∂μ) atTop (𝓝 0) := by
    rw [show (0 : ℝ≥0∞) = ∫⁻ _x : γ, (0 : ℝ≥0∞) ∂μ by simp]
    refine tendsto_lintegral_of_dominated_convergence' (fun x ↦ bound x ^ p.toReal)
      (fun N ↦ (hu_meas N).eNorm.pow_const p.toReal)
      (fun N ↦ (h_bd N).mono fun x hx ↦ ENNReal.rpow_le_rpow hx hp_pos.le)
      hfin_int (h_lim.mono fun x hx ↦ ?_)
    simpa [hp_pos, Function.comp_def] using
      ((ENNReal.continuous_rpow_const (y := p.toReal)).tendsto 0).comp hx
  have h_rpow := ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0).comp h_int_tend
  simp only [ENNReal.zero_rpow_of_pos (div_pos zero_lt_one hp_pos), Function.comp_def] at h_rpow
  exact h_rpow.congr fun N ↦ (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (hu_meas N)).symm

/-- **Density of product-simple functions in `L^q(ν₁; L^r(ν₂))`** for `σ`-finite measures and
finite exponents `1 ≤ q < ∞`, `1 ≤ r < ∞`. -/
theorem MemProdLp.exists_isProductSimpleFunc_eProdLpNorm_sub_lt
    {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SigmaFinite ν₁] [SigmaFinite ν₂]
    {q r : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ∞) (hr1 : 1 ≤ r) (hr_top : r ≠ ∞)
    {f : β₁ × β₂ → E} (hf : MemProdLp f q r ν₁ ν₂) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : β₁ × β₂ → E, IsProductSimpleFunc ν₁ ν₂ g ∧
      eProdLpNorm (f - g) q r ν₁ ν₂ < ε := by
  classical
  borelize E
  obtain ⟨ε', hε'0, hε'_top, hε'_le⟩ : ∃ ε' : ℝ≥0∞, ε' ≠ 0 ∧ ε' ≠ ∞ ∧ ε' ≤ ε :=
    ⟨min ε 1, (lt_min (pos_iff_ne_zero.2 hε) one_pos).ne',
      (min_le_right ε 1 |>.trans_lt ENNReal.one_lt_top).ne, min_le_left ε 1⟩
  set f' := hf.aestronglyMeasurable.mk f
  have hf'_sm := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hff' : f =ᵐ[ν₁.prod ν₂] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hf'_mem : MemProdLp f' q r ν₁ ν₂ := hf.congr_ae hff'
  let S₁ := spanningSets ν₁; let S₂ := spanningSets ν₂
  let h : ℕ → β₁ × β₂ → E := fun N z ↦ if z ∈ S₁ N ×ˢ S₂ N ∧ ‖f' z‖ ≤ N then f' z else 0
  have hh_sm : ∀ N, StronglyMeasurable (h N) := fun N ↦ StronglyMeasurable.ite
    (((measurableSet_spanningSets ν₁ N).prod (measurableSet_spanningSets ν₂ N)).inter
      (measurableSet_le hf'_sm.measurable.norm measurable_const)) hf'_sm stronglyMeasurable_zero
  have hh_bd : ∀ N z, ‖h N z‖ ≤ N := fun N z ↦ by
    dsimp only [h]; split_ifs with hz; exacts [hz.2, by simp]
  have hh_supp : ∀ N, ∀ z ∉ S₁ N ×ˢ S₂ N, h N z = 0 := fun N z hz ↦ by
    dsimp only [h]; split_ifs with h'; exacts [absurd h'.1 hz, rfl]
  have hh_le : ∀ N z, ‖f' z - h N z‖ ≤ ‖f' z‖ := fun N z ↦ by dsimp only [h]; split_ifs <;> simp
  have hh_tend : ∀ z, Tendsto (fun N ↦ h N z) atTop (𝓝 (f' z)) := fun ⟨x, y⟩ ↦ by
    obtain ⟨N₁, hN₁⟩ := Set.mem_iUnion.1 (iUnion_spanningSets ν₁ ▸ Set.mem_univ x)
    obtain ⟨N₂, hN₂⟩ := Set.mem_iUnion.1 (iUnion_spanningSets ν₂ ▸ Set.mem_univ y)
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge ‖f' (x, y)‖
    refine tendsto_atTop_of_eventually_const (i₀ := max (max N₁ N₂) N₀) fun N hN ↦ ?_
    have hm₁ : x ∈ S₁ N :=
      monotone_spanningSets ν₁ ((le_max_left _ _).trans ((le_max_left _ _).trans hN)) hN₁
    have hm₂ : y ∈ S₂ N :=
      monotone_spanningSets ν₂ ((le_max_right _ _).trans ((le_max_left _ _).trans hN)) hN₂
    have hmn : ‖f' (x, y)‖ ≤ N := hN₀.trans (Nat.cast_le.2 ((le_max_right _ _).trans hN))
    simp [h, hm₁, hm₂, hmn]
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  have htend_sec : ∀ᵐ x ∂ν₁, Tendsto (fun N ↦ eLpNorm (fun y ↦ f' (x, y) - h N (x, y)) r ν₂)
      atTop (𝓝 0) := by
    filter_upwards [hf'_mem.ae_memLp_prod_right hq0 hr0] with x hx
    exact tendsto_eLpNorm_of_dominated_enorm (u := fun N y ↦ f' (x, y) - h N (x, y))
      (bound := fun y ↦ ‖f' (x, y)‖ₑ) hr0 hr_top (fun N ↦ hx.aestronglyMeasurable.sub
        ((hh_sm N).comp_measurable measurable_prodMk_left).aestronglyMeasurable)
      (fun N ↦ Eventually.of_forall fun y ↦ by rw [eNorm_le_iff_norm_le]; exact hh_le N (x, y))
      (by rw [eLpNorm_eNorm _ hx.aestronglyMeasurable]; exact hx.eLpNorm_lt_top)
      (Eventually.of_forall fun y ↦ by
        simpa [Function.comp_def] using (continuous_eNorm.tendsto (0 : E)).comp (by
          simpa only [sub_self] using (tendsto_const_nhds (x := f' (x, y))).sub (hh_tend (x, y))))
  have htend_mix : Tendsto (fun N ↦ eProdLpNorm (f' - h N) q r ν₁ ν₂) atTop (𝓝 0) := by
    have hlt_out : eLpNorm (fun x ↦ eLpNorm (fun y ↦ f' (x, y)) r ν₂) q ν₁ < ∞ := by
      rw [← eProdLpNorm_def]; exact hf'_mem.eProdLpNorm_lt_top
    refine (tendsto_eLpNorm_of_dominated_enorm hq0 hq_top (fun N ↦
      (hf'_sm.aestronglyMeasurable.sub (hh_sm N).aestronglyMeasurable).eLpNorm_prod_right)
      (fun N ↦ Eventually.of_forall fun x ↦ by
        rw [eNorm_eq_self]
        refine eLpNorm_mono_eNorm ((hf'_sm.comp_measurable measurable_prodMk_left)
          |>.aestronglyMeasurable.sub
            ((hh_sm N).comp_measurable measurable_prodMk_left).aestronglyMeasurable)
          fun y ↦ by rw [eNorm_le_iff_norm_le]; exact hh_le N (x, y))
      hlt_out (htend_sec.mono fun x hx ↦ by
        simpa only [eNorm_eq_self, Pi.sub_apply] using hx)).congr fun _ ↦ rfl
  have hε2 : 0 < ε' / 2 := ENNReal.half_pos hε'0
  obtain ⟨N, hN_lt⟩ := (htend_mix.eventually (gt_mem_nhds hε2)).exists
  let p := max q r; have hp1 : 1 ≤ p := le_max_of_le_left hq1
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_top : p ≠ ∞ := (max_lt_iff.2 ⟨hq_top.lt_top, hr_top.lt_top⟩).ne
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let K : ℝ≥0∞ := ν₁ (S₁ N) ^ (1 / q.toReal - 1 / p.toReal) *
    ν₂ (S₂ N) ^ (1 / r.toReal - 1 / p.toReal) * ENNReal.ofReal (2 * N) ^ (1 - 1 / p.toReal)
  have hK_top : K < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le hq_pos
      (ENNReal.toReal_mono hp_top (le_max_left q r)))) (measure_spanningSets_lt_top ν₁ N).ne)
    (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le hr_pos
      (ENNReal.toReal_mono hp_top (le_max_right q r)))) (measure_spanningSets_lt_top ν₂ N).ne))
    (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.2 (div_le_one_of_le₀
      (by simpa using ENNReal.toReal_mono hp_top hp1) hp_pos.le)) ENNReal.ofReal_ne_top)
  let K' : ℝ≥0∞ := K + 1; have hK'0 : K' ≠ 0 := by simp [K']
  have hK'top : K' ≠ ∞ := ENNReal.add_ne_top.2 ⟨hK_top.ne, ENNReal.one_ne_top⟩
  have hε2_top : ε' / 2 ≠ ∞ := (ENNReal.div_lt_top hε'_top (by norm_num)).ne
  obtain ⟨m, n, A, B, b, hAm, hAsub, hAdisj, hBm, hBsub, hBdisj, hg_bd, hg_l1⟩ :=
    exists_bounded_prodRectPart_l1_sub_lt (measurableSet_spanningSets ν₁ N)
      (measure_spanningSets_lt_top ν₁ N) (measurableSet_spanningSets ν₂ N)
      (measure_spanningSets_lt_top ν₂ N) (hh_sm N) (Nat.cast_nonneg N) (hh_bd N) (hh_supp N)
      (ENNReal.rpow_pos (ENNReal.div_pos hε2.ne' hK'top) (ENNReal.div_ne_top hε2_top hK'0)).ne'
      (ENNReal.rpow_lt_top_of_nonneg hp_pos.le (ENNReal.div_ne_top hε2_top hK'0)).ne
  let g := prodRectPart A B b
  have hgps : IsProductSimpleFunc ν₁ ν₂ g := (isProductSimpleFunc_def ν₁ ν₂ _).2 ⟨m, n, A, B, b,
    hAm, fun i ↦ (measure_mono (hAsub i)).trans_lt (measure_spanningSets_lt_top ν₁ N), hAdisj, hBm,
    fun j ↦ (measure_mono (hBsub j)).trans_lt (measure_spanningSets_lt_top ν₂ N), hBdisj,
    fun _ ↦ rfl⟩
  have hg_sm : StronglyMeasurable g := Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      stronglyMeasurable_const.indicator ((hAm i).prod (hBm j))
  have hg_supp : ∀ z ∉ S₁ N ×ˢ S₂ N, g z = 0 := fun ⟨x, y⟩ hz ↦ by
    by_cases hx : ∃ i, x ∈ A i
    · obtain ⟨i, hxi⟩ := hx; by_cases hy : ∃ j, y ∈ B j
      · obtain ⟨j, hyj⟩ := hy; exact absurd ⟨hAsub i hxi, hBsub j hyj⟩ hz
      · push Not at hy; exact prodRectPart_apply_of_notMem b (Or.inr hy)
    · push Not at hx; exact prodRectPart_apply_of_notMem b (Or.inl hx)
  have h_hg_mix : eProdLpNorm (h N - g) q r ν₁ ν₂ < ε' / 2 := by
    have h_bound := eProdLpNorm_sub_prodRectPart_le_of_supported (N := 2 * (N : ℝ)) hq1 hq_top
      hr_top (measurableSet_spanningSets ν₁ N) (measure_spanningSets_lt_top ν₁ N)
      (measure_spanningSets_lt_top ν₂ N) (hh_sm N) hg_sm (hh_supp N) hg_supp
      (fun z ↦ (norm_sub_le _ _).trans (by linarith [hh_bd N z, hg_bd z]))
    have h_rpow : eLpNorm (h N - g) 1 (ν₁.prod ν₂) ^ (1 / p.toReal) ≤ (ε' / 2) / K' :=
      (ENNReal.rpow_le_rpow hg_l1.le (div_nonneg zero_le_one hp_pos.le)).trans_eq
        (by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one])
    have h_final : K * ((ε' / 2) / K') < ε' / 2 := by
      rw [mul_comm, div_eq_mul_inv, mul_assoc, mul_comm K'⁻¹ K, ← mul_assoc, ← div_eq_mul_inv,
        ENNReal.div_lt_iff (Or.inl hK'0) (Or.inl hK'top)]
      simpa [mul_comm] using ENNReal.mul_lt_mul_left hε2.ne' hε2_top
        (ENNReal.lt_add_right hK_top.ne one_ne_zero)
    exact (h_bound.trans (by gcongr)).trans_lt h_final
  refine ⟨g, hgps, lt_of_lt_of_le ?_ hε'_le⟩
  rw [eProdLpNorm_congr_ae (hff'.sub EventuallyEq.rfl),
    show f' - g = (f' - h N) + (h N - g) by ext z; simp]
  exact (eProdLpNorm_add_le hq1 hr1 ((hf'_sm.aestronglyMeasurable.sub
    (hh_sm N).aestronglyMeasurable).add ((hh_sm N).aestronglyMeasurable.sub
    hg_sm.aestronglyMeasurable))).trans_lt ((ENNReal.add_lt_add hN_lt h_hg_mix).trans_eq
    (ENNReal.add_halves ε'))

private noncomputable def sliceLp (r : ℝ≥0∞) (ν₂ : Measure β₂) (f : β₁ × β₂ → E) (x : β₁) :
    Lp E r ν₂ := by
  classical
  exact if h : MemLp (fun y ↦ f (x, y)) r ν₂ then h.toLp (fun y ↦ f (x, y)) else 0
omit [MeasurableSpace β₁] in
private theorem sliceLp_eq_toLp {r : ℝ≥0∞} {ν₂ : Measure β₂} {f : β₁ × β₂ → E} {x : β₁}
    (hx : MemLp (fun y ↦ f (x, y)) r ν₂) :
    sliceLp r ν₂ f x = hx.toLp (fun y ↦ f (x, y)) := by dsimp only [sliceLp]; split_ifs; rfl
private theorem sliceLp_ae_eq {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SFinite ν₂]
    {q r : ℝ≥0∞} (hq0 : q ≠ 0) (hr0 : r ≠ 0) {f : β₁ × β₂ → E} (hf : MemProdLp f q r ν₁ ν₂) :
    ∀ᵐ x ∂ν₁, ∃ hx : MemLp (fun y ↦ f (x, y)) r ν₂,
      sliceLp r ν₂ f x = hx.toLp (fun y ↦ f (x, y)) :=
  (hf.ae_memLp_prod_right hq0 hr0).mono fun _ hx ↦ ⟨hx, sliceLp_eq_toLp hx⟩
private theorem sliceLp_stronglyMeasurable_of_isProductSimpleFunc {ν₁ : Measure β₁}
    {ν₂ : Measure β₂} {r : ℝ≥0∞} [Fact (1 ≤ r)] {g : β₁ × β₂ → E}
    (hg : IsProductSimpleFunc ν₁ ν₂ g) : StronglyMeasurable (sliceLp r ν₂ g) := by
  obtain ⟨m, n, A, B, c, hAm, _, hAdisj, hBm, hBfin, _, hg_eq⟩ :=
    (isProductSimpleFunc_def ν₁ ν₂ g).1 hg
  rw [show sliceLp r ν₂ g = fun x ↦
      ∑ i, (A i).indicator (fun _ ↦ ∑ j, indicatorConstLp r (hBm j) (hBfin j).ne (c i j)) x from
    funext fun x ↦ by
      by_cases hx : ∃ i, x ∈ A i
      · obtain ⟨i₀, hxi₀⟩ := hx
        have hsec : (fun y ↦ g (x, y)) = fun y ↦ ∑ j, (B j).indicator (fun _ ↦ c i₀ j) y := by
          ext y; rw [hg_eq (x, y), Finset.sum_eq_single i₀ (fun i _ hi ↦ Finset.sum_eq_zero
            fun j _ ↦ Set.indicator_of_notMem (fun h ↦ Disjoint.notMem_of_mem_left
              (hAdisj hi.symm) hxi₀ (Set.mem_prod.1 h).1) _) (by simp)]
          exact Finset.sum_congr rfl fun j _ ↦ by by_cases hy : y ∈ B j <;> simp [hxi₀, hy]
        have hmem : MemLp (fun y ↦ g (x, y)) r ν₂ := by
          rw [hsec]; exact memLp_finsetSum Finset.univ fun j _ ↦
            memLp_indicator_const r (hBm j).nullMeasurableSet (c i₀ j) (Or.inr (hBfin j).ne)
        rw [sliceLp_eq_toLp hmem, Finset.sum_eq_single i₀ (fun i _ hi ↦ Set.indicator_of_notMem
            (Disjoint.notMem_of_mem_left (hAdisj hi.symm) hxi₀) _) (by simp),
          Set.indicator_of_mem hxi₀]
        apply Lp.ext
        filter_upwards [hmem.coeFn_toLp, Lp.coeFn_fun_finsetSum Finset.univ
          fun j ↦ indicatorConstLp r (hBm j) (hBfin j).ne (c i₀ j),
          ae_all_iff.2 fun j ↦ indicatorConstLp_coeFn (p := r) (hs := hBm j)
            (hμs := (hBfin j).ne) (c := c i₀ j)] with y hy1 hy2 hy3
        rw [hy1, congrFun hsec y, hy2]; exact Finset.sum_congr rfl fun j _ ↦ (hy3 j).symm
      · push Not at hx
        have h0 : (fun y ↦ g (x, y)) = 0 := by
          ext y; rw [hg_eq (x, y)]; exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero
            fun j _ ↦ Set.indicator_of_notMem (fun h ↦ hx i (Set.mem_prod.1 h).1) _
        have hmem : MemLp (fun y ↦ g (x, y)) r ν₂ := by rw [h0]; exact MemLp.zero
        rw [sliceLp_eq_toLp hmem, Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hx i) _]
        apply Lp.ext; filter_upwards [hmem.coeFn_toLp, Lp.coeFn_zero E r ν₂] with y hy1 hy2
        rw [hy1, congrFun h0 y, hy2]]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    stronglyMeasurable_const.indicator (hAm i)

private theorem memLp_sliceLp {ν₁ : Measure β₁} {ν₂ : Measure β₂}
    [SigmaFinite ν₁] [SigmaFinite ν₂] {q r : ℝ≥0∞} [hq : Fact (1 ≤ q)] [hr : Fact (1 ≤ r)]
    (hq_top : q ≠ ∞) (hr_top : r ≠ ∞) (f : MixedLp E q r ν₁ ν₂) :
    MemLp (sliceLp r ν₂ (⇑f)) q ν₁ ∧
      eLpNorm (sliceLp r ν₂ (⇑f)) q ν₁ = eProdLpNorm f q r ν₁ ν₂ := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq.out).ne'
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr.out).ne'
  have hsm : AEStronglyMeasurable (sliceLp r ν₂ (⇑f)) ν₁ := by
    choose g hgps hg_lt using fun n : ℕ ↦ (MixedLp.memProdLp f)
      |>.exists_isProductSimpleFunc_eProdLpNorm_sub_lt hq.out hq_top hr.out hr_top
      (ε := (1 / 2 : ℝ≥0∞) ^ n) (pow_ne_zero n (by norm_num))
    let d : ℕ → β₁ → ℝ := fun n x ↦ (eLpNorm (fun y ↦ f (x, y) - g n (x, y)) r ν₂).toReal
    obtain ⟨ns, _, hns⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (f := d) (g := 0) hq0 (by
      simpa using tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (1 / 2 : ℝ≥0∞) < 1))
        (fun _ ↦ zero_le) fun n ↦ (eLpNorm_mono_eNorm
          ((((MixedLp.aestronglyMeasurable f).sub ((hgps n).aestronglyMeasurable
            (ν₁.prod ν₂))).eLpNorm_prod_right).aemeasurable.ennreal_toReal.aestronglyMeasurable)
          fun x ↦ by rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg]
                     exact ENNReal.ofReal_toReal_le).trans (hg_lt n).le)).exists_seq_tendsto_ae
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦
      (sliceLp_stronglyMeasurable_of_isProductSimpleFunc (hgps (ns k))).aestronglyMeasurable) ?_
    filter_upwards [hns, sliceLp_ae_eq hq0 hr0 (MixedLp.memProdLp f)] with x hdx ⟨hfx, hfx_eq⟩
    rw [tendsto_iff_dist_tendsto_zero]; refine hdx.congr fun k ↦ ?_
    have hgk_mem : MemLp (fun y ↦ g (ns k) (x, y)) r ν₂ := by
      obtain ⟨m, n, A, B, c, _, _, _, hBm, hBfin, _, hg_eq⟩ :=
        (isProductSimpleFunc_def ν₁ ν₂ _).1 (hgps (ns k))
      rw [show (fun y ↦ g (ns k) (x, y)) = fun y ↦ ∑ i, ∑ j,
          (A i ×ˢ B j).indicator (fun _ ↦ c i j) (x, y) by ext y; exact hg_eq (x, y)]
      exact memLp_finsetSum Finset.univ fun i _ ↦ memLp_finsetSum Finset.univ fun j _ ↦ by
        by_cases hx : x ∈ A i
        · exact (memLp_indicator_const r (hBm j).nullMeasurableSet (c i j)
            (Or.inr (hBfin j).ne)).ae_eq (Eventually.of_forall fun y ↦ by
              by_cases hy : y ∈ B j <;> simp [hx, hy])
        · simp [hx]
    rw [dist_comm, hfx_eq, sliceLp_eq_toLp hgk_mem, Lp.dist_def,
      eLpNorm_congr_ae (hfx.coeFn_toLp.sub hgk_mem.coeFn_toLp)]; rfl
  have heq : eLpNorm (sliceLp r ν₂ (⇑f)) q ν₁ = eProdLpNorm f q r ν₁ ν₂ := by
    rw [← eLpNorm_eNorm _ hsm, eLpNorm_congr_ae (by
      filter_upwards [sliceLp_ae_eq hq0 hr0 (MixedLp.memProdLp f)] with x ⟨hx, hseq⟩
      rw [hseq, Lp.eNorm_toLp] :
      (fun x ↦ ‖sliceLp r ν₂ (⇑f) x‖ₑ) =ᵐ[ν₁] fun x ↦ eLpNorm (fun y ↦ f (x, y)) r ν₂),
      ← eProdLpNorm_def]
  exact ⟨by rw [memLp_iff_eLpNorm_of_ne_zero hq0, heq]; exact MixedLp.eProdLpNorm_lt_top f, heq⟩

private noncomputable def toLpLpₗᵢ (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 E]
    (q r : ℝ≥0∞) [hq : Fact (1 ≤ q)] [hr : Fact (1 ≤ r)] (ν₁ : Measure β₁) (ν₂ : Measure β₂)
    [SigmaFinite ν₁] [SigmaFinite ν₂] (hq_top : q ≠ ∞) (hr_top : r ≠ ∞) :
    MixedLp E q r ν₁ ν₂ →ₗᵢ[𝕜] Lp (Lp E r ν₂) q ν₁ where
  toFun f := (memLp_sliceLp hq_top hr_top f).1.toLp (sliceLp r ν₂ (⇑f))
  map_add' f g := Lp.ext (by
    filter_upwards [(memLp_sliceLp hq_top hr_top (f + g)).1.coeFn_toLp, Lp.coeFn_add
      ((memLp_sliceLp hq_top hr_top f).1.toLp _) ((memLp_sliceLp hq_top hr_top g).1.toLp _),
      (memLp_sliceLp hq_top hr_top f).1.coeFn_toLp, (memLp_sliceLp hq_top hr_top g).1.coeFn_toLp,
      sliceLp_ae_eq (zero_lt_one.trans_le hq.out).ne' (zero_lt_one.trans_le hr.out).ne'
        (MixedLp.memProdLp (f + g)),
      sliceLp_ae_eq (zero_lt_one.trans_le hq.out).ne' (zero_lt_one.trans_le hr.out).ne'
        (MixedLp.memProdLp f),
      sliceLp_ae_eq (zero_lt_one.trans_le hq.out).ne' (zero_lt_one.trans_le hr.out).ne'
        (MixedLp.memProdLp g),
      Measure.ae_ae_of_ae_prod (show ∀ᵐ z ∂ν₁.prod ν₂, ⇑(f + g) z = (⇑f + ⇑g) z from
        MixedLp.coeFn_add f g)] with x h1 h2 h3 h4 ⟨hfgx, hfg_eq⟩ ⟨hfx, hf_eq⟩ ⟨hgx, hg_eq⟩ hadd
    rw [h1, h2, Pi.add_apply, h3, h4, hfg_eq, hf_eq, hg_eq]; apply Lp.ext
    filter_upwards [hfgx.coeFn_toLp, hadd, Lp.coeFn_add (hfx.toLp _) (hgx.toLp _),
      hfx.coeFn_toLp, hgx.coeFn_toLp] with y hy1 hy2 hy3 hy4 hy5
    rw [hy1, hy2, hy3, Pi.add_apply, Pi.add_apply, hy4, hy5])
  map_smul' c f := Lp.ext (by
    filter_upwards [(memLp_sliceLp hq_top hr_top (c • f)).1.coeFn_toLp,
      Lp.coeFn_smul c ((memLp_sliceLp hq_top hr_top f).1.toLp _),
      (memLp_sliceLp hq_top hr_top f).1.coeFn_toLp,
      sliceLp_ae_eq (zero_lt_one.trans_le hq.out).ne' (zero_lt_one.trans_le hr.out).ne'
        (MixedLp.memProdLp (c • f)),
      sliceLp_ae_eq (zero_lt_one.trans_le hq.out).ne' (zero_lt_one.trans_le hr.out).ne'
        (MixedLp.memProdLp f),
      Measure.ae_ae_of_ae_prod (show ∀ᵐ z ∂ν₁.prod ν₂, ⇑(c • f) z = (c • ⇑f) z from
        MixedLp.coeFn_smul c f)] with x h1 h2 h3 ⟨hcfx, hcf_eq⟩ ⟨hfx, hf_eq⟩ hsmul
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, hcf_eq, hf_eq]; apply Lp.ext
    filter_upwards [hcfx.coeFn_toLp, hsmul, Lp.coeFn_smul c (hfx.toLp _), hfx.coeFn_toLp]
      with y hy1 hy2 hy3 hy4
    rw [hy1, hy2, hy3, Pi.smul_apply, Pi.smul_apply, hy4])
  norm_map' f := by
    change ‖(memLp_sliceLp hq_top hr_top f).1.toLp (sliceLp r ν₂ (⇑f))‖ = ‖f‖
    rw [Lp.norm_toLp, (memLp_sliceLp hq_top hr_top f).2, MixedLp.norm_def]

private theorem toLpLpₗᵢ_surjective (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 E]
    [CompleteSpace E] (q r : ℝ≥0∞) [hq : Fact (1 ≤ q)] [hr : Fact (1 ≤ r)]
    (ν₁ : Measure β₁) (ν₂ : Measure β₂) [SigmaFinite ν₁] [SigmaFinite ν₂]
    (hq_top : q ≠ ∞) (hr_top : r ≠ ∞) :
    Function.Surjective (toLpLpₗᵢ 𝕜 (E := E) q r ν₁ ν₂ hq_top hr_top) := by
  let L := toLpLpₗᵢ 𝕜 (E := E) q r ν₁ ν₂ hq_top hr_top
  have hclosed : IsClosed (Set.range L) := L.isometry.isClosedEmbedding.isClosed_range
  intro F; refine Lp.induction (p := q) (E := Lp E r ν₂) (μ := ν₁) hq_top
    (fun F ↦ F ∈ Set.range L) ?_ (by
      rintro F₁ F₂ _ _ _ ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩; exact ⟨f₁ + f₂, by rw [map_add, hf₁, hf₂]⟩)
    hclosed F
  intro v s hs hν₁s
  let ind : Lp E r ν₂ →L[𝕜] Lp (Lp E r ν₂) q ν₁ := LinearMap.mkContinuous
    { toFun := fun w ↦ indicatorConstLp q hs hν₁s.ne w
      map_add' := fun _ _ ↦ indicatorConstLp_add.symm
      map_smul' := fun c w ↦ by
        apply Lp.ext
        filter_upwards [indicatorConstLp_coeFn (p := q) (hs := hs) (hμs := hν₁s.ne) (c := c • w),
          Lp.coeFn_smul c (indicatorConstLp q hs hν₁s.ne w),
          indicatorConstLp_coeFn (p := q) (hs := hs) (hμs := hν₁s.ne) (c := w)]
          with x h1 h2 h3
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]; by_cases hx : x ∈ s <;> simp [hx] }
    (ν₁.real s ^ (1 / q.toReal)) (fun w ↦ by
      change ‖indicatorConstLp q hs hν₁s.ne w‖ ≤ _
      simpa only [mul_comm] using norm_indicatorConstLp_le (p := q) (c := w))
  refine Lp.induction (p := r) (E := E) (μ := ν₂) hr_top
    (fun w ↦ indicatorConstLp q hs hν₁s.ne w ∈ Set.range L) ?_ (by
      rintro u w _ _ _ ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩
      refine ⟨f₁ + f₂, ?_⟩; rw [map_add, hf₁, hf₂, indicatorConstLp_add])
    (hclosed.preimage ind.continuous) v
  intro c t ht hν₂t; simp only [Lp.simpleFunc.coe_indicatorConst]
  let g : β₁ × β₂ → E := (s ×ˢ t).indicator fun _ ↦ c
  have hg_mem := (isProductSimpleFunc_indicator_prod hs hν₁s ht hν₂t c).memProdLp q r
  refine ⟨hg_mem.toMixedLp g, Lp.ext ?_⟩
  filter_upwards [(memLp_sliceLp hq_top hr_top (hg_mem.toMixedLp g)).1.coeFn_toLp,
    sliceLp_ae_eq (zero_lt_one.trans_le hq.out).ne' (zero_lt_one.trans_le hr.out).ne'
      (MixedLp.memProdLp (hg_mem.toMixedLp g)),
    indicatorConstLp_coeFn (p := q) (hs := hs) (hμs := hν₁s.ne)
      (c := indicatorConstLp r ht hν₂t.ne c),
    Measure.ae_ae_of_ae_prod (show ∀ᵐ z ∂ν₁.prod ν₂, ⇑(hg_mem.toMixedLp g) z = g z from
      hg_mem.coeFn_toMixedLp)] with x h1 ⟨hfx, hfx_eq⟩ h3 hgx
  change (L (hg_mem.toMixedLp g)) x = _
  dsimp only [L, toLpLpₗᵢ, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [h1, hfx_eq, h3]; apply Lp.ext; by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx]
    filter_upwards [hfx.coeFn_toLp, hgx, indicatorConstLp_coeFn (p := r) (hs := ht)
      (hμs := hν₂t.ne) (c := c)] with y hy1 hy2 hy3
    rw [hy1, hy2, hy3]; by_cases hy : y ∈ t <;> simp [g, hx, hy]
  · rw [Set.indicator_of_notMem hx]
    filter_upwards [hfx.coeFn_toLp, hgx, Lp.coeFn_zero E r ν₂] with y hy1 hy2 hy3
    rw [hy1, hy2, hy3]; simp [g, hx]

namespace MixedLp

/-- **Isometric iterated `Lp (Lp)` equivalence**: for `1 ≤ q < ∞` and `1 ≤ r < ∞` on `σ`-finite
measure spaces, `MixedLp E q r ν₁ ν₂ ≃ₗᵢ[𝕜] Lp (Lp E r ν₂) q ν₁`. -/
noncomputable def toLpLp (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 E] [CompleteSpace E]
    (q r : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ r)] (ν₁ : Measure β₁) (ν₂ : Measure β₂)
    [SigmaFinite ν₁] [SigmaFinite ν₂] (hq_top : q ≠ ∞) (hr_top : r ≠ ∞) :
    MixedLp E q r ν₁ ν₂ ≃ₗᵢ[𝕜] Lp (Lp E r ν₂) q ν₁ :=
  LinearIsometryEquiv.ofSurjective (toLpLpₗᵢ 𝕜 q r ν₁ ν₂ hq_top hr_top)
    (toLpLpₗᵢ_surjective 𝕜 q r ν₁ ν₂ hq_top hr_top)

/-- Almost-everywhere slice evaluation of `MixedLp.toLpLp`. -/
theorem ae_coeFn_toLpLp {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] [CompleteSpace E]
    {q r : ℝ≥0∞} [hq : Fact (1 ≤ q)] [hr : Fact (1 ≤ r)] {ν₁ : Measure β₁} {ν₂ : Measure β₂}
    [SigmaFinite ν₁] [SigmaFinite ν₂] (hq_top : q ≠ ∞) (hr_top : r ≠ ∞)
    (f : MixedLp E q r ν₁ ν₂) :
    ∀ᵐ x ∂ν₁, ⇑((toLpLp 𝕜 q r ν₁ ν₂ hq_top hr_top f) x) =ᵐ[ν₂] fun y ↦ f (x, y) := by
  filter_upwards [(memLp_sliceLp hq_top hr_top f).1.coeFn_toLp,
    sliceLp_ae_eq (zero_lt_one.trans_le hq.out).ne' (zero_lt_one.trans_le hr.out).ne'
      (MixedLp.memProdLp f)] with x h1 ⟨hfx, hfx_eq⟩
  rw [show (toLpLp 𝕜 q r ν₁ ν₂ hq_top hr_top f) x = hfx.toLp (fun y ↦ f (x, y)) from by
    rw [toLpLp, LinearIsometryEquiv.coe_ofSurjective]
    change (memLp_sliceLp hq_top hr_top f).1.toLp (sliceLp r ν₂ (⇑f)) x = _
    rw [h1, hfx_eq]]
  exact hfx.coeFn_toLp

/-- **Reflexivity of `MixedLp`** for `1 < q < ∞` and `1 < r < ∞` when `E` is complete and
uniformly convex (in particular for `E = 𝕜` with `[RCLike 𝕜]`). -/
theorem surjective_inclusionInDoubleDual {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    [CompleteSpace E] [UniformConvexSpace E] {q r : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SigmaFinite ν₁] [SigmaFinite ν₂]
    (hq : 1 < q) (hq_top : q ≠ ∞) (hr : 1 < r) (hr_top : r ≠ ∞) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 (MixedLp E q r ν₁ ν₂)) := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have := MeasureTheory.Lp.uniformConvexSpace (E := E) (μ := ν₂) hr hr_top
  exact (toLpLp 𝕜 q r ν₁ ν₂ hq_top hr_top).toContinuousLinearEquiv
    |>.surjective_inclusionInDoubleDual_iff.2
      (MeasureTheory.Lp.surjective_inclusionInDoubleDual (𝕜 := 𝕜) (E := Lp E r ν₂) hq hq_top)

end MixedLp

end DensityAndIteratedLp

/-! ### 4. Dual Representation of `MixedLp` -/

section DualRepresentation

variable {β₁ β₂ : Type*} [MeasurableSpace β₁] [MeasurableSpace β₂]

/-- Lifting mixed-norm Bochner integral duality (`eProdLpNorm_eq_iSup_enorm_integral_mul`)
from `ℂ` to an arbitrary `[RCLike 𝕜]` scalar field (`ℝ` or `ℂ`). -/
theorem eProdLpNorm_eq_iSup_enorm_integral_mul_rclike {𝕜 : Type*} [RCLike 𝕜]
    {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SigmaFinite ν₁] [SigmaFinite ν₂]
    {q q' r r' : ℝ≥0∞} [hq : q.HolderConjugate q'] [hr : r.HolderConjugate r']
    {f : β₁ × β₂ → 𝕜} (hf : AEStronglyMeasurable f (ν₁.prod ν₂))
    (hfin : eProdLpNorm f q r ν₁ ν₂ ≠ ∞) :
    eProdLpNorm f q r ν₁ ν₂ =
      ⨆ (g : β₁ × β₂ → 𝕜) (_ : IsProductSimpleFunc ν₁ ν₂ g)
        (_ : eProdLpNorm g q' r' ν₁ ν₂ ≤ 1), ‖∫ z, f z * g z ∂(ν₁.prod ν₂)‖ₑ := by
  refine le_antisymm ?_ (iSup_le fun g ↦ iSup_le fun _ ↦ iSup_le fun hgn ↦
    (enorm_integral_mul_le_eProdLpNorm f g).trans (mul_le_of_le_one_right' hgn))
  let toC : 𝕜 →L[ℝ] ℂ := RCLike.map 𝕜 ℂ
  have htoC_mul : ∀ x y : 𝕜, toC (x * y) = toC x * toC y := fun x y ↦ by
    apply Complex.ext <;> simp [toC, RCLike.mul_re, RCLike.mul_im]
  have htoC_norm : ∀ x : 𝕜, ‖toC x‖ = ‖x‖ := fun x ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
      RCLike.norm_sq_eq_def]; simp [toC]
  have hfC := toC.continuous.comp_aestronglyMeasurable hf
  have heqC : eProdLpNorm (fun z ↦ toC (f z)) q r ν₁ ν₂ = eProdLpNorm f q r ν₁ ν₂ := by
    rw [← eProdLpNorm_enorm hfC, ← eProdLpNorm_enorm hf]; simp_rw [← ofReal_norm, htoC_norm]
  rw [← heqC, eProdLpNorm_eq_iSup_enorm_integral_mul (q' := q') (r' := r') hfC (heqC ▸ hfin)]
  refine iSup_le fun g ↦ iSup_le fun hgps ↦ iSup_le fun hgn ↦ ?_
  have hint_prod : ∀ h : β₁ × β₂ → 𝕜, IsProductSimpleFunc ν₁ ν₂ h →
      Integrable (fun z ↦ f z * h z) (ν₁.prod ν₂) := fun h hhps ↦
    ⟨hf.mul (hhps.aestronglyMeasurable _), by
      rw [hasFiniteIntegral_iff_eNorm]; simp_rw [eNorm_mul]
      exact (lintegral_enorm_mul_le_eProdLpNorm f h).trans_lt
        (ENNReal.mul_lt_top hfin.lt_top (hhps.memProdLp q' r').eProdLpNorm_lt_top)⟩
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
  · let z₀ : ℂ := ∫ z, toC (f z) * g z ∂(ν₁.prod ν₂)
    let ω : ℂ := if z₀ = 0 then 0 else starRingEnd ℂ z₀ / (‖z₀‖ : ℂ)
    have hω_le : ‖ω‖ ≤ 1 := by
      dsimp only [ω]; split_ifs with hz
      · simp
      · rw [norm_div, Complex.norm_conj, norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.2 hz)]
    have hω_mul : (ω * z₀).re = ‖z₀‖ := by
      dsimp only [ω]; split_ifs with hz
      · simp [hz]
      · rw [div_mul_eq_mul_div, Complex.conj_mul', ← Complex.ofReal_pow, sq, Complex.ofReal_mul,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)),
          Complex.ofReal_re]
    let g_𝕜 : β₁ × β₂ → 𝕜 := fun z ↦ ((ω * g z).re : 𝕜)
    have hg_ps := hgps.comp_of_map_zero (ψ := fun w : ℂ ↦ ((ω * w).re : 𝕜)) (by simp)
    have hg_norm : eProdLpNorm g_𝕜 q' r' ν₁ ν₂ ≤ 1 :=
      (eProdLpNorm_mono_enorm (hg_ps.aestronglyMeasurable _) fun z ↦ by
        rw [eNorm_le_iff_norm_le]
        calc ‖g_𝕜 z‖ = |(ω * g z).re| := by simp only [g_𝕜, RCLike.norm_ofReal]
          _ ≤ ‖ω * g z‖ := Complex.abs_re_le_norm _
          _ ≤ 1 * ‖g z‖ := (norm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right hω_le (norm_nonneg _))
          _ = ‖g z‖ := one_mul _).trans hgn
    have hint_C : Integrable (fun z ↦ toC (f z) * g z) (ν₁.prod ν₂) :=
      ⟨hfC.mul (hgps.aestronglyMeasurable _), by
        rw [hasFiniteIntegral_iff_eNorm]; simp_rw [eNorm_mul]
        exact (lintegral_enorm_mul_le_eProdLpNorm (fun z ↦ toC (f z)) g).trans_lt
          (ENNReal.mul_lt_top (heqC ▸ hfin).lt_top (hgps.memProdLp q' r').eProdLpNorm_lt_top)⟩
    have h_int_eq : (ω * z₀).re = RCLike.re (∫ z, f z * g_𝕜 z ∂(ν₁.prod ν₂)) := by
      have h_re2 : RCLike.re (∫ z, f z * g_𝕜 z ∂(ν₁.prod ν₂)) =
          ∫ z, RCLike.re (f z * g_𝕜 z) ∂(ν₁.prod ν₂) :=
        (RCLike.reCLM.integral_comp_comm (hint_prod g_𝕜 hg_ps)).symm
      rw [show (ω * z₀).re = (∫ z, ω * (toC (f z) * g z) ∂(ν₁.prod ν₂)).re from
          congrArg Complex.re (by simpa [z₀] using (integral_const_mul ω _).symm),
        show (∫ z, ω * (toC (f z) * g z) ∂(ν₁.prod ν₂)).re =
          ∫ z, (ω * (toC (f z) * g z)).re ∂(ν₁.prod ν₂) from
          by simpa using (Complex.reCLM.integral_comp_comm (hint_C.const_mul ω)).symm, h_re2]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      have htoC_re : toC (f z) = (RCLike.re (f z) : ℂ) := by simp [toC, RCLike.im_eq_zero hI _]
      dsimp only; rw [htoC_re, mul_left_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      dsimp only [g_𝕜]; rw [RCLike.re_mul_ofReal]
    refine le_trans ?_ (le_iSup_of_le g_𝕜 (le_iSup_of_le hg_ps (le_iSup_of_le hg_norm le_rfl)))
    rw [← ofReal_norm, ← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
    rw [← hω_mul, h_int_eq]; exact (le_abs_self _).trans (RCLike.norm_re_le_norm _)
  · let fromC : ℂ →L[ℝ] 𝕜 := RCLike.map ℂ 𝕜
    have h_inv : ∀ w : ℂ, toC (fromC w) = w := fun w ↦ by
      apply Complex.ext <;> simp [toC, fromC, hI]
    let g_𝕜 : β₁ × β₂ → 𝕜 := fun z ↦ fromC (g z)
    have hg_ps := hgps.comp_of_map_zero (map_zero fromC)
    have hg_norm : eProdLpNorm g_𝕜 q' r' ν₁ ν₂ ≤ 1 :=
      (eProdLpNorm_mono_enorm (hg_ps.aestronglyMeasurable _) fun z ↦ by
        rw [← ofReal_norm, ← ofReal_norm, ← htoC_norm (fromC (g z)), h_inv]).trans hgn
    have h_comp : toC (∫ z, f z * g_𝕜 z ∂(ν₁.prod ν₂)) = ∫ z, toC (f z) * g z ∂(ν₁.prod ν₂) := by
      rw [← toC.integral_comp_comm (hint_prod g_𝕜 hg_ps)]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by dsimp only; rw [htoC_mul, h_inv])
    refine le_trans ?_ (le_iSup_of_le g_𝕜 (le_iSup_of_le hg_ps (le_iSup_of_le hg_norm le_rfl)))
    rw [← ofReal_norm, ← ofReal_norm, ← h_comp, htoC_norm]

namespace MixedLp
section toDual

/-- The pointwise product of `g : MixedLp 𝕜 q' r' ν₁ ν₂` and `f : MixedLp 𝕜 q r ν₁ ν₂` is
Bochner integrable on `ν₁.prod ν₂`. -/
theorem integrable_mul {𝕜 : Type*} [RCLike 𝕜] {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SFinite ν₂]
    {q q' r r' : ℝ≥0∞} [q.HolderConjugate q'] [r.HolderConjugate r']
    (g : MixedLp 𝕜 q' r' ν₁ ν₂) (f : MixedLp 𝕜 q r ν₁ ν₂) :
    Integrable (fun z ↦ g z * f z) (ν₁.prod ν₂) :=
  ⟨(MixedLp.aestronglyMeasurable g).mul (MixedLp.aestronglyMeasurable f), by
    rw [hasFiniteIntegral_iff_eNorm]; simp_rw [eNorm_mul]
    exact (lintegral_enorm_mul_le_eProdLpNorm (q := q') (q' := q) (r := r') (r' := r) ⇑g
      ⇑f).trans_lt (ENNReal.mul_lt_top (eProdLpNorm_lt_top g) (eProdLpNorm_lt_top f))⟩

/-- On `σ`-finite measure spaces, for Hölder conjugate pairs `(q, q')` and `(r, r')`, the
integral pairing `g ↦ (f ↦ ∫ z, g z * f z ∂(ν₁.prod ν₂))` is a linear isometry from
`MixedLp 𝕜 q' r' ν₁ ν₂` into `StrongDual 𝕜 (MixedLp 𝕜 q r ν₁ ν₂)`. -/
noncomputable def toDual (𝕜 : Type*) [RCLike 𝕜] (q q' r r' : ℝ≥0∞) (ν₁ : Measure β₁)
    (ν₂ : Measure β₂) [SigmaFinite ν₁] [SigmaFinite ν₂] [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    [q.HolderConjugate q'] [Fact (1 ≤ r)] [Fact (1 ≤ r')] [r.HolderConjugate r'] :
    MixedLp 𝕜 q' r' ν₁ ν₂ →ₗᵢ[𝕜] StrongDual 𝕜 (MixedLp 𝕜 q r ν₁ ν₂) :=
  let pair (g : MixedLp 𝕜 q' r' ν₁ ν₂) : StrongDual 𝕜 (MixedLp 𝕜 q r ν₁ ν₂) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ∫ z, g z * f z ∂(ν₁.prod ν₂)
        map_add' := fun f₁ f₂ ↦ (integral_add (integrable_mul g f₁) (integrable_mul g f₂)).symm ▸
          integral_congr_ae ((coeFn_add f₁ f₂).mono fun z hz ↦ by
            dsimp only; rw [hz, Pi.add_apply, mul_add])
        map_smul' := fun c f ↦ by
          rw [RingHom.id_apply, ← integral_smul]
          exact integral_congr_ae ((coeFn_smul c f).mono fun z hz ↦ by
            dsimp only; rw [hz, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]) }
      ‖g‖ (fun f ↦ by
        change ‖∫ z, g z * f z ∂(ν₁.prod ν₂)‖ ≤ ‖g‖ * ‖f‖
        have hle : ‖∫ z, g z * f z ∂(ν₁.prod ν₂)‖ₑ ≤ ‖g‖ₑ * ‖f‖ₑ := by
          rw [enorm_def, enorm_def]
          exact enorm_integral_mul_le_eProdLpNorm (q := q') (q' := q) (r := r') (r' := r) ⇑g ⇑f
        simpa only [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
          ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using hle)
  { toFun := pair
    map_add' := fun g₁ g₂ ↦ by
      ext f; change pair (g₁ + g₂) f = pair g₁ f + pair g₂ f
      dsimp only [pair, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      exact (integral_add (integrable_mul g₁ f) (integrable_mul g₂ f)).symm ▸ integral_congr_ae
        ((coeFn_add g₁ g₂).mono fun z hz ↦ by dsimp only; rw [hz, Pi.add_apply, add_mul])
    map_smul' := fun c g ↦ by
      ext f; change pair (c • g) f = c • pair g f
      dsimp only [pair, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← integral_smul]; exact integral_congr_ae ((coeFn_smul c g).mono fun z hz ↦ by
        dsimp only; rw [hz, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc])
    norm_map' := fun g ↦ by
      rw [← toReal_eNorm, ← toReal_eNorm]; congr 1
      refine le_antisymm ((pair g).opENorm_le_bound fun f ↦ ?_) ?_
      · change ‖∫ z, g z * f z ∂(ν₁.prod ν₂)‖ₑ ≤ ‖g‖ₑ * ‖f‖ₑ; rw [enorm_def, enorm_def]
        exact enorm_integral_mul_le_eProdLpNorm (q := q') (q' := q) (r := r') (r' := r) ⇑g ⇑f
      · rw [enorm_def, eProdLpNorm_eq_iSup_enorm_integral_mul_rclike (q' := q) (r' := r)
          (MixedLp.aestronglyMeasurable g) (eProdLpNorm_ne_top g)]
        refine iSup_le fun h ↦ iSup_le fun hhps ↦ iSup_le fun hhn ↦ ?_
        have hhmem := hhps.memProdLp q r; let f := hhmem.toMixedLp h
        calc ‖∫ z, g z * h z ∂(ν₁.prod ν₂)‖ₑ = ‖pair g f‖ₑ := by
              congr 1; exact integral_congr_ae (hhmem.coeFn_toMixedLp.mono fun z hz ↦ by
                dsimp only; rw [hz])
          _ ≤ ‖pair g‖ₑ * ‖f‖ₑ := (pair g).le_opENorm f
          _ ≤ ‖pair g‖ₑ := mul_le_of_le_one_right' (by simpa [f] using hhn) }

@[simp] theorem toDual_apply {𝕜 : Type*} [RCLike 𝕜] {q q' r r' : ℝ≥0∞} {ν₁ : Measure β₁}
    {ν₂ : Measure β₂} [SigmaFinite ν₁] [SigmaFinite ν₂] [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    [q.HolderConjugate q'] [Fact (1 ≤ r)] [Fact (1 ≤ r')] [r.HolderConjugate r']
    (g : MixedLp 𝕜 q' r' ν₁ ν₂) (f : MixedLp 𝕜 q r ν₁ ν₂) :
    toDual 𝕜 q q' r r' ν₁ ν₂ g f = ∫ z, g z * f z ∂(ν₁.prod ν₂) := by
  rw [toDual, LinearIsometry.coe_mk]; rfl
/-- **Riesz representation surjectivity for mixed-norm spaces**: for `1 < q < ∞` and `1 < r < ∞`
on `σ`-finite measure spaces, every continuous linear functional on `MixedLp 𝕜 q r ν₁ ν₂` is
represented by integration against an element of `MixedLp 𝕜 q' r' ν₁ ν₂`. -/
theorem toDual_surjective {𝕜 : Type*} [RCLike 𝕜] {q q' r r' : ℝ≥0∞} {ν₁ : Measure β₁}
    {ν₂ : Measure β₂} [SigmaFinite ν₁] [SigmaFinite ν₂] [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    [q.HolderConjugate q'] [Fact (1 ≤ r)] [Fact (1 ≤ r')] [r.HolderConjugate r']
    (hq : 1 < q) (hq_top : q ≠ ∞) (hr : 1 < r) (hr_top : r ≠ ∞) :
    Function.Surjective (toDual 𝕜 q q' r r' ν₁ ν₂) := by
  let S := (toDual 𝕜 q q' r r' ν₁ ν₂).toLinearMap.range
  have hS : IsClosed (S : Set (StrongDual 𝕜 (MixedLp 𝕜 q r ν₁ ν₂))) :=
    (toDual 𝕜 q q' r r' ν₁ ν₂).isometry.isClosedEmbedding.isClosed_range
  intro Λ; suffices Λ ∈ S.topologicalClosure by rwa [hS.submodule_topologicalClosure_eq] at this
  refine (S.mem_topologicalClosure_iff_forall_dual_eq_zero Λ).2 fun Ψ hΨ ↦ ?_
  obtain ⟨f, rfl⟩ := surjective_inclusionInDoubleDual (𝕜 := 𝕜) (E := 𝕜) hq hq_top hr hr_top Ψ
  have hf : f = 0 := (toDual 𝕜 q' q r' r ν₁ ν₂).injective (by
    ext g; have hzero := hΨ (toDual 𝕜 q q' r r' ν₁ ν₂ g)
      (LinearMap.mem_range_self (toDual 𝕜 q q' r r' ν₁ ν₂).toLinearMap g)
    rw [NormedSpace.dual_def, toDual_apply] at hzero
    rw [map_zero, zero_apply, toDual_apply]; simpa only [mul_comm] using hzero)
  simp [hf]
/-- Isometric linear equivalence `MixedLp 𝕜 q' r' ν₁ ν₂ ≃ₗᵢ[𝕜] StrongDual 𝕜 (MixedLp 𝕜 q r ν₁ ν₂)`
identifying the dual of `L^q(ν₁; L^r(ν₂))` with `L^{q'}(ν₁; L^{r'}(ν₂))` for `1 < q, r < ∞`. -/
noncomputable def dualEquiv (𝕜 : Type*) [RCLike 𝕜] (q q' r r' : ℝ≥0∞) (ν₁ : Measure β₁)
    (ν₂ : Measure β₂) [SigmaFinite ν₁] [SigmaFinite ν₂] [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    [q.HolderConjugate q'] [Fact (1 ≤ r)] [Fact (1 ≤ r')] [r.HolderConjugate r']
    (hq : 1 < q) (hq_top : q ≠ ∞) (hr : 1 < r) (hr_top : r ≠ ∞) :
    MixedLp 𝕜 q' r' ν₁ ν₂ ≃ₗᵢ[𝕜] StrongDual 𝕜 (MixedLp 𝕜 q r ν₁ ν₂) :=
  LinearIsometryEquiv.ofSurjective (toDual 𝕜 q q' r r' ν₁ ν₂)
    (toDual_surjective hq hq_top hr hr_top)
/-- Evaluation of the mixed-norm dual representation equivalence. -/
@[simp] theorem dualEquiv_apply {𝕜 : Type*} [RCLike 𝕜] {q q' r r' : ℝ≥0∞} {ν₁ : Measure β₁}
    {ν₂ : Measure β₂} [SigmaFinite ν₁] [SigmaFinite ν₂] [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    [q.HolderConjugate q'] [Fact (1 ≤ r)] [Fact (1 ≤ r')] [r.HolderConjugate r']
    (hq : 1 < q) (hq_top : q ≠ ∞) (hr : 1 < r) (hr_top : r ≠ ∞)
    (g : MixedLp 𝕜 q' r' ν₁ ν₂) (f : MixedLp 𝕜 q r ν₁ ν₂) :
    dualEquiv 𝕜 q q' r r' ν₁ ν₂ hq hq_top hr hr_top g f = ∫ z, g z * f z ∂(ν₁.prod ν₂) :=
  toDual_apply g f

/-- The representing density `(dualEquiv ...).symm Λ` integrates to `Λ f` for every
`f : MixedLp 𝕜 q r ν₁ ν₂`. -/
@[simp] theorem integral_dualEquiv_symm_mul {𝕜 : Type*} [RCLike 𝕜] {q q' r r' : ℝ≥0∞}
    {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SigmaFinite ν₁] [SigmaFinite ν₂] [Fact (1 ≤ q)]
    [Fact (1 ≤ q')] [q.HolderConjugate q'] [Fact (1 ≤ r)] [Fact (1 ≤ r')] [r.HolderConjugate r']
    (hq : 1 < q) (hq_top : q ≠ ∞) (hr : 1 < r) (hr_top : r ≠ ∞)
    (Λ : StrongDual 𝕜 (MixedLp 𝕜 q r ν₁ ν₂)) (f : MixedLp 𝕜 q r ν₁ ν₂) :
    ∫ z, (dualEquiv 𝕜 q q' r r' ν₁ ν₂ hq hq_top hr hr_top).symm Λ z * f z ∂(ν₁.prod ν₂) = Λ f := by
  rw [← dualEquiv_apply hq hq_top hr hr_top, LinearIsometryEquiv.apply_symm_apply]

end toDual
end MixedLp
end DualRepresentation

/-! ### 5. Concrete Non-Vacuity Witnesses on `Fin 2 × Fin 2` -/

section Witnesses

private theorem memProdLp_fin2 (f : Fin 2 × Fin 2 → ℝ) (q r : ℝ≥0∞) :
    MemProdLp f q r Measure.count Measure.count :=
  ⟨Measurable.of_discrete.aestronglyMeasurable, ((isProductSimpleFunc_def
    (Measure.count : Measure (Fin 2)) Measure.count f).2 ⟨2, 2, fun i ↦ ({i} : Set (Fin 2)),
      fun j ↦ ({j} : Set (Fin 2)), fun i j ↦ f (i, j), fun _ ↦ measurableSet_singleton _,
      fun _ ↦ by simp, fun i j hij ↦ by simp [hij], fun _ ↦ measurableSet_singleton _,
      fun _ ↦ by simp, fun i j hij ↦ by simp [hij], fun ⟨i, j⟩ ↦ by
        rw [Finset.sum_eq_single i (fun i' _ hi ↦ Finset.sum_eq_zero fun j' _ ↦
          Set.indicator_of_notMem (by simp [Ne.symm hi]) _) (by simp), Finset.sum_eq_single j
          (fun j' _ hj ↦ Set.indicator_of_notMem (by simp [Ne.symm hj]) _) (by simp)]; simp⟩
    |>.memProdLp q r).eProdLpNorm_lt_top⟩

private theorem integral_toMixedLp_mul_fin2 {q₁ r₁ q₂ r₂ : ℝ≥0∞} {f₁ f₂ : Fin 2 × Fin 2 → ℝ}
    (h₁ : MemProdLp f₁ q₁ r₁ Measure.count Measure.count)
    (h₂ : MemProdLp f₂ q₂ r₂ Measure.count Measure.count) :
    ∫ z, h₁.toMixedLp f₁ z * h₂.toMixedLp f₂ z
        ∂((Measure.count : Measure (Fin 2)).prod Measure.count) =
      ∑ i : Fin 2, ∑ j : Fin 2, f₁ (i, j) * f₂ (i, j) := by
  rw [integral_congr_ae (h₁.coeFn_toMixedLp.mono fun z hz ↦ by dsimp only; rw [hz] :
      (fun z ↦ ⇑(h₁.toMixedLp f₁) z * ⇑(h₂.toMixedLp f₂) z) =ᵐ[(Measure.count :
      Measure (Fin 2)).prod Measure.count] fun z ↦ f₁ z * ⇑(h₂.toMixedLp f₂) z),
    integral_congr_ae (h₂.coeFn_toMixedLp.mono fun z hz ↦ by dsimp only; rw [hz] :
      (fun z ↦ f₁ z * ⇑(h₂.toMixedLp f₂) z) =ᵐ[(Measure.count : Measure (Fin 2)).prod
      Measure.count] fun z ↦ f₁ z * f₂ z), integral_prod _ Integrable.of_finite]
  simp [integral_fintype, Integrable.of_finite]

/-- Concrete non-vacuity witness on `(Fin 2, Measure.count) × (Fin 2, Measure.count)` for
`(q, r) = (2, 2)`: exhibits a nonzero `MixedLp` function of norm `1`, verifies exact dual
pairing via `MixedLp.dualEquiv`, and verifies norm preservation under `MixedLp.toLpLp`. -/
theorem exists_mixedLp_fin2_witness :
    ∃ f : MixedLp ℝ 2 2 (Measure.count : Measure (Fin 2)) (Measure.count : Measure (Fin 2)),
      ‖f‖ = 1 ∧ f ≠ 0 ∧ ‖MixedLp.toLpLp ℝ 2 2 (Measure.count : Measure (Fin 2)) Measure.count
        ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top f‖ = 1 ∧
      MixedLp.dualEquiv ℝ 2 2 2 2 (Measure.count : Measure (Fin 2)) Measure.count
        (by norm_num) ENNReal.ofNat_ne_top (by norm_num) ENNReal.ofNat_ne_top f f = 1 := by
  let f₀ : Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (0, 0) then 1 else 0
  have hf₀_mem := memProdLp_fin2 f₀ 2 2; let f := hf₀_mem.toMixedLp f₀
  have hf_norm : ‖f‖ = 1 := by
    rw [MixedLp.norm_toMixedLp, eProdLpNorm_diag hf₀_mem.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hf₀_mem.aestronglyMeasurable, lintegral_prod _ Measurable.of_discrete.aemeasurable]
    simp [f₀, lintegral_count, tsum_fintype, Fin.sum_univ_two]
  refine ⟨f, hf_norm, fun h0 ↦ by simp [h0] at hf_norm, by simp [hf_norm], ?_⟩
  rw [MixedLp.dualEquiv_apply, integral_toMixedLp_mul_fin2 hf₀_mem hf₀_mem]; simp [f₀]

/-- Concrete asymmetric exponent and coordinate-order witness on `(Fin 2, Measure.count)^2`:
for `(q, r) = (2, 1)` (with conjugate `(q', r') = (2, ∞)`), the first-coordinate indicator
`f₁(i, j) = if i = 0 then 1 else 0` satisfies `‖f₁‖ = 2` in `MixedLp ℝ 2 1`, its dual
evaluation against `f₁ ∈ MixedLp ℝ 2 ∞` via `MixedLp.toDual` equals `2`, and its coordinate
swap has distinct norm `√2`. -/
theorem exists_mixedLp_fin2_asymmetric_witness :
    ∃ (f : MixedLp ℝ 2 1 (Measure.count : Measure (Fin 2)) (Measure.count : Measure (Fin 2)))
      (g : MixedLp ℝ 2 ∞ (Measure.count : Measure (Fin 2)) (Measure.count : Measure (Fin 2)))
      (f_swap : MixedLp ℝ 2 1 (Measure.count : Measure (Fin 2)) (Measure.count : Measure (Fin 2))),
      ‖f‖ = 2 ∧ ‖f‖ ≠ ‖f_swap‖ ∧
      MixedLp.toDual ℝ 2 2 1 ∞ (Measure.count : Measure (Fin 2)) Measure.count g f = 2 := by
  let f₁ : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.1 = 0 then 1 else 0
  let f₂ : Fin 2 × Fin 2 → ℝ := fun p ↦ f₁ p.swap
  have hf₁_mem := memProdLp_fin2 f₁ 2 1; have hf₂_mem := memProdLp_fin2 f₂ 2 1
  have hg_mem := memProdLp_fin2 f₁ 2 ∞
  let f := hf₁_mem.toMixedLp f₁; let f_swap := hf₂_mem.toMixedLp f₂; let g := hg_mem.toMixedLp f₁
  have hnorm_f : ‖f‖ = 2 := by
    rw [MixedLp.norm_toMixedLp, eProdLpNorm_def, show (fun i : Fin 2 ↦
        eLpNorm (fun j : Fin 2 ↦ f₁ (i, j)) 1 Measure.count) =
        fun i ↦ if i = 0 then (2 : ℝ≥0∞) else 0 by
      ext i; fin_cases i
      · rw [eLpNorm_one_eq_lintegral_eNorm Measurable.of_discrete.aestronglyMeasurable]; simp [f₁]
      · simp [f₁], eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        Measurable.of_discrete.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, lintegral_count, tsum_fintype, Fin.sum_univ_two, ↓reduceIte,
      Fin.isValue, one_ne_zero, eNorm_zero, ENNReal.zero_rpow_of_pos two_pos, add_zero, one_div]
    rw [eNorm_eq_self, ← ENNReal.rpow_mul]; norm_num
  have hnorm_swap : ‖f_swap‖ = √2 := by
    rw [MixedLp.norm_toMixedLp, eProdLpNorm_def, show (fun i : Fin 2 ↦
        eLpNorm (fun j : Fin 2 ↦ f₂ (i, j)) 1 Measure.count) = fun _ ↦ (1 : ℝ≥0∞) by
      ext i; rw [eLpNorm_one_eq_lintegral_eNorm Measurable.of_discrete.aestronglyMeasurable]
      simp [f₂, f₁, lintegral_count, tsum_fintype], eLpNorm_eq_lintegral_rpow_eNorm_toReal
        two_ne_zero ENNReal.ofNat_ne_top Measurable.of_discrete.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, lintegral_count, tsum_fintype, Fin.sum_univ_two, one_div]
    rw [eNorm_eq_self, ENNReal.one_rpow, one_add_one_eq_two,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal zero_le_two, Real.sqrt_eq_rpow, one_div]
  refine ⟨f, g, f_swap, hnorm_f, fun heq ↦ by
    have hsq := congrArg (· ^ 2) (hnorm_f ▸ hnorm_swap ▸ heq)
    norm_num [Real.sq_sqrt zero_le_two] at hsq, ?_⟩
  rw [MixedLp.toDual_apply, integral_toMixedLp_mul_fin2 hg_mem hf₁_mem]; simp [f₁]
end Witnesses
end MeasureTheory
