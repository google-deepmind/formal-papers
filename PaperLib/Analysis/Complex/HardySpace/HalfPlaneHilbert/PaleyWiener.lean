/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.HalfPlaneHilbert.Multipliers
public import PaperLib.Analysis.Complex.HardySpace.NearlyInvariant.Basic
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear

import PaperLib.Analysis.Complex.HardySpace.Beurling
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Paley–Wiener Laplace Isomorphism, Shift Semigroups, and Lax's Theorem on $H^2(\mathbb{C}_+)$

Hilbert-space Paley–Wiener theory linking `Hardy.HalfLineL2`, `Hardy.HalfPlaneHardy`, and
`TauCeti.HardySpace`, with shift/multiplication $C_0$-semigroups and Lax's theorem.

## Main declarations
- `Hardy.HalfLineL2`, `Hardy.halfLineExtend`, `Hardy.halfLineRestrict`, `Hardy.halfLineShift`,
  `Hardy.halfLineShiftSemigroup`, `Hardy.halfPlaneMul`, `Hardy.diskExpMul`,
  `Hardy.halfPlaneMulSemigroup`, `Hardy.diskExpMulSemigroup`, `Hardy.laguerreHalfLine`,
  `Hardy.halfLineLaplaceUnitary`, `Hardy.halfLineLaplace`, `Hardy.lax_halfPlaneMul_invariant_iff`,
  `Hardy.adjoint_halfPlaneMul_invariant_iff`, `Hardy.adjoint_diskExpMul_invariant_iff`.

## References

* Yuxia Liang, Jonathan R. Partington, *Cyclic nearly invariant subspaces for semigroups of
  isometries*, arXiv:2309.08306 (2023) (source licensed under CC BY 4.0).
-/
public section
noncomputable section
open Filter FourierTransform MeasureTheory Metric Set Submodule Topology OperatorTheory TauCeti
open scoped ENNReal InnerProductSpace NNReal Real
namespace Hardy
private abbrev I0 : Set ℝ := Ioi (0 : ℝ)

private lemma mI0 : MeasurableSet I0 := measurableSet_Ioi

private abbrev μHalf : Measure ℝ := Measure.restrict volume I0

private abbrev L2R := Lp ℂ 2 (volume : Measure ℝ)

section SemigroupBuilder
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (T : ℝ≥0 → X →L[ℂ] X)
  (h0 : T 0 = ContinuousLinearMap.id ℂ X) (hadd : ∀ s t, T (s + t) = T s ∘L T t)
  (hcont : ∀ x, Continuous fun t ↦ T t x) (hnorm : ∀ t x, ‖T t x‖ ≤ ‖x‖)
private def mkComplexContractionSemigroup : Semigroups.ContractionSemigroup X :=
  { toFun := fun t ↦ (T t).restrictScalars ℝ, continuousAt_zero' := fun x ↦ (hcont x).continuousAt
    map_zero' := ContinuousLinearMap.ext fun x ↦ by simp [h0]
    map_add' := fun s t ↦ ContinuousLinearMap.ext fun x ↦ by simp [hadd], contracting := fun t ↦
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simpa using hnorm t x }

private lemma isComplexLinear_mk :
    (mkComplexContractionSemigroup T h0 hadd hcont hnorm).IsComplexLinear :=
  (Semigroups.StronglyContinuousSemigroup.isComplexLinear_iff _).mpr fun t ↦ (T t).map_smul

private lemma complexLinearOperator_mk
    (hlin : (mkComplexContractionSemigroup T h0 hadd hcont hnorm).IsComplexLinear) :
    (mkComplexContractionSemigroup T h0 hadd hcont hnorm).complexLinearOperator hlin = T :=
  funext fun t ↦ ContinuousLinearMap.ext fun x ↦
    Semigroups.StronglyContinuousSemigroup.complexLinearOperator_apply _ _ t x
end SemigroupBuilder
/-! ### Half-Line $L^2(0, \infty)$ Carrier and Right-Shift $C_0$-Semigroup -/
/-- The Hilbert space $L^2(0, \infty)$ of square-integrable complex functions on $(0, \infty)$. -/
abbrev HalfLineL2 : Type := Lp ℂ 2 (Measure.restrict volume (Ioi (0 : ℝ)))

private lemma memLp_ind (f : HalfLineL2) : MemLp (I0.indicator (f : ℝ → ℂ)) 2 volume :=
  (memLp_indicator_iff_restrict mI0.nullMeasurableSet).mpr (Lp.memLp f)

/-- Isometric zero-extension $L^2(0, \infty) \hookrightarrow L^2(\mathbb{R})$. -/
def halfLineExtend : HalfLineL2 →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun f := (memLp_ind f).toLp (I0.indicator (f : ℝ → ℂ))
  map_add' f g := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]; filter_upwards [ae_restrict_iff' mI0 |>.mp
      (Lp.coeFn_add (f : Lp ℂ 2 μHalf) (g : Lp ℂ 2 μHalf)).eventually] with t ht
    by_cases h : t ∈ I0 <;> [
      (rw [indicator_of_mem h, Pi.add_apply, indicator_of_mem h, indicator_of_mem h, ht h]; rfl);
      simp [indicator_of_notMem h]]
  map_smul' c f := by
    simp only [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    filter_upwards [ae_restrict_iff' mI0 |>.mp (Lp.coeFn_smul c (f : Lp ℂ 2 μHalf)).eventually]
      with t ht; by_cases h : t ∈ I0 <;> [
        (rw [indicator_of_mem h, Pi.smul_apply, indicator_of_mem h, ht h]; rfl);
        simp [indicator_of_notMem h]]
  norm_map' f := show ‖(memLp_ind f).toLp _‖ = ‖f‖ by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_indicator_eq_eLpNorm_restrict mI0.nullMeasurableSet]

/-- Almost-everywhere formula for `Hardy.halfLineExtend` as zero-extension off $(0, \infty)$. -/
theorem ae_halfLineExtend (f : HalfLineL2) : (halfLineExtend f : ℝ → ℂ) =ᵐ[volume]
    (Ioi (0 : ℝ)).indicator (f : ℝ → ℂ) := (memLp_ind f).coeFn_toLp

private lemma ae_ind_ext {f : HalfLineL2} {g : ℝ → ℂ} (h : (f : ℝ → ℂ) =ᵐ[μHalf] g) :
    (halfLineExtend f : ℝ → ℂ) =ᵐ[volume] I0.indicator g := by
  filter_upwards [ae_halfLineExtend f, ae_restrict_iff' mI0 |>.mp h] with t he hg
  by_cases ht : t ∈ I0 <;> simp [he, ht, hg]

/-- Continuous linear restriction $L^2(\mathbb{R}) \to L^2(0, \infty)$. -/
def halfLineRestrict : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] HalfLineL2 :=
  LpToLpRestrictCLM ℝ ℂ ℂ (volume : Measure ℝ) 2 I0

/-- Almost-everywhere formula for `Hardy.halfLineRestrict` on $(0, \infty)$. -/
theorem ae_halfLineRestrict (F : Lp ℂ 2 (volume : Measure ℝ)) : (halfLineRestrict F : ℝ → ℂ)
    =ᵐ[Measure.restrict volume (Ioi (0 : ℝ))] (F : ℝ → ℂ) := LpToLpRestrictCLM_coeFn (𝕜 := ℂ) I0 F

/-- Restricting a zero-extended half-line function recovers the original function. -/
@[simp, grind =] theorem halfLineRestrict_halfLineExtend_apply (f : HalfLineL2) :
    halfLineRestrict (halfLineExtend f) = f := Lp.ext <| by
  filter_upwards [ae_halfLineRestrict (halfLineExtend f), ae_restrict_of_ae (ae_halfLineExtend f),
    ae_restrict_mem mI0] with t hr he ht; rw [hr, he, indicator_of_mem ht]

/-- The Hilbert-space adjoint of `Hardy.halfLineExtend` is `Hardy.halfLineRestrict`. -/
@[simp] theorem adjoint_halfLineExtend :
    halfLineExtend.toContinuousLinearMap.adjoint = halfLineRestrict :=
  ContinuousLinearMap.ext fun F ↦ ext_inner_left ℂ fun f ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap,
      L2.inner_def, L2.inner_def, ← integral_indicator mI0]; refine integral_congr_ae ?_
    filter_upwards [ae_halfLineExtend f, ae_restrict_iff' mI0 |>.mp (ae_halfLineRestrict F)]
      with t he hr; by_cases ht : t ∈ I0 <;> simp [he, ht, hr]

/-- Membership in `range halfLineExtend` is equivalent to vanishing a.e. on $(-\infty, 0]$. -/
theorem mem_range_halfLineExtend_iff (F : Lp ℂ 2 (volume : Measure ℝ)) :
    F ∈ LinearMap.range halfLineExtend.toLinearMap ↔
      ∀ᵐ t : ℝ ∂volume, t ≤ 0 → (F : ℝ → ℂ) t = 0 :=
  ⟨fun ⟨f, hf⟩ ↦ by filter_upwards [hf ▸ ae_halfLineExtend f] with t ht hle
                    exact ht.trans (indicator_of_notMem (notMem_Ioi.mpr hle) _),
   fun hzero ↦ ⟨halfLineRestrict F, Lp.ext <| by
    filter_upwards [ae_ind_ext (ae_halfLineRestrict F), hzero] with t he hz
    rw [LinearIsometry.coe_toLinearMap, he]; by_cases ht : t ∈ I0 <;>
      [rw [indicator_of_mem ht]; rw [indicator_of_notMem ht, hz (notMem_Ioi.mp ht)]]⟩⟩

private lemma qmp_add (h : ℝ) : QuasiMeasurePreserving (fun x : ℝ ↦ x + h) volume volume :=
  (measurePreserving_add_right volume h).quasiMeasurePreserving

private def translateL2C (h : ℝ) : L2R ≃ₗᵢ[ℂ] L2R :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_add_right volume h)
    (measurePreserving_add_right volume (-h)) (Eventually.of_forall fun x ↦ by dsimp; ring)

private lemma ae_translateL2C (h : ℝ) (F : L2R) : (translateL2C h F : ℝ → ℂ) =ᵐ[volume]
    fun t : ℝ ↦ (F : ℝ → ℂ) (t + h) := Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ _ _ _ F

/-- Isometric right-shift operator $S(t) : L^2(0, \infty) \to L^2(0, \infty)$ for $t \ge 0$. -/
def halfLineShift (t : ℝ≥0) : HalfLineL2 →L[ℂ] HalfLineL2 :=
  halfLineRestrict ∘L (translateL2C (-(t : ℝ))).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    halfLineExtend.toContinuousLinearMap

private lemma halfLineExtend_halfLineShift (t : ℝ≥0) (f : HalfLineL2) :
    halfLineExtend (halfLineShift t f) = translateL2C (-(t : ℝ)) (halfLineExtend f) := by
  obtain ⟨g, hg⟩ : translateL2C (-(t : ℝ)) (halfLineExtend f) ∈
      LinearMap.range halfLineExtend.toLinearMap := (mem_range_halfLineExtend_iff _).mpr <| by
    filter_upwards [ae_translateL2C (-(t : ℝ)) (halfLineExtend f),
      (qmp_add (-(t : ℝ))).ae ((mem_range_halfLineExtend_iff _).mp ⟨f, rfl⟩)] with x hx hxz hle
    exact hx.trans (hxz (by linarith [t.coe_nonneg]))
  change halfLineExtend (halfLineRestrict (translateL2C (-(t : ℝ)) (halfLineExtend f))) = _
  rw [← hg, LinearIsometry.coe_toLinearMap, halfLineRestrict_halfLineExtend_apply]

/-- Almost-everywhere piecewise formula for `Hardy.halfLineShift`. -/
theorem ae_halfLineShift (t : ℝ≥0) (f : HalfLineL2) :
    (halfLineShift t f : ℝ → ℂ) =ᵐ[Measure.restrict volume (Ioi (0 : ℝ))]
      fun ζ : ℝ ↦ if ζ ≤ (t : ℝ) then 0 else (f : ℝ → ℂ) (ζ - (t : ℝ)) := by
  filter_upwards [ae_halfLineRestrict (translateL2C (-(t : ℝ)) (halfLineExtend f)),
    ae_restrict_of_ae (ae_translateL2C (-(t : ℝ)) (halfLineExtend f)),
    ae_restrict_of_ae ((qmp_add (-(t : ℝ))).ae (ae_halfLineExtend f))] with ζ hr h1 h2
  change (halfLineRestrict (translateL2C (-(t : ℝ)) (halfLineExtend f)) : ℝ → ℂ) ζ = _
  rw [hr, h1, h2, ← sub_eq_add_neg]; split_ifs with hle
  · exact indicator_of_notMem (notMem_Ioi.mpr (sub_nonpos.mpr hle)) (f : ℝ → ℂ)
  · exact indicator_of_mem (mem_Ioi.mpr (sub_pos.mpr (lt_of_not_ge hle))) (f : ℝ → ℂ)

/-- Each right-shift operator `Hardy.halfLineShift t` is a linear isometry on $L^2(0, \infty)$. -/
theorem isometry_halfLineShift (t : ℝ≥0) : Isometry (halfLineShift t) :=
  AddMonoidHomClass.isometry_of_norm (halfLineShift t) fun f ↦ by
    rw [← halfLineExtend.norm_map (halfLineShift t f), halfLineExtend_halfLineShift,
      (translateL2C (-(t : ℝ))).norm_map, halfLineExtend.norm_map]

/-- Norm preservation for `Hardy.halfLineShift`. -/
@[simp, grind =] theorem norm_halfLineShift_apply (t : ℝ≥0) (f : HalfLineL2) :
    ‖halfLineShift t f‖ = ‖f‖ := (isometry_halfLineShift t).norm_map_of_map_zero (map_zero _) f

/-- At $t = 0$, `Hardy.halfLineShift 0` is the identity operator. -/
@[simp] theorem halfLineShift_zero : halfLineShift 0 = ContinuousLinearMap.id ℂ HalfLineL2 :=
  ContinuousLinearMap.ext fun f ↦ halfLineExtend.injective <| by
    rw [halfLineExtend_halfLineShift, ContinuousLinearMap.id_apply]; exact Lp.ext <|
      (ae_translateL2C (-(0 : ℝ≥0) : ℝ) (halfLineExtend f)).trans (Eventually.of_forall (by simp))

/-- Additive semigroup law for `Hardy.halfLineShift`. -/
theorem halfLineShift_add (s t : ℝ≥0) :
    halfLineShift (s + t) = halfLineShift s ∘L halfLineShift t :=
  ContinuousLinearMap.ext fun f ↦ halfLineExtend.injective <| by
    rw [ContinuousLinearMap.comp_apply, halfLineExtend_halfLineShift,
      halfLineExtend_halfLineShift, halfLineExtend_halfLineShift]; refine Lp.ext ?_
    filter_upwards [ae_translateL2C (-((s + t : ℝ≥0) : ℝ)) (halfLineExtend f),
      ae_translateL2C (-(s : ℝ)) (translateL2C (-(t : ℝ)) (halfLineExtend f)),
      (qmp_add (-(s : ℝ))).ae (ae_translateL2C (-(t : ℝ)) (halfLineExtend f))] with x h1 h2 h3
    rw [h1, h2, h3]; congr 1; push_cast; ring

/-- The adjoint `(halfLineShift t).adjoint` acts a.e. by $\zeta \mapsto g(\zeta + t)$. -/
theorem ae_adjoint_halfLineShift (t : ℝ≥0) (g : HalfLineL2) :
    ((halfLineShift t).adjoint g : ℝ → ℂ) =ᵐ[Measure.restrict volume (Ioi (0 : ℝ))]
      fun ζ : ℝ ↦ (g : ℝ → ℂ) (ζ + (t : ℝ)) := by
  have hadj : (halfLineShift t).adjoint g =
      halfLineRestrict (translateL2C (t : ℝ) (halfLineExtend g)) := ext_inner_left ℂ fun f ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, ← adjoint_halfLineExtend,
      ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap,
      ← halfLineExtend.inner_map_map (halfLineShift t f) g, halfLineExtend_halfLineShift,
      ← (translateL2C (t : ℝ)).inner_map_map (translateL2C (-(t : ℝ)) (halfLineExtend f))
        (halfLineExtend g)]; congr 1; refine Lp.ext ?_
    filter_upwards [ae_translateL2C (t : ℝ) (translateL2C (-(t : ℝ)) (halfLineExtend f)),
      (qmp_add (t : ℝ)).ae (ae_translateL2C (-(t : ℝ)) (halfLineExtend f))] with x h1 h2
    rw [h1, h2, add_neg_cancel_right]
  rw [hadj]; filter_upwards [ae_halfLineRestrict (translateL2C (t : ℝ) (halfLineExtend g)),
    ae_restrict_of_ae (ae_translateL2C (t : ℝ) (halfLineExtend g)),
    ae_restrict_of_ae ((qmp_add (t : ℝ)).ae (ae_halfLineExtend g)),
    ae_restrict_mem mI0] with ζ hr htr he hζ
  rw [hr, htr, he, indicator_of_mem (mem_Ioi.mpr (add_pos_of_pos_of_nonneg hζ t.coe_nonneg))]

private lemma continuous_halfLineShift_apply (f : HalfLineL2) :
    Continuous fun t : ℝ≥0 ↦ halfLineShift t f := (halfLineRestrict.continuous.comp
  ((Lp.continuous_compMeasurePreserving_add_right ENNReal.ofNat_ne_top (halfLineExtend f)).comp
    (continuous_neg.comp NNReal.continuous_coe))).congr fun _ ↦
  congrArg halfLineRestrict (Lp.compMeasurePreservingₗᵢEquiv_apply ℂ _ _ _ _).symm

/-- The right-shift $C_0$-contraction semigroup $\{S(t)\}_{t \ge 0}$ on $L^2(0, \infty)$. -/
def halfLineShiftSemigroup :
    @Semigroups.ContractionSemigroup HalfLineL2 _ NormedSpace.complexToReal :=
  mkComplexContractionSemigroup halfLineShift halfLineShift_zero halfLineShift_add
    continuous_halfLineShift_apply fun t f ↦ (norm_halfLineShift_apply t f).le

/-- `Hardy.halfLineShiftSemigroup` is $\mathbb{C}$-linear. -/
theorem isComplexLinear_halfLineShiftSemigroup : halfLineShiftSemigroup.IsComplexLinear :=
  isComplexLinear_mk _ _ _ _ _

/-- Complex-linear operator family of `Hardy.halfLineShiftSemigroup`. -/
@[simp, grind =] theorem complexLinearOperator_halfLineShiftSemigroup :
    halfLineShiftSemigroup.complexLinearOperator isComplexLinear_halfLineShiftSemigroup =
      halfLineShift := complexLinearOperator_mk _ _ _ _ _ _

/-! ### Multiplication Operators on `HalfPlaneHardy` and `HardySpace` -/

/-- The half-plane Toeplitz operator of symbol `1` is the identity. -/
@[simp] theorem halfPlaneToeplitz_one : halfPlaneToeplitz (1 : Lp ℂ ∞ (volume : Measure ℝ)) =
    ContinuousLinearMap.id ℂ HalfPlaneHardy := ContinuousLinearMap.ext fun g ↦ by
  have h1 : toeplitz (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) =
      ContinuousLinearMap.id ℂ HardySpace :=
    (hardyMultiplierHom_apply 1).symm.trans hardyMultiplierHom.map_one
  rw [halfPlaneToeplitz_apply, cayleyLinfEquiv_symm_one, h1, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply, cayleyHardyEquiv.apply_symm_apply]

/-- Brown–Halmos right-analytic composition $T_a \circ T_b = T_{a b}$ for $b \in H^\infty$. -/
theorem halfPlaneToeplitz_comp_of_mem (a : Lp ℂ ∞ (volume : Measure ℝ))
    {b : Lp ℂ ∞ (volume : Measure ℝ)} (hb : b ∈ halfPlaneMultiplierAlgebra) :
    halfPlaneToeplitz a ∘L halfPlaneToeplitz b = halfPlaneToeplitz (a * b) :=
  ContinuousLinearMap.ext fun g ↦ by
    have hc := DFunLike.congr_fun (toeplitz_comp_of_analytic (cayleyLinfEquiv.symm a)
      (cayleyLinfEquiv.symm b) ((mem_hardyMultiplierAlgebra_iff _).mp
        ((mem_halfPlaneMultiplierAlgebra_iff b).mp hb))) (cayleyHardyEquiv.symm g)
    rw [ContinuousLinearMap.comp_apply, halfPlaneToeplitz_apply a, halfPlaneToeplitz_apply b,
      cayleyHardyEquiv.symm_apply_apply, ← ContinuousLinearMap.comp_apply, hc,
      ← cayleyLinfEquiv_symm_mul, ← halfPlaneToeplitz_apply]

/-- Pointwise star of `Hardy.halfPlaneExpInner` negates the parameter. -/
@[simp] theorem star_halfPlaneExpInner (δ : ℝ) :
    star (halfPlaneExpInner δ) = halfPlaneExpInner (-δ) := Lp.ext <| by
  filter_upwards [Lp.coeFn_star (halfPlaneExpInner δ), ae_halfPlaneExpInner δ,
    ae_halfPlaneExpInner (-δ)] with y hst h1 h2; rw [hst, Pi.star_apply, h1, h2,
      RCLike.star_def, ← Complex.exp_conj]; congr 1; simp [mul_comm, mul_left_comm]

/-- Pointwise star of `Hardy.diskExpInner` negates the parameter. -/
@[simp] theorem star_diskExpInner (δ : ℝ) : star (diskExpInner δ) = diskExpInner (-δ) := by
  rw [← cayleyLinfEquiv_symm_halfPlaneExpInner, ← cayleyLinfEquiv_symm_star,
    star_halfPlaneExpInner, cayleyLinfEquiv_symm_halfPlaneExpInner]

/-- Isometric multiplication operator $M(t) : H^2(\mathbb{C}_+) \to H^2(\mathbb{C}_+)$. -/
def halfPlaneMul (t : ℝ≥0) : HalfPlaneHardy →L[ℂ] HalfPlaneHardy :=
  halfPlaneToeplitz (halfPlaneExpInner t)

/-- Unfolding identity for `Hardy.halfPlaneMul`. -/
theorem halfPlaneMul_def (t : ℝ≥0) :
    halfPlaneMul t = halfPlaneToeplitz (halfPlaneExpInner t) := by rfl

/-- Each `Hardy.halfPlaneMul t` is a linear isometry on `HalfPlaneHardy`. -/
theorem isometry_halfPlaneMul (t : ℝ≥0) : Isometry (halfPlaneMul t) :=
  isometry_halfPlaneToeplitz_of_isHalfPlaneInnerMultiplier
    (isHalfPlaneInnerMultiplier_halfPlaneExpInner t.coe_nonneg)

/-- Norm preservation for `Hardy.halfPlaneMul`. -/
@[grind =] theorem norm_halfPlaneMul_apply (t : ℝ≥0) (g : HalfPlaneHardy) :
    ‖halfPlaneMul t g‖ = ‖g‖ := (isometry_halfPlaneMul t).norm_map_of_map_zero (map_zero _) g

/-- At $t = 0$, `Hardy.halfPlaneMul 0` is the identity operator. -/
@[simp] theorem halfPlaneMul_zero : halfPlaneMul 0 = ContinuousLinearMap.id ℂ HalfPlaneHardy := by
  rw [halfPlaneMul_def, NNReal.coe_zero, halfPlaneExpInner_zero, halfPlaneToeplitz_one]

/-- Semigroup law for `Hardy.halfPlaneMul`. -/
theorem halfPlaneMul_add (s t : ℝ≥0) :
    halfPlaneMul (s + t) = halfPlaneMul s ∘L halfPlaneMul t := by
  rw [halfPlaneMul_def, halfPlaneMul_def, halfPlaneMul_def, NNReal.coe_add, halfPlaneExpInner_add,
    halfPlaneToeplitz_comp_of_mem _ (((isHalfPlaneInnerMultiplier_def _).mp
      (isHalfPlaneInnerMultiplier_halfPlaneExpInner t.coe_nonneg)).1)]

/-- Pointwise evaluation formula on $\mathbb{C}_+$ for `Hardy.halfPlaneMul`. -/
theorem halfPlaneFunction_halfPlaneMul (t : ℝ≥0) (g : HalfPlaneHardy) {s : ℂ} (hs : 0 < s.re) :
    (halfPlaneMul t g).halfPlaneFunction s = Complex.exp (-(t : ℂ) * s) * g.halfPlaneFunction s :=
  halfPlaneFunction_halfPlaneToeplitz_halfPlaneExpInner t.coe_nonneg g hs

/-- Adjoint of `Hardy.halfPlaneMul` in terms of `star (halfPlaneExpInner t)`. -/
theorem adjoint_halfPlaneMul (t : ℝ≥0) : (halfPlaneMul t).adjoint =
    halfPlaneToeplitz (star (halfPlaneExpInner t)) := adjoint_halfPlaneToeplitz _

/-- Isometric multiplication operator $T(t) : H^2(\mathbb{T}) \to H^2(\mathbb{T})$. -/
def diskExpMul (t : ℝ≥0) : HardySpace →L[ℂ] HardySpace := toeplitz (diskExpInner t)

/-- Unfolding identity for `Hardy.diskExpMul`. -/
theorem diskExpMul_def (t : ℝ≥0) : diskExpMul t = toeplitz (diskExpInner t) := by rfl

/-- Each `Hardy.diskExpMul t` is a linear isometry on `TauCeti.HardySpace`. -/
theorem isometry_diskExpMul (t : ℝ≥0) : Isometry (diskExpMul t) :=
  isometry_toeplitz_of_isInnerMultiplier (diskExpInner_spec t.coe_nonneg).1

/-- Norm preservation for `Hardy.diskExpMul`. -/
@[grind =] theorem norm_diskExpMul_apply (t : ℝ≥0) (h : HardySpace) :
    ‖diskExpMul t h‖ = ‖h‖ := norm_toeplitz_apply_eq_of_isInnerMultiplier
  (diskExpInner_spec t.coe_nonneg).1 h

/-- Intertwining of `Hardy.halfPlaneMul` and `Hardy.diskExpMul` under `cayleyHardyEquiv.symm`. -/
@[simp, grind =] theorem cayleyHardyEquiv_symm_halfPlaneMul (t : ℝ≥0) (g : HalfPlaneHardy) :
    cayleyHardyEquiv.symm (halfPlaneMul t g) = diskExpMul t (cayleyHardyEquiv.symm g) := by
  rw [halfPlaneMul_def, halfPlaneToeplitz_apply, cayleyLinfEquiv_symm_halfPlaneExpInner,
    cayleyHardyEquiv.symm_apply_apply, diskExpMul_def]

/-- Intertwining of `Hardy.diskExpMul` and `Hardy.halfPlaneMul` under `cayleyHardyEquiv`. -/
@[simp, grind =] theorem cayleyHardyEquiv_diskExpMul (t : ℝ≥0) (h : HardySpace) :
    cayleyHardyEquiv (diskExpMul t h) = halfPlaneMul t (cayleyHardyEquiv h) := by
  rw [halfPlaneMul_def, halfPlaneToeplitz_cayleyHardyEquiv,
    cayleyLinfEquiv_symm_halfPlaneExpInner, diskExpMul_def]

/-- At $t = 0$, `Hardy.diskExpMul 0` is the identity operator. -/
@[simp] theorem diskExpMul_zero : diskExpMul 0 = ContinuousLinearMap.id ℂ HardySpace :=
  ContinuousLinearMap.ext fun h ↦ cayleyHardyEquiv.injective <| by
    rw [cayleyHardyEquiv_diskExpMul, halfPlaneMul_zero]; rfl

/-- Semigroup law for `Hardy.diskExpMul`. -/
theorem diskExpMul_add (s t : ℝ≥0) : diskExpMul (s + t) = diskExpMul s ∘L diskExpMul t :=
  ContinuousLinearMap.ext fun h ↦ cayleyHardyEquiv.injective <| by
    rw [cayleyHardyEquiv_diskExpMul, halfPlaneMul_add, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, cayleyHardyEquiv_diskExpMul, cayleyHardyEquiv_diskExpMul]

/-- Pointwise evaluation formula on the open unit disc for `Hardy.diskExpMul`. -/
theorem diskFunction_diskExpMul (t : ℝ≥0) (h : HardySpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (diskExpMul t h).diskFunction z =
      Complex.exp (-(t : ℂ) * cayleyDiskToHalfPlane z) * h.diskFunction z := by
  have hspec := diskExpInner_spec t.coe_nonneg
  rw [diskExpMul_def, diskFunction_toeplitz_apply hspec.1.mem_hardyMultiplierAlgebra h
    (mem_ball_zero_iff.mp hz), hspec.2 z hz]

/-- Adjoint of `Hardy.diskExpMul` as the Toeplitz operator with symbol `star (diskExpInner t)`. -/
theorem adjoint_diskExpMul (t : ℝ≥0) :
    (diskExpMul t).adjoint = toeplitz (star (diskExpInner t)) := adjoint_toeplitz (diskExpInner t)

/-! ### Paley–Wiener Laplace Isomorphism and Multiplication $C_0$-Semigroups -/

private lemma two_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

private lemma two_pi_ne_zero : (2 * Real.pi : ℝ) ≠ 0 := two_pi_pos.ne'

private lemma two_pi_c_ne_zero : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := by exact_mod_cast two_pi_ne_zero

private abbrev cs2pi : ℂ := (Real.sqrt (2 * Real.pi) : ℂ)

private lemma cs2pi_ne_zero : cs2pi ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)

private def fourierUnitaryR : L2R ≃ₗᵢ[ℂ] L2R :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).trans
    (Measure.dilateLp (volume : Measure ℝ) ℂ 2 (2 * Real.pi) two_pi_pos)

private lemma ae_fourierUnitaryR_of_integrable (F : L2R) {f : ℝ → ℂ} (hf : Integrable f)
    (hFf : (F : ℝ → ℂ) =ᵐ[volume] f) : ((cs2pi • fourierUnitaryR F : L2R) : ℝ → ℂ) =ᵐ[volume]
      fun y : ℝ ↦ ∫ t : ℝ, Complex.exp (-Complex.I * (y : ℂ) * (t : ℂ)) * f t := by
  have hlp : ((𝓕 F : L2R) : ℝ → ℂ) =ᵐ[volume] 𝓕 f :=
    Lp.ae_eq_of_toTemperedDistribution_apply_eq (𝓕 F : L2R)
      (Integrable.continuous_fourier hf).locallyIntegrable fun φ ↦
        (Lp.fourier_toTemperedDistribution_eq F).symm ▸
          Lp.fourier_toTemperedDistribution_apply F hf hFf φ
  have hrd : (2 * Real.pi) ^ (-((Module.finrank ℝ ℝ : ℝ) / (2 : ℝ≥0∞).toReal)) =
      (Real.sqrt (2 * Real.pi))⁻¹ := by
    simp only [Module.finrank_self, Nat.cast_one, ENNReal.toReal_ofNat]
    rw [Real.rpow_neg two_pi_pos.le, ← Real.sqrt_eq_rpow]
  filter_upwards [Lp.coeFn_smul cs2pi (fourierUnitaryR F),
    Measure.coeFn_dilateLp (μ := volume) (𝕜 := ℂ) (p := 2) two_pi_pos (𝓕 F : L2R),
    (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
      (inv_ne_zero two_pi_ne_zero)).ae_eq_comp hlp] with y hsm hdil hf'
  simp only [Function.comp_apply] at hf'; rw [hsm, Pi.smul_apply]; change cs2pi •
    (Measure.dilateLp (volume : Measure ℝ) ℂ 2 (2 * Real.pi) two_pi_pos (𝓕 F) : L2R) y = _
  rw [hdil, hrd, hf', smul_eq_mul, Complex.real_smul, smul_eq_mul, ← mul_assoc,
    ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr two_pi_pos), Complex.ofReal_one,
    one_mul, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only; rw [smul_eq_mul]
  congr 2; have hreal : -2 * Real.pi * t * ((2 * Real.pi)⁻¹ * y) = -(y * t) := by
    field_simp [two_pi_ne_zero]
  rw [hreal]; push_cast; ring

private lemma integral_exp_neg_mul_Ioi {z : ℂ} (hz : 0 < z.re) :
    ∫ t : ℝ in I0, Complex.exp (-z * (t : ℂ)) = 1 / z := by
  simpa [neg_div_neg_eq, one_div] using
    integral_exp_mul_complex_Ioi (a := -z) (by simpa using hz) 0

private lemma integrableOn_exp_neg_mul_Ioi {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ))) I0 := by
  refine Integrable.mono' (integrableOn_pow_mul_exp_neg_mul_Ioi 0 hz) (by fun_prop) ?_
  filter_upwards [ae_restrict_mem mI0] with t _
  rw [Complex.norm_exp, pow_zero, one_mul, show (-z * (t : ℂ)).re = -(z.re * t) by simp]

private lemma memLp_expDecay (s : ℂ) (hs : 0 < s.re) :
    MemLp (fun t : ℝ ↦ Complex.exp (-star s * (t : ℂ))) 2 μHalf := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
  refine (integrableOn_pow_mul_exp_neg_mul_Ioi 0 (by positivity : 0 < 2 * s.re)).congr
    (Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [pow_zero, one_mul, Complex.norm_exp, ← Real.exp_natCast_mul]
  congr 1; simp [RCLike.star_def]; ring

private def expDecayHalfLine (s : ℂ) (hs : 0 < s.re) : HalfLineL2 := (memLp_expDecay s hs).toLp _

private lemma inner_expDecay_ae (f : HalfLineL2) {s : ℂ} (hs : 0 < s.re) :
    (fun t : ℝ ↦ inner ℂ ((expDecayHalfLine s hs : ℝ → ℂ) t) ((f : ℝ → ℂ) t)) =ᵐ[μHalf]
      fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f : ℝ → ℂ) t := by
  filter_upwards [(memLp_expDecay s hs).coeFn_toLp] with t ht
  rw [expDecayHalfLine, ht, RCLike.inner_apply, mul_comm, ← Complex.exp_conj]
  congr 2; simp [RCLike.star_def]

private lemma fourierUnitaryR_expDecayHalfLine (s : ℂ) (hs : 0 < s.re) :
    cs2pi • fourierUnitaryR (halfLineExtend (expDecayHalfLine s hs)) =
      (2 * (Real.pi : ℂ)) • (halfPlaneReproducingKernel s hs : L2R) := by
  have hint : Integrable (I0.indicator fun t : ℝ ↦ Complex.exp (-star s * (t : ℂ))) volume :=
    (integrable_indicator_iff mI0).mpr
      (integrableOn_exp_neg_mul_Ioi (by simpa [RCLike.star_def] using hs))
  refine Lp.ext ?_; filter_upwards [ae_fourierUnitaryR_of_integrable
    (halfLineExtend (expDecayHalfLine s hs)) hint (ae_ind_ext (memLp_expDecay s hs).coeFn_toLp),
    Lp.coeFn_smul (2 * (Real.pi : ℂ)) (halfPlaneReproducingKernel s hs : L2R),
    ae_halfPlaneReproducingKernel s hs] with y hfour hsm hker
  rw [hfour, hsm, Pi.smul_apply, hker, smul_eq_mul,
    show (fun t : ℝ ↦ Complex.exp (-Complex.I * (y : ℂ) * (t : ℂ)) *
        I0.indicator (fun t : ℝ ↦ Complex.exp (-star s * (t : ℂ))) t) =
      I0.indicator fun t ↦ Complex.exp (-(star s + Complex.I * (y : ℂ)) * (t : ℂ)) from
      funext fun t ↦ by by_cases ht : t ∈ I0 <;> [
        (rw [indicator_of_mem ht, indicator_of_mem ht, ← Complex.exp_add]; congr 1; ring);
        rw [indicator_of_notMem ht, indicator_of_notMem ht, mul_zero]],
    integral_indicator mI0, integral_exp_neg_mul_Ioi (by simpa [RCLike.star_def] using hs)]
  simp only [RCLike.star_def]; field_simp [two_pi_c_ne_zero]; ring

private lemma range_fourierUnitaryR_comp_halfLineExtend :
    LinearMap.range (fourierUnitaryR.toLinearMap.comp halfLineExtend.toLinearMap) =
      halfPlaneHardySubmodule := by
  let U := fourierUnitaryR.toLinearIsometry.comp halfLineExtend
  set R : Submodule ℂ L2R := LinearMap.range U.toLinearMap
  have hRc : IsClosed (R : Set L2R) := U.isometry.isClosedEmbedding.isClosed_range
  have hexp_R (s : ℂ) (hs : 0 < s.re) : U (expDecayHalfLine s hs) =
      (cs2pi⁻¹ * (2 * (Real.pi : ℂ))) • (halfPlaneReproducingKernel s hs : L2R) :=
    smul_right_injective L2R cs2pi_ne_zero <| by dsimp only [U]; rw [smul_smul,
      mul_inv_cancel_left₀ cs2pi_ne_zero, ← fourierUnitaryR_expDecayHalfLine s hs]; rfl
  have hle : halfPlaneHardySubmodule ≤ R := by
    let K : Submodule ℂ HalfPlaneHardy := R.comap halfPlaneHardySubmodule.subtype
    have : CompleteSpace K := (hRc.preimage continuous_subtypeVal).completeSpace_coe
    have hK_orth : Kᗮ = ⊥ := eq_bot_iff.mpr fun g hg ↦ by
      rw [Submodule.mem_bot, ← HalfPlaneHardy.eqOn_halfPlaneFunction_zero_iff]; intro s hs
      have hs' : 0 < s.re := Complex.mem_openRightHalfPlane_iff.mp hs
      rw [Pi.zero_apply, ← inner_halfPlaneReproducingKernel s hs' g]
      refine (mem_orthogonal K g).mp hg _
        ⟨((2 * (Real.pi : ℂ))⁻¹ * cs2pi) • expDecayHalfLine s hs', ?_⟩
      change U _ = (halfPlaneReproducingKernel s hs' : L2R)
      rw [map_smul, hexp_R s hs', smul_smul,
        show (2 * (Real.pi : ℂ))⁻¹ * cs2pi * (cs2pi⁻¹ * (2 * (Real.pi : ℂ))) = 1 by
          field_simp [cs2pi_ne_zero, two_pi_c_ne_zero], one_smul]
    exact fun G hG ↦ show (⟨G, hG⟩ : HalfPlaneHardy) ∈ K by
      rw [← orthogonal_orthogonal K, hK_orth, bot_orthogonal_eq_top]; trivial
  refine le_antisymm ?_ hle
  let M : Submodule ℂ HalfLineL2 := halfPlaneHardySubmodule.comap U.toLinearMap
  have : CompleteSpace M :=
    (isClosed_halfPlaneHardySubmodule.preimage U.continuous).completeSpace_coe
  have hM_exp (s : ℂ) (hs : 0 < s.re) : expDecayHalfLine s hs ∈ M := by
    change U _ ∈ halfPlaneHardySubmodule
    rw [hexp_R s hs]
    exact halfPlaneHardySubmodule.smul_mem _ (halfPlaneReproducingKernel s hs).property
  have hM_orth : Mᗮ = ⊥ := eq_bot_iff.mpr fun f hf ↦ by
    rw [Submodule.mem_bot]; have hg₀ : MemLp (fun t : ℝ ↦ Complex.exp (-1 * (t : ℂ)) *
        (f : ℝ → ℂ) t) 2 μHalf := (Lp.memLp f).mono (by fun_prop) <| by
      filter_upwards [ae_restrict_mem mI0] with t (ht : 0 < t)
      rw [norm_mul, Complex.norm_exp, show (-1 * (t : ℂ)).re = -t by simp]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
    let F₀ : HalfLineL2 := hg₀.toLp _
    have hG_int : Integrable (I0.indicator fun t ↦ Complex.exp (-1 * (t : ℂ)) * (f : ℝ → ℂ) t) :=
      (integrable_indicator_iff mI0).mpr ((L2.integrable_inner (𝕜 := ℂ)
        (expDecayHalfLine 1 zero_lt_one) f).congr (inner_expDecay_ae f zero_lt_one))
    have hFG : cs2pi • U F₀ = 0 := Lp.ext <| by
      filter_upwards [ae_fourierUnitaryR_of_integrable (halfLineExtend F₀) hG_int
        (ae_ind_ext hg₀.coeFn_toLp), Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with y hfour hz
      change ((cs2pi • fourierUnitaryR (halfLineExtend F₀) : L2R) : ℝ → ℂ) y = _
      rw [hfour, hz, Pi.zero_apply]; have hs1 : 0 < (1 + Complex.I * (y : ℂ)).re := by simp
      have horth0 := (mem_orthogonal M f).mp hf _ (hM_exp _ hs1)
      rw [L2.inner_def, integral_congr_ae (inner_expDecay_ae f hs1),
        ← integral_indicator mI0] at horth0
      refine (integral_congr_ae (Eventually.of_forall fun t ↦ ?_)).trans horth0
      by_cases ht : t ∈ I0
      · rw [indicator_of_mem ht, indicator_of_mem ht, ← mul_assoc, ← Complex.exp_add]
        congr 2; ring
      · rw [indicator_of_notMem ht, indicator_of_notMem ht, mul_zero]
    have hF₀ : F₀ = 0 := U.injective
      (((smul_eq_zero.mp hFG).resolve_left cs2pi_ne_zero).trans U.map_zero.symm)
    refine Lp.ext ?_; filter_upwards [hg₀.coeFn_toLp.symm.trans (hF₀ ▸ Lp.coeFn_zero ℂ 2 μHalf),
      Lp.coeFn_zero ℂ 2 μHalf] with t ht0 hz
    rw [hz, Pi.zero_apply]; exact (mul_eq_zero.mp ht0).resolve_left (Complex.exp_ne_zero _)
  rintro _ ⟨f, rfl⟩; exact show f ∈ M by
    rw [← orthogonal_orthogonal M, hM_orth, bot_orthogonal_eq_top]; trivial

/-- Unitary Paley–Wiener Laplace isomorphism $L^2(0, \infty) \simeq_{\mathrm{li}} H^2$. -/
def halfLineLaplaceUnitary : HalfLineL2 ≃ₗᵢ[ℂ] HalfPlaneHardy :=
  LinearIsometryEquiv.ofSurjective
    { toFun := fun f ↦ ⟨fourierUnitaryR (halfLineExtend f),
        range_fourierUnitaryR_comp_halfLineExtend ▸ ⟨f, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp), map_smul' := fun _ _ ↦ Subtype.ext (by simp)
      norm_map' := fun _ ↦ by simp } fun ⟨G, hG⟩ ↦ by
    rw [← range_fourierUnitaryR_comp_halfLineExtend] at hG; rcases hG with ⟨f, rfl⟩
    exact ⟨f, Subtype.ext rfl⟩

/-- Unnormalized Paley–Wiener Laplace isomorphism $\mathcal{L} : L^2(0, \infty) \simeq_L H^2$. -/
def halfLineLaplace : HalfLineL2 ≃L[ℂ] HalfPlaneHardy where
  toFun := (cs2pi • halfLineLaplaceUnitary ·); invFun := (cs2pi⁻¹ • halfLineLaplaceUnitary.symm ·)
  map_add' _ _ := by rw [map_add, smul_add]
  map_smul' _ _ := by rw [map_smul, smul_comm, RingHom.id_apply]
  left_inv _ := by dsimp only; rw [map_smul, halfLineLaplaceUnitary.symm_apply_apply,
    inv_smul_smul₀ cs2pi_ne_zero]
  right_inv _ := by dsimp only; rw [map_smul, halfLineLaplaceUnitary.apply_symm_apply,
    smul_inv_smul₀ cs2pi_ne_zero]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Relation between `Hardy.halfLineLaplace` and `Hardy.halfLineLaplaceUnitary`. -/
theorem halfLineLaplace_def (f : HalfLineL2) :
    halfLineLaplace f = (Real.sqrt (2 * Real.pi) : ℂ) • halfLineLaplaceUnitary f := by rfl

/-- Plancherel norm identity $\|\mathcal{L} f\| = \sqrt{2\pi}\,\|f\|$. -/
@[grind =] theorem norm_halfLineLaplace (f : HalfLineL2) :
    ‖halfLineLaplace f‖ = Real.sqrt (2 * Real.pi) * ‖f‖ := by
  rw [halfLineLaplace_def, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    halfLineLaplaceUnitary.norm_map]

/-- Plancherel inner-product identity for `Hardy.halfLineLaplace` with factor $2\pi$. -/
theorem inner_halfLineLaplace (f₁ f₂ : HalfLineL2) :
    ⟪halfLineLaplace f₁, halfLineLaplace f₂⟫_ℂ = (2 * (Real.pi : ℂ)) * ⟪f₁, f₂⟫_ℂ := by
  rw [halfLineLaplace_def, halfLineLaplace_def, inner_smul_left, inner_smul_right,
    halfLineLaplaceUnitary.inner_map_map, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    Real.mul_self_sqrt two_pi_pos.le, Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- Integrability of $t \mapsto e^{-s t} f(t)$ on $(0, \infty)$ for $\mathrm{Re}\,s > 0$. -/
theorem integrableOn_exp_neg_mul_halfLineL2 (f : HalfLineL2) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f : ℝ → ℂ) t) (Ioi (0 : ℝ)) :=
  (L2.integrable_inner (𝕜 := ℂ) (expDecayHalfLine s hs) f).congr (inner_expDecay_ae f hs)

/-- Pointwise Laplace integral formula $(\mathcal{L} f)(s) = \int_0^\infty e^{-s t} f(t)\,dt$. -/
theorem halfPlaneFunction_halfLineLaplace (f : HalfLineL2) {s : ℂ} (hs : 0 < s.re) :
    (halfLineLaplace f).halfPlaneFunction s =
      ∫ t : ℝ in Ioi 0, Complex.exp (-s * (t : ℂ)) * (f : ℝ → ℂ) t := by
  have hexp : halfLineLaplace (expDecayHalfLine s hs) =
      (2 * (Real.pi : ℂ)) • halfPlaneReproducingKernel s hs :=
    Subtype.ext (fourierUnitaryR_expDecayHalfLine s hs)
  have hinv : starRingEnd ℂ ((2 * (Real.pi : ℂ))⁻¹) * (2 * (Real.pi : ℂ)) = 1 := by
    rw [map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal, inv_mul_cancel₀ two_pi_c_ne_zero]
  rw [← inner_halfPlaneReproducingKernel s hs (halfLineLaplace f),
    show halfPlaneReproducingKernel s hs =
      (2 * (Real.pi : ℂ))⁻¹ • halfLineLaplace (expDecayHalfLine s hs) by
        rw [hexp, inv_smul_smul₀ two_pi_c_ne_zero],
    inner_smul_left, inner_halfLineLaplace, ← mul_assoc, hinv, one_mul, L2.inner_def]
  exact integral_congr_ae (inner_expDecay_ae f hs)

/-- The Laplace isomorphism intertwines `Hardy.halfLineShift` with `Hardy.halfPlaneMul`. -/
@[simp, grind =] theorem halfLineLaplace_halfLineShift (t : ℝ≥0) (f : HalfLineL2) :
    halfLineLaplace (halfLineShift t f) = halfPlaneMul t (halfLineLaplace f) :=
  HalfPlaneHardy.eq_of_eqOn_halfPlaneFunction fun s hs ↦ by
    have hs' : 0 < s.re := Complex.mem_openRightHalfPlane_iff.mp hs
    rw [halfPlaneFunction_halfLineLaplace _ hs', halfPlaneFunction_halfPlaneMul t _ hs',
      halfPlaneFunction_halfLineLaplace f hs', ← integral_indicator mI0, ← integral_indicator mI0,
      ← integral_const_mul]; refine (integral_congr_ae ?_).trans ((integral_add_right_eq_self
      (fun ζ : ℝ ↦ (Ioi (t : ℝ)).indicator
        (fun ζ : ℝ ↦ Complex.exp (-s * (ζ : ℂ)) * (f : ℝ → ℂ) (ζ - (t : ℝ))) ζ)
      (t : ℝ)).symm.trans (integral_congr_ae (Eventually.of_forall fun u ↦ ?_)))
    · filter_upwards [ae_restrict_iff' mI0 |>.mp (ae_halfLineShift t f)] with ζ hsh
      by_cases hζ0 : ζ ∈ I0 <;> [
        (rw [indicator_of_mem hζ0, hsh hζ0]; split_ifs with hle <;> [
          rw [mul_zero, indicator_of_notMem (notMem_Ioi.mpr hle)];
          rw [indicator_of_mem (mem_Ioi.mpr (lt_of_not_ge hle))]]);
        rw [indicator_of_notMem hζ0,
          indicator_of_notMem (notMem_Ioi.mpr ((notMem_Ioi.mp hζ0).trans t.coe_nonneg))]]
    · dsimp only; by_cases hu : u ∈ I0
      · have hu_pos : 0 < u := hu; rw [indicator_of_mem (mem_Ioi.mpr (by linarith)),
          indicator_of_mem hu, add_sub_cancel_right, ← mul_assoc]; push_cast
        rw [← Complex.exp_add]; congr 2; ring
      · have hu_le : u ≤ 0 := notMem_Ioi.mp hu
        rw [indicator_of_notMem (notMem_Ioi.mpr (by linarith)), indicator_of_notMem hu, mul_zero]

/-- Laplace intertwining of `(halfLineShift t).adjoint` and `(halfPlaneMul t).adjoint`. -/
theorem halfLineLaplace_adjoint_halfLineShift (t : ℝ≥0) (g : HalfLineL2) :
    halfLineLaplace ((halfLineShift t).adjoint g) =
      (halfPlaneMul t).adjoint (halfLineLaplace g) := ext_inner_left ℂ fun h ↦ by
  obtain ⟨f, rfl⟩ : ∃ f, halfLineLaplace f = h := ⟨_, halfLineLaplace.apply_symm_apply h⟩
  rw [inner_halfLineLaplace, ContinuousLinearMap.adjoint_inner_right, ← inner_halfLineLaplace,
    halfLineLaplace_halfLineShift, ContinuousLinearMap.adjoint_inner_right]

private lemma continuous_halfPlaneMul_apply (g : HalfPlaneHardy) :
    Continuous fun t : ℝ≥0 ↦ halfPlaneMul t g := (halfLineLaplace.continuous.comp
  (continuous_halfLineShift_apply (halfLineLaplace.symm g))).congr fun t ↦ by
    dsimp only [Function.comp_apply]; rw [halfLineLaplace_halfLineShift,
      halfLineLaplace.apply_symm_apply]

/-- Bundled $C_0$-contraction semigroup $\{M(t)\}_{t \ge 0}$ on `Hardy.HalfPlaneHardy`. -/
def halfPlaneMulSemigroup :
    @Semigroups.ContractionSemigroup HalfPlaneHardy _ NormedSpace.complexToReal :=
  mkComplexContractionSemigroup halfPlaneMul halfPlaneMul_zero halfPlaneMul_add
    continuous_halfPlaneMul_apply fun t g ↦ (norm_halfPlaneMul_apply t g).le

/-- `Hardy.halfPlaneMulSemigroup` is $\mathbb{C}$-linear. -/
theorem isComplexLinear_halfPlaneMulSemigroup : halfPlaneMulSemigroup.IsComplexLinear :=
  isComplexLinear_mk _ _ _ _ _

/-- Complex-linear operator family of `Hardy.halfPlaneMulSemigroup`. -/
@[simp, grind =] theorem complexLinearOperator_halfPlaneMulSemigroup :
    halfPlaneMulSemigroup.complexLinearOperator isComplexLinear_halfPlaneMulSemigroup =
      halfPlaneMul := complexLinearOperator_mk _ _ _ _ _ _

private lemma continuous_diskExpMul_apply (h : HardySpace) :
    Continuous fun t : ℝ≥0 ↦ diskExpMul t h := (cayleyHardyEquiv.symm.continuous.comp
  (continuous_halfPlaneMul_apply (cayleyHardyEquiv h))).congr fun t ↦ by
    dsimp only [Function.comp_apply]; rw [cayleyHardyEquiv_symm_halfPlaneMul,
      cayleyHardyEquiv.symm_apply_apply]

/-- Bundled $C_0$-contraction semigroup $\{T(t)\}_{t \ge 0}$ on `TauCeti.HardySpace`. -/
def diskExpMulSemigroup :
    @Semigroups.ContractionSemigroup HardySpace _ NormedSpace.complexToReal :=
  mkComplexContractionSemigroup diskExpMul diskExpMul_zero diskExpMul_add
    continuous_diskExpMul_apply fun t h ↦ (norm_diskExpMul_apply t h).le

/-- `Hardy.diskExpMulSemigroup` is $\mathbb{C}$-linear. -/
theorem isComplexLinear_diskExpMulSemigroup : diskExpMulSemigroup.IsComplexLinear :=
  isComplexLinear_mk _ _ _ _ _

/-- Complex-linear operator family of `Hardy.diskExpMulSemigroup`. -/
@[simp, grind =] theorem complexLinearOperator_diskExpMulSemigroup :
    diskExpMulSemigroup.complexLinearOperator isComplexLinear_diskExpMulSemigroup = diskExpMul :=
  complexLinearOperator_mk _ _ _ _ _ _

private def laguerreFn (n : ℕ) (t : ℝ) : ℂ :=
  ((t ^ n / (Nat.factorial n : ℝ) * Real.exp (-t) : ℝ) : ℂ)

private lemma memLp_laguerreFn (n : ℕ) : MemLp (laguerreFn n) 2 μHalf := by
  rw [memLp_two_iff_integrable_sq_norm (by unfold laguerreFn; fun_prop)]
  refine ((integrableOn_pow_mul_exp_neg_mul_Ioi (2 * n) (two_pos : (0 : ℝ) < 2)).const_mul
    (((Nat.factorial n : ℝ) ^ 2)⁻¹)).congr (Eventually.of_forall fun t ↦ ?_)
  simp only [laguerreFn, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [mul_pow, div_pow, ← Real.exp_natCast_mul, ← pow_mul]; ring_nf

/-- Laguerre half-line function $t \mapsto \frac{t^n}{n!} e^{-t}$ in $L^2(0, \infty)$. -/
def laguerreHalfLine (n : ℕ) : HalfLineL2 := (memLp_laguerreFn n).toLp (laguerreFn n)

/-- Almost-everywhere formula for `Hardy.laguerreHalfLine` on $(0, \infty)$. -/
theorem ae_laguerreHalfLine (n : ℕ) :
    (laguerreHalfLine n : ℝ → ℂ) =ᵐ[Measure.restrict volume (Ioi (0 : ℝ))]
      fun t : ℝ ↦ ((t ^ n / (Nat.factorial n : ℝ) * Real.exp (-t) : ℝ) : ℂ) :=
  (memLp_laguerreFn n).coeFn_toLp

/-- Under `Hardy.halfLineLaplace`, `laguerreHalfLine n` maps to `halfPlaneRationalPower n`. -/
@[simp, grind =] theorem halfLineLaplace_laguerreHalfLine (n : ℕ) :
    halfLineLaplace (laguerreHalfLine n) = halfPlaneRationalPower n := by
  let d : HalfPlaneHardy := halfLineLaplace (laguerreHalfLine n) - halfPlaneRationalPower n
  apply sub_eq_zero.mp; rw [← (HalfPlaneHardy.eqOn_halfPlaneFunction_zero_iff (g := d))]
  have hreal {x : ℝ} (hx : 0 < x) : d.halfPlaneFunction (x : ℂ) = 0 := by
    have hx' : 0 < (x : ℂ).re := by simpa using hx
    have hn0 : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [HalfPlaneHardy.halfPlaneFunction_sub (g₁ := halfLineLaplace (laguerreHalfLine n))
        (g₂ := halfPlaneRationalPower n) hx', halfPlaneFunction_halfLineLaplace _ hx',
      halfPlaneFunction_halfPlaneRationalPower n hx', sub_eq_zero]
    have hint_eq : ∫ t : ℝ in Ioi 0,
        Complex.exp (-(x : ℂ) * (t : ℂ)) * (laguerreHalfLine n : ℝ → ℂ) t =
          (Nat.factorial n : ℂ)⁻¹ *
            Complex.ofRealCLM (∫ t : ℝ in Ioi 0, t ^ n * Real.exp (-((1 + x) * t))) := by
      rw [← Complex.ofRealCLM.integral_comp_comm
        (integrableOn_pow_mul_exp_neg_mul_Ioi n (by linarith)), ← integral_const_mul]
      refine integral_congr_ae ?_; filter_upwards [ae_laguerreHalfLine n] with t ht
      rw [ht, Complex.ofRealCLM_apply]; push_cast
      rw [div_eq_mul_inv, show -((1 + (x : ℂ)) * (t : ℂ)) = -(x : ℂ) * (t : ℂ) + -(t : ℂ) by ring,
        Complex.exp_add]; ring
    rw [hint_eq, Complex.ofRealCLM_apply,
      TauCeti.integral_pow_mul_exp_neg_mul_Ioi n (by linarith : 0 < 1 + x)]; push_cast
    field_simp [hn0]
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), d.halfPlaneFunction z = 0 := by
    rw [Filter.frequently_iff]; intro U hU
    rcases Metric.mem_nhdsWithin_iff.mp hU with ⟨ε, hε, hball⟩
    let δ : ℝ := min (ε / 2) 1; have hδ : 0 < δ := by positivity
    refine ⟨((1 + δ : ℝ) : ℂ), hball ⟨?_, fun heq ↦ by
      have := congrArg Complex.re heq; simp at this; linarith⟩, hreal (by linarith)⟩
    rw [mem_ball, Complex.dist_eq, show ((1 + δ : ℝ) : ℂ) - 1 = (δ : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg hδ.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  exact d.analyticOnNhd_halfPlaneFunction.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (Complex.openRightHalfPlane_def ▸ (convex_halfSpace_re_gt 0).isPreconnected)
    (Complex.mem_openRightHalfPlane_iff.mpr (by norm_num)) hfreq

/-! ### Lax's Invariant-Subspace Theorem and Model-Space Duality -/

private lemma isClosed_map_lie {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] (e : E₁ ≃ₗᵢ[ℂ] E₂) {S : Submodule ℂ E₁}
    (hS : IsClosed (S : Set E₁)) : IsClosed (S.map e.toLinearMap : Set E₂) :=
  e.toHomeomorph.isClosedMap (S : Set E₁) hS

/-- For any half-plane inner multiplier $\varphi$, `range (halfPlaneToeplitz φ)` is closed. -/
theorem isClosed_range_halfPlaneToeplitz_of_isHalfPlaneInnerMultiplier
    {φ : Lp ℂ ∞ (volume : Measure ℝ)} (hφ : IsHalfPlaneInnerMultiplier φ) :
    IsClosed (LinearMap.range (halfPlaneToeplitz φ : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy) :
      Set HalfPlaneHardy) :=
  (isometry_halfPlaneToeplitz_of_isHalfPlaneInnerMultiplier hφ).isClosedEmbedding.isClosed_range

/-- For $\varphi \in H^\infty$, `range (halfPlaneToeplitz φ)` is `halfPlaneMul`-invariant. -/
theorem halfPlaneMul_mem_range_halfPlaneToeplitz {φ : Lp ℂ ∞ (volume : Measure ℝ)}
    (hφ : φ ∈ halfPlaneMultiplierAlgebra) (t : ℝ≥0) {f : HalfPlaneHardy}
    (hf : f ∈ LinearMap.range (halfPlaneToeplitz φ : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy)) :
    halfPlaneMul t f ∈
      LinearMap.range (halfPlaneToeplitz φ : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy) := by
  rcases hf with ⟨g, rfl⟩; refine ⟨halfPlaneMul t g, ?_⟩
  have h1 := DFunLike.congr_fun (halfPlaneToeplitz_comp_of_mem φ (((isHalfPlaneInnerMultiplier_def
    _).mp (isHalfPlaneInnerMultiplier_halfPlaneExpInner t.coe_nonneg)).1)) g
  have h2 := DFunLike.congr_fun (halfPlaneToeplitz_comp_of_mem (halfPlaneExpInner t) hφ) g
  simp only [ContinuousLinearMap.comp_apply] at h1 h2
  exact h1.trans ((congrArg (fun a ↦ halfPlaneToeplitz a g) (mul_comm _ _)).trans h2.symm)

/-- **Lax's Theorem** (Lax 1959; Partington 2004): closed $\{M(t)\}$-invariant subspaces. -/
theorem exists_isHalfPlaneInnerMultiplier_range_eq_of_halfPlaneMul_invariant
    (N : Submodule ℂ HalfPlaneHardy) (hN_ne : N ≠ ⊥)
    (hN_closed : IsClosed (N : Set HalfPlaneHardy))
    (hN_inv : ∀ t : ℝ≥0, ∀ f ∈ N, halfPlaneMul t f ∈ N) :
    ∃ φ : Lp ℂ ∞ (volume : Measure ℝ), IsHalfPlaneInnerMultiplier φ ∧
      LinearMap.range (halfPlaneToeplitz φ : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy) = N := by
  have : CompleteSpace N := hN_closed.completeSpace_coe
  have hcayley_inv (f : HalfPlaneHardy) (hf : f ∈ N) :
      halfPlaneToeplitz halfPlaneCayleyInner f ∈ N := by
    let F : ℝ → N := fun t ↦ Real.exp (-t) • ⟨halfPlaneMul t.toNNReal f, hN_inv t.toNNReal f hf⟩
    have hF_cont : Continuous F := Topology.IsInducing.subtypeVal.continuous_iff.mpr <|
      (Real.continuous_exp.comp continuous_neg).smul
        ((continuous_halfPlaneMul_apply f).comp continuous_real_toNNReal)
    have hF_int : IntegrableOn F I0 := Integrable.mono'
      ((integrableOn_pow_mul_exp_neg_mul_Ioi 0 zero_lt_one).const_mul ‖f‖)
      hF_cont.aestronglyMeasurable <| by filter_upwards [ae_restrict_mem mI0] with t _
                                         change ‖Real.exp (-t) • (halfPlaneMul _ f : _)‖ ≤ _
                                         rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
                                           norm_halfPlaneMul_apply]; exact le_of_eq (by ring_nf)
    let I_N : N := ∫ t : ℝ in I0, F t; let I_f : HalfPlaneHardy := N.subtypeL I_N
    have hIf_eval {s : ℂ} (hs : 0 < s.re) :
        I_f.halfPlaneFunction s = (1 / (1 + s)) * f.halfPlaneFunction s := by
      let ev : HalfPlaneHardy →L[ℂ] ℂ := innerSL ℂ (halfPlaneReproducingKernel s hs)
      rw [← inner_halfPlaneReproducingKernel s hs I_f]
      change (ev ∘L N.subtypeL) (∫ t : ℝ in I0, F t) = _
      rw [((ev ∘L N.subtypeL).integral_comp_comm hF_int).symm,
        ← integral_exp_neg_mul_Ioi (by dsimp; linarith : 0 < (1 + s).re), ← integral_mul_const]
      refine setIntegral_congr_fun mI0 fun t (ht : 0 < t) ↦ ?_
      change ⟪halfPlaneReproducingKernel s hs,
        (Real.exp (-t) : ℂ) • halfPlaneMul t.toNNReal f⟫_ℂ = _
      rw [inner_smul_right, inner_halfPlaneReproducingKernel s hs,
        halfPlaneFunction_halfPlaneMul _ _ hs, Real.coe_toNNReal t ht.le, Complex.ofReal_exp,
        Complex.ofReal_neg, ← mul_assoc, ← Complex.exp_add]; congr 2; ring
    have hcomb : (2 : ℂ) • I_f - f = halfPlaneToeplitz halfPlaneCayleyInner f :=
      HalfPlaneHardy.eq_of_eqOn_halfPlaneFunction fun s hs ↦ by
        have hs' : 0 < s.re := Complex.mem_openRightHalfPlane_iff.mp hs
        rw [HalfPlaneHardy.halfPlaneFunction_sub (g₁ := (2 : ℂ) • I_f) (g₂ := f) hs',
          HalfPlaneHardy.halfPlaneFunction_smul, hIf_eval hs',
          halfPlaneFunction_halfPlaneToeplitz_halfPlaneCayleyInner f hs']
        field_simp [one_add_ne_zero_of_re_pos hs']; ring
    exact hcomb ▸ sub_mem (smul_mem N _ I_N.property) hf
  let M' : Submodule ℂ HardySpace := N.map cayleyHardyEquiv.symm.toLinearMap
  have hM'_ne : M' ≠ ⊥ := by
    obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN_ne; intro hbot; apply hx0
    exact cayleyHardyEquiv.symm.injective
      (((Submodule.mem_bot ℂ).mp (hbot ▸ ⟨x, hxN, rfl⟩)).trans (map_zero _).symm)
  obtain ⟨θ, hθ_in, hθ_eq⟩ := exists_isInnerMultiplier_range_eq_of_hardyShift_invariant M' hM'_ne
    (isClosed_map_lie cayleyHardyEquiv.symm hN_closed) <| by
      rintro _ ⟨f, hf, rfl⟩; refine ⟨_, hcayley_inv f hf, ?_⟩
      change cayleyHardyEquiv.symm (halfPlaneToeplitz _ f) = hardyShift (cayleyHardyEquiv.symm f)
      rw [halfPlaneToeplitz_apply, cayleyLinfEquiv_symm_halfPlaneCayleyInner,
        cayleyHardyEquiv.symm_apply_apply, ← hardyShift_def]
  refine ⟨cayleyLinfEquiv θ, by rwa [isHalfPlaneInnerMultiplier_iff,
    cayleyLinfEquiv.symm_apply_apply], ?_⟩
  ext g; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]; constructor
  · rintro ⟨u, rfl⟩; rcases (hθ_eq ▸ ⟨_, rfl⟩ : toeplitz θ (cayleyHardyEquiv.symm u) ∈ M') with
      ⟨f, hfN, hfeq⟩; rwa [show halfPlaneToeplitz (cayleyLinfEquiv θ) u = f by
    rw [halfPlaneToeplitz_apply, cayleyLinfEquiv.symm_apply_apply]
    exact cayleyHardyEquiv.symm.injective ((cayleyHardyEquiv.symm_apply_apply _).trans hfeq.symm)]
  · intro hgN; rcases (hθ_eq.symm ▸ ⟨g, hgN, rfl⟩ : cayleyHardyEquiv.symm g ∈
      LinearMap.range (toeplitz θ : HardySpace →ₗ[ℂ] HardySpace)) with ⟨v, hv⟩
    change toeplitz θ v = cayleyHardyEquiv.symm g at hv; refine ⟨cayleyHardyEquiv v, ?_⟩
    rw [halfPlaneToeplitz_cayleyHardyEquiv, cayleyLinfEquiv.symm_apply_apply, hv,
      cayleyHardyEquiv.apply_symm_apply]

/-- Bidirectional Lax characterization of closed $\{M(t)\}_{t \ge 0}$-invariant subspaces. -/
theorem lax_halfPlaneMul_invariant_iff {N : Submodule ℂ HalfPlaneHardy}
    (hN_closed : IsClosed (N : Set HalfPlaneHardy)) :
    (∀ t : ℝ≥0, ∀ f ∈ N, halfPlaneMul t f ∈ N) ↔ N = ⊥ ∨
      ∃ φ : Lp ℂ ∞ (volume : Measure ℝ), IsHalfPlaneInnerMultiplier φ ∧
        N = LinearMap.range (halfPlaneToeplitz φ : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy) := by
  refine ⟨fun hinv ↦ or_iff_not_imp_left.mpr fun hbot ↦ ?_, ?_⟩
  · rcases exists_isHalfPlaneInnerMultiplier_range_eq_of_halfPlaneMul_invariant N hbot hN_closed
      hinv with ⟨φ, hφ, hrange⟩; exact ⟨φ, hφ, hrange.symm⟩
  · rintro (rfl | ⟨φ, hφ, rfl⟩); · intro t f hf; rw [Submodule.mem_bot] at hf ⊢; rw [hf, map_zero]
    · exact fun t _ hf ↦ halfPlaneMul_mem_range_halfPlaneToeplitz
        (((isHalfPlaneInnerMultiplier_def _).mp hφ).1) t hf

/-- Dual Lax characterization on `HalfPlaneHardy` via `halfPlaneModelSpace`. -/
theorem adjoint_halfPlaneMul_invariant_iff {M : Submodule ℂ HalfPlaneHardy}
    (hM_closed : IsClosed (M : Set HalfPlaneHardy)) :
    (∀ t : ℝ≥0, ∀ f ∈ M, (halfPlaneMul t).adjoint f ∈ M) ↔ M = ⊤ ∨
      ∃ φ : Lp ℂ ∞ (volume : Measure ℝ), IsHalfPlaneInnerMultiplier φ ∧
        M = halfPlaneModelSpace φ := by
  have : CompleteSpace M := hM_closed.completeSpace_coe
  have hadj_orth : (∀ t : ℝ≥0, ∀ f ∈ M, (halfPlaneMul t).adjoint f ∈ M) ↔
      ∀ t : ℝ≥0, ∀ g ∈ Mᗮ, halfPlaneMul t g ∈ Mᗮ := ⟨fun hinv t g hg f hf ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_left]; exact hg _ (hinv t f hf), fun hinv t f hf ↦ by
    rw [← orthogonal_orthogonal M]; intro g hg
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm,
      inner_right_of_mem_orthogonal hf (hinv t g hg), map_zero]⟩
  rw [hadj_orth, lax_halfPlaneMul_invariant_iff (isClosed_orthogonal M)]; constructor
  · rintro (hbot | ⟨φ, hφ, hrange⟩)
    · exact Or.inl <| by rw [← orthogonal_orthogonal M, hbot, bot_orthogonal_eq_top]
    · exact Or.inr ⟨φ, hφ, by rw [← orthogonal_orthogonal M, hrange, halfPlaneModelSpace_def]⟩
  · rintro (rfl | ⟨φ, hφ, rfl⟩); · exact Or.inl top_orthogonal_eq_bot
    · have : CompleteSpace
          (LinearMap.range (halfPlaneToeplitz φ : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy)) :=
        (isClosed_range_halfPlaneToeplitz_of_isHalfPlaneInnerMultiplier hφ).completeSpace_coe
      exact Or.inr ⟨φ, hφ, by rw [halfPlaneModelSpace_def, orthogonal_orthogonal]⟩

/-- Dual Lax characterization on `TauCeti.HardySpace` via `modelSpace`. -/
theorem adjoint_diskExpMul_invariant_iff {M : Submodule ℂ HardySpace}
    (hM_closed : IsClosed (M : Set HardySpace)) :
    (∀ t : ℝ≥0, ∀ h ∈ M, (diskExpMul t).adjoint h ∈ M) ↔
      M = ⊤ ∨ ∃ θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
        IsInnerMultiplier θ ∧ M = modelSpace θ := by
  let e := cayleyHardyEquiv; let M' : Submodule ℂ HalfPlaneHardy := M.map e.toLinearMap
  have hadj (t : ℝ≥0) (h : HardySpace) : e ((diskExpMul t).adjoint h) =
      (halfPlaneMul t).adjoint (e h) := by rw [adjoint_diskExpMul, adjoint_halfPlaneMul,
    halfPlaneToeplitz_cayleyHardyEquiv, cayleyLinfEquiv_symm_star,
    cayleyLinfEquiv_symm_halfPlaneExpInner]
  have heq : (∀ t : ℝ≥0, ∀ h ∈ M, (diskExpMul t).adjoint h ∈ M) ↔
      ∀ t : ℝ≥0, ∀ g ∈ M', (halfPlaneMul t).adjoint g ∈ M' :=
    ⟨by rintro hinv t _ ⟨h, hh, rfl⟩; exact ⟨_, hinv t h hh, hadj t h⟩,
     fun hinv t h hh ↦ by rcases hinv t (e h) ⟨h, hh, rfl⟩ with ⟨u, hu, he⟩
                          rwa [← e.injective (he.trans (hadj t h).symm)]⟩
  have hmap_inj {N₁ N₂ : Submodule ℂ HardySpace} : N₁.map e.toLinearMap = N₂.map e.toLinearMap ↔
      N₁ = N₂ := (Submodule.map_injective_of_injective e.injective).eq_iff
  rw [heq, adjoint_halfPlaneMul_invariant_iff (isClosed_map_lie e hM_closed),
    show M' = ⊤ ↔ M = ⊤ by
      rw [← hmap_inj]; simp [M', Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]]
  refine or_congr_right ⟨fun ⟨φ, hφ, hEq⟩ ↦ ⟨cayleyLinfEquiv.symm φ,
    (isHalfPlaneInnerMultiplier_iff φ).mp hφ,
    hmap_inj.mp (hEq.trans (halfPlaneModelSpace_eq_map _))⟩, fun ⟨θ, hθ, hEq⟩ ↦
    ⟨cayleyLinfEquiv θ, by rwa [isHalfPlaneInnerMultiplier_iff, cayleyLinfEquiv.symm_apply_apply],
      by rw [hEq, halfPlaneModelSpace_eq_map, cayleyLinfEquiv.symm_apply_apply]⟩⟩

/-! ### Non-Degenerate Concrete Witnesses -/

/-- Positive witness: `laguerreHalfLine 0` ($t \mapsto e^{-t}$) is nonzero in $L^2(0, \infty)$. -/
theorem laguerreHalfLine_zero_ne_zero : laguerreHalfLine 0 ≠ 0 := fun h ↦
  halfPlaneRationalPower_zero_ne_zero <| by rw [← halfLineLaplace_laguerreHalfLine 0, h, map_zero]

/-- Non-degeneracy witness: `halfLineShift 1 (laguerreHalfLine 0) ≠ laguerreHalfLine 0`. -/
theorem halfLineShift_one_laguerre_zero_ne :
    halfLineShift 1 (laguerreHalfLine 0) ≠ laguerreHalfLine 0 := fun h ↦ by
  have h0 := congrArg (fun f : HalfLineL2 ↦ (halfLineLaplace f).halfPlaneFunction 1) h
  rw [halfLineLaplace_halfLineShift, halfPlaneFunction_halfPlaneMul _ _ zero_lt_one,
    halfLineLaplace_laguerreHalfLine 0, halfPlaneFunction_halfPlaneRationalPower 0 zero_lt_one]
    at h0; simp only [zero_add, pow_one, NNReal.coe_one, Complex.ofReal_one, neg_one_mul] at h0
  have hexp_re := congrArg Complex.re <|
    mul_right_cancel₀ (by norm_num : (1 : ℂ) / (1 + 1) ≠ 0) (h0.trans (one_mul _).symm)
  rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp, Complex.exp_ofReal_re, Complex.one_re] at hexp_re
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
end Hardy
