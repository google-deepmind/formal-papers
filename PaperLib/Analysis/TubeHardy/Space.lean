/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.TubeHardy.Defs
public import Mathlib.Analysis.Analytic.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.Pi

/-!
# The Bundled Tube Hardy Space `Complex.TubeHardy p B` ($0 < p < \infty$)

This module packages `Complex.TubeHardy p B`, the space of holomorphic functions on
`Complex.imagTubeDomain B` (normalized to `0` outside `imagTubeDomain B`) with finite $H^p(T_B)$
supremum:

1. **Bundled type and extensionality**: `Complex.TubeHardy`, `FunLike`, `@[ext]`, and
   `TubeHardy.mkOfIsTubeHardy`.
2. **Vector space, quasi-norm, and topology**: `AddCommGroup`, `Module ℂ`, `Module ℝ`,
   `IsScalarTower ℝ ℂ`, `Norm`, quasi-triangle inequalities (`norm_add_rpow_le`, `norm_add_le`,
   `norm_add_le_of_one_le`, `norm_add_le_general`, `norm_sub_le_general`), `UniformSpace`,
   `IsUniformAddGroup`, `ContinuousAdd`, `ContinuousSMul`, `T2Space`, and `Bornology`.
3. **Octant symmetry and vertical shifts**: norm-preserving complex-linear equivalence
   `TubeHardy.octantEquiv σ` and contraction operator `TubeHardy.shiftOp σ hδ`.
4. **Nontrivial positive and negative witnesses**: `Complex.tubeHardyTestFun`,
   `Complex.isTubeHardy_tubeHardyTestFun`, `Complex.TubeHardy.instNontrivialFirstOctant`, and
   `Complex.not_isTubeHardy_const_one`.

## References

* Guantie Deng, Haichou Li, Tao Qian, *Hardy Space Decompositions of $L^p(\mathbb{R}^n)$ for
  $0<p<1$ with Rational Approximation*, arXiv:1711.04918 (2017) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Uniformity

namespace Complex

/-! ### 1. Core API and Extensionality -/

/-- The bundled Hardy space $H^p(T_B)$ of holomorphic functions on `imagTubeDomain B` (normalized to
`0` outside `imagTubeDomain B`) with finite $H^p(T_B)$ quasi-norm. -/
structure TubeHardy {n : ℕ} (p : ℝ) (B : Set (Fin n → ℝ)) where
  /-- Underlying complex-valued function on `ℂⁿ`, normalized to `0` outside `imagTubeDomain B`. -/
  toFun : (Fin n → ℂ) → ℂ
  /-- Membership in `IsTubeHardy p B`. -/
  isTubeHardy' : IsTubeHardy p B toFun
  /-- Normalization outside `imagTubeDomain B`. -/
  eq_zero_of_notMem' : ∀ z, z ∉ imagTubeDomain B → toFun z = 0

namespace TubeHardy

section Core

variable {n : ℕ} {p : ℝ} {B : Set (Fin n → ℝ)}

instance instFunLike : FunLike (TubeHardy p B) (Fin n → ℂ) ℂ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

theorem eq_zero_of_notMem (f : TubeHardy p B) {z : Fin n → ℂ} (hz : z ∉ imagTubeDomain B) :
    f z = 0 :=
  f.eq_zero_of_notMem' z hz

@[ext]
theorem ext {f g : TubeHardy p B} (h : ∀ z ∈ imagTubeDomain B, f z = g z) : f = g :=
  DFunLike.ext f g fun z ↦ by
    by_cases hz : z ∈ imagTubeDomain B
    · exact h z hz
    · rw [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz]

theorem isTubeHardy (f : TubeHardy p B) : IsTubeHardy p B f :=
  f.isTubeHardy'

theorem differentiableOn (f : TubeHardy p B) : DifferentiableOn ℂ f (imagTubeDomain B) :=
  f.isTubeHardy.1

theorem continuousOn (f : TubeHardy p B) : ContinuousOn f (imagTubeDomain B) :=
  f.differentiableOn.continuousOn

theorem analyticOnNhd (hB : IsOpen B) (f : TubeHardy p B) :
    AnalyticOnNhd ℂ f (imagTubeDomain B) :=
  (TauCeti.analyticOnNhd_iff_differentiableOn_of_finiteDimensional
    (isOpen_imagTubeDomain hB)).mpr f.differentiableOn

theorem tubeHardyNormPow_lt_top (f : TubeHardy p B) : tubeHardyNormPow p B f < ⊤ :=
  f.isTubeHardy.2

/-- Construct an element of `TubeHardy p B` from a holomorphic function `f` satisfying
`IsTubeHardy p B f`, extending by `0` outside `imagTubeDomain B`. -/
noncomputable def mkOfIsTubeHardy (f : (Fin n → ℂ) → ℂ) (hf : IsTubeHardy p B f) :
    TubeHardy p B := by
  classical
  exact
    { toFun := fun z ↦ if z ∈ imagTubeDomain B then f z else 0
      isTubeHardy' := hf.congr_imagTubeDomain fun z hz ↦ by simp [hz]
      eq_zero_of_notMem' := fun z hz ↦ by simp [hz] }

@[simp]
theorem mkOfIsTubeHardy_apply_of_mem {f : (Fin n → ℂ) → ℂ} {hf : IsTubeHardy p B f}
    {z : Fin n → ℂ} (hz : z ∈ imagTubeDomain B) :
    mkOfIsTubeHardy f hf z = f z := by
  classical
  dsimp [DFunLike.coe, mkOfIsTubeHardy]
  split_ifs
  rfl

@[simp]
theorem mkOfIsTubeHardy_apply_of_notMem {f : (Fin n → ℂ) → ℂ} {hf : IsTubeHardy p B f}
    {z : Fin n → ℂ} (hz : z ∉ imagTubeDomain B) :
    mkOfIsTubeHardy f hf z = 0 := by
  classical
  dsimp [DFunLike.coe, mkOfIsTubeHardy]
  split_ifs
  rfl

end Core

/-! ### 2. Vector Space, Quasi-Norm, Uniformity, and Bornology -/

section AlgebraAndNorm

variable {n : ℕ} {p : ℝ} {B : Set (Fin n → ℝ)} [Fact (0 < p)]

noncomputable instance instZero : Zero (TubeHardy p B) where
  zero := ⟨0, isTubeHardy_zero Fact.out B, fun _ _ ↦ rfl⟩

@[simp]
theorem zero_apply (z : Fin n → ℂ) : (0 : TubeHardy p B) z = 0 :=
  rfl

noncomputable instance instNeg : Neg (TubeHardy p B) where
  neg f := ⟨fun z ↦ -f z, f.isTubeHardy.neg, fun z hz ↦ by simp [f.eq_zero_of_notMem hz]⟩

omit [Fact (0 < p)] in
@[simp]
theorem neg_apply (f : TubeHardy p B) (z : Fin n → ℂ) : (-f) z = -f z :=
  rfl

noncomputable instance instAdd : Add (TubeHardy p B) where
  add f g := ⟨fun z ↦ f z + g z, f.isTubeHardy.add Fact.out g.isTubeHardy,
    fun z hz ↦ by simp [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz]⟩

@[simp]
theorem add_apply (f g : TubeHardy p B) (z : Fin n → ℂ) : (f + g) z = f z + g z :=
  rfl

noncomputable instance instSub : Sub (TubeHardy p B) where
  sub f g := ⟨fun z ↦ f z - g z, f.isTubeHardy.sub Fact.out g.isTubeHardy,
    fun z hz ↦ by simp [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz]⟩

@[simp]
theorem sub_apply (f g : TubeHardy p B) (z : Fin n → ℂ) : (f - g) z = f z - g z :=
  rfl

noncomputable instance instSMulComplex : SMul ℂ (TubeHardy p B) where
  smul c f := ⟨fun z ↦ c * f z, f.isTubeHardy.smul Fact.out c,
    fun z hz ↦ by simp [f.eq_zero_of_notMem hz]⟩

@[simp]
theorem smul_apply (c : ℂ) (f : TubeHardy p B) (z : Fin n → ℂ) : (c • f) z = c * f z :=
  rfl

noncomputable instance instSMulReal : SMul ℝ (TubeHardy p B) where
  smul r f := (r : ℂ) • f

@[simp]
theorem real_smul_apply (r : ℝ) (f : TubeHardy p B) (z : Fin n → ℂ) :
    (r • f) z = (r : ℂ) * f z :=
  rfl

noncomputable instance instAddCommGroup : AddCommGroup (TubeHardy p B) where
  add_assoc f g h := ext fun z _ ↦ add_assoc _ _ _
  zero_add f := ext fun z _ ↦ zero_add _
  add_zero f := ext fun z _ ↦ add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := ext fun z _ ↦ neg_add_cancel _
  add_comm f g := ext fun z _ ↦ add_comm _ _
  sub_eq_add_neg f g := ext fun z _ ↦ sub_eq_add_neg _ _

noncomputable instance instModuleComplex : Module ℂ (TubeHardy p B) where
  one_smul _ := ext fun _ _ ↦ one_mul _
  mul_smul _ _ _ := ext fun _ _ ↦ mul_assoc _ _ _
  smul_zero _ := ext fun _ _ ↦ mul_zero _
  smul_add _ _ _ := ext fun _ _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext fun _ _ ↦ add_mul _ _ _
  zero_smul _ := ext fun _ _ ↦ zero_mul _

noncomputable instance instModuleReal : Module ℝ (TubeHardy p B) where
  one_smul _ := ext fun _ _ ↦ by simp
  mul_smul _ _ _ := ext fun _ _ ↦ by simp [mul_assoc]
  smul_zero _ := ext fun _ _ ↦ by simp
  smul_add _ _ _ := ext fun _ _ ↦ by simp
  add_smul _ _ _ := ext fun _ _ ↦ by simp [add_mul]
  zero_smul _ := ext fun _ _ ↦ by simp

instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (TubeHardy p B) where
  smul_assoc _ _ _ := ext fun _ _ ↦ by simp [mul_assoc]

/-- The canonical $H^p(T_B)$ quasi-norm on `TubeHardy p B`. -/
noncomputable instance instNorm : Norm (TubeHardy p B) where
  norm f := tubeHardyNorm p B f

omit [Fact (0 < p)] in
theorem norm_def (f : TubeHardy p B) : ‖f‖ = tubeHardyNorm p B f :=
  rfl

omit [Fact (0 < p)] in
theorem norm_nonneg (f : TubeHardy p B) : 0 ≤ ‖f‖ :=
  tubeHardyNorm_nonneg p B f

theorem norm_rpow_eq_toReal (f : TubeHardy p B) :
    ‖f‖ ^ p = (tubeHardyNormPow p B f).toReal :=
  tubeHardyNorm_rpow_eq_toReal Fact.out B f

theorem tubeHardyNormPow_eq_ofReal_norm_rpow (f : TubeHardy p B) :
    tubeHardyNormPow p B f = ENNReal.ofReal (‖f‖ ^ p) :=
  tubeHardyNormPow_eq_ofReal_tubeHardyNorm Fact.out f.tubeHardyNormPow_lt_top

theorem tubeSliceIntegral_le_norm_rpow (f : TubeHardy p B) {y : Fin n → ℝ} (hy : y ∈ B) :
    tubeSliceIntegral p f y ≤ ‖f‖ ^ p :=
  tubeSliceIntegral_le_tubeHardyNorm_rpow Fact.out f.isTubeHardy hy

@[simp]
theorem norm_zero : ‖(0 : TubeHardy p B)‖ = 0 :=
  tubeHardyNorm_zero Fact.out B

omit [Fact (0 < p)] in
@[simp]
theorem norm_neg (f : TubeHardy p B) : ‖-f‖ = ‖f‖ :=
  tubeHardyNorm_neg p B f

theorem norm_sub_rev (f g : TubeHardy p B) : ‖f - g‖ = ‖g - f‖ := by
  rw [← neg_sub g f, norm_neg]

@[simp]
theorem norm_smul (c : ℂ) (f : TubeHardy p B) : ‖c • f‖ = ‖c‖ * ‖f‖ :=
  tubeHardyNorm_const_smul Fact.out c B f

@[simp]
theorem norm_real_smul (r : ℝ) (f : TubeHardy p B) : ‖r • f‖ = |r| * ‖f‖ := by
  change ‖(r : ℂ) • f‖ = |r| * ‖f‖
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- Non-degeneracy of the $H^p(T_B)$ quasi-norm: `‖f‖ = 0 ↔ f = 0`. -/
@[simp]
theorem norm_eq_zero {f : TubeHardy p B} : ‖f‖ = 0 ↔ f = 0 := by
  have hp : 0 < p := Fact.out
  constructor
  · intro hnorm
    have hpow : tubeHardyNormPow p B f = 0 := by
      rw [tubeHardyNormPow_eq_ofReal_norm_rpow f, hnorm, Real.zero_rpow hp.ne',
        ENNReal.ofReal_zero]
    ext z hz
    have hslice : tubeHardyLIntegral p f (fun i ↦ (z i).im) = 0 :=
      le_antisymm (le_trans (tubeHardyLIntegral_le_tubeHardyNormPow f hz) hpow.le) bot_le
    have hcont_f : Continuous (fun x : Fin n → ℝ ↦ tubeSlice f (fun i ↦ (z i).im) x) :=
      f.continuousOn.comp_continuous (continuous_tubePoint_left _) fun _ ↦
        mem_imagTubeDomain_tubePoint_iff.mpr hz
    have hcont : Continuous (fun x : Fin n → ℝ ↦ ‖tubeSlice f (fun i ↦ (z i).im) x‖) :=
      hcont_f.norm
    have hae : ∀ᵐ x : Fin n → ℝ ∂volume, ‖tubeSlice f (fun i ↦ (z i).im) x‖ₑ ^ p = 0 :=
      (lintegral_eq_zero_iff' (hcont_f.measurable.aemeasurable.eNorm.pow_const p)).mp hslice
    have hae_zero : (fun x : Fin n → ℝ ↦ ‖tubeSlice f (fun i ↦ (z i).im) x‖) =ᵐ[volume] 0 :=
      hae.mono fun x hx ↦ by
        by_contra hne
        have hpos : 0 < ‖tubeSlice f (fun i ↦ (z i).im) x‖ₑ :=
          eNorm_pos.mpr (_root_.norm_ne_zero_iff.mp hne)
        exact (ENNReal.rpow_pos hpos eNorm_ne_top).ne' hx
    have hall : (fun x : Fin n → ℝ ↦ ‖tubeSlice f (fun i ↦ (z i).im) x‖) = 0 :=
      (hcont.ae_eq_iff_eq (μ := volume) continuous_const).mp hae_zero
    have hpt := _root_.norm_eq_zero.mp (congrFun hall (fun i ↦ (z i).re))
    rwa [tubeSlice_apply, tubePoint_re_im] at hpt
  · rintro rfl; exact norm_zero

/-- Subadditivity of `‖·‖ ^ p` for `0 < p ≤ 1`. -/
theorem norm_add_rpow_le (hp1 : p ≤ 1) (f g : TubeHardy p B) :
    ‖f + g‖ ^ p ≤ ‖f‖ ^ p + ‖g‖ ^ p := by
  have hp : 0 < p := Fact.out
  rw [norm_rpow_eq_toReal, norm_rpow_eq_toReal, norm_rpow_eq_toReal,
    ← ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
    ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (f + g).tubeHardyNormPow_lt_top.ne,
    ENNReal.ofReal_toReal f.tubeHardyNormPow_lt_top.ne,
    ENNReal.ofReal_toReal g.tubeHardyNormPow_lt_top.ne]
  exact tubeHardyNormPow_add_le_of_le_one hp hp1 B
    (fun _ hy ↦ f.isTubeHardy.aestronglyMeasurable_tubeSlice hy) g

/-- Quasi-triangle inequality for `0 < p ≤ 1`: `‖f + g‖ ≤ 2 ^ (1 / p - 1) * (‖f‖ + ‖g‖)`. -/
theorem norm_add_le (hp1 : p ≤ 1) (f g : TubeHardy p B) :
    ‖f + g‖ ≤ (2 : ℝ) ^ (1 / p - 1) * (‖f‖ + ‖g‖) := by
  have hp : 0 < p := Fact.out
  have hconc : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (a + b) ^ (1 / p) ≤ (2 : ℝ) ^ (1 / p - 1) * (a ^ (1 / p) + b ^ (1 / p)) := by
    intro a b ha hb
    lift a to NNReal using ha; lift b to NNReal using hb
    have h1p : 1 ≤ 1 / p := (one_le_div hp).mpr hp1
    exact mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow a b h1p
  calc
    ‖f + g‖ = (‖f + g‖ ^ p) ^ (1 / p) := by
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
    _ ≤ (‖f‖ ^ p + ‖g‖ ^ p) ^ (1 / p) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) (norm_add_rpow_le hp1 f g)
        (by positivity)
    _ ≤ (2 : ℝ) ^ (1 / p - 1) * ((‖f‖ ^ p) ^ (1 / p) + (‖g‖ ^ p) ^ (1 / p)) :=
      hconc _ _ (Real.rpow_nonneg (norm_nonneg f) p) (Real.rpow_nonneg (norm_nonneg g) p)
    _ = (2 : ℝ) ^ (1 / p - 1) * (‖f‖ + ‖g‖) := by
      rw [← Real.rpow_mul (norm_nonneg f), ← Real.rpow_mul (norm_nonneg g),
        mul_one_div_cancel hp.ne', Real.rpow_one, Real.rpow_one]

/-- Triangle inequality for `1 ≤ p`: `‖f + g‖ ≤ ‖f‖ + ‖g‖` (via `eLpNorm_add_le` on each slice).
-/
theorem norm_add_le_of_one_le (hp1 : 1 ≤ p) (f g : TubeHardy p B) :
    ‖f + g‖ ≤ ‖f‖ + ‖g‖ := by
  have hp : 0 < p := Fact.out
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : 1 ≤ q := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp1
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hqtop : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpow_le : ‖f + g‖ ^ p ≤ (‖f‖ + ‖g‖) ^ p := by
    rw [norm_rpow_eq_toReal, ← ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg
      (add_nonneg (norm_nonneg f) (norm_nonneg g)) p),
      ENNReal.ofReal_toReal (f + g).tubeHardyNormPow_lt_top.ne]
    refine iSup₂_le fun y hy ↦ ?_
    have hel_eq : ∀ h : TubeHardy p B,
        eLpNorm (tubeSlice h y) q volume ^ p = tubeHardyLIntegral p h y := fun h ↦ by
      have hm := h.isTubeHardy.aestronglyMeasurable_tubeSlice hy
      rw [eLpNorm_eq_eLpNorm' hq0 hqtop hm, eLpNorm', ENNReal.toReal_ofReal hp.le,
        ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
      rfl
    have hel_sum : eLpNorm (tubeSlice (f + g) y) q volume ≤
        eLpNorm (tubeSlice f y) q volume + eLpNorm (tubeSlice g y) q volume := by
      have hcongr : tubeSlice (f + g) y = tubeSlice f y + tubeSlice g y := rfl
      rw [hcongr]
      exact eLpNorm_add_le hq1
    have hnorm_sum : eLpNorm (tubeSlice f y) q volume + eLpNorm (tubeSlice g y) q volume ≤
        ENNReal.ofReal (‖f‖ + ‖g‖) := by
      rw [ENNReal.ofReal_add (norm_nonneg f) (norm_nonneg g)]
      refine add_le_add ?_ ?_
      · rw [← ENNReal.rpow_le_rpow_iff hp, hel_eq f,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg f) hp.le,
          ← f.tubeHardyNormPow_eq_ofReal_norm_rpow]
        exact tubeHardyLIntegral_le_tubeHardyNormPow f hy
      · rw [← ENNReal.rpow_le_rpow_iff hp, hel_eq g,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg g) hp.le,
          ← g.tubeHardyNormPow_eq_ofReal_norm_rpow]
        exact tubeHardyLIntegral_le_tubeHardyNormPow g hy
    calc
      tubeHardyLIntegral p (f + g) y
          = eLpNorm (tubeSlice (f + g) y) q volume ^ p := (hel_eq (f + g)).symm
      _ ≤ (ENNReal.ofReal (‖f‖ + ‖g‖)) ^ p := ENNReal.rpow_le_rpow (hel_sum.trans hnorm_sum) hp.le
      _ = ENNReal.ofReal ((‖f‖ + ‖g‖) ^ p) :=
          ENNReal.ofReal_rpow_of_nonneg (add_nonneg (norm_nonneg f) (norm_nonneg g)) hp.le
  calc
    ‖f + g‖ = (‖f + g‖ ^ p) ^ (1 / p) := by
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
    _ ≤ ((‖f‖ + ‖g‖) ^ p) ^ (1 / p) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hpow_le (by positivity)
    _ = ‖f‖ + ‖g‖ := by
      rw [← Real.rpow_mul (add_nonneg (norm_nonneg f) (norm_nonneg g)),
        mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Unified quasi-triangle inequality on `TubeHardy p B` for all `0 < p`:
`‖f + g‖ ≤ max 2 (2 ^ (1 / p - 1)) * (‖f‖ + ‖g‖)`. -/
theorem norm_add_le_general (f g : TubeHardy p B) :
    ‖f + g‖ ≤ max 2 ((2 : ℝ) ^ (1 / p - 1)) * (‖f‖ + ‖g‖) := by
  rcases le_or_gt p 1 with hp1 | hp1
  · exact (norm_add_le hp1 f g).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg (norm_nonneg f) (norm_nonneg g)))
  · exact (norm_add_le_of_one_le hp1.le f g).trans <| by
      have h1 : 1 ≤ max 2 ((2 : ℝ) ^ (1 / p - 1)) := by
        linarith [le_max_left (2 : ℝ) ((2 : ℝ) ^ (1 / p - 1))]
      exact le_mul_of_one_le_left (add_nonneg (norm_nonneg f) (norm_nonneg g)) h1

/-- Three-point quasi-triangle inequality on `TubeHardy p B`. -/
theorem norm_sub_le_general (f g h : TubeHardy p B) :
    ‖f - h‖ ≤ max 2 ((2 : ℝ) ^ (1 / p - 1)) * (‖f - g‖ + ‖g - h‖) := by
  have hEq : f - h = (f - g) + (g - h) := by abel
  rw [hEq]
  exact norm_add_le_general (f - g) (g - h)

omit [Fact (0 < p)] in
private lemma quasiConst_pos (q : ℝ) : 0 < max 2 ((2 : ℝ) ^ (1 / q - 1)) :=
  lt_of_lt_of_le zero_lt_two (le_max_left _ _)

private lemma norm_add_lt_of_lt_half {a : ℝ} {f g : TubeHardy p B}
    (hf : ‖f‖ < a / (2 * max 2 ((2 : ℝ) ^ (1 / p - 1))))
    (hg : ‖g‖ < a / (2 * max 2 ((2 : ℝ) ^ (1 / p - 1)))) :
    ‖f + g‖ < a := by
  set K : ℝ := max 2 ((2 : ℝ) ^ (1 / p - 1))
  have hK : 0 < K := quasiConst_pos p
  calc
    ‖f + g‖ ≤ K * (‖f‖ + ‖g‖) := norm_add_le_general f g
    _ < K * (a / (2 * K) + a / (2 * K)) := mul_lt_mul_of_pos_left (add_lt_add hf hg) hK
    _ = a := by field_simp [hK.ne']; ring

private lemma uniformityFilter_hasBasis :
    (⨅ ε ∈ Set.Ioi (0 : ℝ),
        Filter.principal {x : TubeHardy p B × TubeHardy p B | ‖x.1 - x.2‖ < ε}).HasBasis
      (fun ε : ℝ ↦ 0 < ε)
      (fun ε ↦ {x : TubeHardy p B × TubeHardy p B | ‖x.1 - x.2‖ < ε}) := by
  have h :
      (⨅ ε ∈ Set.Ioi (0 : ℝ),
          Filter.principal {x : TubeHardy p B × TubeHardy p B | ‖x.1 - x.2‖ < ε}).HasBasis
        (fun ε : ℝ ↦ ε ∈ Set.Ioi (0 : ℝ))
        (fun ε ↦ {x : TubeHardy p B × TubeHardy p B | ‖x.1 - x.2‖ < ε}) :=
    Filter.hasBasis_biInf_principal
      (fun ε₁ hε₁ ε₂ hε₂ ↦ ⟨min ε₁ ε₂, Set.mem_Ioi.mpr (lt_min hε₁ hε₂),
        fun _ hx ↦ lt_of_lt_of_le (show ‖_ - _‖ < min ε₁ ε₂ from hx) (min_le_left _ _),
        fun _ hx ↦ lt_of_lt_of_le (show ‖_ - _‖ < min ε₁ ε₂ from hx) (min_le_right _ _)⟩)
      ⟨(1 : ℝ), Set.mem_Ioi.mpr zero_lt_one⟩
  simpa only [Set.mem_Ioi] using h

/-- The canonical quasi-norm uniformity on `TubeHardy p B`. -/
noncomputable instance instUniformSpace : UniformSpace (TubeHardy p B) :=
  UniformSpace.ofCore <| UniformSpace.Core.mk'
    (⨅ ε ∈ Set.Ioi (0 : ℝ),
      Filter.principal {x : TubeHardy p B × TubeHardy p B | ‖x.1 - x.2‖ < ε})
    (fun s hs f ↦ by
      rcases (uniformityFilter_hasBasis (p := p) (B := B)).mem_iff.mp hs with ⟨ε, hε, hsub⟩
      exact hsub (by simpa [sub_self] using hε))
    (fun s hs ↦ by
      rcases (uniformityFilter_hasBasis (p := p) (B := B)).mem_iff.mp hs with ⟨ε, hε, hsub⟩
      refine (uniformityFilter_hasBasis (p := p) (B := B)).mem_iff.mpr ⟨ε, hε, fun x hx ↦ hsub ?_⟩
      change ‖x.2 - x.1‖ < ε
      rwa [norm_sub_rev])
    (fun s hs ↦ by
      rcases (uniformityFilter_hasBasis (p := p) (B := B)).mem_iff.mp hs with ⟨ε, hε, hsub⟩
      set δ : ℝ := ε / (2 * max 2 ((2 : ℝ) ^ (1 / p - 1)))
      refine ⟨{x | ‖x.1 - x.2‖ < δ},
        (uniformityFilter_hasBasis (p := p) (B := B)).mem_iff.mpr
          ⟨δ, div_pos hε (mul_pos zero_lt_two (quasiConst_pos p)), subset_rfl⟩, ?_⟩
      rintro ⟨f, h⟩ ⟨g, hfg, hgh⟩
      refine hsub ?_
      change ‖f - h‖ < ε
      have hEq : f - h = (f - g) + (g - h) := by abel
      rw [hEq]
      exact norm_add_lt_of_lt_half hfg hgh)

theorem uniformity_hasBasis :
    (𝓤 (TubeHardy p B)).HasBasis (fun ε : ℝ ↦ 0 < ε)
      (fun ε ↦ {x : TubeHardy p B × TubeHardy p B | ‖x.1 - x.2‖ < ε}) :=
  uniformityFilter_hasBasis

theorem nhds_hasBasis (f : TubeHardy p B) :
    (𝓝 f).HasBasis (fun ε : ℝ ↦ 0 < ε) (fun ε ↦ {g : TubeHardy p B | ‖f - g‖ < ε}) := by
  rw [nhds_eq_comap_uniformity]
  exact uniformity_hasBasis.comap (Prod.mk f)

instance instIsUniformAddGroup : IsUniformAddGroup (TubeHardy p B) where
  uniformContinuous_sub := by
    rw [UniformContinuous, uniformity_prod_eq_prod, Filter.tendsto_map'_iff,
      Filter.HasBasis.tendsto_iff uniformity_hasBasis.prod_self uniformity_hasBasis]
    intro ε hε
    refine ⟨ε / (2 * max 2 ((2 : ℝ) ^ (1 / p - 1))),
      div_pos hε (mul_pos zero_lt_two (quasiConst_pos p)), ?_⟩
    rintro ⟨⟨f₁, f₂⟩, ⟨g₁, g₂⟩⟩ ⟨hf, hg⟩
    change ‖(f₁ - g₁) - (f₂ - g₂)‖ < ε
    have hEq : (f₁ - g₁) - (f₂ - g₂) = (f₁ - f₂) + -(g₁ - g₂) := by abel
    rw [hEq]
    exact norm_add_lt_of_lt_half hf (by rw [norm_neg]; exact hg)

instance instContinuousAdd : ContinuousAdd (TubeHardy p B) :=
  ⟨uniformContinuous_add.continuous⟩

instance instContinuousSMulComplex : ContinuousSMul ℂ (TubeHardy p B) where
  continuous_smul := by
    rw [continuous_iff_continuousAt]
    rintro ⟨c₀, f₀⟩
    rw [ContinuousAt, nhds_prod_eq, Filter.HasBasis.tendsto_iff
      (Metric.nhds_basis_ball.prod (nhds_hasBasis f₀)) (nhds_hasBasis (c₀ • f₀))]
    intro ε hε
    set K : ℝ := max 2 ((2 : ℝ) ^ (1 / p - 1))
    have hK : 0 < K := quasiConst_pos p
    have hf0 : 0 < ‖f₀‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg f₀) zero_lt_one
    have hc0 : 0 < 1 + ‖c₀‖ := add_pos_of_pos_of_nonneg zero_lt_one (_root_.norm_nonneg c₀)
    set δ₁ : ℝ := min 1 (ε / (2 * K * (‖f₀‖ + 1)))
    set δ₂ : ℝ := ε / (2 * K * (1 + ‖c₀‖))
    refine ⟨(δ₁, δ₂), ⟨lt_min zero_lt_one (div_pos hε (mul_pos (mul_pos zero_lt_two hK) hf0)),
      div_pos hε (mul_pos (mul_pos zero_lt_two hK) hc0)⟩, ?_⟩
    rintro ⟨c, f⟩ ⟨hc, hf⟩
    have hc_dist : ‖c - c₀‖ < δ₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hc
    have hc_bound : ‖c‖ < 1 + ‖c₀‖ := by
      have htri : ‖c‖ ≤ ‖c - c₀‖ + ‖c₀‖ := by
        simpa [sub_add_cancel] using _root_.norm_add_le (c - c₀) c₀
      linarith [lt_of_lt_of_le hc_dist (min_le_left _ _)]
    have h1 : ‖(c₀ - c) • f₀‖ < ε / (2 * K) := by
      rw [norm_smul, _root_.norm_sub_rev c₀ c]
      calc
        ‖c - c₀‖ * ‖f₀‖ ≤ ‖c - c₀‖ * (‖f₀‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (_root_.norm_nonneg _)
        _ < (ε / (2 * K * (‖f₀‖ + 1))) * (‖f₀‖ + 1) :=
          mul_lt_mul_of_pos_right (lt_of_lt_of_le hc_dist (min_le_right _ _)) hf0
        _ = ε / (2 * K) := by field_simp [hK.ne', hf0.ne']
    have h2 : ‖c • (f₀ - f)‖ < ε / (2 * K) := by
      rw [norm_smul]
      calc
        ‖c‖ * ‖f₀ - f‖ ≤ (1 + ‖c₀‖) * ‖f₀ - f‖ :=
          mul_le_mul_of_nonneg_right hc_bound.le (norm_nonneg _)
        _ < (1 + ‖c₀‖) * δ₂ := mul_lt_mul_of_pos_left hf hc0
        _ = ε / (2 * K) := by dsimp [δ₂]; field_simp [hK.ne', hc0.ne']
    change ‖c₀ • f₀ - c • f‖ < ε
    have hsplit : c₀ • f₀ - c • f = (c₀ - c) • f₀ + c • (f₀ - f) :=
      ext fun z _ ↦ by simp only [sub_apply, add_apply, smul_apply]; ring
    rw [hsplit]
    exact norm_add_lt_of_lt_half h1 h2

instance instContinuousSMulReal : ContinuousSMul ℝ (TubeHardy p B) where
  continuous_smul := by
    have hcomp :
        (fun x : ℝ × TubeHardy p B ↦ x.1 • x.2) =
          (fun y : ℂ × TubeHardy p B ↦ y.1 • y.2) ∘
            (fun x : ℝ × TubeHardy p B ↦ ((x.1 : ℂ), x.2)) := by
      ext ⟨r, f⟩ z; rfl
    rw [hcomp]
    exact continuous_smul.comp ((Complex.continuous_ofReal.comp continuous_fst).prodMk
      continuous_snd)

instance instT2Space : T2Space (TubeHardy p B) := by
  rw [t2Space_iff_disjoint_nhds]
  intro f g hfg
  have hpos : 0 < ‖f - g‖ :=
    lt_of_le_of_ne (norm_nonneg _) (Ne.symm (mt norm_eq_zero.mp (sub_ne_zero.mpr hfg)))
  set δ : ℝ := ‖f - g‖ / (2 * max 2 ((2 : ℝ) ^ (1 / p - 1)))
  have hδ : 0 < δ := div_pos hpos (mul_pos zero_lt_two (quasiConst_pos p))
  refine Filter.disjoint_iff.mpr ⟨{h | ‖f - h‖ < δ}, (nhds_hasBasis f).mem_of_mem hδ,
    {h | ‖g - h‖ < δ}, (nhds_hasBasis g).mem_of_mem hδ, Set.disjoint_left.mpr fun h hfh hgh ↦ ?_⟩
  have hEq : f - g = (f - h) + (h - g) := by abel
  have hlt : ‖(f - h) + (h - g)‖ < ‖f - g‖ :=
    norm_add_lt_of_lt_half hfh (by rw [norm_sub_rev]; exact hgh)
  rw [← hEq] at hlt
  exact lt_irrefl _ hlt

private lemma norm_sub_le_of_chain {C₁ C₂ : ℝ} {f f₁ f₂ g : TubeHardy p B}
    (h1 : ‖f - f₁‖ ≤ C₁) (h2 : ‖f₂ - g‖ ≤ C₂) :
    ‖f - g‖ ≤ max 2 ((2 : ℝ) ^ (1 / p - 1)) *
      (C₁ + max 2 ((2 : ℝ) ^ (1 / p - 1)) * (‖f₁ - f₂‖ + C₂)) := by
  set K : ℝ := max 2 ((2 : ℝ) ^ (1 / p - 1))
  have hK : 0 ≤ K := (quasiConst_pos p).le
  calc
    ‖f - g‖ ≤ K * (‖f - f₁‖ + ‖f₁ - g‖) := norm_sub_le_general f f₁ g
    _ ≤ K * (C₁ + K * (‖f₁ - f₂‖ + ‖f₂ - g‖)) := by gcongr; exact norm_sub_le_general f₁ f₂ g
    _ ≤ K * (C₁ + K * (‖f₁ - f₂‖ + C₂)) := by gcongr

/-- The canonical quasi-norm bornology on `TubeHardy p B`. -/
noncomputable instance instBornology : Bornology (TubeHardy p B) :=
  Bornology.ofBounded
    {s : Set (TubeHardy p B) | ∃ C : ℝ, ∀ f ∈ s, ∀ g ∈ s, ‖f - g‖ ≤ C}
    ⟨0, by simp⟩
    (fun _ ⟨C, hC⟩ _ hsub ↦ ⟨C, fun f hf g hg ↦ hC f (hsub hf) g (hsub hg)⟩)
    (fun s₁ ⟨C₁, hC₁⟩ s₂ ⟨C₂, hC₂⟩ ↦ by
      rcases s₁.eq_empty_or_nonempty with rfl | ⟨f₁, hf₁⟩
      · exact ⟨C₂, by simpa using hC₂⟩
      rcases s₂.eq_empty_or_nonempty with rfl | ⟨f₂, hf₂⟩
      · exact ⟨C₁, by simpa using hC₁⟩
      set K : ℝ := max 2 ((2 : ℝ) ^ (1 / p - 1))
      refine ⟨max (max C₁ C₂) (K * (C₁ + K * (‖f₁ - f₂‖ + C₂))), fun f hf g hg ↦ ?_⟩
      rcases hf with hf | hf <;> rcases hg with hg | hg
      · exact (hC₁ f hf g hg).trans ((le_max_left _ _).trans (le_max_left _ _))
      · exact (norm_sub_le_of_chain (hC₁ f hf f₁ hf₁) (hC₂ f₂ hf₂ g hg)).trans (le_max_right _ _)
      · rw [norm_sub_rev]
        exact (norm_sub_le_of_chain (hC₁ g hg f₁ hf₁) (hC₂ f₂ hf₂ f hf)).trans (le_max_right _ _)
      · exact (hC₂ f hf g hg).trans ((le_max_right _ _).trans (le_max_left _ _)))
    (fun f ↦ ⟨0, fun g hg h hh ↦ by
      rw [Set.mem_singleton_iff.mp hg, Set.mem_singleton_iff.mp hh, sub_self, norm_zero]⟩)

theorem isBounded_iff {s : Set (TubeHardy p B)} :
    Bornology.IsBounded s ↔ ∃ C : ℝ, ∀ f ∈ s, ∀ g ∈ s, ‖f - g‖ ≤ C := by
  simp [Bornology.isBounded_def]

end AlgebraAndNorm

/-! ### 3. Octant Symmetry and Vertical Shift Operators -/

section OctantEquivAndShift

variable {n : ℕ} {p : ℝ} [Fact (0 < p)]

/-- Norm-preserving complex-linear equivalence between `TubeHardy p (octantCone σ)` and
`TubeHardy p (firstOctant n)` induced by coordinate sign reflection `octantReflect σ`. -/
noncomputable def octantEquiv (σ : Fin n → Bool) :
    TubeHardy p (octantCone σ) ≃ₗ[ℂ] TubeHardy p (firstOctant n) where
  toFun f := mkOfIsTubeHardy (fun w ↦ f (octantReflect σ w))
    ((isTubeHardy_comp_octantReflect_iff σ _).mp <| by
      simpa only [octantReflect_involutive] using f.isTubeHardy)
  map_add' _ _ := ext fun _ hw ↦ by simp [hw]
  map_smul' _ _ := ext fun _ hw ↦ by simp [hw]
  invFun g := mkOfIsTubeHardy (fun z ↦ g (octantReflect σ z))
    ((isTubeHardy_comp_octantReflect_iff σ g).mpr g.isTubeHardy)
  left_inv f := ext fun z hz ↦ by
    have hz' : octantReflect σ z ∈ imagTubeDomain (firstOctant n) :=
      (octantReflect_mem_imagTubeDomain_firstOctant_iff σ z).mpr hz
    simp [hz, hz']
  right_inv g := ext fun w hw ↦ by
    have hw' : octantReflect σ w ∈ imagTubeDomain (octantCone σ) := by
      rw [← octantReflect_mem_imagTubeDomain_firstOctant_iff σ, octantReflect_involutive]
      exact hw
    simp [hw, hw']

@[simp]
theorem octantEquiv_apply_of_mem (σ : Fin n → Bool) (f : TubeHardy p (octantCone σ))
    {w : Fin n → ℂ} (hw : w ∈ imagTubeDomain (firstOctant n)) :
    octantEquiv σ f w = f (octantReflect σ w) := by
  dsimp [octantEquiv]
  exact mkOfIsTubeHardy_apply_of_mem hw

@[simp]
theorem octantEquiv_symm_apply_of_mem (σ : Fin n → Bool) (g : TubeHardy p (firstOctant n))
    {z : Fin n → ℂ} (hz : z ∈ imagTubeDomain (octantCone σ)) :
    (octantEquiv σ).symm g z = g (octantReflect σ z) := by
  dsimp [octantEquiv]
  exact mkOfIsTubeHardy_apply_of_mem hz

@[simp]
theorem norm_octantEquiv (σ : Fin n → Bool) (f : TubeHardy p (octantCone σ)) :
    ‖octantEquiv σ f‖ = ‖f‖ := by
  change tubeHardyNorm p (firstOctant n) (octantEquiv σ f) = tubeHardyNorm p (octantCone σ) f
  have hcongr1 : tubeHardyNorm p (firstOctant n) (octantEquiv σ f) =
      tubeHardyNorm p (firstOctant n) (fun w ↦ f (octantReflect σ w)) :=
    tubeHardyNorm_congr_imagTubeDomain fun _ hw ↦ octantEquiv_apply_of_mem σ f hw
  rw [hcongr1, ← tubeHardyNorm_comp_octantReflect p σ (fun w ↦ f (octantReflect σ w))]
  simp only [octantReflect_involutive]

/-- Vertical shift operator `f ↦ (z ↦ f (z + i δ))` on `TubeHardy p (octantCone σ)` for
`δ ∈ closure (octantCone σ)`. -/
noncomputable def shiftOp (σ : Fin n → Bool) {δ : Fin n → ℝ}
    (hδ : δ ∈ closure (octantCone σ)) :
    TubeHardy p (octantCone σ) →ₗ[ℂ] TubeHardy p (octantCone σ) where
  toFun f := mkOfIsTubeHardy (fun z ↦ f (z + fun i ↦ (δ i : ℂ) * Complex.I))
    (f.isTubeHardy.shift fun y hy i ↦ by
      have hyi := hy i
      have hδi := (mem_closure_octantCone_iff.mp hδ) i
      rw [Pi.add_apply, mul_add]
      linarith)
  map_add' _ _ := ext fun _ hz ↦ by simp [hz]
  map_smul' _ _ := ext fun _ hz ↦ by simp [hz]

@[simp]
theorem shiftOp_apply_of_mem (σ : Fin n → Bool) {δ : Fin n → ℝ}
    (hδ : δ ∈ closure (octantCone σ)) (f : TubeHardy p (octantCone σ)) {z : Fin n → ℂ}
    (hz : z ∈ imagTubeDomain (octantCone σ)) :
    shiftOp σ hδ f z = f (z + fun i ↦ (δ i : ℂ) * Complex.I) := by
  dsimp [shiftOp]
  exact mkOfIsTubeHardy_apply_of_mem hz

theorem norm_shiftOp_le (σ : Fin n → Bool) {δ : Fin n → ℝ}
    (hδ : δ ∈ closure (octantCone σ)) (f : TubeHardy p (octantCone σ)) :
    ‖shiftOp σ hδ f‖ ≤ ‖f‖ := by
  have hp : 0 < p := Fact.out
  rw [norm_def, norm_def, tubeHardyNorm_def, tubeHardyNorm_def]
  refine Real.rpow_le_rpow ENNReal.toReal_nonneg ?_ (by positivity)
  refine ENNReal.toReal_mono f.tubeHardyNormPow_lt_top.ne ?_
  rw [tubeHardyNormPow_congr_imagTubeDomain (G := fun z ↦ f (z + fun i ↦ (δ i : ℂ) * Complex.I))
    (fun z hz ↦ shiftOp_apply_of_mem σ hδ f hz)]
  exact tubeHardyNormPow_shift_le (fun y hy i ↦ by
    have hyi := hy i
    have hδi := (mem_closure_octantCone_iff.mp hδ) i
    rw [Pi.add_apply, mul_add]
    linarith) f

end OctantEquivAndShift

end TubeHardy

/-! ### 4. Positive and Negative Witnesses -/

section Witnesses

/-- Standard rational test function $\prod_{i=1}^n (z_i + i)^{-m}$ on $\mathbb{C}^n$. -/
noncomputable def tubeHardyTestFun (n m : ℕ) (z : Fin n → ℂ) : ℂ :=
  ∏ i : Fin n, ((z i + Complex.I) ^ m)⁻¹

theorem tubeHardyTestFun_def (n m : ℕ) (z : Fin n → ℂ) :
    tubeHardyTestFun n m z = ∏ i : Fin n, ((z i + Complex.I) ^ m)⁻¹ :=
  rfl

private lemma norm_tubePoint_add_I_eq (x y : ℝ) :
    ‖((x : ℂ) + (y : ℂ) * Complex.I) + Complex.I‖ = Real.sqrt (x ^ 2 + (y + 1) ^ 2) := by
  have h1 : ((x : ℂ) + (y : ℂ) * Complex.I) + Complex.I =
      (x : ℂ) + ((y + 1 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, Complex.norm_def, Complex.normSq_apply]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, sq]

private lemma integrable_tubeSlice_oneD_testFun {p : ℝ} {m : ℕ}
    (hm : 1 < (m : ℝ) * p) {y : ℝ} (hy : 0 < y) :
    Integrable (fun x : ℝ ↦ (Real.sqrt (x ^ 2 + (y + 1) ^ 2) ^ m)⁻¹ ^ p) := by
  have hpow_eq : ∀ x : ℝ, (Real.sqrt (x ^ 2 + (y + 1) ^ 2) ^ m)⁻¹ ^ p =
      (x ^ 2 + (y + 1) ^ 2) ^ (-((m : ℝ) * p / 2)) := fun x ↦ by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hle : ∀ x : ℝ, (Real.sqrt (x ^ 2 + (y + 1) ^ 2) ^ m)⁻¹ ^ p ≤
      (1 + x ^ 2) ^ (-((m : ℝ) * p / 2)) := fun x ↦ by
    have hge_sq : 1 + x ^ 2 ≤ x ^ 2 + (y + 1) ^ 2 := by nlinarith [sq_nonneg y]
    rw [hpow_eq x, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      inv_le_inv₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_pos_of_pos (by positivity) _)]
    exact Real.rpow_le_rpow (by positivity) hge_sq (by positivity)
  have hint : Integrable (fun x : ℝ ↦ (1 + x ^ 2) ^ (-((m : ℝ) * p / 2))) :=
    TauCeti.integrable_one_add_sq_rpow (by linarith)
  refine hint.mono' ?_ (Eventually.of_forall fun x ↦ ?_)
  · have hc : Continuous (fun x : ℝ ↦ (x ^ 2 + (y + 1) ^ 2) ^ (-((m : ℝ) * p / 2))) :=
      Continuous.rpow_const (by fun_prop) fun x ↦ Or.inl (by positivity)
    rw [show (fun x : ℝ ↦ (Real.sqrt (x ^ 2 + (y + 1) ^ 2) ^ m)⁻¹ ^ p) =
      fun x ↦ (x ^ 2 + (y + 1) ^ 2) ^ (-((m : ℝ) * p / 2)) from funext hpow_eq]
    exact hc.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg
      (inv_nonneg.mpr (pow_nonneg (Real.sqrt_nonneg _) m)) p)]
    exact hle x

private lemma differentiableOn_finset_prod' {n : ℕ} {ι : Type*} {s : Set (Fin n → ℂ)}
    (t : Finset ι) {g : ι → (Fin n → ℂ) → ℂ} (hg : ∀ i ∈ t, DifferentiableOn ℂ (g i) s) :
    DifferentiableOn ℂ (fun z ↦ ∏ i ∈ t, g i z) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | insert i t hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hg i (Finset.mem_insert_self i t)).mul
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- Positive non-vacuity witness: `tubeHardyTestFun n m` belongs to `IsTubeHardy p (firstOctant n)`
whenever `0 < p` and `1 < (m : ℝ) * p`. -/
theorem isTubeHardy_tubeHardyTestFun {n m : ℕ} {p : ℝ} (hp : 0 < p) (hm : 1 < (m : ℝ) * p) :
    IsTubeHardy p (firstOctant n) (tubeHardyTestFun n m) := by
  have hdiff : DifferentiableOn ℂ (tubeHardyTestFun n m) (imagTubeDomain (firstOctant n)) := by
    refine differentiableOn_finset_prod' Finset.univ fun i _ ↦ ?_
    refine (((differentiable_apply i).add (differentiable_const Complex.I)).differentiableOn.pow
      m).inv fun z hz ↦ pow_ne_zero m fun h0 ↦ ?_
    have him := congrArg Complex.im h0
    have hpos : 0 < (z i).im := (mem_firstOctant_iff.mp hz) i
    simp at him
    linarith
  have hC_nn : 0 ≤ ∫ x : ℝ, (1 + x ^ 2) ^ (-((m : ℝ) * p / 2)) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  have hbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ firstOctant n,
      Integrable (fun x : Fin n → ℝ ↦ ‖tubeSlice (tubeHardyTestFun n m) y x‖ ^ p) ∧
        tubeSliceIntegral p (tubeHardyTestFun n m) y ≤ M := by
    refine ⟨(∫ x : ℝ, (1 + x ^ 2) ^ (-((m : ℝ) * p / 2))) ^ n, pow_nonneg hC_nn n, fun y hy ↦ ?_⟩
    have hy_pos : ∀ i : Fin n, 0 < y i := mem_firstOctant_iff.mp hy
    have hfactor : ∀ x : Fin n → ℝ,
        ‖tubeSlice (tubeHardyTestFun n m) y x‖ ^ p =
          ∏ i : Fin n, (Real.sqrt (x i ^ 2 + (y i + 1) ^ 2) ^ m)⁻¹ ^ p := fun x ↦ by
      rw [tubeSlice_apply, tubeHardyTestFun_def, norm_prod,
        ← Real.finsetProd_rpow Finset.univ _ (fun _ _ ↦ norm_nonneg _)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [norm_inv, norm_pow, tubePoint_apply, norm_tubePoint_add_I_eq]
    simp_rw [hfactor]
    have hcoord : ∀ i : Fin n,
        Integrable (fun x : ℝ ↦ (Real.sqrt (x ^ 2 + (y i + 1) ^ 2) ^ m)⁻¹ ^ p) := fun i ↦
      integrable_tubeSlice_oneD_testFun hm (hy_pos i)
    have hint_pi : Integrable (fun x : Fin n → ℝ ↦
        ∏ i : Fin n, (Real.sqrt (x i ^ 2 + (y i + 1) ^ 2) ^ m)⁻¹ ^ p) volume := by
      rw [MeasureTheory.volume_pi]
      exact Integrable.fintype_prod hcoord
    refine ⟨hint_pi, ?_⟩
    rw [tubeSliceIntegral_def]
    simp_rw [hfactor]
    rw [MeasureTheory.volume_pi, integral_fintype_prod_eq_prod
      (fun i (x : ℝ) ↦ (Real.sqrt (x ^ 2 + (y i + 1) ^ 2) ^ m)⁻¹ ^ p)]
    have h_nn : ∀ i : Fin n,
        0 ≤ ∫ x : ℝ, (Real.sqrt (x ^ 2 + (y i + 1) ^ 2) ^ m)⁻¹ ^ p := fun i ↦
      integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
    have hprod_le : (∏ i : Fin n, ∫ x : ℝ, (Real.sqrt (x ^ 2 + (y i + 1) ^ 2) ^ m)⁻¹ ^ p) ≤
        ∏ _i : Fin n, ∫ x : ℝ, (1 + x ^ 2) ^ (-((m : ℝ) * p / 2)) := by
      refine Finset.prod_le_prod₀ (fun i _ ↦ h_nn i) fun i _ ↦
        integral_mono (hcoord i) (TauCeti.integrable_one_add_sq_rpow (by linarith)) fun x ↦ ?_
      have hyi : 0 < y i := hy_pos i
      have hge_sq : 1 + x ^ 2 ≤ x ^ 2 + (y i + 1) ^ 2 := by nlinarith [hyi.le]
      have h1 : (Real.sqrt (x ^ 2 + (y i + 1) ^ 2) ^ m)⁻¹ ^ p =
          (x ^ 2 + (y i + 1) ^ 2) ^ (-((m : ℝ) * p / 2)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          ← Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity)]
        congr 1; ring
      rw [h1, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
        inv_le_inv₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_pos_of_pos (by positivity) _)]
      exact Real.rpow_le_rpow (by positivity) hge_sq (by positivity)
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hprod_le
  exact (isTubeHardy_iff_exists_bound hp).mpr ⟨hdiff, hbound⟩

/-- `TubeHardy p (firstOctant n)` is nontrivial for every `0 < p` and `n : ℕ`. -/
instance TubeHardy.instNontrivialFirstOctant (n : ℕ) (p : ℝ) [Fact (0 < p)] :
    Nontrivial (TubeHardy p (firstOctant n)) := by
  have hp : 0 < p := Fact.out
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / p)
  have hm_pos : 1 < (m : ℝ) * p := (div_lt_iff₀ hp).mp hm
  let f : TubeHardy p (firstOctant n) :=
    TubeHardy.mkOfIsTubeHardy (tubeHardyTestFun n m) (isTubeHardy_tubeHardyTestFun hp hm_pos)
  refine ⟨⟨f, 0, fun h ↦ ?_⟩⟩
  have h1 : f (tubePoint 0 (fun _ ↦ 1)) =
      (0 : TubeHardy p (firstOctant n)) (tubePoint 0 (fun _ ↦ 1)) := by rw [h]
  have hmem : tubePoint (0 : Fin n → ℝ) (fun _ ↦ 1) ∈ imagTubeDomain (firstOctant n) := by
    simp [mem_firstOctant_iff]
  rw [TubeHardy.mkOfIsTubeHardy_apply_of_mem hmem, TubeHardy.zero_apply,
    tubeHardyTestFun_def] at h1
  have hprod_ne : (∏ i : Fin n, ((tubePoint (0 : Fin n → ℝ) (fun _ ↦ 1) i + Complex.I) ^ m)⁻¹) ≠
      0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (pow_ne_zero m (by
      rw [tubePoint_apply]
      simp only [Pi.zero_apply, Complex.ofReal_zero, zero_add, Complex.ofReal_one, one_mul]
      intro h0
      have him := congrArg Complex.im h0
      norm_num at him))
  exact hprod_ne h1

/-- Negative witness: the constant function `1` does not belong to `IsTubeHardy p (firstOctant n)`
when `0 < n`. -/
theorem not_isTubeHardy_const_one {n : ℕ} (hn : 0 < n) (p : ℝ) :
    ¬ IsTubeHardy p (firstOctant n) (fun _ ↦ (1 : ℂ)) := by
  intro h
  have hy : (fun _ : Fin n ↦ (1 : ℝ)) ∈ firstOctant n := mem_firstOctant_iff.mpr fun _ ↦ zero_lt_one
  have hfin : tubeHardyLIntegral p (fun _ ↦ (1 : ℂ)) (fun _ ↦ (1 : ℝ)) < ⊤ :=
    (tubeHardyLIntegral_le_tubeHardyNormPow _ hy).trans_lt h.2
  have hconst : tubeHardyLIntegral (n := n) p (fun _ ↦ (1 : ℂ)) (fun _ ↦ (1 : ℝ)) = ⊤ := by
    simp only [tubeHardyLIntegral_def, tubeSlice_apply, eNorm_one, ENNReal.one_rpow,
      lintegral_const]
    rw [MeasureTheory.volume_pi, Measure.pi_univ, Real.volume_univ, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ENNReal.top_pow hn.ne', one_mul]
  rw [hconst] at hfin
  exact lt_irrefl ⊤ hfin

end Witnesses

end Complex
