/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay

/-!
# Upper Half-Plane Hardy Space $H^2(\Pi_+)$

This module constructs the canonical Banach space `Complex.HalfPlaneHardyTwoSpace` representing
the Hardy space $H^2(\Pi_+)$ of holomorphic functions on the open upper half-plane
$\Pi_+ = \{z \in \mathbb{C} : 0 < \mathrm{Im}\, z\}$ (`UpperHalfPlane.upperHalfPlaneSet`)
whose horizontal $L^2(\mathbb{R})$ slice norms are uniformly bounded in $y > 0$:
$$
\|f\|_{H^2(\Pi_+)}^2 = \sup_{y > 0} \int_{-\infty}^{\infty} |f(x + i y)|^2 \, \mathrm{d}x < \infty.
$$

## Main declarations

* `Complex.halfPlaneHardyTwoENormSq`, `Complex.IsHalfPlaneHardyTwo`: extended squared Hardy norm
  and membership predicate with algebraic closure and `const_one` non-membership.
* `Complex.HalfPlaneHardyTwoSpace`: Banach space (`FunLike`, `@[ext]`, `mkOfDifferentiableOn`,
  `NormedAddCommGroup`, `NormedSpace ℂ`, `NormedSpace ℝ`, `CompleteSpace`).
* `Complex.HalfPlaneHardyTwoSpace.norm_apply_le`,
  `Complex.HalfPlaneHardyTwoSpace.norm_iteratedDeriv_le`,
  `Complex.HalfPlaneHardyTwoSpace.exists_uniform_deriv_bound_le_two`,
  `Complex.HalfPlaneHardyTwoSpace.norm_deriv_le`,
  `Complex.HalfPlaneHardyTwoSpace.norm_deriv_deriv_le`:
  pointwise and higher-derivative Cauchy/harmonic growth bounds of order
  $O((\mathrm{Im}\, z)^{-(n + 1/2)})$.
* `Complex.HalfPlaneHardyTwoSpace.exists_norm_lt_of_abs_re_gt`,
  `Complex.HalfPlaneHardyTwoSpace.tendsto_cobounded_strip`:
  uniform horizontal-strip decay $\|f(z)\| \to 0$ as $|\mathrm{Re}\, z| \to \infty$ within
  $\{z \in \Pi_+ : a \le \mathrm{Im}\, z \le b\}$.
* `Complex.integral_inv_add_sq_sq`, `Complex.halfPlaneTestKernel`, `Complex.halfPlaneTestFun`,
  `Complex.norm_halfPlaneTestFun_sq`, `Complex.norm_halfPlaneTestFun`,
  `Complex.halfPlaneTestFun_self_norm`, `Complex.deriv_halfPlaneTestFun_self_norm`,
  `Complex.tendstoLocallyUniformlyOn_halfPlaneTestFun_zero_of_im`,
  `Complex.tendstoLocallyUniformlyOn_halfPlaneTestFun_zero_of_norm`,
  `Complex.halfPlaneShiftFun`, `Complex.norm_halfPlaneShiftFun`,
  `Complex.tendstoLocallyUniformlyOn_halfPlaneShiftFun_zero`:
  explicit test functions, exact norm/evaluation identities, and locally uniform vanishing
  witnesses.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace Complex

/-! ### Section 1: Extended Hardy $H^2(\Pi_+)$ Norm and Membership Predicate -/

section ExtendedNormAndPredicate

/-- Extended squared Hardy $H^2(\Pi_+)$ norm
$\sup_{y > 0} \int_{-\infty}^{\infty} \|f(x + i y)\|^2 \, \mathrm{d}x \in [0, \infty]$. -/
noncomputable def halfPlaneHardyTwoENormSq (f : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ (y : ℝ) (_ : 0 < y), ∫⁻ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ 2

/-- Definitional expansion of `Complex.halfPlaneHardyTwoENormSq`. -/
theorem halfPlaneHardyTwoENormSq_def (f : ℂ → ℂ) :
    halfPlaneHardyTwoENormSq f =
      ⨆ (y : ℝ) (_ : 0 < y), ∫⁻ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ 2 := rfl

/-- Unfolding of `halfPlaneHardyTwoENormSq f ≤ M` across all positive horizontal slices. -/
theorem halfPlaneHardyTwoENormSq_le_iff {f : ℂ → ℂ} {M : ℝ≥0∞} :
    halfPlaneHardyTwoENormSq f ≤ M ↔
      ∀ y : ℝ, 0 < y → ∫⁻ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ 2 ≤ M := by
  rw [halfPlaneHardyTwoENormSq_def]; simp only [iSup_le_iff]

/-- Each horizontal slice integral is bounded by `halfPlaneHardyTwoENormSq f`. -/
theorem lintegral_slice_le_halfPlaneHardyTwoENormSq (f : ℂ → ℂ) {y : ℝ} (hy : 0 < y) :
    ∫⁻ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ 2 ≤ halfPlaneHardyTwoENormSq f := by
  rw [halfPlaneHardyTwoENormSq_def]; exact le_iSup_of_le y (le_iSup_of_le hy le_rfl)

/-- `halfPlaneHardyTwoENormSq` depends only on values on `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem halfPlaneHardyTwoENormSq_congr_on_uhp {f g : ℂ → ℂ}
    (h : Set.EqOn f g UpperHalfPlane.upperHalfPlaneSet) :
    halfPlaneHardyTwoENormSq f = halfPlaneHardyTwoENormSq g := by
  simp only [halfPlaneHardyTwoENormSq_def]
  refine iSup_congr fun y ↦ iSup_congr fun hy ↦ lintegral_congr fun x ↦ ?_
  rw [h (show 0 < ((x : ℂ) + (y : ℂ) * I).im by simpa using hy)]

@[simp]
theorem halfPlaneHardyTwoENormSq_zero : halfPlaneHardyTwoENormSq (0 : ℂ → ℂ) = 0 := by
  simp [halfPlaneHardyTwoENormSq_def]

@[simp]
theorem halfPlaneHardyTwoENormSq_neg (f : ℂ → ℂ) :
    halfPlaneHardyTwoENormSq (-f) = halfPlaneHardyTwoENormSq f := by
  simp [halfPlaneHardyTwoENormSq_def]

@[simp]
theorem halfPlaneHardyTwoENormSq_const_smul (c : ℂ) (f : ℂ → ℂ) :
    halfPlaneHardyTwoENormSq (c • f) = ‖c‖ₑ ^ 2 * halfPlaneHardyTwoENormSq f := by
  simp only [halfPlaneHardyTwoENormSq_def, Pi.smul_apply, smul_eq_mul, eNorm_mul, mul_pow]
  have hmul : ∀ y : ℝ, ∫⁻ x : ℝ, ‖c‖ₑ ^ 2 * ‖f ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ 2 =
      ‖c‖ₑ ^ 2 * ∫⁻ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ 2 := fun y ↦
    lintegral_const_mul' _ _ (ENNReal.pow_lt_top eNorm_lt_top).ne
  simp_rw [hmul, ← ENNReal.mul_iSup]

/-- Scaling behavior of `halfPlaneHardyTwoENormSq` under pointwise multiplication by `c : ℂ`. -/
theorem halfPlaneHardyTwoENormSq_const_mul (c : ℂ) (f : ℂ → ℂ) :
    halfPlaneHardyTwoENormSq (fun z ↦ c * f z) = ‖c‖ₑ ^ 2 * halfPlaneHardyTwoENormSq f :=
  halfPlaneHardyTwoENormSq_const_smul c f

private lemma ofReal_norm_sq_eq (w : ℂ) : ENNReal.ofReal (‖w‖ ^ 2) = ‖w‖ₑ ^ 2 := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

private lemma continuous_slice_of_differentiableOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet) {y : ℝ} (hy : 0 < y) :
    Continuous (fun x : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) :=
  hf.continuousOn.comp_continuous (continuous_ofReal.add continuous_const) fun x ↦ by
    change 0 < ((x : ℂ) + (y : ℂ) * I).im; simpa using hy

/-- Crude additive bound on `halfPlaneHardyTwoENormSq` when the first summand is holomorphic on
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem halfPlaneHardyTwoENormSq_add_le_four {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet) :
    halfPlaneHardyTwoENormSq (f + g) ≤
      4 * halfPlaneHardyTwoENormSq f + 4 * halfPlaneHardyTwoENormSq g := by
  rw [halfPlaneHardyTwoENormSq_le_iff]; intro y hy
  have hmeas_f : Measurable (fun x : ℝ ↦ ‖f ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ 2) :=
    ((continuous_slice_of_differentiableOn hf hy).measurable.eNorm).pow_const 2
  calc ∫⁻ x : ℝ, ‖(f + g) ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ 2
      ≤ ∫⁻ x : ℝ, (4 * ‖f ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ 2 +
          4 * ‖g ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ 2) := lintegral_mono fun x ↦ by
        have htri := pow_le_pow_left (eNorm_add_le (f ((x : ℂ) + (y : ℂ) * I))
          (g ((x : ℂ) + (y : ℂ) * I))) 2
        rcases le_total ‖f ((x : ℂ) + (y : ℂ) * I)‖ₑ ‖g ((x : ℂ) + (y : ℂ) * I)‖ₑ with
          hab | hba
        · calc ‖(f + g) ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ 2
              ≤ (‖g ((x : ℂ) + (y : ℂ) * I)‖ₑ + ‖g ((x : ℂ) + (y : ℂ) * I)‖ₑ) ^ 2 :=
                htri.trans (by gcongr)
            _ = 4 * ‖g _‖ₑ ^ 2 := by ring
            _ ≤ 4 * ‖f _‖ₑ ^ 2 + 4 * ‖g _‖ₑ ^ 2 := le_add_self
        · calc ‖(f + g) ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ 2
              ≤ (‖f ((x : ℂ) + (y : ℂ) * I)‖ₑ + ‖f ((x : ℂ) + (y : ℂ) * I)‖ₑ) ^ 2 :=
                htri.trans (by gcongr)
            _ = 4 * ‖f _‖ₑ ^ 2 := by ring
            _ ≤ 4 * ‖f _‖ₑ ^ 2 + 4 * ‖g _‖ₑ ^ 2 := le_self_add
    _ = 4 * (∫⁻ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ 2) +
          4 * (∫⁻ x : ℝ, ‖g ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ 2) := by
        rw [lintegral_add_left (hmeas_f.const_mul 4) _,
          lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ 4 * halfPlaneHardyTwoENormSq f + 4 * halfPlaneHardyTwoENormSq g := by
        gcongr <;> exact lintegral_slice_le_halfPlaneHardyTwoENormSq _ hy

/-- Membership predicate for the Hardy space $H^2(\Pi_+)$: holomorphicity on
`UpperHalfPlane.upperHalfPlaneSet` together with finite `halfPlaneHardyTwoENormSq`. -/
def IsHalfPlaneHardyTwo (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet ∧ halfPlaneHardyTwoENormSq f < ⊤

/-- Definitional equality for `Complex.IsHalfPlaneHardyTwo`. -/
theorem isHalfPlaneHardyTwo_def (f : ℂ → ℂ) :
    IsHalfPlaneHardyTwo f =
      (DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet ∧
        halfPlaneHardyTwoENormSq f < ⊤) := rfl

@[simp, grind =]
theorem isHalfPlaneHardyTwo_iff {f : ℂ → ℂ} :
    IsHalfPlaneHardyTwo f ↔
      DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet ∧
        halfPlaneHardyTwoENormSq f < ⊤ := Iff.rfl

/-- Holomorphicity on `UpperHalfPlane.upperHalfPlaneSet` for `IsHalfPlaneHardyTwo`. -/
theorem IsHalfPlaneHardyTwo.differentiableOn {f : ℂ → ℂ} (hf : IsHalfPlaneHardyTwo f) :
    DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet := hf.1

/-- Finiteness of `halfPlaneHardyTwoENormSq` for `IsHalfPlaneHardyTwo`. -/
theorem IsHalfPlaneHardyTwo.halfPlaneHardyTwoENormSq_lt_top {f : ℂ → ℂ}
    (hf : IsHalfPlaneHardyTwo f) : halfPlaneHardyTwoENormSq f < ⊤ := hf.2

/-- `IsHalfPlaneHardyTwo` is invariant under congruence on `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem IsHalfPlaneHardyTwo.congr {f g : ℂ → ℂ} (hf : IsHalfPlaneHardyTwo f)
    (h : Set.EqOn f g UpperHalfPlane.upperHalfPlaneSet) : IsHalfPlaneHardyTwo g :=
  ⟨hf.1.congr fun _ hz ↦ (h hz).symm, (halfPlaneHardyTwoENormSq_congr_on_uhp h) ▸ hf.2⟩

/-- The zero function belongs to `IsHalfPlaneHardyTwo`. -/
theorem isHalfPlaneHardyTwo_zero : IsHalfPlaneHardyTwo (0 : ℂ → ℂ) :=
  ⟨differentiableOn_const 0, by simp⟩

/-- `IsHalfPlaneHardyTwo` is closed under addition. -/
theorem IsHalfPlaneHardyTwo.add {f g : ℂ → ℂ} (hf : IsHalfPlaneHardyTwo f)
    (hg : IsHalfPlaneHardyTwo g) : IsHalfPlaneHardyTwo (f + g) :=
  ⟨hf.1.add hg.1, (halfPlaneHardyTwoENormSq_add_le_four hf.1).trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (by norm_num) hf.2, ENNReal.mul_lt_top (by norm_num) hg.2⟩)⟩

/-- `IsHalfPlaneHardyTwo` is closed under negation. -/
theorem IsHalfPlaneHardyTwo.neg {f : ℂ → ℂ} (hf : IsHalfPlaneHardyTwo f) :
    IsHalfPlaneHardyTwo (-f) := ⟨hf.1.neg, by simpa using hf.2⟩

/-- `IsHalfPlaneHardyTwo` is closed under subtraction. -/
theorem IsHalfPlaneHardyTwo.sub {f g : ℂ → ℂ} (hf : IsHalfPlaneHardyTwo f)
    (hg : IsHalfPlaneHardyTwo g) : IsHalfPlaneHardyTwo (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- `IsHalfPlaneHardyTwo` is closed under complex scalar multiplication. -/
theorem IsHalfPlaneHardyTwo.smul (c : ℂ) {f : ℂ → ℂ} (hf : IsHalfPlaneHardyTwo f) :
    IsHalfPlaneHardyTwo (c • f) := by
  refine ⟨hf.1.const_smul c, ?_⟩; rw [halfPlaneHardyTwoENormSq_const_smul]
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top eNorm_lt_top) hf.2

/-- Non-membership witness: the constant function `1` does not belong to `IsHalfPlaneHardyTwo`. -/
theorem not_isHalfPlaneHardyTwo_const_one : ¬ IsHalfPlaneHardyTwo (fun _ : ℂ ↦ (1 : ℂ)) := by
  intro h; have hle := lintegral_slice_le_halfPlaneHardyTwoENormSq (fun _ : ℂ ↦ (1 : ℂ)) one_pos
  have htop : ∫⁻ _ : ℝ, ‖(1 : ℂ)‖ₑ ^ 2 = ⊤ := by simp
  rw [htop, top_le_iff] at hle; exact h.2.ne hle

end ExtendedNormAndPredicate

/-! ### Section 2: Banach Space `HalfPlaneHardyTwoSpace` -/

/-- The Hardy space $H^2(\Pi_+)$ of holomorphic functions on `UpperHalfPlane.upperHalfPlaneSet`
(normalized to `0` outside `UpperHalfPlane.upperHalfPlaneSet`) with finite extended squared
Hardy norm `halfPlaneHardyTwoENormSq`. -/
structure HalfPlaneHardyTwoSpace where
  /-- The underlying function `ℂ → ℂ`, vanishing outside `UpperHalfPlane.upperHalfPlaneSet`. -/
  toFun : ℂ → ℂ
  /-- Holomorphicity on `UpperHalfPlane.upperHalfPlaneSet`. -/
  differentiableOn' : DifferentiableOn ℂ toFun UpperHalfPlane.upperHalfPlaneSet
  /-- Normalization to `0` outside `UpperHalfPlane.upperHalfPlaneSet`. -/
  eq_zero_of_notMem' : ∀ z : ℂ, z ∉ UpperHalfPlane.upperHalfPlaneSet → toFun z = 0
  /-- Finiteness of `halfPlaneHardyTwoENormSq`. -/
  hardyBound' : halfPlaneHardyTwoENormSq toFun < ⊤

namespace HalfPlaneHardyTwoSpace

section BasicAPI

/-- `FunLike` instance viewing `f : HalfPlaneHardyTwoSpace` as a function `ℂ → ℂ`. -/
instance instFunLike : FunLike HalfPlaneHardyTwoSpace ℂ ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

@[simp, grind =]
theorem coe_mk (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (h0 : ∀ z : ℂ, z ∉ UpperHalfPlane.upperHalfPlaneSet → f z = 0)
    (hb : halfPlaneHardyTwoENormSq f < ⊤) (z : ℂ) :
    (⟨f, hf, h0, hb⟩ : HalfPlaneHardyTwoSpace) z = f z := rfl

/-- Two elements of `HalfPlaneHardyTwoSpace` are equal iff they agree pointwise on `ℂ`. -/
@[ext]
theorem ext {f g : HalfPlaneHardyTwoSpace} (h : ∀ z : ℂ, f z = g z) : f = g :=
  DFunLike.ext f g h

/-- Every element of `HalfPlaneHardyTwoSpace` vanishes outside
`UpperHalfPlane.upperHalfPlaneSet`. -/
@[simp, grind =]
theorem apply_eq_zero_of_notMem (f : HalfPlaneHardyTwoSpace) {z : ℂ}
    (hz : z ∉ UpperHalfPlane.upperHalfPlaneSet) : f z = 0 :=
  f.eq_zero_of_notMem' z hz

/-- Two elements of `HalfPlaneHardyTwoSpace` are equal iff they agree on
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem ext_on_uhp {f g : HalfPlaneHardyTwoSpace}
    (h : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, f z = g z) : f = g := by
  refine ext fun z ↦ ?_
  by_cases hz : z ∈ UpperHalfPlane.upperHalfPlaneSet
  · exact h z hz
  · rw [f.apply_eq_zero_of_notMem hz, g.apply_eq_zero_of_notMem hz]

/-- Every element of `HalfPlaneHardyTwoSpace` is holomorphic on `upperHalfPlaneSet`. -/
theorem differentiableOn (f : HalfPlaneHardyTwoSpace) :
    DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet := f.differentiableOn'

/-- Every element of `HalfPlaneHardyTwoSpace` is analytic on `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem analyticOnNhd (f : HalfPlaneHardyTwoSpace) :
    AnalyticOnNhd ℂ f UpperHalfPlane.upperHalfPlaneSet :=
  f.differentiableOn.analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet

/-- Every element of `HalfPlaneHardyTwoSpace` is analytic at points of `upperHalfPlaneSet`. -/
theorem analyticAt (f : HalfPlaneHardyTwoSpace) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) : AnalyticAt ℂ f z :=
  f.analyticOnNhd z hz

/-- Every element of `HalfPlaneHardyTwoSpace` is continuous on `upperHalfPlaneSet`. -/
theorem continuousOn (f : HalfPlaneHardyTwoSpace) :
    ContinuousOn f UpperHalfPlane.upperHalfPlaneSet := f.differentiableOn.continuousOn

/-- Every element of `HalfPlaneHardyTwoSpace` has finite `halfPlaneHardyTwoENormSq`. -/
theorem halfPlaneHardyTwoENormSq_lt_top (f : HalfPlaneHardyTwoSpace) :
    halfPlaneHardyTwoENormSq f < ⊤ := f.hardyBound'

/-- Every element of `HalfPlaneHardyTwoSpace` satisfies `IsHalfPlaneHardyTwo`. -/
theorem isHalfPlaneHardyTwo (f : HalfPlaneHardyTwoSpace) : IsHalfPlaneHardyTwo f :=
  ⟨f.differentiableOn, f.halfPlaneHardyTwoENormSq_lt_top⟩

/-- Construct an element of `HalfPlaneHardyTwoSpace` from a holomorphic function on
`UpperHalfPlane.upperHalfPlaneSet` with finite `halfPlaneHardyTwoENormSq`, extending by `0`
outside `UpperHalfPlane.upperHalfPlaneSet`. -/
noncomputable def mkOfDifferentiableOn (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hb : halfPlaneHardyTwoENormSq f < ⊤) : HalfPlaneHardyTwoSpace where
  toFun := UpperHalfPlane.upperHalfPlaneSet.indicator f
  differentiableOn' := hf.congr fun _ hz ↦ indicator_of_mem hz f
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz f
  hardyBound' := by
    rw [halfPlaneHardyTwoENormSq_congr_on_uhp fun _ hz ↦ indicator_of_mem hz f]; exact hb

/-- Definitional expansion of `HalfPlaneHardyTwoSpace.mkOfDifferentiableOn`. -/
theorem mkOfDifferentiableOn_def (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hb : halfPlaneHardyTwoENormSq f < ⊤) (z : ℂ) :
    mkOfDifferentiableOn f hf hb z = UpperHalfPlane.upperHalfPlaneSet.indicator f z := rfl

@[simp, grind =]
theorem mkOfDifferentiableOn_apply_of_mem (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hb : halfPlaneHardyTwoENormSq f < ⊤) {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    mkOfDifferentiableOn f hf hb z = f z := indicator_of_mem hz f

/-- Outside `UpperHalfPlane.upperHalfPlaneSet`, `mkOfDifferentiableOn` vanishes. -/
@[grind =]
theorem mkOfDifferentiableOn_apply_of_notMem (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hb : halfPlaneHardyTwoENormSq f < ⊤) {z : ℂ} (hz : z ∉ UpperHalfPlane.upperHalfPlaneSet) :
    mkOfDifferentiableOn f hf hb z = 0 := indicator_of_notMem hz f

/-- The `n`-th iterated derivative of `mkOfDifferentiableOn f hf hb` at `z ∈ Π_+` agrees with
`iteratedDeriv n f z`. -/
theorem iteratedDeriv_mkOfDifferentiableOn_of_mem (n : ℕ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hb : halfPlaneHardyTwoENormSq f < ⊤) {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    iteratedDeriv n (mkOfDifferentiableOn f hf hb) z = iteratedDeriv n f z := by
  have hev : (mkOfDifferentiableOn f hf hb : ℂ → ℂ) =ᶠ[𝓝 z] f :=
    Filter.eventually_of_mem (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)
      fun _ hw ↦ mkOfDifferentiableOn_apply_of_mem f hf hb hw
  exact hev.iteratedDeriv_eq n

@[simp]
theorem deriv_mkOfDifferentiableOn_of_mem (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hb : halfPlaneHardyTwoENormSq f < ⊤) {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    deriv (mkOfDifferentiableOn f hf hb) z = deriv f z := by
  simpa only [iteratedDeriv_one] using iteratedDeriv_mkOfDifferentiableOn_of_mem 1 f hf hb hz

/-- Zero element of `HalfPlaneHardyTwoSpace`. -/
instance instZero : Zero HalfPlaneHardyTwoSpace where
  zero := ⟨0, differentiableOn_const 0, fun _ _ ↦ rfl, by simp⟩

/-- Pointwise addition on `HalfPlaneHardyTwoSpace`. -/
instance instAdd : Add HalfPlaneHardyTwoSpace where
  add f g := ⟨f + g, f.differentiableOn.add g.differentiableOn,
    fun _ hz ↦ by simp [f.apply_eq_zero_of_notMem hz, g.apply_eq_zero_of_notMem hz],
    (halfPlaneHardyTwoENormSq_add_le_four f.differentiableOn).trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by norm_num) f.halfPlaneHardyTwoENormSq_lt_top,
        ENNReal.mul_lt_top (by norm_num) g.halfPlaneHardyTwoENormSq_lt_top⟩)⟩

/-- Pointwise negation on `HalfPlaneHardyTwoSpace`. -/
instance instNeg : Neg HalfPlaneHardyTwoSpace where
  neg f := ⟨-f, f.differentiableOn.neg, fun _ hz ↦ by simp [f.apply_eq_zero_of_notMem hz],
    by simpa using f.halfPlaneHardyTwoENormSq_lt_top⟩

/-- Pointwise subtraction on `HalfPlaneHardyTwoSpace`. -/
instance instSub : Sub HalfPlaneHardyTwoSpace where
  sub f g := ⟨f - g, f.differentiableOn.sub g.differentiableOn,
    fun _ hz ↦ by simp [f.apply_eq_zero_of_notMem hz, g.apply_eq_zero_of_notMem hz], by
      rw [sub_eq_add_neg]
      exact (halfPlaneHardyTwoENormSq_add_le_four f.differentiableOn).trans_lt
        (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) f.halfPlaneHardyTwoENormSq_lt_top,
          ENNReal.mul_lt_top (by norm_num) (by simpa using g.halfPlaneHardyTwoENormSq_lt_top)⟩)⟩

/-- Complex scalar multiplication on `HalfPlaneHardyTwoSpace`. -/
instance instSMulComplex : SMul ℂ HalfPlaneHardyTwoSpace where
  smul c f := ⟨c • (f : ℂ → ℂ), f.differentiableOn.const_smul c,
    fun _ hz ↦ by simp [f.apply_eq_zero_of_notMem hz], by
      rw [halfPlaneHardyTwoENormSq_const_smul]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top eNorm_lt_top) f.halfPlaneHardyTwoENormSq_lt_top⟩

/-- Real scalar multiplication on `HalfPlaneHardyTwoSpace`. -/
noncomputable instance instSMulReal : SMul ℝ HalfPlaneHardyTwoSpace where
  smul r f := ⟨r • (f : ℂ → ℂ),
    by simpa [Complex.real_smul] using f.differentiableOn.const_smul (r : ℂ),
    fun _ hz ↦ by simp [f.apply_eq_zero_of_notMem hz], by
      have hsm : r • (f : ℂ → ℂ) = (r : ℂ) • (f : ℂ → ℂ) := by
        ext z; simp [Complex.real_smul]
      rw [hsm, halfPlaneHardyTwoENormSq_const_smul]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top eNorm_lt_top) f.halfPlaneHardyTwoENormSq_lt_top⟩

@[simp, grind =] theorem zero_apply (z : ℂ) : (0 : HalfPlaneHardyTwoSpace) z = 0 := rfl

@[simp, grind =] theorem add_apply (f g : HalfPlaneHardyTwoSpace) (z : ℂ) :
    (f + g) z = f z + g z := rfl

@[simp, grind =] theorem neg_apply (f : HalfPlaneHardyTwoSpace) (z : ℂ) : (-f) z = -f z := rfl

@[simp, grind =] theorem sub_apply (f g : HalfPlaneHardyTwoSpace) (z : ℂ) :
    (f - g) z = f z - g z := rfl

@[simp, grind =] theorem smul_apply (c : ℂ) (f : HalfPlaneHardyTwoSpace) (z : ℂ) :
    (c • f) z = c * f z := rfl

@[simp, grind =] theorem real_smul_apply (r : ℝ) (f : HalfPlaneHardyTwoSpace) (z : ℂ) :
    (r • f) z = (r : ℂ) * f z := by change r • f z = _; rw [Complex.real_smul]

/-- Additive commutative group structure on `HalfPlaneHardyTwoSpace`. -/
instance instAddCommGroup : AddCommGroup HalfPlaneHardyTwoSpace where
  add_assoc _ _ _ := by ext z; simp [add_assoc]
  zero_add _ := by ext z; simp
  add_zero _ := by ext z; simp
  add_comm _ _ := by ext z; simp [add_comm]
  neg_add_cancel _ := by ext z; simp
  sub_eq_add_neg _ _ := by ext z; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Complex vector space structure on `HalfPlaneHardyTwoSpace`. -/
instance instModuleComplex : Module ℂ HalfPlaneHardyTwoSpace where
  one_smul _ := by ext z; simp
  mul_smul _ _ _ := by ext z; simp [mul_assoc]
  smul_zero _ := by ext z; simp
  smul_add _ _ _ := by ext z; simp [mul_add]
  add_smul _ _ _ := by ext z; simp [add_mul]
  zero_smul _ := by ext z; simp

/-- Real vector space structure on `HalfPlaneHardyTwoSpace`. -/
noncomputable instance instModuleReal : Module ℝ HalfPlaneHardyTwoSpace where
  one_smul _ := by ext z; simp
  mul_smul _ _ _ := by ext z; simp [mul_assoc]
  smul_zero _ := by ext z; simp
  smul_add _ _ _ := by ext z; simp
  add_smul _ _ _ := by ext z; simp [add_mul]
  zero_smul _ := by ext z; simp

/-- Compatibility of real and complex scalar multiplication on `HalfPlaneHardyTwoSpace`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ HalfPlaneHardyTwoSpace where
  smul_assoc _ _ _ := by ext z; simp [mul_assoc]

end BasicAPI

section NormedStructure

/-- The canonical Hardy $H^2(\Pi_+)$ norm `(halfPlaneHardyTwoENormSq f).toReal ^ (1 / 2 : ℝ)`. -/
noncomputable instance instNorm : Norm HalfPlaneHardyTwoSpace where
  norm f := (halfPlaneHardyTwoENormSq f).toReal ^ (1 / 2 : ℝ)

/-- Definitional formula for the norm on `HalfPlaneHardyTwoSpace`. -/
theorem norm_def (f : HalfPlaneHardyTwoSpace) :
    ‖f‖ = (halfPlaneHardyTwoENormSq f).toReal ^ (1 / 2 : ℝ) := rfl

/-- Nonnegativity of `‖f‖` on `HalfPlaneHardyTwoSpace`. -/
theorem norm_nonneg' (f : HalfPlaneHardyTwoSpace) : 0 ≤ ‖f‖ :=
  Real.rpow_nonneg ENNReal.toReal_nonneg _

/-- The squared norm on `HalfPlaneHardyTwoSpace` equals `(halfPlaneHardyTwoENormSq f).toReal`. -/
theorem norm_sq_eq_toReal (f : HalfPlaneHardyTwoSpace) :
    ‖f‖ ^ 2 = (halfPlaneHardyTwoENormSq f).toReal := by
  rw [norm_def, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]; norm_num

/-- `ENNReal.ofReal (‖f‖ ^ 2)` recovers `halfPlaneHardyTwoENormSq f`. -/
theorem ofReal_norm_sq (f : HalfPlaneHardyTwoSpace) :
    ENNReal.ofReal (‖f‖ ^ 2) = halfPlaneHardyTwoENormSq f := by
  rw [norm_sq_eq_toReal, ENNReal.ofReal_toReal f.halfPlaneHardyTwoENormSq_lt_top.ne]

/-- Every horizontal slice `x ↦ ‖f (x + y * I)‖ ^ 2` (`y > 0`) is Lebesgue integrable on `ℝ`. -/
theorem integrable_norm_sq_slice (f : HalfPlaneHardyTwoSpace) {y : ℝ} (hy : 0 < y) :
    Integrable (fun x : ℝ ↦ ‖f ((x : ℂ) + (y : ℂ) * I)‖ ^ 2) volume := by
  have hcont : Continuous (fun x : ℝ ↦ ‖f ((x : ℂ) + (y : ℂ) * I)‖ ^ 2) :=
    (continuous_slice_of_differentiableOn f.differentiableOn hy).norm.pow 2
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  simp_rw [ofReal_norm_sq_eq]
  exact (lintegral_slice_le_halfPlaneHardyTwoENormSq f hy).trans_lt f.hardyBound'

/-- Every horizontal slice integral `∫ x, ‖f (x + y * I)‖ ^ 2` (`y > 0`) is at most `‖f‖ ^ 2`. -/
theorem integral_norm_sq_slice_le_norm_sq (f : HalfPlaneHardyTwoSpace) {y : ℝ} (hy : 0 < y) :
    ∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  have he : ENNReal.ofReal (∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ ^ 2) ≤
      ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal (f.integrable_norm_sq_slice hy)
        (Eventually.of_forall fun _ ↦ sq_nonneg _), ofReal_norm_sq]
    simp_rw [ofReal_norm_sq_eq]
    exact lintegral_slice_le_halfPlaneHardyTwoENormSq f hy
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg ‖f‖)).mp he

/-- Supremum characterization of `‖f‖ ^ 2` over positive horizontal slices `y > 0`. -/
theorem norm_sq_eq_iSup (f : HalfPlaneHardyTwoSpace) :
    ‖f‖ ^ 2 = ⨆ y : {y : ℝ // 0 < y}, ∫ x : ℝ, ‖f ((x : ℂ) + (y.val : ℂ) * I)‖ ^ 2 := by
  have hbdd : BddAbove (range fun y : {y : ℝ // 0 < y} ↦
      ∫ x : ℝ, ‖f ((x : ℂ) + (y.val : ℂ) * I)‖ ^ 2) :=
    ⟨‖f‖ ^ 2, fun _ ⟨y, hy⟩ ↦ hy ▸ f.integral_norm_sq_slice_le_norm_sq y.property⟩
  refine le_antisymm ?_ (ciSup_le fun y ↦ f.integral_norm_sq_slice_le_norm_sq y.property)
  set S : ℝ := ⨆ y : {y : ℝ // 0 < y}, ∫ x : ℝ, ‖f ((x : ℂ) + (y.val : ℂ) * I)‖ ^ 2
  have hS_nn : 0 ≤ S := (integral_nonneg fun _ ↦ sq_nonneg _).trans (le_ciSup hbdd ⟨1, one_pos⟩)
  have he : halfPlaneHardyTwoENormSq f ≤ ENNReal.ofReal S := by
    rw [halfPlaneHardyTwoENormSq_le_iff]; intro y hy
    simp_rw [← ofReal_norm_sq_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal (f.integrable_norm_sq_slice hy)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd ⟨y, hy⟩)
  rw [← ofReal_norm_sq] at he
  exact (ENNReal.ofReal_le_ofReal_iff hS_nn).mp he

private lemma norm_eq_zero_iff_aux (f : HalfPlaneHardyTwoSpace) : ‖f‖ = 0 ↔ f = 0 := by
  refine ⟨fun hf0 ↦ ?_, fun h ↦ by
    subst h; rw [norm_def]
    change (halfPlaneHardyTwoENormSq (0 : ℂ → ℂ)).toReal ^ (1 / 2 : ℝ) = 0; simp⟩
  have hsq0 : ENNReal.ofReal (‖f‖ ^ 2) = 0 := by simp [hf0]
  rw [ofReal_norm_sq] at hsq0
  refine ext_on_uhp fun z hz ↦ ?_
  have hy : 0 < z.im := hz
  have hslice : ∫⁻ x : ℝ, ‖f ((x : ℂ) + (z.im : ℂ) * I)‖ₑ ^ 2 = 0 :=
    le_antisymm (hsq0 ▸ lintegral_slice_le_halfPlaneHardyTwoENormSq f hy) zero_le
  have hcont := continuous_slice_of_differentiableOn f.differentiableOn hy
  have hae0 : (fun x : ℝ ↦ f ((x : ℂ) + (z.im : ℂ) * I)) =ᵐ[volume] 0 :=
    ((lintegral_eq_zero_iff (hcont.measurable.eNorm.pow_const 2)).mp hslice).mono
      fun _ hx ↦ by simpa using hx
  simpa [Complex.re_add_im z] using
    congrFun ((hcont.ae_eq_iff_eq volume continuous_zero).mp hae0) z.re

private lemma norm_smul_aux (c : ℂ) (f : HalfPlaneHardyTwoSpace) : ‖c • f‖ = ‖c‖ * ‖f‖ := by
  have hsq : ‖c • f‖ ^ 2 = (‖c‖ * ‖f‖) ^ 2 := by
    have he : ENNReal.ofReal (‖c • f‖ ^ 2) = ENNReal.ofReal ((‖c‖ * ‖f‖) ^ 2) := by
      rw [ofReal_norm_sq, show ((c • f : HalfPlaneHardyTwoSpace) : ℂ → ℂ) = c • (f : ℂ → ℂ)
          from rfl, halfPlaneHardyTwoENormSq_const_smul, ← ofReal_norm_sq f, ← ofReal_norm,
        ← ENNReal.ofReal_pow (norm_nonneg c), ← ENNReal.ofReal_mul (sq_nonneg ‖c‖), mul_pow]
    exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp he
  exact (pow_left_inj₀ (norm_nonneg' _) (mul_nonneg (norm_nonneg c) (norm_nonneg' f))
    two_ne_zero).mp hsq

private lemma eLpNorm_slice_le (f : HalfPlaneHardyTwoSpace) {y : ℝ} (hy : 0 < y) :
    eLpNorm (fun x : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) 2 volume ≤ ENNReal.ofReal ‖f‖ := by
  have hc := continuous_slice_of_differentiableOn f.differentiableOn hy
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hc.aestronglyMeasurable,
    ENNReal.toReal_ofNat]
  simp_rw [ENNReal.rpow_ofNat]
  calc (∫⁻ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ 2) ^ (1 / 2 : ℝ)
      ≤ (halfPlaneHardyTwoENormSq f) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (lintegral_slice_le_halfPlaneHardyTwoENormSq f hy) (by positivity)
    _ = (ENNReal.ofReal (‖f‖ ^ 2)) ^ (1 / 2 : ℝ) := by rw [ofReal_norm_sq]
    _ = ENNReal.ofReal ((‖f‖ ^ 2) ^ (1 / 2 : ℝ)) :=
        ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity)
    _ = ENNReal.ofReal ‖f‖ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg' f)]; norm_num

private lemma norm_add_le_aux (f g : HalfPlaneHardyTwoSpace) : ‖f + g‖ ≤ ‖f‖ + ‖g‖ := by
  have he : halfPlaneHardyTwoENormSq (f + g : HalfPlaneHardyTwoSpace) ≤
      ENNReal.ofReal ((‖f‖ + ‖g‖) ^ 2) := by
    rw [halfPlaneHardyTwoENormSq_le_iff]; intro y hy
    let u : ℝ → ℂ := fun x ↦ f ((x : ℂ) + (y : ℂ) * I)
    let v : ℝ → ℂ := fun x ↦ g ((x : ℂ) + (y : ℂ) * I)
    have huv_c := (continuous_slice_of_differentiableOn f.differentiableOn hy).add
      (continuous_slice_of_differentiableOn g.differentiableOn hy)
    have htri := (eLpNorm_add_le (f := u) (g := v) (μ := volume) (p := 2) (by norm_num)).trans
      (add_le_add (f.eLpNorm_slice_le hy) (g.eLpNorm_slice_le hy))
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        huv_c.aestronglyMeasurable, ENNReal.toReal_ofNat,
      ← ENNReal.ofReal_add (norm_nonneg' f) (norm_nonneg' g)] at htri
    simp_rw [ENNReal.rpow_ofNat] at htri
    have hsq := pow_le_pow_left htri 2
    rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul, Nat.cast_ofNat,
      one_div_mul_cancel (by norm_num), ENNReal.rpow_one,
      ← ENNReal.ofReal_pow (add_nonneg (norm_nonneg' f) (norm_nonneg' g))] at hsq
    simpa [u, v, Pi.add_apply] using hsq
  rw [← ofReal_norm_sq (f + g)] at he
  have hsq := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg (‖f‖ + ‖g‖))).mp he
  nlinarith [norm_nonneg' (f + g), norm_nonneg' f, norm_nonneg' g]

/-- The canonical `NormedSpace.Core` witness on `HalfPlaneHardyTwoSpace`. -/
theorem normedCore : NormedSpace.Core ℂ HalfPlaneHardyTwoSpace where
  norm_nonneg := norm_nonneg'
  norm_eq_zero_iff := norm_eq_zero_iff_aux
  norm_smul := norm_smul_aux
  norm_triangle := norm_add_le_aux

/-- `HalfPlaneHardyTwoSpace` is a normed additive commutative group. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup HalfPlaneHardyTwoSpace :=
  NormedAddCommGroup.ofCore normedCore

/-- `HalfPlaneHardyTwoSpace` is a complex normed vector space. -/
noncomputable instance instNormedSpaceComplex : NormedSpace ℂ HalfPlaneHardyTwoSpace :=
  NormedSpace.ofCore normedCore

/-- `HalfPlaneHardyTwoSpace` is a real normed vector space by scalar restriction. -/
noncomputable instance instNormedSpaceReal : NormedSpace ℝ HalfPlaneHardyTwoSpace :=
  NormedSpace.restrictScalars ℝ ℂ HalfPlaneHardyTwoSpace

end NormedStructure

/-! ### Section 3: Pointwise, Cauchy Derivative Bounds, and Completeness -/

section PointwiseAndDerivativeBounds

private lemma pi_mul_sq_mul_norm_sq_le_ball (f : HalfPlaneHardyTwoSpace) {z : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : closedBall z r ⊆ UpperHalfPlane.upperHalfPlaneSet) :
    Real.pi * r ^ 2 * ‖f z‖ ^ 2 ≤ ∫ w in ball z r, ‖f w‖ ^ 2 := by
  have hharm : InnerProductSpace.HarmonicOnNhd f (closedBall z r) := fun w hw ↦
    (f.analyticAt (hsub hw)).harmonicAt
  have hmvi := hharm.measureReal_ball_mul_norm_sq_le_setIntegral (μ := volume)
  have hvol : (volume : Measure ℂ).real (ball z r) = Real.pi * r ^ 2 := by
    rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.le, ENNReal.coe_toReal, NNReal.coe_real_pi]; ring
  rwa [hvol] at hmvi

private noncomputable def stripSliceSq (f : HalfPlaneHardyTwoSpace) (c d : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.2 ∈ Set.Icc c d then ‖f ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 else 0

private lemma measurable_stripSliceSq (f : HalfPlaneHardyTwoSpace) {c d : ℝ} (hc : 0 < c) :
    Measurable (stripSliceSq f c d) := by
  let U : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ Set.Icc c d
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ ‖f ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2) U :=
    ((f.continuousOn.comp (by fun_prop) fun p hp ↦ by
      change 0 < ((p.1 : ℂ) + (p.2 : ℂ) * I).im; simpa using hc.trans_le hp.2.1).norm).pow 2
  have heq : stripSliceSq f c d =
      Set.piecewise U (fun p : ℝ × ℝ ↦ ‖f ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2) 0 := by
    ext p; simp [stripSliceSq, U, Set.piecewise]
  rw [heq]
  exact hcont.measurable_piecewise continuousOn_const
    (isClosed_univ.prod isClosed_Icc).measurableSet

private lemma integrable_stripSliceSq (f : HalfPlaneHardyTwoSpace) {c d : ℝ} (hc : 0 < c) :
    Integrable (stripSliceSq f c d) (volume.prod (volume.restrict (Set.Icc c d))) := by
  have hm := measurable_stripSliceSq f (d := d) hc
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  dsimp [HasFiniteIntegral]
  rw [lintegral_prod_symm _ hm.eNorm.aemeasurable]
  have h_inner : ∀ v ∈ Set.Icc c d,
      ∫⁻ u : ℝ, ‖stripSliceSq f c d (u, v)‖ₑ ≤ halfPlaneHardyTwoENormSq f := fun v hv ↦ by
    have heq : (fun u : ℝ ↦ ‖stripSliceSq f c d (u, v)‖ₑ) =
        fun u : ℝ ↦ ‖f ((u : ℂ) + (v : ℂ) * I)‖ₑ ^ 2 := funext fun u ↦ by
      simp only [stripSliceSq, ite_eq_left hv]
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _), ← ofReal_norm,
        ENNReal.ofReal_pow (norm_nonneg _)]
    rw [heq]; exact lintegral_slice_le_halfPlaneHardyTwoENormSq f (hc.trans_le hv.1)
  calc ∫⁻ v in Set.Icc c d, ∫⁻ u : ℝ, ‖stripSliceSq f c d (u, v)‖ₑ
      ≤ ∫⁻ _ in Set.Icc c d, halfPlaneHardyTwoENormSq f :=
        setLIntegral_mono' measurableSet_Icc h_inner
    _ = halfPlaneHardyTwoENormSq f * volume (Set.Icc c d) := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top f.halfPlaneHardyTwoENormSq_lt_top (by simp [Real.volume_Icc])

private lemma setIntegral_ball_le_stripSliceSq (f : HalfPlaneHardyTwoSpace) {z : ℂ} {r c d : ℝ}
    {s : Set ℝ} (hc : 0 < c) (hs : MeasurableSet s)
    (hsub : ball z r ⊆ {w : ℂ | w.re ∈ s ∧ w.im ∈ Set.Icc c d}) :
    ∫ w in ball z r, ‖f w‖ ^ 2 ≤
      ∫ p : ℝ × ℝ, (s ×ˢ Set.Icc c d).indicator (stripSliceSq f c d) p
        ∂(volume.prod (volume.restrict (Set.Icc c d))) := by
  let μs : Measure (ℝ × ℝ) := volume.prod (volume.restrict (Set.Icc c d))
  have hmeas_eq : μs.restrict (s ×ˢ Set.Icc c d) =
      ((volume : Measure ℝ).prod volume).restrict (s ×ˢ Set.Icc c d) := by
    dsimp only [μs]
    rw [← Measure.prod_restrict, Measure.restrict_restrict measurableSet_Icc, inter_self,
      Measure.prod_restrict]
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦ ‖f ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2)
      (s ×ˢ Set.Icc c d) (volume.prod volume) := by
    rw [IntegrableOn, ← hmeas_eq]
    exact (integrable_stripSliceSq f (d := d) hc).integrableOn.congr_fun
      (fun p hp ↦ by simp [stripSliceSq, hp.2]) (hs.prod measurableSet_Icc)
  have hsymm_eq : ∀ p : ℝ × ℝ, Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * I :=
    fun p ↦ by apply Complex.ext <;> simp
  have hmp : MeasurePreserving Complex.measurableEquivRealProd.symm
      (volume.prod volume) volume := by
    rw [← Measure.volume_eq_prod]; exact Complex.volume_preserving_equiv_real_prod.symm
  have hpre : Complex.measurableEquivRealProd.symm ⁻¹'
      {w : ℂ | w.re ∈ s ∧ w.im ∈ Set.Icc c d} = s ×ˢ Set.Icc c d := by
    ext p; simp [hsymm_eq]
  have hint_W : IntegrableOn (fun w : ℂ ↦ ‖f w‖ ^ 2) {w : ℂ | w.re ∈ s ∧ w.im ∈ Set.Icc c d}
      volume := by
    rw [← hmp.integrableOn_comp_preimage Complex.measurableEquivRealProd.symm.measurableEmbedding,
      hpre]
    exact hint_prod.congr_fun (fun p _ ↦ congrArg (fun w : ℂ ↦ ‖f w‖ ^ 2) (hsymm_eq p).symm)
      (hs.prod measurableSet_Icc)
  have hmono := setIntegral_mono_set hint_W (Eventually.of_forall fun _ ↦ sq_nonneg _)
    hsub.eventuallySubset
  have hW_eq : ∫ w in {w : ℂ | w.re ∈ s ∧ w.im ∈ Set.Icc c d}, ‖f w‖ ^ 2 =
      ∫ p in s ×ˢ Set.Icc c d, ‖f ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 ∂(volume.prod volume) := by
    rw [← hmp.setIntegral_preimage_emb Complex.measurableEquivRealProd.symm.measurableEmbedding,
      hpre]
    exact setIntegral_congr_fun (hs.prod measurableSet_Icc) fun p _ ↦
      congrArg (fun w : ℂ ↦ ‖f w‖ ^ 2) (hsymm_eq p)
  have hprod_eq : ∫ p in s ×ˢ Set.Icc c d, ‖f ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2
      ∂(volume.prod volume) =
      ∫ p : ℝ × ℝ, (s ×ˢ Set.Icc c d).indicator (stripSliceSq f c d) p ∂μs := by
    rw [← hmeas_eq]
    calc ∫ p in s ×ˢ Set.Icc c d, ‖f ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 ∂μs
        = ∫ p in s ×ˢ Set.Icc c d, stripSliceSq f c d p ∂μs :=
          setIntegral_congr_fun (hs.prod measurableSet_Icc) fun p hp ↦ by
            dsimp only [stripSliceSq]; rw [ite_eq_left hp.2]
      _ = ∫ p : ℝ × ℝ, (s ×ˢ Set.Icc c d).indicator (stripSliceSq f c d) p ∂μs :=
          (integral_indicator (hs.prod measurableSet_Icc)).symm
  exact hmono.trans (hW_eq.trans hprod_eq).le

private lemma im_bounds_of_mem_closedBall {z w : ℂ} {r : ℝ} (hw : w ∈ closedBall z r) :
    z.im - r ≤ w.im ∧ w.im ≤ z.im + r := by
  rw [mem_closedBall, dist_eq_norm] at hw
  have him := abs_le.mp ((by simp : |w.im - z.im| = |(w - z).im|).trans_le
    ((abs_im_le_norm (w - z)).trans hw))
  exact ⟨by linarith [him.1], by linarith [him.2]⟩

/-- **Pointwise interior bound on $H^2(\Pi_+)$**: for every `f : HalfPlaneHardyTwoSpace` and
`z ∈ UpperHalfPlane.upperHalfPlaneSet`, `‖f z‖ ≤ (2 / √π) * ‖f‖ / (Im z) ^ (1 / 2)`. -/
theorem norm_apply_le (f : HalfPlaneHardyTwoSpace) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    ‖f z‖ ≤ (2 / Real.sqrt Real.pi) * ‖f‖ / z.im ^ (1 / 2 : ℝ) := by
  have hy : 0 < z.im := hz
  set r : ℝ := z.im / 2 with hr_def
  have hr : 0 < r := half_pos hy
  have him_bounds : ∀ w ∈ closedBall z r, z.im / 2 ≤ w.im ∧ w.im ≤ 3 * z.im / 2 := fun w hw ↦
    ⟨by linarith [(im_bounds_of_mem_closedBall hw).1, hr_def],
     by linarith [(im_bounds_of_mem_closedBall hw).2, hr_def]⟩
  have hmvi := pi_mul_sq_mul_norm_sq_le_ball f hr fun w hw ↦
    show 0 < w.im by linarith [(him_bounds w hw).1]
  have hstrip := setIntegral_ball_le_stripSliceSq f (z := z) (r := r)
    (c := z.im / 2) (d := 3 * z.im / 2) (s := Set.univ) hr MeasurableSet.univ fun w hw ↦
    ⟨trivial, him_bounds w (ball_subset_closedBall hw)⟩
  have hint_le : ∫ p : ℝ × ℝ, ((Set.univ : Set ℝ) ×ˢ Set.Icc (z.im / 2) (3 * z.im / 2)).indicator
      (stripSliceSq f (z.im / 2) (3 * z.im / 2)) p
      ∂(volume.prod (volume.restrict (Set.Icc (z.im / 2) (3 * z.im / 2)))) ≤ z.im * ‖f‖ ^ 2 := by
    have heq : (fun p : ℝ × ℝ ↦ ((Set.univ : Set ℝ) ×ˢ Set.Icc (z.im / 2) (3 * z.im / 2)).indicator
        (stripSliceSq f (z.im / 2) (3 * z.im / 2)) p) = stripSliceSq f (z.im / 2) (3 * z.im / 2) :=
      funext fun p ↦ by by_cases hp : p.2 ∈ Set.Icc (z.im / 2) (3 * z.im / 2) <;>
        simp [Set.indicator, stripSliceSq, hp]
    have hint_prod := integrable_stripSliceSq f (c := z.im / 2) (d := 3 * z.im / 2) hr
    rw [heq, integral_prod_symm _ hint_prod]
    calc ∫ v in Set.Icc (z.im / 2) (3 * z.im / 2),
          ∫ u : ℝ, stripSliceSq f (z.im / 2) (3 * z.im / 2) (u, v)
        ≤ ∫ _ in Set.Icc (z.im / 2) (3 * z.im / 2), ‖f‖ ^ 2 :=
          setIntegral_mono_on hint_prod.integral_prod_right (integrableOn_const (by simp))
            measurableSet_Icc fun v hv ↦ by
              simp_rw [stripSliceSq, ite_eq_left hv]
              exact f.integral_norm_sq_slice_le_norm_sq (hr.trans_le hv.1)
      _ = z.im * ‖f‖ ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]; ring
  have hsq : ‖f z‖ ^ 2 ≤ ((2 / Real.sqrt Real.pi) * ‖f‖ / z.im ^ (1 / 2 : ℝ)) ^ 2 := by
    have hpi := Real.pi_pos
    have hz_sq : (z.im ^ (1 / 2 : ℝ)) ^ 2 = z.im := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]; norm_num
    refine ((le_div_iff₀' (by positivity : 0 < Real.pi * (z.im / 2) ^ 2)).mpr
      (hmvi.trans (hstrip.trans hint_le))).trans (le_of_eq ?_)
    calc z.im * ‖f‖ ^ 2 / (Real.pi * (z.im / 2) ^ 2)
        = (4 / Real.pi) * ‖f‖ ^ 2 / z.im := by field_simp [hpi.ne', hy.ne']; ring
      _ = ((2 / Real.sqrt Real.pi) * ‖f‖ / z.im ^ (1 / 2 : ℝ)) ^ 2 := by
          rw [div_pow, mul_pow, div_pow, hz_sq, Real.sq_sqrt hpi.le]; ring
  nlinarith [norm_nonneg (f z), show (0 : ℝ) ≤ (2 / Real.sqrt Real.pi) * ‖f‖ / z.im ^ (1 / 2 : ℝ)
    from by positivity]

end PointwiseAndDerivativeBounds

section Completeness

/-- `HalfPlaneHardyTwoSpace` is a complete normed space (Banach space). -/
instance instCompleteSpace : CompleteSpace HalfPlaneHardyTwoSpace := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hunif : ∀ K : Set ℂ, K ⊆ UpperHalfPlane.upperHalfPlaneSet → IsCompact K →
      UniformCauchySeqOn (fun n z ↦ u n z) atTop K := fun K hKsub hK ↦ by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp [Metric.uniformCauchySeqOn_iff]
    obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKne Complex.continuous_im.continuousOn
    have hy₀ : 0 < z₀.im := hKsub hz₀
    set C : ℝ := (2 / Real.sqrt Real.pi) / z₀.im ^ (1 / 2 : ℝ)
    have hC : 0 < C := by dsimp [C]; positivity
    rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / C) (div_pos hε hC)
    refine ⟨N, fun m hm n hn z hz ↦ ?_⟩
    have hp := (u m - u n).norm_apply_le (hKsub hz)
    rw [sub_apply, ← dist_eq_norm] at hp
    have hpow := Real.rpow_le_rpow hy₀.le (hmin hz) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    calc dist (u m z) (u n z)
        ≤ (2 / Real.sqrt Real.pi) * ‖u m - u n‖ / z.im ^ (1 / 2 : ℝ) := hp
      _ ≤ (2 / Real.sqrt Real.pi) * ‖u m - u n‖ / z₀.im ^ (1 / 2 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hy₀ _) hpow
      _ = C * dist (u m) (u n) := by rw [dist_eq_norm]; dsimp [C]; ring
      _ < C * (ε / C) := mul_lt_mul_of_pos_left (hN m hm n hn) hC
      _ = ε := mul_div_cancel₀ ε hC.ne'
  let g₀ : ℂ → ℂ := fun z ↦ limUnder atTop (fun n ↦ u n z)
  have hpoint : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      Tendsto (fun n ↦ u n z) atTop (𝓝 (g₀ z)) := fun z hz ↦
    ((hunif {z} (singleton_subset_iff.mpr hz) isCompact_singleton).cauchySeq
      (mem_singleton z)).tendsto_limUnder
  have hg_diff : DifferentiableOn ℂ g₀ UpperHalfPlane.upperHalfPlaneSet :=
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact UpperHalfPlane.isOpen_upperHalfPlaneSet).mpr
      fun K hKsub hK ↦ (hunif K hKsub hK).tendstoUniformlyOn_of_tendsto
        fun z hz ↦ hpoint z (hKsub hz)).differentiableOn
      (Eventually.of_forall fun n ↦ (u n).differentiableOn)
      UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hg_zero : ∀ z : ℂ, z ∉ UpperHalfPlane.upperHalfPlaneSet → g₀ z = 0 := fun z hz ↦ by
    have hconst : (fun n : ℕ ↦ u n z) = fun _ ↦ (0 : ℂ) :=
      funext fun n ↦ (u n).apply_eq_zero_of_notMem hz
    dsimp only [g₀]; rw [hconst]; exact tendsto_const_nhds.limUnder_eq
  have hfatou : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      halfPlaneHardyTwoENormSq (fun z ↦ g₀ z - u m z) ≤ ENNReal.ofReal (ε ^ 2) := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [halfPlaneHardyTwoENormSq_le_iff]; intro y hy
    have hlim_x : ∀ x : ℝ, ‖g₀ ((x : ℂ) + (y : ℂ) * I) - u m ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ 2 =
        liminf (fun n : ℕ ↦ ‖(u n - u m) ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ 2) atTop := fun x ↦ by
      have hz_uhp : (x : ℂ) + (y : ℂ) * I ∈ UpperHalfPlane.upperHalfPlaneSet := by
        change 0 < ((x : ℂ) + (y : ℂ) * I).im; simpa using hy
      have hsub : Tendsto (fun n : ℕ ↦ (u n - u m) ((x : ℂ) + (y : ℂ) * I)) atTop
          (𝓝 (g₀ ((x : ℂ) + (y : ℂ) * I) - u m ((x : ℂ) + (y : ℂ) * I))) := by
        simpa [sub_apply] using (hpoint _ hz_uhp).sub tendsto_const_nhds
      exact (ENNReal.Tendsto.pow (n := 2) ((continuous_eNorm.tendsto _).comp hsub)).liminf_eq.symm
    have hmeas_n : ∀ n : ℕ,
        Measurable (fun x : ℝ ↦ ‖(u n - u m) ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ 2) := fun n ↦
      ((continuous_slice_of_differentiableOn (u n - u m).differentiableOn
        hy).measurable.eNorm).pow_const 2
    have hle_n : ∀ n : ℕ, N ≤ n →
        ∫⁻ x : ℝ, ‖(u n - u m) ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ 2 ≤ ENNReal.ofReal (ε ^ 2) :=
      fun n hn ↦ by
        refine (lintegral_slice_le_halfPlaneHardyTwoENormSq (⇑(u n - u m)) hy).trans ?_
        rw [← ofReal_norm_sq (u n - u m)]
        have hlt : ‖u n - u m‖ < ε := by simpa [dist_eq_norm] using hN n hn m hm
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hlt.le 2)
    calc ∫⁻ x : ℝ, ‖g₀ ((x : ℂ) + (y : ℂ) * I) - u m ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ 2
        = ∫⁻ x : ℝ, liminf (fun n : ℕ ↦ ‖(u n - u m) ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ 2) atTop :=
          lintegral_congr hlim_x
      _ ≤ liminf (fun n : ℕ ↦ ∫⁻ x : ℝ, ‖(u n - u m) ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ 2) atTop :=
          lintegral_liminf_le hmeas_n
      _ ≤ ENNReal.ofReal (ε ^ 2) :=
          liminf_le_of_frequently_le' ((eventually_atTop.mpr ⟨N, hle_n⟩).frequently)
  obtain ⟨N₀, hN₀⟩ := hfatou 1 one_pos
  have hg_bound : halfPlaneHardyTwoENormSq g₀ < ⊤ := by
    rw [show g₀ = (fun z ↦ g₀ z - u N₀ z) + (u N₀ : ℂ → ℂ) from by ext z; simp]
    exact (halfPlaneHardyTwoENormSq_add_le_four (hg_diff.sub (u N₀).differentiableOn)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num)
        ((hN₀ N₀ le_rfl).trans_lt (by norm_num)),
        ENNReal.mul_lt_top (by norm_num) (u N₀).halfPlaneHardyTwoENormSq_lt_top⟩)
  let g : HalfPlaneHardyTwoSpace := ⟨g₀, hg_diff, hg_zero, hg_bound⟩
  refine ⟨g, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hfatou (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm ↦ ?_⟩
  have he := hN m hm
  change halfPlaneHardyTwoENormSq (⇑(g - u m)) ≤ ENNReal.ofReal ((ε / 2) ^ 2) at he
  rw [← ofReal_norm_sq (g - u m)] at he
  have hsq := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg (ε / 2))).mp he
  have hnorm_le : ‖g - u m‖ ≤ ε / 2 := by nlinarith [norm_nonneg (g - u m), half_pos hε]
  rw [dist_comm, dist_eq_norm]; linarith

end Completeness

section HigherDerivativeBounds

/-- **Cauchy growth bound for arbitrary-order derivatives in $H^2(\Pi_+)$**:
for every `n : ℕ`, `f : HalfPlaneHardyTwoSpace`, and `z ∈ UpperHalfPlane.upperHalfPlaneSet`,
`‖iteratedDeriv n f z‖ ≤ ((n! : ℝ) * 2 ^ ((n : ℝ) + 3 / 2) / √π) * ‖f‖ / (Im z) ^ (n + 1 / 2)`. -/
theorem norm_iteratedDeriv_le (n : ℕ) (f : HalfPlaneHardyTwoSpace) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    ‖iteratedDeriv n f z‖ ≤
      ((n.factorial : ℝ) * 2 ^ ((n : ℝ) + 3 / 2) / Real.sqrt Real.pi) * ‖f‖ /
        z.im ^ ((n : ℝ) + 1 / 2) := by
  have hy : 0 < z.im := hz
  set R : ℝ := z.im / 2 with hR_def
  have hR : 0 < R := half_pos hy
  have hsub_uhp : closedBall z R ⊆ UpperHalfPlane.upperHalfPlaneSet := fun w hw ↦ by
    change 0 < w.im; linarith [(im_bounds_of_mem_closedBall hw).1, hR_def]
  have hdiff_cl : DiffContOnCl ℂ (f : ℂ → ℂ) (ball z R) :=
    ⟨f.differentiableOn.mono (ball_subset_closedBall.trans hsub_uhp),
      f.continuousOn.mono (closure_ball_subset_closedBall.trans hsub_uhp)⟩
  set C : ℝ := (2 * 2 ^ (1 / 2 : ℝ) / Real.sqrt Real.pi) * ‖f‖ / z.im ^ (1 / 2 : ℝ)
  have hC : ∀ w ∈ sphere z R, ‖f w‖ ≤ C := fun w hw ↦ by
    have hw_im : z.im / 2 ≤ w.im := by
      linarith [(im_bounds_of_mem_closedBall (sphere_subset_closedBall hw)).1, hR_def]
    have hpow := Real.rpow_le_rpow hR.le hw_im (by norm_num : (0 : ℝ) ≤ 1 / 2)
    refine (f.norm_apply_le (hsub_uhp (sphere_subset_closedBall hw))).trans
      ((div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hR _) hpow).trans_eq ?_)
    dsimp only [C]; rw [Real.div_rpow hy.le (by norm_num)]
    field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos, hy.ne']
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hdiff_cl hC).trans_eq ?_
  have hpow2 : (2 : ℝ) ^ ((n : ℝ) + 3 / 2) = 2 * 2 ^ (1 / 2 : ℝ) * 2 ^ n := by
    rw [show (n : ℝ) + 3 / 2 = 1 + (1 / 2 + (n : ℝ)) by ring,
      Real.rpow_add two_pos, Real.rpow_one, Real.rpow_add two_pos, Real.rpow_natCast]; ring
  have hpow_im : z.im ^ ((n : ℝ) + 1 / 2) = z.im ^ (1 / 2 : ℝ) * z.im ^ n := by
    rw [add_comm (n : ℝ) (1 / 2 : ℝ), Real.rpow_add hy, Real.rpow_natCast]
  dsimp only [C]; rw [hR_def, div_pow, hpow2, hpow_im]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos, hy.ne']

/-- Uniform Cauchy growth bound for derivatives of order `n ≤ 2` in $H^2(\Pi_+)$. -/
theorem exists_uniform_deriv_bound_le_two :
    ∃ C > 0, ∀ (f : HalfPlaneHardyTwoSpace) {z : ℂ},
      z ∈ UpperHalfPlane.upperHalfPlaneSet → ∀ n ≤ 2,
        ‖iteratedDeriv n f z‖ ≤ C * ‖f‖ / z.im ^ ((n : ℝ) + 1 / 2) := by
  refine ⟨2 * 2 ^ (7 / 2 : ℝ) / Real.sqrt Real.pi, by positivity, fun f z hz n hn ↦ ?_⟩
  refine (f.norm_iteratedDeriv_le n hz).trans ?_
  have hfac : (n.factorial : ℝ) ≤ 2 := by interval_cases n <;> norm_num
  have hpow2 : (2 : ℝ) ^ ((n : ℝ) + 3 / 2) ≤ 2 ^ (7 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [show (n : ℝ) ≤ 2 by exact_mod_cast hn])
  have him_nn : 0 ≤ z.im ^ ((n : ℝ) + 1 / 2) := Real.rpow_nonneg (hz : 0 < z.im).le _
  gcongr

/-- First-derivative Cauchy growth bound in $H^2(\Pi_+)$:
`‖deriv f z‖ ≤ (2 ^ (5 / 2 : ℝ) / √π) * ‖f‖ / (Im z) ^ (3 / 2)`. -/
theorem norm_deriv_le (f : HalfPlaneHardyTwoSpace) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    ‖deriv f z‖ ≤ (2 ^ (5 / 2 : ℝ) / Real.sqrt Real.pi) * ‖f‖ / z.im ^ (3 / 2 : ℝ) := by
  have h := f.norm_iteratedDeriv_le 1 hz; norm_num at h; exact h

/-- Second-derivative Cauchy growth bound in $H^2(\Pi_+)$:
`‖deriv (deriv f) z‖ ≤ (2 * 2 ^ (7 / 2 : ℝ) / √π) * ‖f‖ / (Im z) ^ (5 / 2)`. -/
theorem norm_deriv_deriv_le (f : HalfPlaneHardyTwoSpace) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    ‖deriv (deriv f) z‖ ≤
      (2 * 2 ^ (7 / 2 : ℝ) / Real.sqrt Real.pi) * ‖f‖ / z.im ^ (5 / 2 : ℝ) := by
  have h := f.norm_iteratedDeriv_le 2 hz
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h; norm_num at h; exact h

end HigherDerivativeBounds

/-! ### Section 4: Horizontal-Strip Decay at Infinity -/

section HorizontalStripDecay

/-- **Horizontal-strip decay at infinity**: for `0 < a`, `f : HalfPlaneHardyTwoSpace`,
and `ε > 0`, there exists `M > 0` such that `‖f z‖ < ε` whenever `a ≤ z.im ≤ b` and
`M < |z.re|`. -/
theorem exists_norm_lt_of_abs_re_gt (f : HalfPlaneHardyTwoSpace) {a b : ℝ} (ha : 0 < a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M > 0, ∀ z : ℂ, a ≤ z.im → z.im ≤ b → M < |z.re| → ‖f z‖ < ε := by
  set r : ℝ := a / 2 with hr_def
  have hr : 0 < r := half_pos ha
  set d : ℝ := b + r
  let μ_strip : Measure (ℝ × ℝ) := volume.prod (volume.restrict (Set.Icc r d))
  let F : ℕ → ℝ × ℝ → ℝ := fun n p ↦ if (n : ℝ) ≤ |p.1| then stripSliceSq f r d p else 0
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) μ_strip := fun n ↦
    ((measurable_stripSliceSq f hr).ite
      (measurableSet_le measurable_const (continuous_abs.comp continuous_fst).measurable)
      measurable_const).aestronglyMeasurable
  have hF_bound : ∀ n : ℕ, ∀ᵐ p ∂μ_strip, ‖F n p‖ ≤ stripSliceSq f r d p := fun n ↦
    Eventually.of_forall fun p ↦ by
      have hnn : 0 ≤ stripSliceSq f r d p := by dsimp only [stripSliceSq]; split_ifs <;> positivity
      dsimp only [F]; split_ifs
      · exact (Real.norm_of_nonneg hnn).le
      · rw [norm_zero]; exact hnn
  have hF_lim : ∀ᵐ p ∂μ_strip, Tendsto (fun n : ℕ ↦ F n p) atTop (𝓝 (0 : ℝ)) :=
    Eventually.of_forall fun p ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt |p.1|
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      dsimp only [F]; rw [ite_eq_right (not_le.mpr (hN.trans_le (Nat.cast_le.mpr hn)))]
  have htend : Tendsto (fun n : ℕ ↦ ∫ p : ℝ × ℝ, F n p ∂μ_strip) atTop (𝓝 (0 : ℝ)) := by
    simpa using tendsto_integral_of_dominated_convergence (stripSliceSq f r d) hF_meas
      (f.integrable_stripSliceSq hr) hF_bound hF_lim
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (Real.pi * r ^ 2 * ε ^ 2) (by positivity)
  have hN_lt : ∫ p : ℝ × ℝ, F N p ∂μ_strip < Real.pi * r ^ 2 * ε ^ 2 := by
    have h1 := hN N le_rfl; rw [Real.dist_0_eq_abs] at h1; exact (le_abs_self _).trans_lt h1
  refine ⟨(N : ℝ) + r, by positivity, fun z hza hzb hzre ↦ ?_⟩
  have hmvi := pi_mul_sq_mul_norm_sq_le_ball f hr fun w hw ↦ by
    change 0 < w.im; linarith [(im_bounds_of_mem_closedBall hw).1, hza, hr_def]
  have hm_set : MeasurableSet {u : ℝ | (N : ℝ) ≤ |u|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hsub_strip : ball z r ⊆ {w : ℂ | w.re ∈ {u : ℝ | (N : ℝ) ≤ |u|} ∧ w.im ∈ Set.Icc r d} :=
    fun w hw ↦ by
      have hw_cb := ball_subset_closedBall hw
      have him := im_bounds_of_mem_closedBall hw_cb
      rw [mem_ball, dist_eq_norm] at hw
      have hre_abs : |z.re| - |w.re| ≤ r := by
        calc |z.re| - |w.re| ≤ |z.re - w.re| := abs_sub_abs_le_abs_sub z.re w.re
          _ = |(w - z).re| := by rw [abs_sub_comm]; simp
          _ ≤ ‖w - z‖ := abs_re_le_norm (w - z)
          _ ≤ r := hw.le
      exact ⟨by change (N : ℝ) ≤ |w.re|; linarith,
        ⟨by linarith [him.1, hza, hr_def], by dsimp [d]; linarith [him.2, hzb]⟩⟩
  have hstrip := setIntegral_ball_le_stripSliceSq f hr hm_set hsub_strip
  have hF_eq : ∫ p : ℝ × ℝ, ({u : ℝ | (N : ℝ) ≤ |u|} ×ˢ Set.Icc r d).indicator
      (stripSliceSq f r d) p ∂μ_strip = ∫ p : ℝ × ℝ, F N p ∂μ_strip :=
    integral_congr_ae (Eventually.of_forall fun p ↦ by
      dsimp only [F, stripSliceSq, Set.indicator]
      by_cases h1 : (N : ℝ) ≤ |p.1| <;> by_cases h2 : p.2 ∈ Set.Icc r d <;> simp [h1, h2])
  rw [hF_eq] at hstrip
  have hlt_sq : ‖f z‖ ^ 2 < ε ^ 2 :=
    lt_of_mul_lt_mul_left ((hmvi.trans hstrip).trans_lt hN_lt) (by positivity)
  nlinarith [norm_nonneg (f z)]

/-- **Filter form of horizontal-strip decay at infinity**: for `0 < a` and `b : ℝ`, any
`f : HalfPlaneHardyTwoSpace` tends to `0` along `cobounded ℂ` restricted to the strip
`{z ∈ Π_+ | a ≤ z.im ∧ z.im ≤ b}`. -/
theorem tendsto_cobounded_strip (f : HalfPlaneHardyTwoSpace) {a b : ℝ} (ha : 0 < a) :
    Tendsto f (Bornology.cobounded ℂ ⊓
      Filter.principal {z : ℂ | z ∈ UpperHalfPlane.upperHalfPlaneSet ∧ a ≤ z.im ∧ z.im ≤ b})
      (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨M, _, hM⟩ := f.exists_norm_lt_of_abs_re_gt ha (b := b) hε
  refine Filter.mem_of_superset (Filter.inter_mem_inf
    ((Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_of_mem (i := M + b) trivial)
    (Filter.mem_principal_self _)) fun z hz ↦ ?_
  rcases hz with ⟨hz_out, _, hza, hzb⟩
  rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hz_out
  have hnorm_le : ‖z‖ ≤ |z.re| + |z.im| := by
    calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * I‖ := by rw [Complex.re_add_im z]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by simp [Complex.norm_real]
  have him_abs : |z.im| ≤ b := by rw [abs_of_pos (ha.trans_le hza)]; exact hzb
  simpa [dist_zero_right] using hM z hza hzb (by linarith)

end HorizontalStripDecay

end HalfPlaneHardyTwoSpace

/-! ### Section 5: Explicit Test Functions and Translation Witnesses -/

section TestFunctions

private lemma integrable_inv_add_one_sq_sq : Integrable (fun t : ℝ ↦ (t ^ 2 + 1)⁻¹ ^ 2) volume := by
  refine Integrable.mono' integrable_inv_one_add_sq
    ((continuous_id.pow 2 |>.add continuous_const).inv₀
      (fun t ↦ (by positivity : (0 : ℝ) < t ^ 2 + 1).ne') |>.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  have hpos : 0 < t ^ 2 + 1 := by positivity
  rw [Real.norm_of_nonneg (sq_nonneg _), sq, add_comm 1 (t ^ 2)]
  exact mul_le_of_le_one_left (inv_nonneg.mpr hpos.le)
    (inv_le_one_of_one_le₀ (by linarith [sq_nonneg t]))

private lemma tendsto_div_sq_add_one_zero_atTop :
    Tendsto (fun t : ℝ ↦ t / (t ^ 2 + 1)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < t ^ 2 + 1), abs_of_pos ht]
  calc t / (t ^ 2 + 1) ≤ t / t ^ 2 :=
        div_le_div_of_nonneg_left ht.le (sq_pos_of_pos ht) (by linarith)
    _ = t⁻¹ := by rw [sq]; field_simp [ht.ne']

private lemma tendsto_div_sq_add_one_zero_atBot :
    Tendsto (fun t : ℝ ↦ t / (t ^ 2 + 1)) atBot (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp tendsto_abs_atBot_atTop)
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < t ^ 2 + 1), Function.comp_apply]
  calc |t| / (t ^ 2 + 1) ≤ |t| / t ^ 2 :=
        div_le_div_of_nonneg_left (abs_nonneg t) (sq_pos_of_ne_zero ht.ne) (by linarith)
    _ = |t|⁻¹ := by rw [← sq_abs, sq]; field_simp [(abs_pos.mpr ht.ne).ne']

private lemma integral_inv_sq_add_one_sq : ∫ t : ℝ, (t ^ 2 + 1)⁻¹ ^ 2 = Real.pi / 2 := by
  let F : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (t / (t ^ 2 + 1) + Real.arctan t)
  have hderiv : ∀ t : ℝ, HasDerivAt F ((t ^ 2 + 1)⁻¹ ^ 2) t := fun t ↦ by
    have hpos : 0 < t ^ 2 + 1 := by positivity
    have hd1 := (hasDerivAt_id t).div (((hasDerivAt_id t).fun_pow 2).add_const 1) hpos.ne'
    refine ((hd1.add (Real.hasDerivAt_arctan t)).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    field_simp [hpos.ne']; ring
  have htop : Tendsto F atTop (𝓝 (Real.pi / 4)) := by
    have h := (tendsto_div_sq_add_one_zero_atTop.add
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop)).const_mul (1 / 2 : ℝ)
    dsimp only [F]; rwa [show (1 / 2 : ℝ) * (0 + Real.pi / 2) = Real.pi / 4 by ring] at h
  have hbot : Tendsto F atBot (𝓝 (-(Real.pi / 4))) := by
    have h := (tendsto_div_sq_add_one_zero_atBot.add
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot)).const_mul (1 / 2 : ℝ)
    dsimp only [F]; rwa [show (1 / 2 : ℝ) * (0 + -(Real.pi / 2)) = -(Real.pi / 4) by ring] at h
  linarith [integral_of_hasDerivAt_of_tendsto hderiv integrable_inv_add_one_sq_sq hbot htop]

private lemma inv_add_sq_sq_eq (u : ℝ) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ((x - u) ^ 2 + a ^ 2)⁻¹ ^ 2 = (a ^ 4)⁻¹ * (((x - u) / a) ^ 2 + 1)⁻¹ ^ 2 := by
  have hden : 0 < ((x - u) / a) ^ 2 + 1 := by positivity
  field_simp [ha.ne', hden.ne']

private lemma inv_add_sq_eq (u : ℝ) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ((x - u) ^ 2 + a ^ 2)⁻¹ = (a ^ 2)⁻¹ * (1 + ((x - u) / a) ^ 2)⁻¹ := by
  have hden : 0 < 1 + ((x - u) / a) ^ 2 := by positivity
  field_simp [ha.ne', hden.ne']; ring

/-- Exact improper integral `∫ x : ℝ, ((x - u) ^ 2 + a ^ 2)⁻¹ ^ 2 = π / (2 * a ^ 3)` for `0 < a`. -/
theorem integral_inv_add_sq_sq (u : ℝ) {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, ((x - u) ^ 2 + a ^ 2)⁻¹ ^ 2 = Real.pi / (2 * a ^ 3) := by
  simp_rw [inv_add_sq_sq_eq u ha]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun t : ℝ ↦ ((t / a) ^ 2 + 1)⁻¹ ^ 2) u,
    Measure.integral_comp_div (fun t : ℝ ↦ (t ^ 2 + 1)⁻¹ ^ 2) a, smul_eq_mul,
    abs_of_pos ha, integral_inv_sq_add_one_sq]
  field_simp [ha.ne']

private lemma integral_inv_add_sq (u : ℝ) {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, ((x - u) ^ 2 + a ^ 2)⁻¹ = Real.pi / a := by
  simp_rw [inv_add_sq_eq u ha]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun t : ℝ ↦ (1 + (t / a) ^ 2)⁻¹) u,
    Measure.integral_comp_div (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) a, smul_eq_mul,
    abs_of_pos ha, integral_univ_inv_one_add_sq]
  field_simp [ha.ne']

private lemma halfPlaneHardyTwoENormSq_eq_of_slices {f : ℂ → ℂ} (g : ℝ → ℝ) {M : ℝ}
    (hint : ∀ y : ℝ, 0 < y → Integrable (fun x : ℝ ↦ ‖f ((x : ℂ) + (y : ℂ) * I)‖ ^ 2) volume)
    (hval : ∀ y : ℝ, 0 < y → ∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 = g y)
    (hle : ∀ y : ℝ, 0 < y → g y ≤ M)
    (htend : Tendsto (fun n : ℕ ↦ g (1 / ((n : ℝ) + 1))) atTop (𝓝 M)) :
    halfPlaneHardyTwoENormSq f = ENNReal.ofReal M := by
  have hslice : ∀ y : ℝ, 0 < y →
      ∫⁻ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ 2 = ENNReal.ofReal (g y) := fun y hy ↦ by
    simp_rw [← ofReal_norm_sq_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal (hint y hy)
      (Eventually.of_forall fun _ ↦ sq_nonneg _), hval y hy]
  refine le_antisymm ?_ ?_
  · rw [halfPlaneHardyTwoENormSq_le_iff]; intro y hy
    rw [hslice y hy]; exact ENNReal.ofReal_le_ofReal (hle y hy)
  · refine le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend)
      (Eventually.of_forall fun n ↦ ?_)
    have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
    change ENNReal.ofReal (g (1 / ((n : ℝ) + 1))) ≤ halfPlaneHardyTwoENormSq f
    rw [← hslice _ hn]; exact lintegral_slice_le_halfPlaneHardyTwoENormSq f hn

/-- The normalized reproducing-derivative test kernel on the upper half-plane:
$k_w(z) = \frac{(\mathrm{Im}\, w)^{3/2}}{\sqrt{\pi} (z - \overline{w})^2}$. -/
noncomputable def halfPlaneTestKernel (w z : ℂ) : ℂ :=
  ((w.im ^ (3 / 2 : ℝ) / Real.sqrt Real.pi : ℝ) : ℂ) / (z - starRingEnd ℂ w) ^ 2

/-- Definitional expansion of `Complex.halfPlaneTestKernel`. -/
theorem halfPlaneTestKernel_def (w z : ℂ) :
    halfPlaneTestKernel w z =
      ((w.im ^ (3 / 2 : ℝ) / Real.sqrt Real.pi : ℝ) : ℂ) / (z - starRingEnd ℂ w) ^ 2 := rfl

private lemma sub_star_ne_zero_of_im_pos {w z : ℂ} (hw : 0 < w.im) (hz : 0 < z.im) :
    z - starRingEnd ℂ w ≠ 0 := fun h0 ↦ by
  have him := congrArg Complex.im h0
  simp only [sub_im, conj_im, zero_im] at him; linarith

/-- Holomorphicity of `halfPlaneTestKernel (w : ℂ)` on `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem differentiableOn_halfPlaneTestKernel (w : UpperHalfPlane) :
    DifferentiableOn ℂ (halfPlaneTestKernel (w : ℂ)) UpperHalfPlane.upperHalfPlaneSet := by
  intro z hz
  have h1 : DifferentiableAt ℂ (fun ζ : ℂ ↦ (ζ - starRingEnd ℂ (w : ℂ)) ^ 2) z := by fun_prop
  exact ((differentiableAt_const _).div h1
    (pow_ne_zero 2 (sub_star_ne_zero_of_im_pos w.im_pos hz))).differentiableWithinAt

private lemma norm_sq_halfPlaneTestKernel (w : UpperHalfPlane) (x y : ℝ) :
    ‖halfPlaneTestKernel (w : ℂ) ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 =
      ((w.im ^ 3) / Real.pi) * ((x - w.re) ^ 2 + (y + w.im) ^ 2)⁻¹ ^ 2 := by
  have hpi := Real.pi_pos; have hw_im := w.im_pos
  have hden : ‖((x : ℂ) + (y : ℂ) * I) - starRingEnd ℂ (w : ℂ)‖ ^ 2 =
      (x - w.re) ^ 2 + (y + w.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      sub_zero, sub_im, add_im, mul_im, mul_one, zero_add, conj_re, conj_im, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im, sub_neg_eq_add]; ring
  have hnum_nn : 0 ≤ (w : ℂ).im ^ (3 / 2 : ℝ) / Real.sqrt Real.pi :=
    div_nonneg (Real.rpow_nonneg hw_im.le _) (Real.sqrt_nonneg _)
  rw [halfPlaneTestKernel_def, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hnum_nn,
    div_pow, div_pow, UpperHalfPlane.coe_im, Real.sq_sqrt hpi.le,
    ← Real.rpow_natCast (w.im ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hw_im.le,
    show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast, hden,
    div_eq_mul_inv, inv_pow]

/-- Exact extended squared Hardy norm of `halfPlaneTestKernel (w : ℂ)` equals
`ENNReal.ofReal (1 / 2)`. -/
theorem halfPlaneHardyTwoENormSq_halfPlaneTestKernel (w : UpperHalfPlane) :
    halfPlaneHardyTwoENormSq (halfPlaneTestKernel (w : ℂ)) = ENNReal.ofReal (1 / 2) := by
  have hw_im := w.im_pos; have hpi := Real.pi_pos
  refine halfPlaneHardyTwoENormSq_eq_of_slices (fun y ↦ w.im ^ 3 / (2 * (y + w.im) ^ 3))
    (fun y hy ↦ by
      have ha : 0 < y + w.im := by linarith
      simp_rw [norm_sq_halfPlaneTestKernel, inv_add_sq_sq_eq w.re ha]
      exact ((integrable_inv_add_one_sq_sq.comp_div ha.ne').comp_sub_right w.re).const_mul _
        |>.const_mul _)
    (fun y hy ↦ by
      have ha : 0 < y + w.im := by linarith
      simp_rw [norm_sq_halfPlaneTestKernel, integral_const_mul, integral_inv_add_sq_sq w.re ha]
      field_simp [hpi.ne', ha.ne'])
    (fun y hy ↦ by
      have hpow : w.im ^ 3 ≤ (y + w.im) ^ 3 := pow_le_pow_left₀ hw_im.le (by linarith) 3
      calc w.im ^ 3 / (2 * (y + w.im) ^ 3)
          ≤ w.im ^ 3 / (2 * w.im ^ 3) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        _ = 1 / 2 := by field_simp [hw_im.ne'])
    ?_
  have hden : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (1 / ((n : ℝ) + 1) + w.im) ^ 3)
      atTop (𝓝 (2 * w.im ^ 3)) := by
    simpa using (((tendsto_one_div_add_atTop_nhds_zero_nat.add
      (tendsto_const_nhds (x := w.im))).pow 3).const_mul (2 : ℝ))
  have hq := (tendsto_const_nhds (x := w.im ^ 3)).div hden (by positivity : 2 * w.im ^ 3 ≠ 0)
  rwa [show w.im ^ 3 / (2 * w.im ^ 3) = 1 / 2 by field_simp [hw_im.ne']] at hq

/-- The canonical reproducing-derivative test function `halfPlaneTestFun w` in
`HalfPlaneHardyTwoSpace` associated to `w : UpperHalfPlane`. -/
noncomputable def halfPlaneTestFun (w : UpperHalfPlane) : HalfPlaneHardyTwoSpace :=
  HalfPlaneHardyTwoSpace.mkOfDifferentiableOn (halfPlaneTestKernel (w : ℂ))
    (differentiableOn_halfPlaneTestKernel w)
    (by rw [halfPlaneHardyTwoENormSq_halfPlaneTestKernel]; exact ENNReal.ofReal_lt_top)

@[simp, grind =]
theorem halfPlaneTestFun_apply (w : UpperHalfPlane) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    halfPlaneTestFun w z = halfPlaneTestKernel (w : ℂ) z :=
  HalfPlaneHardyTwoSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ hz

/-- Outside `UpperHalfPlane.upperHalfPlaneSet`, `halfPlaneTestFun w` vanishes. -/
@[grind =]
theorem halfPlaneTestFun_apply_of_notMem (w : UpperHalfPlane) {z : ℂ}
    (hz : z ∉ UpperHalfPlane.upperHalfPlaneSet) :
    halfPlaneTestFun w z = 0 :=
  HalfPlaneHardyTwoSpace.mkOfDifferentiableOn_apply_of_notMem _ _ _ hz

/-- Exact squared norm `‖halfPlaneTestFun w‖ ^ 2 = 1 / 2`. -/
theorem norm_halfPlaneTestFun_sq (w : UpperHalfPlane) : ‖halfPlaneTestFun w‖ ^ 2 = 1 / 2 := by
  have he : ENNReal.ofReal (‖halfPlaneTestFun w‖ ^ 2) = ENNReal.ofReal (1 / 2) := by
    rw [HalfPlaneHardyTwoSpace.ofReal_norm_sq,
      halfPlaneHardyTwoENormSq_congr_on_uhp (g := halfPlaneTestKernel (w : ℂ))
        fun _ hz ↦ halfPlaneTestFun_apply w hz, halfPlaneHardyTwoENormSq_halfPlaneTestKernel]
  exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (by norm_num)).mp he

/-- Exact norm `‖halfPlaneTestFun w‖ = 1 / √2`. -/
theorem norm_halfPlaneTestFun (w : UpperHalfPlane) :
    ‖halfPlaneTestFun w‖ = 1 / Real.sqrt 2 := by
  have hsq : ‖halfPlaneTestFun w‖ ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
    rw [norm_halfPlaneTestFun_sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- Explicit derivative of `halfPlaneTestFun w` on `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem deriv_halfPlaneTestFun_apply (w : UpperHalfPlane) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    deriv (halfPlaneTestFun w) z = -2 * ((w.im ^ (3 / 2 : ℝ) / Real.sqrt Real.pi : ℝ) : ℂ) /
        (z - starRingEnd ℂ (w : ℂ)) ^ 3 := by
  have hne : z - starRingEnd ℂ (w : ℂ) ≠ 0 := sub_star_ne_zero_of_im_pos w.im_pos hz
  have hd : HasDerivAt (halfPlaneTestKernel (w : ℂ))
      (-2 * ((w.im ^ (3 / 2 : ℝ) / Real.sqrt Real.pi : ℝ) : ℂ) /
        (z - starRingEnd ℂ (w : ℂ)) ^ 3) z := by
    have h1 : HasDerivAt (fun ζ : ℂ ↦ (ζ - starRingEnd ℂ (w : ℂ)) ^ 2)
        (2 * (z - starRingEnd ℂ (w : ℂ))) z := by
      simpa using ((hasDerivAt_id z).sub_const _).fun_pow 2
    refine ((hasDerivAt_const z _).div h1 (pow_ne_zero 2 hne)).congr_deriv ?_
    rw [UpperHalfPlane.coe_im]; field_simp [hne]; ring
  rw [halfPlaneTestFun, HalfPlaneHardyTwoSpace.deriv_mkOfDifferentiableOn_of_mem _ _ _ hz, hd.deriv]

/-- Pointwise self-evaluation norm `‖halfPlaneTestFun w (w : ℂ)‖ = 1 / (4 √π (Im w)^(1/2))`. -/
theorem halfPlaneTestFun_self_norm (w : UpperHalfPlane) :
    ‖halfPlaneTestFun w (w : ℂ)‖ = 1 / (4 * Real.sqrt Real.pi * w.im ^ (1 / 2 : ℝ)) := by
  have hw_im := w.im_pos; have hpi := Real.pi_pos
  have hsub : (w : ℂ) - starRingEnd ℂ (w : ℂ) = ((2 * w.im : ℝ) : ℂ) * I := by
    simpa [Complex.ofReal_mul] using Complex.sub_conj (w : ℂ)
  have hnum_nn : 0 ≤ (w : ℂ).im ^ (3 / 2 : ℝ) / Real.sqrt Real.pi :=
    div_nonneg (Real.rpow_nonneg hw_im.le _) (Real.sqrt_nonneg _)
  rw [halfPlaneTestFun_apply w hw_im, halfPlaneTestKernel_def, hsub, norm_div, norm_pow,
    norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hnum_nn, Real.norm_of_nonneg (by positivity), UpperHalfPlane.coe_im,
    mul_pow]
  have hpow : w.im ^ (3 / 2 : ℝ) * w.im ^ (1 / 2 : ℝ) = w.im ^ 2 := by
    rw [← Real.rpow_add hw_im, show (3 / 2 : ℝ) + 1 / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  field_simp [Real.sqrt_ne_zero'.mpr hpi, hw_im.ne']
  rw [mul_comm (w.im ^ (3 / 2 : ℝ)) 4, mul_assoc 4, hpow]; ring

/-- Derivative self-evaluation norm
`‖deriv (halfPlaneTestFun w) (w : ℂ)‖ = 1 / (4 √π (Im w)^(3/2))`. -/
theorem deriv_halfPlaneTestFun_self_norm (w : UpperHalfPlane) :
    ‖deriv (halfPlaneTestFun w) (w : ℂ)‖ =
      1 / (4 * Real.sqrt Real.pi * w.im ^ (3 / 2 : ℝ)) := by
  have hw_im := w.im_pos; have hpi := Real.pi_pos
  have hsub : (w : ℂ) - starRingEnd ℂ (w : ℂ) = ((2 * w.im : ℝ) : ℂ) * I := by
    simpa [Complex.ofReal_mul] using Complex.sub_conj (w : ℂ)
  have hnum_nn : 0 ≤ w.im ^ (3 / 2 : ℝ) / Real.sqrt Real.pi :=
    div_nonneg (Real.rpow_nonneg hw_im.le _) (Real.sqrt_nonneg _)
  rw [deriv_halfPlaneTestFun_apply w hw_im, hsub, norm_div, norm_pow, norm_mul, norm_neg,
    Complex.norm_ofNat, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hnum_nn, Real.norm_of_nonneg (by positivity), mul_pow]
  have hpow : (w.im ^ (3 / 2 : ℝ)) ^ 2 = w.im ^ 3 := by
    rw [sq, ← Real.rpow_add hw_im, show (3 / 2 : ℝ) + 3 / 2 = (3 : ℕ) by norm_num,
      Real.rpow_natCast]
  field_simp [Real.sqrt_ne_zero'.mpr hpi, hw_im.ne']; rw [mul_comm _ 4, hpow]; ring

private lemma tendstoLocallyUniformlyOn_uhp_zero_of_isCompact_bound {F : ℕ → ℂ → ℂ}
    (h : ∀ K : Set ℂ, K ⊆ UpperHalfPlane.upperHalfPlaneSet → IsCompact K → K.Nonempty →
      ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ z ∈ K, ‖F n z‖ ≤ b n) :
    TendstoLocallyUniformlyOn F 0 atTop UpperHalfPlane.upperHalfPlaneSet := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact UpperHalfPlane.isOpen_upperHalfPlaneSet]
  intro K hKsub hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [TendstoUniformlyOn]
  obtain ⟨b, hb_lim, hb_le⟩ := h K hKsub hK hKne
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [hb_le, hb_lim (Metric.ball_mem_nhds 0 hε)] with n hn_le hn_eps z hz
  rw [Pi.zero_apply, dist_zero_left]
  change dist (b n) 0 < ε at hn_eps; rw [Real.dist_0_eq_abs] at hn_eps
  exact (hn_le z hz).trans_lt ((le_abs_self _).trans_lt hn_eps)

/-- As `(w n).im → 0⁺`, `halfPlaneTestFun (w n)` converges locally uniformly to `0` on
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem tendstoLocallyUniformlyOn_halfPlaneTestFun_zero_of_im {w : ℕ → UpperHalfPlane}
    (hw : Tendsto (fun n ↦ (w n).im) atTop (𝓝 0)) :
    TendstoLocallyUniformlyOn (fun n z ↦ halfPlaneTestFun (w n) z) 0 atTop
      UpperHalfPlane.upperHalfPlaneSet := by
  refine tendstoLocallyUniformlyOn_uhp_zero_of_isCompact_bound fun K hKsub hK hKne ↦ ?_
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKne Complex.continuous_im.continuousOn
  have hy₀ : 0 < z₀.im := hKsub hz₀
  refine ⟨fun n ↦ ((w n).im ^ (3 / 2 : ℝ) / Real.sqrt Real.pi) / z₀.im ^ 2, ?_,
    Eventually.of_forall fun n z hz ↦ ?_⟩
  · have hc := (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 3 / 2)).tendsto 0
    rw [Real.zero_rpow (by norm_num)] at hc
    simpa using ((hc.comp hw).div_const (Real.sqrt Real.pi)).div_const (z₀.im ^ 2)
  · have hz_im : 0 < z.im := hKsub hz; have hw_im : 0 < (w n).im := (w n).im_pos
    have hden : z₀.im ≤ ‖z - starRingEnd ℂ (w n : ℂ)‖ := by
      have him : z₀.im ≤ |(z - starRingEnd ℂ (w n : ℂ)).im| := by
        have him_eq : (z - starRingEnd ℂ (w n : ℂ)).im = z.im + (w n).im := by
          simp only [sub_im, conj_im, UpperHalfPlane.coe_im, sub_neg_eq_add]
        have hz_min : z₀.im ≤ z.im := hmin hz
        rw [him_eq, abs_of_pos (by linarith)]; linarith
      exact him.trans (abs_im_le_norm _)
    rw [halfPlaneTestFun_apply (w n) hz_im, halfPlaneTestKernel_def, norm_div, norm_pow,
      Complex.norm_real, UpperHalfPlane.coe_im, Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hy₀)
      (pow_le_pow_left₀ hy₀.le hden 2)

/-- As `‖(w n : ℂ)‖ → ∞`, `halfPlaneTestFun (w n)` converges locally uniformly to `0` on
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem tendstoLocallyUniformlyOn_halfPlaneTestFun_zero_of_norm {w : ℕ → UpperHalfPlane}
    (hw : Tendsto (fun n ↦ ‖(w n : ℂ)‖) atTop atTop) :
    TendstoLocallyUniformlyOn (fun n z ↦ halfPlaneTestFun (w n) z) 0 atTop
      UpperHalfPlane.upperHalfPlaneSet := by
  refine tendstoLocallyUniformlyOn_uhp_zero_of_isCompact_bound fun K hKsub hK hKne ↦ ?_
  obtain ⟨z₁, _, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  set R : ℝ := max ‖z₁‖ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨fun n ↦ (4 / Real.sqrt Real.pi) * ‖(w n : ℂ)‖ ^ (-(1 / 2 : ℝ)), ?_, ?_⟩
  · simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hw).const_mul
      (4 / Real.sqrt Real.pi)
  · filter_upwards [hw (Ici_mem_atTop (2 * R))] with n hn_big z hz
    have hwn_pos : 0 < ‖(w n : ℂ)‖ := lt_of_lt_of_le (by positivity) hn_big
    have hz_le : ‖z‖ ≤ R := (hmax hz).trans (le_max_left ‖z₁‖ 1)
    have hden : ‖(w n : ℂ)‖ / 2 ≤ ‖z - starRingEnd ℂ (w n : ℂ)‖ := by
      have htri := norm_sub_norm_le (starRingEnd ℂ (w n : ℂ)) z
      rw [Complex.norm_conj, norm_sub_rev] at htri
      linarith [show 2 * R ≤ ‖(w n : ℂ)‖ from hn_big]
    have hnum := Real.rpow_le_rpow (w n).im_pos.le ((le_abs_self _).trans (abs_im_le_norm _))
      (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have hden_sq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ ‖(w n : ℂ)‖ / 2) hden 2
    have hw_im : 0 < (w n).im := (w n).im_pos
    rw [halfPlaneTestFun_apply (w n) (hKsub hz), halfPlaneTestKernel_def, norm_div, norm_pow,
      Complex.norm_real, UpperHalfPlane.coe_im, Real.norm_of_nonneg (by positivity)]
    calc ((w n).im ^ (3 / 2 : ℝ) / Real.sqrt Real.pi) / ‖z - starRingEnd ℂ (w n : ℂ)‖ ^ 2
        ≤ (‖(w n : ℂ)‖ ^ (3 / 2 : ℝ) / Real.sqrt Real.pi) / (‖(w n : ℂ)‖ / 2) ^ 2 :=
          div_le_div₀ (by positivity) (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _))
            (by positivity) hden_sq
      _ = (4 / Real.sqrt Real.pi) * ‖(w n : ℂ)‖ ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg hwn_pos.le]
          have hpow2 : ‖(w n : ℂ)‖ ^ (3 / 2 : ℝ) * ‖(w n : ℂ)‖ ^ (1 / 2 : ℝ) = ‖(w n : ℂ)‖ ^ 2 := by
            rw [← Real.rpow_add hwn_pos, show (3 / 2 : ℝ) + 1 / 2 = (2 : ℕ) by norm_num,
              Real.rpow_natCast]
          field_simp [hwn_pos.ne']; rw [mul_assoc (2 ^ 2), hpow2]; ring

private lemma sub_nat_add_I_ne_zero (n : ℕ) {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    z - (n : ℂ) + I ≠ 0 := fun h0 ↦ by
  have him := congrArg Complex.im h0
  simp only [add_im, sub_im, natCast_im, I_im, zero_im, sub_zero] at him
  have hz_pos : 0 < z.im := hz; linarith

/-- Holomorphicity of `z ↦ (z - n + I)⁻¹` on `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem differentiableOn_halfPlaneShift (n : ℕ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ (z - (n : ℂ) + I)⁻¹) UpperHalfPlane.upperHalfPlaneSet := by
  intro z hz
  have h1 : DifferentiableAt ℂ (fun ζ : ℂ ↦ ζ - (n : ℂ) + I) z := by fun_prop
  exact (h1.inv (sub_nat_add_I_ne_zero n hz)).differentiableWithinAt

/-- Exact extended squared Hardy norm of `z ↦ (z - n + I)⁻¹` equals `ENNReal.ofReal π`. -/
theorem halfPlaneHardyTwoENormSq_shift (n : ℕ) :
    halfPlaneHardyTwoENormSq (fun z : ℂ ↦ (z - (n : ℂ) + I)⁻¹) = ENNReal.ofReal Real.pi := by
  have hpi := Real.pi_pos
  have hnorm_sq : ∀ x y : ℝ, ‖((x : ℂ) + (y : ℂ) * I - (n : ℂ) + I)⁻¹‖ ^ 2 =
      ((x - (n : ℝ)) ^ 2 + (y + 1) ^ 2)⁻¹ := fun x y ↦ by
    have hden : ‖(x : ℂ) + (y : ℂ) * I - (n : ℂ) + I‖ ^ 2 = (x - (n : ℝ)) ^ 2 + (y + 1) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [add_re, sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        sub_zero, natCast_re, add_zero, add_im, sub_im, mul_im, mul_one, zero_add, natCast_im]
      ring
    rw [norm_inv, inv_pow, hden]
  refine halfPlaneHardyTwoENormSq_eq_of_slices (fun y ↦ Real.pi / (y + 1))
    (fun y hy ↦ by
      have ha : 0 < y + 1 := by linarith
      simp_rw [hnorm_sq, inv_add_sq_eq (n : ℝ) ha]
      exact ((integrable_inv_one_add_sq.comp_div ha.ne').comp_sub_right (n : ℝ)).const_mul _)
    (fun y hy ↦ by simp_rw [hnorm_sq]; exact integral_inv_add_sq (n : ℝ) (by linarith))
    (fun y hy ↦ div_le_self hpi.le (by linarith)) ?_
  have h := (tendsto_const_nhds (x := Real.pi)).div
    (tendsto_one_div_add_atTop_nhds_zero_nat.add (tendsto_const_nhds (x := (1 : ℝ))))
    (by norm_num)
  rw [zero_add, div_one] at h; exact h

/-- Translation witness `z ↦ (z - n + I)⁻¹` in `HalfPlaneHardyTwoSpace`. -/
noncomputable def halfPlaneShiftFun (n : ℕ) : HalfPlaneHardyTwoSpace :=
  HalfPlaneHardyTwoSpace.mkOfDifferentiableOn (fun z : ℂ ↦ (z - (n : ℂ) + I)⁻¹)
    (differentiableOn_halfPlaneShift n)
    (by rw [halfPlaneHardyTwoENormSq_shift]; exact ENNReal.ofReal_lt_top)

@[simp, grind =]
theorem halfPlaneShiftFun_apply (n : ℕ) {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    halfPlaneShiftFun n z = (z - (n : ℂ) + I)⁻¹ :=
  HalfPlaneHardyTwoSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ hz

/-- Self-evaluation of `halfPlaneShiftFun n` at `n + I` equals `(2 * I)⁻¹`. -/
theorem halfPlaneShiftFun_apply_self (n : ℕ) :
    halfPlaneShiftFun n ((n : ℂ) + I) = (2 * I)⁻¹ := by
  rw [halfPlaneShiftFun_apply n (show 0 < ((n : ℂ) + I).im by simp)]; ring_nf

/-- Exact squared norm `‖halfPlaneShiftFun n‖ ^ 2 = π`. -/
theorem norm_halfPlaneShiftFun_sq (n : ℕ) : ‖halfPlaneShiftFun n‖ ^ 2 = Real.pi := by
  have he : ENNReal.ofReal (‖halfPlaneShiftFun n‖ ^ 2) = ENNReal.ofReal Real.pi := by
    rw [HalfPlaneHardyTwoSpace.ofReal_norm_sq,
      halfPlaneHardyTwoENormSq_congr_on_uhp (g := fun z : ℂ ↦ (z - (n : ℂ) + I)⁻¹)
        fun _ hz ↦ halfPlaneShiftFun_apply n hz,
      halfPlaneHardyTwoENormSq_shift]
  exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) Real.pi_pos.le).mp he

/-- Exact norm `‖halfPlaneShiftFun n‖ = √π`. -/
theorem norm_halfPlaneShiftFun (n : ℕ) : ‖halfPlaneShiftFun n‖ = Real.sqrt Real.pi := by
  have hsq : ‖halfPlaneShiftFun n‖ ^ 2 = (Real.sqrt Real.pi) ^ 2 := by
    rw [norm_halfPlaneShiftFun_sq, Real.sq_sqrt Real.pi_pos.le]
  exact (pow_left_inj₀ (norm_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).mp hsq

/-- As `n → ∞`, `halfPlaneShiftFun n` converges locally uniformly to `0` on
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem tendstoLocallyUniformlyOn_halfPlaneShiftFun_zero :
    TendstoLocallyUniformlyOn (fun n z ↦ halfPlaneShiftFun n z) 0 atTop
      UpperHalfPlane.upperHalfPlaneSet := by
  refine tendstoLocallyUniformlyOn_uhp_zero_of_isCompact_bound fun K hKsub hK hKne ↦ ?_
  obtain ⟨z₁, _, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  set R : ℝ := ‖z₁‖ + 1 with hR_def
  refine ⟨fun n ↦ ((n : ℝ) - R)⁻¹,
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds), ?_⟩
  filter_upwards [eventually_gt_atTop (Nat.ceil R + 1)] with n hn_big z hz
  have hn_gt : R < (n : ℝ) := by
    have := Nat.le_ceil R; have : (Nat.ceil R + 1 : ℝ) ≤ n := by exact_mod_cast hn_big.le
    linarith
  have hden : (n : ℝ) - R ≤ ‖z - (n : ℂ) + I‖ := by
    have htri := norm_sub_norm_le (n : ℂ) (z + I)
    rw [Complex.norm_natCast, norm_sub_rev,
      show z + I - (n : ℂ) = z - (n : ℂ) + I by ring] at htri
    have hz_le : ‖z‖ ≤ ‖z₁‖ := hmax hz
    have hzI : ‖z + I‖ ≤ R := (norm_add_le z I).trans (by
      rw [Complex.norm_I, hR_def]; linarith)
    linarith
  rw [halfPlaneShiftFun_apply n (hKsub hz), norm_inv]
  exact inv_anti₀ (sub_pos.mpr hn_gt) hden

/-- `HalfPlaneHardyTwoSpace` is nontrivial (witnessed by `halfPlaneShiftFun 0 ≠ 0`). -/
instance HalfPlaneHardyTwoSpace.instNontrivial : Nontrivial HalfPlaneHardyTwoSpace :=
  ⟨⟨halfPlaneShiftFun 0, 0, fun h ↦ by
    have h0 := congrArg norm h
    simp only [norm_halfPlaneShiftFun, norm_zero] at h0
    exact (Real.sqrt_pos.mpr Real.pi_pos).ne' h0⟩⟩

end TestFunctions

end Complex
