/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Fisher--KPP Reaction Nonlinearities

This module develops the foundational analytic theory of Fisher--Kolmogorov--Petrovskii--Piskunov
(Fisher--KPP) reaction nonlinearities `f: ℝ → ℝ` of class `C¹([0, 1])` satisfying
`f 0 = f 1 = 0`, `f s > 0` for `s ∈ (0, 1)`, and `s ↦ f s / s` nonincreasing on `(0, 1]`.

We define the canonical zero-extension `kppExt f` outside `[0, 1]`, the right-hand derivative
`kppDerivZero f = derivWithin f [0, 1] 0`, and the minimal traveling-wave spreading speed
`kppMinimalSpeed f = 2 √(kppDerivZero f)`. From the `C¹([0, 1])` regularity and monotonicity of
the secant quotient alone, we prove unconditional positivity `kppDerivZero f > 0` and
`kppMinimalSpeed f > 0`, the linear KPP upper bound `kppExt f s ≤ kppDerivZero f * s` for `s ≥ 0`,
subadditivity `kppExt f (a + b) ≤ kppExt f a + kppExt f b` for `a, b ≥ 0`, global Lipschitz
continuity, continuity, and uniform boundedness of `kppExt f`, together with concrete positive
and negative witnesses (logistic, bistable, constant, and superlinear nonlinearities).

## Main declarations

* `TauCeti.PDE.IsFisherKPP`: the Fisher--KPP reaction condition on `C¹([0, 1])`.
* `TauCeti.PDE.kppExt`: the extension of `f` by `0` outside `[0, 1]`.
* `TauCeti.PDE.kppDerivZero`: the right-hand derivative `derivWithin f [0, 1] 0`.
* `TauCeti.PDE.kppMinimalSpeed`: the KPP minimal spreading speed `2 * √(kppDerivZero f)`.
* `TauCeti.PDE.IsFisherKPP.derivWithin_pos`: unconditional positivity `0 < kppDerivZero f`.
* `TauCeti.PDE.IsFisherKPP.minimalSpeed_pos`: unconditional positivity `0 < kppMinimalSpeed f`.
* `TauCeti.PDE.IsFisherKPP.kppExt_le_mul_derivZero`: KPP linear bound
  `kppExt f s ≤ kppDerivZero f * s` for all `s ≥ 0`.
* `TauCeti.PDE.IsFisherKPP.kppExt_add_le`: subadditivity
  `kppExt f (a + b) ≤ kppExt f a + kppExt f b` for all `a, b ≥ 0`.
* `TauCeti.PDE.IsFisherKPP.exists_lipschitzWith_kppExt`: global Lipschitz continuity of `kppExt f`.
* `TauCeti.PDE.IsFisherKPP.continuous_kppExt`: global continuity of `kppExt f`.
* `TauCeti.PDE.IsFisherKPP.exists_bound_kppExt`: uniform boundedness of `kppExt f`.
* `TauCeti.PDE.isFisherKPP_logistic`, `TauCeti.PDE.not_isFisherKPP_bistable`,
  `TauCeti.PDE.not_isFisherKPP_const_one`, `TauCeti.PDE.not_isFisherKPP_superlinear`:
  benchmark positive and negative witnesses.

## Source correspondence

* Fisher--KPP condition: `TauCeti.PDE.IsFisherKPP`.
* Zero extension and global Lipschitz regularity: `TauCeti.PDE.kppExt`,
  `TauCeti.PDE.IsFisherKPP.exists_lipschitzWith_kppExt`.
* Minimal spreading speed `c* = 2 √(f'(0))`: `TauCeti.PDE.kppDerivZero`,
  `TauCeti.PDE.kppMinimalSpeed`, `TauCeti.PDE.IsFisherKPP.derivWithin_pos`,
  `TauCeti.PDE.IsFisherKPP.minimalSpeed_pos`.
* Subadditivity for sums of positive solutions:
  `TauCeti.PDE.IsFisherKPP.kppExt_add_le`.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open Set Filter
open scoped NNReal Topology

/-! ### Fisher--KPP condition -/

/-- A function `f : ℝ → ℝ` satisfies the Fisher--KPP condition if it is of class `C¹` on `[0, 1]`,
vanishes at `0` and `1`, is strictly positive on `(0, 1)`, and `s ↦ f s / s` is nonincreasing on
`(0, 1]`. -/
def IsFisherKPP (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 f (Icc 0 1) ∧
    f 0 = 0 ∧
    f 1 = 0 ∧
    (∀ s ∈ Ioo 0 1, 0 < f s) ∧
    AntitoneOn (fun s ↦ f s / s) (Ioc 0 1)

theorem isFisherKPP_def (f : ℝ → ℝ) :
    IsFisherKPP f =
      (ContDiffOn ℝ 1 f (Icc 0 1) ∧
        f 0 = 0 ∧
        f 1 = 0 ∧
        (∀ s ∈ Ioo 0 1, 0 < f s) ∧
        AntitoneOn (fun s ↦ f s / s) (Ioc 0 1)) := by
  rfl

@[simp, grind =]
theorem isFisherKPP_iff (f : ℝ → ℝ) :
    IsFisherKPP f ↔
      ContDiffOn ℝ 1 f (Icc 0 1) ∧
        f 0 = 0 ∧
        f 1 = 0 ∧
        (∀ s ∈ Ioo 0 1, 0 < f s) ∧
        AntitoneOn (fun s ↦ f s / s) (Ioc 0 1) :=
  Iff.rfl

section Projections

variable {f : ℝ → ℝ}

theorem IsFisherKPP.contDiffOn (hf : IsFisherKPP f) : ContDiffOn ℝ 1 f (Icc 0 1) :=
  hf.1

theorem IsFisherKPP.continuousOn (hf : IsFisherKPP f) : ContinuousOn f (Icc 0 1) :=
  hf.1.continuousOn

theorem IsFisherKPP.map_zero (hf : IsFisherKPP f) : f 0 = 0 :=
  hf.2.1

theorem IsFisherKPP.map_one (hf : IsFisherKPP f) : f 1 = 0 :=
  hf.2.2.1

theorem IsFisherKPP.pos_of_mem_Ioo (hf : IsFisherKPP f) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    0 < f s :=
  hf.2.2.2.1 s hs

theorem IsFisherKPP.nonneg_of_mem_Icc (hf : IsFisherKPP f) {s : ℝ} (hs : s ∈ Icc 0 1) :
    0 ≤ f s := by
  rcases eq_or_lt_of_le hs.1 with rfl | h0
  · simp [hf.map_zero]
  · rcases eq_or_lt_of_le hs.2 with rfl | h1
    · simp [hf.map_one]
    · exact (hf.pos_of_mem_Ioo ⟨h0, h1⟩).le

theorem IsFisherKPP.antitoneOn_div (hf : IsFisherKPP f) :
    AntitoneOn (fun s ↦ f s / s) (Ioc 0 1) :=
  hf.2.2.2.2

/-- The Fisher--KPP property depends only on the values of `f` on `[0, 1]`. -/
theorem isFisherKPP_congr {g : ℝ → ℝ} (hfg : EqOn f g (Icc 0 1)) :
    IsFisherKPP f ↔ IsFisherKPP g := by
  have h0 : f 0 = g 0 := hfg (left_mem_Icc.mpr zero_le_one)
  have h1 : f 1 = g 1 := hfg (right_mem_Icc.mpr zero_le_one)
  have hdiv : EqOn (fun s ↦ f s / s) (fun s ↦ g s / s) (Ioc 0 1) := by
    intro s hs
    dsimp only
    rw [hfg (Ioc_subset_Icc_self hs)]
  simp only [isFisherKPP_iff, h0, h1, contDiffOn_congr hfg]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr ?_ ?_
  · exact forall₂_congr fun s hs ↦ by rw [hfg (Ioo_subset_Icc_self hs)]
  · exact ⟨fun h a ha b hb hab ↦ by rw [← hdiv ha, ← hdiv hb]; exact h ha hb hab,
      fun h a ha b hb hab ↦ by rw [hdiv ha, hdiv hb]; exact h ha hb hab⟩

end Projections

/-! ### Zero-extension outside `[0, 1]` -/

/-- The canonical extension of a reaction function `f : ℝ → ℝ` by `0` outside `[0, 1]`. -/
def kppExt (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s ∈ Icc 0 1 then f s else 0

theorem kppExt_def (f : ℝ → ℝ) (s : ℝ) :
    kppExt f s = if s ∈ Icc 0 1 then f s else 0 := by
  rfl

section KppExt

variable {f : ℝ → ℝ}

@[simp, grind =]
theorem kppExt_of_mem_Icc {s : ℝ} (hs : s ∈ Icc 0 1) : kppExt f s = f s := by
  rw [kppExt_def, ite_eq_left hs]

theorem kppExt_of_neg {s : ℝ} (hs : s < 0) : kppExt f s = 0 := by
  rw [kppExt_def, ite_eq_right fun h ↦ absurd h.1 (not_le_of_gt hs)]

theorem kppExt_of_nonpos (h0 : f 0 = 0) {s : ℝ} (hs : s ≤ 0) : kppExt f s = 0 := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · rw [kppExt_of_mem_Icc (left_mem_Icc.mpr zero_le_one), h0]
  · exact kppExt_of_neg hlt

theorem kppExt_of_gt_one {s : ℝ} (hs : 1 < s) : kppExt f s = 0 := by
  rw [kppExt_def, ite_eq_right fun h ↦ absurd h.2 (not_le_of_gt hs)]

theorem kppExt_of_one_le (h1 : f 1 = 0) {s : ℝ} (hs : 1 ≤ s) : kppExt f s = 0 := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · rw [kppExt_of_mem_Icc (right_mem_Icc.mpr zero_le_one), h1]
  · exact kppExt_of_gt_one hlt

/-- The zero-extension `kppExt f` of a Fisher--KPP nonlinearity is everywhere nonnegative. -/
theorem kppExt_nonneg (hf : IsFisherKPP f) (s : ℝ) : 0 ≤ kppExt f s := by
  by_cases hs : s ∈ Icc 0 1
  · rw [kppExt_of_mem_Icc hs]
    exact hf.nonneg_of_mem_Icc hs
  · rw [kppExt_def, ite_eq_right hs]

/-- For a Fisher--KPP nonlinearity `f`, the secant quotient `s ↦ kppExt f s / s` is nonincreasing
on the entire positive half-line `(0, ∞)`. -/
theorem antitoneOn_kppExt_div (hf : IsFisherKPP f) :
    AntitoneOn (fun s ↦ kppExt f s / s) (Ioi 0) := by
  intro a ha b hb hab
  change 0 < a at ha
  change 0 < b at hb
  dsimp only
  by_cases hb1 : b ≤ 1
  · have ha1 : a ≤ 1 := hab.trans hb1
    rw [kppExt_of_mem_Icc ⟨ha.le, ha1⟩, kppExt_of_mem_Icc ⟨hb.le, hb1⟩]
    exact hf.antitoneOn_div ⟨ha, ha1⟩ ⟨hb, hb1⟩ hab
  · push Not at hb1
    rw [kppExt_of_gt_one hb1, zero_div]
    exact div_nonneg (kppExt_nonneg hf a) ha.le

private theorem kppExt_eq_comp_projIcc (h0 : f 0 = 0) (h1 : f 1 = 0) (s : ℝ) :
    kppExt f s = f (projIcc 0 1 zero_le_one s) := by
  by_cases hs0 : s < 0
  · rw [kppExt_of_neg hs0, projIcc_of_le_left _ hs0.le, h0]
  · push Not at hs0
    by_cases hs1 : 1 < s
    · rw [kppExt_of_gt_one hs1, projIcc_of_right_le _ hs1.le, h1]
    · push Not at hs1
      have hs : s ∈ Icc 0 1 := ⟨hs0, hs1⟩
      rw [kppExt_of_mem_Icc hs, projIcc_of_mem _ hs]

end KppExt

/-! ### Derivative at `0` and minimal spreading speed -/

/-- The right-hand derivative `f'(0)` of `f` within `[0, 1]`. -/
def kppDerivZero (f : ℝ → ℝ) : ℝ :=
  derivWithin f (Icc 0 1) 0

theorem kppDerivZero_def (f : ℝ → ℝ) :
    kppDerivZero f = derivWithin f (Icc 0 1) 0 := by
  rfl

/-- The KPP minimal traveling-wave spreading speed `c* = 2 √(f'(0))`. -/
def kppMinimalSpeed (f : ℝ → ℝ) : ℝ :=
  2 * Real.sqrt (kppDerivZero f)

theorem kppMinimalSpeed_def (f : ℝ → ℝ) :
    kppMinimalSpeed f = 2 * Real.sqrt (kppDerivZero f) := by
  rfl

/-- When `kppDerivZero f ≥ 0`, the square of the minimal spreading speed equals
`4 * kppDerivZero f`. -/
theorem kppMinimalSpeed_sq {f : ℝ → ℝ} (hf : 0 ≤ kppDerivZero f) :
    kppMinimalSpeed f ^ 2 = 4 * kppDerivZero f := by
  rw [kppMinimalSpeed_def, mul_pow, Real.sq_sqrt hf]
  ring

section DerivAndSpeed

variable {f : ℝ → ℝ}

/-- A Fisher--KPP nonlinearity is differentiable within `[0, 1]` at `0` with derivative
`kppDerivZero f`. -/
theorem IsFisherKPP.hasDerivWithinAt_zero (hf : IsFisherKPP f) :
    HasDerivWithinAt f (kppDerivZero f) (Icc 0 1) 0 := by
  have hdiff : DifferentiableOn ℝ f (Icc 0 1) :=
    hf.contDiffOn.differentiableOn (by norm_num)
  exact (hdiff 0 (left_mem_Icc.mpr zero_le_one)).hasDerivWithinAt

/-- For a Fisher--KPP nonlinearity `f`, the secant quotient `f s / s` converges to
`kppDerivZero f` as `s → 0⁺`. -/
theorem IsFisherKPP.tendsto_div_nhdsGT_zero (hf : IsFisherKPP f) :
    Tendsto (fun s ↦ f s / s) (𝓝[>] 0) (𝓝 (kppDerivZero f)) := by
  have hslope := (hasDerivWithinAt_iff_tendsto_slope).mp hf.hasDerivWithinAt_zero
  have hset : Icc (0 : ℝ) 1 \ {0} = Ioc 0 1 := Icc_sdiff_left
  rw [hset, nhdsWithin_Ioc_eq_nhdsGT zero_lt_one] at hslope
  refine hslope.congr fun s ↦ ?_
  simp [slope, hf.map_zero, div_eq_inv_mul]

/-- For every `s ∈ (0, 1]`, the secant quotient `f s / s` is bounded above by `kppDerivZero f`. -/
theorem IsFisherKPP.div_le_kppDerivZero (hf : IsFisherKPP f) {s : ℝ} (hs : s ∈ Ioc 0 1) :
    f s / s ≤ kppDerivZero f := by
  refine ge_of_tendsto hf.tendsto_div_nhdsGT_zero ?_
  filter_upwards [Ioc_mem_nhdsGT hs.1] with t ht
  exact hf.antitoneOn_div ⟨ht.1, ht.2.trans hs.2⟩ hs ht.2

/-- Every Fisher--KPP nonlinearity has strictly positive right-hand derivative at `0`. -/
theorem IsFisherKPP.derivWithin_pos (hf : IsFisherKPP f) : 0 < kppDerivZero f := by
  have hhalf_oo : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hhalf_oc : (1 / 2 : ℝ) ∈ Ioc 0 1 := Ioo_subset_Ioc_self hhalf_oo
  have hle : 2 * f (1 / 2) ≤ kppDerivZero f := by
    have h := hf.div_le_kppDerivZero hhalf_oc
    linarith
  have hpos : 0 < 2 * f (1 / 2) := mul_pos two_pos (hf.pos_of_mem_Ioo hhalf_oo)
  exact hpos.trans_le hle

/-- Every Fisher--KPP nonlinearity has strictly positive minimal spreading speed
`kppMinimalSpeed f > 0`. -/
theorem IsFisherKPP.minimalSpeed_pos (hf : IsFisherKPP f) : 0 < kppMinimalSpeed f :=
  mul_pos two_pos (Real.sqrt_pos.mpr hf.derivWithin_pos)

end DerivAndSpeed

/-! ### Key Fisher--KPP inequalities and regularity -/

section Inequalities

variable {f : ℝ → ℝ}

/-- Linear KPP upper bound: `kppExt f s ≤ kppDerivZero f * s` for all `s ≥ 0`. -/
theorem IsFisherKPP.kppExt_le_mul_derivZero (hf : IsFisherKPP f) {s : ℝ} (hs : 0 ≤ s) :
    kppExt f s ≤ kppDerivZero f * s := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · rw [kppExt_of_mem_Icc (left_mem_Icc.mpr zero_le_one), hf.map_zero, mul_zero]
  · by_cases hs1 : s ≤ 1
    · rw [kppExt_of_mem_Icc ⟨hs, hs1⟩]
      exact (div_le_iff₀ hpos).mp (hf.div_le_kppDerivZero ⟨hpos, hs1⟩)
    · push Not at hs1
      rw [kppExt_of_gt_one hs1]
      exact mul_nonneg hf.derivWithin_pos.le hs

/-- Subadditivity of the zero-extended Fisher--KPP nonlinearity on `[0, ∞)`:
`kppExt f (a + b) ≤ kppExt f a + kppExt f b` for all `a, b ≥ 0`. -/
theorem IsFisherKPP.kppExt_add_le (hf : IsFisherKPP f) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    kppExt f (a + b) ≤ kppExt f a + kppExt f b := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add, kppExt_of_mem_Icc (left_mem_Icc.mpr zero_le_one), hf.map_zero, zero_add]
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · rw [add_zero, kppExt_of_mem_Icc (left_mem_Icc.mpr zero_le_one), hf.map_zero, add_zero]
    · have hab : 0 < a + b := add_pos ha' hb'
      have hanti := antitoneOn_kppExt_div hf
      have h1 : kppExt f (a + b) / (a + b) ≤ kppExt f a / a :=
        hanti ha' hab (by linarith)
      have h2 : kppExt f (a + b) / (a + b) ≤ kppExt f b / b :=
        hanti hb' hab (by linarith)
      have hm1 : kppExt f (a + b) / (a + b) * a ≤ kppExt f a := by
        calc kppExt f (a + b) / (a + b) * a
            ≤ kppExt f a / a * a := mul_le_mul_of_nonneg_right h1 ha
          _ = kppExt f a := div_mul_cancel₀ _ ha'.ne'
      have hm2 : kppExt f (a + b) / (a + b) * b ≤ kppExt f b := by
        calc kppExt f (a + b) / (a + b) * b
            ≤ kppExt f b / b * b := mul_le_mul_of_nonneg_right h2 hb
          _ = kppExt f b := div_mul_cancel₀ _ hb'.ne'
      calc kppExt f (a + b)
          = kppExt f (a + b) / (a + b) * (a + b) := (div_mul_cancel₀ _ hab.ne').symm
        _ = kppExt f (a + b) / (a + b) * a + kppExt f (a + b) / (a + b) * b := by ring
        _ ≤ kppExt f a + kppExt f b := add_le_add hm1 hm2

/-- The zero-extension `kppExt f` of a Fisher--KPP nonlinearity is globally Lipschitz continuous
on `ℝ`. -/
theorem IsFisherKPP.exists_lipschitzWith_kppExt (hf : IsFisherKPP f) :
    ∃ L : ℝ≥0, LipschitzWith L (kppExt f) := by
  have hcont_deriv : ContinuousOn (derivWithin f (Icc 0 1)) (Icc 0 1) :=
    hf.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_deriv
  let L : ℝ≥0 := Real.toNNReal C
  have hdiff : DifferentiableOn ℝ f (Icc 0 1) :=
    hf.contDiffOn.differentiableOn (by norm_num)
  have hbound : ∀ x ∈ Icc (0 : ℝ) 1, ‖derivWithin f (Icc 0 1) x‖₊ ≤ L := by
    intro x hx
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
    exact (hC x hx).trans (le_max_left _ _)
  have hlipOn : LipschitzOnWith L f (Icc 0 1) :=
    (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnNorm_derivWithin_le
      (fun x hx ↦ hdiff x hx) hbound
  refine ⟨L, fun x y ↦ ?_⟩
  rw [kppExt_eq_comp_projIcc hf.map_zero hf.map_one x,
    kppExt_eq_comp_projIcc hf.map_zero hf.map_one y]
  have hxy := hlipOn (projIcc 0 1 zero_le_one x).property (projIcc 0 1 zero_le_one y).property
  have hproj := LipschitzWith.projIcc zero_le_one x y
  simp only [ENNReal.coe_one, one_mul] at hproj
  exact hxy.trans (mul_le_mul_right hproj (L : ENNReal))

/-- The zero-extension `kppExt f` of a Fisher--KPP nonlinearity is globally continuous on `ℝ`. -/
theorem IsFisherKPP.continuous_kppExt (hf : IsFisherKPP f) : Continuous (kppExt f) := by
  obtain ⟨_, hL⟩ := hf.exists_lipschitzWith_kppExt
  exact hL.continuous

/-- The zero-extension `kppExt f` of a Fisher--KPP nonlinearity is uniformly bounded on `ℝ`. -/
theorem IsFisherKPP.exists_bound_kppExt (hf : IsFisherKPP f) :
    ∃ M : ℝ, ∀ s : ℝ, |kppExt f s| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨M, fun s ↦ ?_⟩
  rw [kppExt_eq_comp_projIcc hf.map_zero hf.map_one s, ← Real.norm_eq_abs]
  exact hM _ (projIcc 0 1 zero_le_one s).property

end Inequalities

/-! ### Concrete positive and negative witnesses -/

section Witnesses

/-- The classical logistic reaction `s ↦ s * (1 - s)` is a Fisher--KPP nonlinearity. -/
theorem isFisherKPP_logistic : IsFisherKPP (fun s : ℝ ↦ s * (1 - s)) := by
  refine ⟨?_, by norm_num, by norm_num, ?_, ?_⟩
  · exact contDiffOn_id.mul (contDiffOn_const.sub contDiffOn_id)
  · intro s hs
    exact mul_pos hs.1 (sub_pos.mpr hs.2)
  · intro a ha b hb hab
    have h1 : a * (1 - a) / a = 1 - a := mul_div_cancel_left₀ _ ha.1.ne'
    have h2 : b * (1 - b) / b = 1 - b := mul_div_cancel_left₀ _ hb.1.ne'
    dsimp only
    rw [h1, h2]
    linarith

/-- The logistic reaction `s ↦ s * (1 - s)` has right-hand derivative `1` at `0`. -/
theorem kppDerivZero_logistic : kppDerivZero (fun s : ℝ ↦ s * (1 - s)) = 1 := by
  have hderiv : HasDerivAt (fun s : ℝ ↦ s * (1 - s)) (1 * (1 - 0) + 0 * (0 - 1)) 0 :=
    (hasDerivAt_id (0 : ℝ)).mul ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ)))
  have hderiv' : HasDerivWithinAt (fun s : ℝ ↦ s * (1 - s)) 1 (Icc 0 1) 0 := by
    convert hderiv.hasDerivWithinAt using 1
    norm_num
  rw [kppDerivZero_def]
  exact hderiv'.derivWithin ((uniqueDiffOn_Icc zero_lt_one) 0 (left_mem_Icc.mpr zero_le_one))

/-- The logistic reaction `s ↦ s * (1 - s)` has minimal spreading speed `2`. -/
theorem kppMinimalSpeed_logistic : kppMinimalSpeed (fun s : ℝ ↦ s * (1 - s)) = 2 := by
  rw [kppMinimalSpeed_def, kppDerivZero_logistic, Real.sqrt_one, mul_one]

/-- The bistable Allen--Cahn reaction `s ↦ s * (1 - s) * (s - 1 / 2)` is not Fisher--KPP
because it takes negative values on `(0, 1 / 2)`. -/
theorem not_isFisherKPP_bistable : ¬ IsFisherKPP (fun s : ℝ ↦ s * (1 - s) * (s - 1 / 2)) := by
  intro hf
  have hpos := hf.pos_of_mem_Ioo (s := 1 / 4) (by norm_num)
  norm_num at hpos

/-- The constant function `1` is not Fisher--KPP because it does not vanish at `0`. -/
theorem not_isFisherKPP_const_one : ¬ IsFisherKPP (fun _ : ℝ ↦ (1 : ℝ)) := by
  intro hf
  have h0 := hf.map_zero
  norm_num at h0

/-- The superlinear monostable reaction `s ↦ s ^ 2 * (1 - s)` satisfies `C¹([0, 1])`,
`f 0 = f 1 = 0`, and `f > 0` on `(0, 1)`, yet fails the Fisher--KPP monotonicity condition on
`s ↦ f s / s`. -/
theorem not_isFisherKPP_superlinear : ¬ IsFisherKPP (fun s : ℝ ↦ s ^ 2 * (1 - s)) := by
  intro hf
  have hanti := hf.antitoneOn_div (a := 1 / 4) (by norm_num) (b := 1 / 2) (by norm_num)
    (by norm_num)
  norm_num at hanti

end Witnesses

end PDE

end TauCeti
