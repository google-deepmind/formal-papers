/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Function.OrliczSpace
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.FunLike.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Finite-Valued Orlicz Functions, Inverses, Nice Orlicz Functions, and Conjugates

This module develops finite-valued continuous convex Orlicz functions on `[0, ∞)` (vanishing at
`0` and strictly positive on `(0, ∞)`), their monotone inverses, right derivatives, nice Orlicz
(N-)functions, and Legendre–Fenchel conjugates.

## Main definitions

* `PaperLib.MusielakOrliczSeq.IsOrliczFunction`, `PaperLib.MusielakOrliczSeq.OrliczFun`: predicate
  and bundled structure for finite-valued Orlicz functions on `[0, ∞)`, with constructor
  `PaperLib.MusielakOrliczSeq.OrliczFun.ofIsOrliczFunction`.
* `PaperLib.MusielakOrliczSeq.OrliczFun.inv`: monotone inverse on `[0, ∞)`.
* Standard constructors: `PaperLib.MusielakOrliczSeq.OrliczFun.smul`,
  `PaperLib.MusielakOrliczSeq.OrliczFun.power`, `PaperLib.MusielakOrliczSeq.OrliczFun.expSubOne`,
  `PaperLib.MusielakOrliczSeq.OrliczFun.expSubOneSub`,
  `PaperLib.MusielakOrliczSeq.OrliczFun.expPowerSubOne`,
  `PaperLib.MusielakOrliczSeq.OrliczFun.compMul`,
  `PaperLib.MusielakOrliczSeq.OrliczFun.expSubInv`.
* `PaperLib.MusielakOrliczSeq.OrliczFun.rightDeriv`, `PaperLib.MusielakOrliczSeq.OrliczFun.IsNice`,
  `PaperLib.MusielakOrliczSeq.OrliczFun.conjugateVal`,
  `PaperLib.MusielakOrliczSeq.OrliczFun.conjugate`: right derivative, nice Orlicz (N-)function
  predicate, and Legendre–Fenchel conjugate.

## Main results

* `PaperLib.MusielakOrliczSeq.OrliczFun.map_mul_le`,
  `PaperLib.MusielakOrliczSeq.OrliczFun.map_div_le`,
  `PaperLib.MusielakOrliczSeq.OrliczFun.strictMonoOn`,
  `PaperLib.MusielakOrliczSeq.OrliczFun.tendsto_atTop`,
  `PaperLib.MusielakOrliczSeq.OrliczFun.isYoungFunction`: core convexity, monotonicity, growth,
  and Young-function properties.
* `PaperLib.MusielakOrliczSeq.OrliczFun.apply_inv`,
  `PaperLib.MusielakOrliczSeq.OrliczFun.inv_apply`,
  `PaperLib.MusielakOrliczSeq.OrliczFun.inv_le_iff`,
  `PaperLib.MusielakOrliczSeq.OrliczFun.le_inv_iff`,
  `PaperLib.MusielakOrliczSeq.OrliczFun.strictMonoOn_inv`,
  `PaperLib.MusielakOrliczSeq.OrliczFun.continuousOn_inv`,
  `PaperLib.MusielakOrliczSeq.OrliczFun.tendsto_inv_atTop`, together with explicit inverse
  formulas (`inv_smul`, `inv_power`, `inv_expSubOne`, `inv_expPowerSubOne`).
* `PaperLib.MusielakOrliczSeq.OrliczFun.hasDerivWithinAt_rightDeriv`,
  `PaperLib.MusielakOrliczSeq.OrliczFun.rightDeriv_zero_eq_zero_iff`,
  `PaperLib.MusielakOrliczSeq.OrliczFun.tendsto_rightDeriv_atTop_iff`: right-differentiability
  and slope characterizations of nice Orlicz functions.
* `PaperLib.MusielakOrliczSeq.OrliczFun.bddAbove_conjugateSet`,
  `PaperLib.MusielakOrliczSeq.OrliczFun.mul_le_add_conjugateVal`,
  `PaperLib.MusielakOrliczSeq.OrliczFun.exists_eq_mul_sub_conjugateVal`,
  `PaperLib.MusielakOrliczSeq.OrliczFun.isOrliczFunction_conjugateVal`,
  `PaperLib.MusielakOrliczSeq.OrliczFun.isNice_conjugate`: Young's inequality, supremum
  attainment, and stability of nice Orlicz functions under Legendre–Fenchel conjugation.

## References

* [J. Musielak, *Orlicz Spaces and Modular Spaces*, Springer, 1983, doi:10.1007/bfb0072210]
* [P. Harjulehto and P. Hästö, *Orlicz Spaces and Generalized Orlicz Spaces*, Springer, 2019,
  doi:10.1007/978-3-030-15100-3]
* [J. Y. T. Woo, *On modular sequence spaces*, Studia Mathematica 48 (1973), no. 3, 271–289,
  doi:10.4064/sm-48-3-271-289]
* [A. Kamińska, *Uniform rotundity of Musielak-Orlicz sequence spaces*, Journal of Approximation
  Theory 47 (1986), no. 4, 302–322, doi:10.1016/0021-9045(86)90020-1]
* Evgeniya Burtseva, Lech Maligranda, *A new result on boundedness of the Riesz potential in
  central Morrey-Orlicz spaces*, arXiv:2302.09538 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MusielakOrliczSeq

/-! ### Orlicz Function Predicate and Bundled Structure -/

/-- A real function `f : ℝ → ℝ` is a finite-valued *Orlicz function* on `[0, ∞)` if it is
continuous and convex on `[0, ∞)`, vanishes at `0`, and is strictly positive on `(0, ∞)`. -/
@[expose]
def IsOrliczFunction (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ici 0) ∧ ConvexOn ℝ (Ici 0) f ∧ f 0 = 0 ∧ ∀ t > 0, 0 < f t

/-- Equivalence characterization of `PaperLib.MusielakOrliczSeq.IsOrliczFunction`. -/
@[grind =]
theorem isOrliczFunction_iff {f : ℝ → ℝ} :
    IsOrliczFunction f ↔
      ContinuousOn f (Ici 0) ∧ ConvexOn ℝ (Ici 0) f ∧ f 0 = 0 ∧ ∀ t > 0, 0 < f t :=
  Iff.rfl

/-- A bundled finite-valued continuous convex Orlicz function on `[0, ∞)`. -/
@[ext]
structure OrliczFun where
  /-- The underlying real function. -/
  toFun : ℝ → ℝ
  /-- Continuity on `[0, ∞)`. -/
  continuousOn' : ContinuousOn toFun (Ici 0)
  /-- Convexity on `[0, ∞)`. -/
  convexOn' : ConvexOn ℝ (Ici 0) toFun
  /-- Vanishing at `0`. -/
  map_zero' : toFun 0 = 0
  /-- Strict positivity on `(0, ∞)`. -/
  pos_of_pos' : ∀ {t : ℝ}, 0 < t → 0 < toFun t

namespace OrliczFun

instance : FunLike OrliczFun ℝ ℝ where
  coe Φ := Φ.toFun
  coe_injective Φ Ψ h := by cases Φ; cases Ψ; congr

@[simp]
theorem coe_mk (f : ℝ → ℝ) (hcont : ContinuousOn f (Ici 0)) (hconv : ConvexOn ℝ (Ici 0) f)
    (h0 : f 0 = 0) (hpos : ∀ {t : ℝ}, 0 < t → 0 < f t) (t : ℝ) :
    (⟨f, hcont, hconv, h0, hpos⟩ : OrliczFun) t = f t :=
  rfl

/-- Every bundled `OrliczFun` satisfies `IsOrliczFunction`. -/
theorem isOrliczFunction (Φ : OrliczFun) : IsOrliczFunction Φ :=
  ⟨Φ.continuousOn', Φ.convexOn', Φ.map_zero', fun _ ht ↦ Φ.pos_of_pos' ht⟩

/-- Construct a bundled `OrliczFun` from a proof of `IsOrliczFunction`. -/
@[expose]
def ofIsOrliczFunction (f : ℝ → ℝ) (hf : IsOrliczFunction f) : OrliczFun where
  toFun := f
  continuousOn' := hf.1
  convexOn' := hf.2.1
  map_zero' := hf.2.2.1
  pos_of_pos' ht := hf.2.2.2 _ ht

@[simp]
theorem ofIsOrliczFunction_apply (f : ℝ → ℝ) (hf : IsOrliczFunction f) (t : ℝ) :
    ofIsOrliczFunction f hf t = f t :=
  rfl

/-! ### Core Analytic Properties -/

section CoreProperties

variable (Φ : OrliczFun)

/-- Continuity of `Φ` on `[0, ∞)`. -/
theorem continuousOn : ContinuousOn Φ (Ici 0) := Φ.continuousOn'

/-- Convexity of `Φ` on `[0, ∞)`. -/
theorem convexOn : ConvexOn ℝ (Ici 0) Φ := Φ.convexOn'

/-- Every Orlicz function vanishes at `0`. -/
@[simp]
theorem map_zero : Φ 0 = 0 := Φ.map_zero'

/-- Every Orlicz function is strictly positive on `(0, ∞)`. -/
theorem pos_of_pos {t : ℝ} (ht : 0 < t) : 0 < Φ t := Φ.pos_of_pos' ht

/-- Every Orlicz function is nonnegative on `[0, ∞)`. -/
theorem nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Φ t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · exact (Φ.pos_of_pos hpos).le

/-- On `[0, ∞)`, `Φ t = 0` if and only if `t = 0`. -/
theorem eq_zero_iff {t : ℝ} (ht : 0 ≤ t) : Φ t = 0 ↔ t = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne
  exact (Φ.pos_of_pos (lt_of_le_of_ne ht (Ne.symm hne))).ne' h

/-- Convex combination inequality for `Φ` on `[0, ∞)`. -/
theorem convex_comb_le {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : Φ (a * x + b * y) ≤ a * Φ x + b * Φ y := by
  simpa only [smul_eq_mul] using Φ.convexOn.2 hx hy ha hb hab

/-- Star-shaped scaling: `Φ (θ * t) ≤ θ * Φ t` for `θ ∈ [0, 1]` and `t ≥ 0`. -/
theorem map_mul_le {θ t : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ht : 0 ≤ t) :
    Φ (θ * t) ≤ θ * Φ t := by
  simpa [Φ.map_zero] using
    Φ.convex_comb_le hθ0 (sub_nonneg.2 hθ1) (add_sub_cancel θ 1) ht le_rfl

/-- Contractive division scaling: `Φ (t / c) ≤ Φ t / c` for `c ≥ 1` and `t ≥ 0`. -/
theorem map_div_le {c t : ℝ} (hc : 1 ≤ c) (ht : 0 ≤ t) : Φ (t / c) ≤ Φ t / c := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  simpa only [div_eq_inv_mul] using
    Φ.map_mul_le (inv_nonneg.2 hc0.le) (inv_le_one_of_one_le₀ hc) ht

/-- Every finite-valued Orlicz function is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn : StrictMonoOn Φ (Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · rw [Φ.map_zero]
    exact Φ.pos_of_pos hxy
  · have hypos : 0 < y := hxpos.trans hxy
    have hθ_lt : x / y < 1 := (div_lt_one hypos).2 hxy
    have hle := Φ.map_mul_le (div_nonneg hx hypos.le) hθ_lt.le hy
    rw [div_mul_cancel₀ x hypos.ne'] at hle
    exact hle.trans_lt ((mul_lt_iff_lt_one_left (Φ.pos_of_pos hypos)).2 hθ_lt)

/-- Every finite-valued Orlicz function is monotone increasing on `[0, ∞)`. -/
theorem monotoneOn : MonotoneOn Φ (Ici 0) := Φ.strictMonoOn.monotoneOn

/-- Every finite-valued Orlicz function diverges to `+∞` as `t → +∞`. -/
theorem tendsto_atTop : Tendsto Φ atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  have h1 : 0 < Φ 1 := Φ.pos_of_pos zero_lt_one
  refine ⟨max 1 (M / Φ 1), fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hdiv : Φ 1 ≤ Φ t / t := by
    simpa [div_self ht0.ne'] using Φ.map_div_le ht1 ht0.le
  have hmul : t * Φ 1 ≤ Φ t := by linarith [(le_div_iff₀ ht0).1 hdiv]
  exact ((div_le_iff₀ h1).1 ((le_max_right _ _).trans ht)).trans hmul

/-- Sub-quadratic addition bound: `Φ (x + y) ≤ (Φ (2 * x) + Φ (2 * y)) / 2`. -/
theorem map_add_le_half_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Φ (x + y) ≤ (Φ (2 * x) + Φ (2 * y)) / 2 := by
  have h := Φ.convex_comb_le (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by linarith : 0 ≤ 2 * x) (by linarith : 0 ≤ 2 * y)
  have harg : (1 / 2 : ℝ) * (2 * x) + (1 / 2 : ℝ) * (2 * y) = x + y := by ring
  rw [harg] at h
  linarith

/-- Viewing a finite-valued Orlicz function `Φ` as an extended-valued function `ℝ≥0 → ℝ≥0∞` via
`ENNReal.ofReal` yields a Young function in the sense of `MeasureTheory.IsYoungFunction`. -/
theorem isYoungFunction :
    MeasureTheory.IsYoungFunction (fun t : ℝ≥0 ↦ ENNReal.ofReal (Φ t)) := by
  rw [MeasureTheory.isYoungFunction_iff]
  refine ⟨by simp, ?_, ?_, ⟨⟨1, zero_lt_one, by simp⟩, ⟨1, ?_⟩⟩⟩
  · intro a b t₁ t₂ ht
    have ht' : (t₁ : ℝ) + (t₂ : ℝ) = 1 := by exact_mod_cast ht
    have hc := Φ.convex_comb_le t₁.coe_nonneg t₂.coe_nonneg ht' a.coe_nonneg b.coe_nonneg
    have hcast : ((t₁ * a + t₂ * b : ℝ≥0) : ℝ) = t₁ * a + t₂ * b := by push_cast; rfl
    rw [hcast]
    exact (ENNReal.ofReal_le_ofReal hc).trans_eq (by
      rw [ENNReal.ofReal_add (mul_nonneg t₁.coe_nonneg (Φ.nonneg a.coe_nonneg))
          (mul_nonneg t₂.coe_nonneg (Φ.nonneg b.coe_nonneg)),
        ENNReal.ofReal_mul t₁.coe_nonneg, ENNReal.ofReal_mul t₂.coe_nonneg,
        ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal])
  · intro x
    have hcont : Continuous (fun t : ℝ≥0 ↦ ENNReal.ofReal (Φ t)) :=
      ENNReal.continuous_ofReal.comp <|
        Φ.continuousOn.comp_continuous NNReal.continuous_coe (fun t ↦ t.coe_nonneg)
    exact hcont.continuousWithinAt
  · exact ENNReal.ofReal_pos.2 (Φ.pos_of_pos zero_lt_one)

end CoreProperties

/-! ### Monotone Inverse -/

section Inverse

variable (Φ : OrliczFun)

/-- The monotone inverse of an Orlicz function `Φ` on `[0, ∞)`, set to `0` on `(-∞, 0]`. -/
@[expose]
def inv (y : ℝ) : ℝ :=
  if y ≤ 0 then 0 else sInf {t : ℝ | 0 ≤ t ∧ y ≤ Φ t}

/-- Definitional unfolding of `OrliczFun.inv`. -/
theorem inv_def (y : ℝ) :
    Φ.inv y = if y ≤ 0 then 0 else sInf {t : ℝ | 0 ≤ t ∧ y ≤ Φ t} :=
  rfl

/-- `Φ.inv y = 0` for all `y ≤ 0`. -/
theorem inv_of_nonpos {y : ℝ} (hy : y ≤ 0) : Φ.inv y = 0 :=
  ite_eq_left hy

/-- `Φ.inv 0 = 0`. -/
@[simp]
theorem inv_zero : Φ.inv 0 = 0 :=
  Φ.inv_of_nonpos le_rfl

/-- On `[0, ∞)`, `Φ` maps `[0, ∞)` onto `[0, ∞)`. -/
private lemma exists_apply_eq {y : ℝ} (hy : 0 ≤ y) : ∃ t ≥ 0, Φ t = y := by
  obtain ⟨M, hM⟩ := tendsto_atTop_atTop.1 Φ.tendsto_atTop y
  have hM0 : 0 ≤ max 0 M := le_max_left _ _
  have hmem : y ∈ Icc (Φ 0) (Φ (max 0 M)) := ⟨by simpa using hy, hM _ (le_max_right _ _)⟩
  obtain ⟨t, ht, hft⟩ :=
    intermediate_value_Icc hM0 (Φ.continuousOn.mono Icc_subset_Ici_self) hmem
  exact ⟨t, ht.1, hft⟩

/-- `Φ.inv y` is always nonnegative. -/
theorem inv_nonneg (y : ℝ) : 0 ≤ Φ.inv y := by
  rw [inv_def]
  split_ifs with hy
  · exact le_rfl
  · push Not at hy
    obtain ⟨t₀, ht₀, hΦt₀⟩ := Φ.exists_apply_eq hy.le
    exact le_csInf ⟨t₀, ht₀, hΦt₀.ge⟩ (fun _ ht ↦ ht.1)

/-- Right-inverse identity: `Φ (Φ.inv y) = y` for all `y ≥ 0`. -/
theorem apply_inv {y : ℝ} (hy : 0 ≤ y) : Φ (Φ.inv y) = y := by
  rcases eq_or_lt_of_le hy with rfl | hypos
  · simp
  · obtain ⟨t₀, ht₀, hΦt₀⟩ := Φ.exists_apply_eq hy
    have hinv_eq : Φ.inv y = t₀ := by
      rw [inv_def, ite_eq_right (not_le.2 hypos)]
      refine le_antisymm (csInf_le ⟨0, fun _ ht ↦ ht.1⟩ ⟨ht₀, hΦt₀.ge⟩)
        (le_csInf ⟨t₀, ht₀, hΦt₀.ge⟩ fun t ⟨ht0, hyt⟩ ↦ ?_)
      by_contra hlt
      push Not at hlt
      exact not_lt_of_ge hyt (hΦt₀ ▸ Φ.strictMonoOn ht0 ht₀ hlt)
    rw [hinv_eq, hΦt₀]

/-- Left-inverse identity: `Φ.inv (Φ t) = t` for all `t ≥ 0`. -/
theorem inv_apply {t : ℝ} (ht : 0 ≤ t) : Φ.inv (Φ t) = t :=
  Φ.strictMonoOn.injOn (Φ.inv_nonneg (Φ t)) ht (Φ.apply_inv (Φ.nonneg ht))

/-- For `y > 0`, `Φ.inv y > 0`. -/
theorem inv_pos_of_pos {y : ℝ} (hy : 0 < y) : 0 < Φ.inv y := by
  refine lt_of_le_of_ne (Φ.inv_nonneg y) fun hEq ↦ hy.ne' ?_
  calc y = Φ (Φ.inv y) := (Φ.apply_inv hy.le).symm
    _ = 0 := by rw [← hEq, Φ.map_zero]

/-- Galois equivalence: `Φ.inv y ≤ t ↔ y ≤ Φ t` for `y ≥ 0` and `t ≥ 0`. -/
theorem inv_le_iff {y t : ℝ} (hy : 0 ≤ y) (ht : 0 ≤ t) : Φ.inv y ≤ t ↔ y ≤ Φ t := by
  refine ⟨fun h ↦ (Φ.apply_inv hy).symm.trans_le (Φ.monotoneOn (Φ.inv_nonneg y) ht h), ?_⟩
  intro h
  by_contra hlt
  push Not at hlt
  have hlt' := Φ.strictMonoOn ht (Φ.inv_nonneg y) hlt
  rw [Φ.apply_inv hy] at hlt'
  exact not_lt_of_ge h hlt'

/-- Dual Galois equivalence: `t ≤ Φ.inv y ↔ Φ t ≤ y` for `y ≥ 0` and `t ≥ 0`. -/
theorem le_inv_iff {y t : ℝ} (hy : 0 ≤ y) (ht : 0 ≤ t) : t ≤ Φ.inv y ↔ Φ t ≤ y := by
  refine ⟨fun h ↦ (Φ.monotoneOn ht (Φ.inv_nonneg y) h).trans_eq (Φ.apply_inv hy), ?_⟩
  intro h
  by_contra hlt
  push Not at hlt
  have hlt' := Φ.strictMonoOn (Φ.inv_nonneg y) ht hlt
  rw [Φ.apply_inv hy] at hlt'
  exact not_lt_of_ge h hlt'

/-- `Φ.inv` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_inv : StrictMonoOn Φ.inv (Ici 0) := by
  intro x hx y hy hxy
  by_contra hle
  push Not at hle
  have h := Φ.monotoneOn (Φ.inv_nonneg y) (Φ.inv_nonneg x) hle
  rw [Φ.apply_inv hy, Φ.apply_inv hx] at h
  exact not_lt_of_ge h hxy

/-- `Φ.inv` is monotone increasing on `[0, ∞)`. -/
theorem monotoneOn_inv : MonotoneOn Φ.inv (Ici 0) :=
  Φ.strictMonoOn_inv.monotoneOn

/-- `Φ.inv` is continuous on `[0, ∞)`. -/
theorem continuousOn_inv : ContinuousOn Φ.inv (Ici 0) := by
  intro y hy
  have hright : ContinuousWithinAt Φ.inv (Ici y) y := by
    refine Φ.strictMonoOn_inv.continuousWithinAt_right_of_surjOn
      (Filter.mem_of_superset self_mem_nhdsWithin (Ici_subset_Ici.2 hy)) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := (Φ.inv_nonneg y).trans ht.le
    exact ⟨Φ t, Φ.nonneg ht0, Φ.inv_apply ht0⟩
  rcases eq_or_lt_of_le hy with rfl | hypos
  · exact hright
  · have hleft : ContinuousWithinAt Φ.inv (Iic y) y := by
      refine Φ.strictMonoOn_inv.continuousWithinAt_left_of_exists_between
        (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hypos)) fun b hb ↦ ?_
      set t : ℝ := max 0 b
      have ht0 : 0 ≤ t := le_max_left 0 b
      exact ⟨Φ t, Φ.nonneg ht0, by
        rw [Φ.inv_apply ht0]
        exact ⟨le_max_right 0 b, max_lt (Φ.inv_pos_of_pos hypos) hb⟩⟩
    exact (continuousAt_iff_continuous_left'_right'.2
      ⟨hleft.mono Iio_subset_Iic_self, hright.mono Ioi_subset_Ici_self⟩).continuousWithinAt

/-- `Φ.inv y → +∞` as `y → +∞`. -/
theorem tendsto_inv_atTop : Tendsto Φ.inv atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  refine ⟨max 0 (Φ (max 0 M)), fun y hy ↦ ?_⟩
  exact (le_max_right 0 M).trans
    ((Φ.le_inv_iff ((le_max_left _ _).trans hy) (le_max_left 0 M)).2 ((le_max_right _ _).trans hy))

end Inverse

/-! ### Standard Orlicz Function Constructors and Explicit Inverses -/

section Constructors

/-- Positive scalar multiple `t ↦ c * Φ t` of an Orlicz function (`c > 0`). -/
@[expose]
def smul (c : ℝ) (hc : 0 < c) (Φ : OrliczFun) : OrliczFun where
  toFun t := c * Φ t
  continuousOn' := continuousOn_const.mul Φ.continuousOn
  convexOn' := Φ.convexOn.smul hc.le
  map_zero' := by simp
  pos_of_pos' ht := mul_pos hc (Φ.pos_of_pos ht)

@[simp]
theorem smul_apply (c : ℝ) (hc : 0 < c) (Φ : OrliczFun) (t : ℝ) :
    (Φ.smul c hc) t = c * Φ t :=
  rfl

/-- Explicit inverse of `Φ.smul c hc`: `(c • Φ)⁻¹(y) = Φ⁻¹(y / c)` for `y ≥ 0`. -/
theorem inv_smul (c : ℝ) (hc : 0 < c) (Φ : OrliczFun) {y : ℝ} (hy : 0 ≤ y) :
    (Φ.smul c hc).inv y = Φ.inv (y / c) := by
  have h := (Φ.smul c hc).inv_apply (Φ.inv_nonneg (y / c))
  rw [smul_apply, Φ.apply_inv (div_nonneg hy hc.le), mul_div_cancel₀ y hc.ne'] at h
  exact h

/-- Power Orlicz function `t ↦ t ^ α` for `1 ≤ α`. -/
@[expose]
def power (α : ℝ) (hα : 1 ≤ α) : OrliczFun where
  toFun t := t ^ α
  continuousOn' := by exact (Real.continuous_rpow_const (zero_le_one.trans hα)).continuousOn
  convexOn' := by exact convexOn_rpow hα
  map_zero' := by exact Real.zero_rpow (zero_lt_one.trans_le hα).ne'
  pos_of_pos' ht := by exact Real.rpow_pos_of_pos ht α

@[simp]
theorem power_apply (α : ℝ) (hα : 1 ≤ α) (t : ℝ) : power α hα t = t ^ α :=
  rfl

/-- Explicit inverse of `power α hα`: `(t ↦ t ^ α)⁻¹(y) = y ^ (1 / α)` for `y ≥ 0`. -/
theorem inv_power (α : ℝ) (hα : 1 ≤ α) {y : ℝ} (hy : 0 ≤ y) :
    (power α hα).inv y = y ^ (1 / α) := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  have h := (power α hα).inv_apply (Real.rpow_nonneg hy (1 / α))
  rw [power_apply, ← Real.rpow_mul hy, one_div_mul_cancel hα0.ne', Real.rpow_one] at h
  exact h

@[simp]
theorem inv_power_one (α : ℝ) (hα : 1 ≤ α) : (power α hα).inv 1 = 1 := by
  rw [inv_power α hα zero_le_one, Real.one_rpow]

/-- Exponential Orlicz function `t ↦ exp t - 1`. -/
@[expose]
def expSubOne : OrliczFun where
  toFun t := Real.exp t - 1
  continuousOn' := by exact (Real.continuous_exp.sub continuous_const).continuousOn
  convexOn' := by
    exact (convexOn_exp.subset (subset_univ _) (convex_Ici 0)).sub
      (concaveOn_const 1 (convex_Ici 0))
  map_zero' := by simp
  pos_of_pos' ht := by exact sub_pos.2 (Real.one_lt_exp_iff.2 ht)

@[simp]
theorem expSubOne_apply (t : ℝ) : expSubOne t = Real.exp t - 1 :=
  rfl

/-- Explicit inverse of `expSubOne`: `(t ↦ exp t - 1)⁻¹(y) = log (y + 1)` for `y ≥ 0`. -/
theorem inv_expSubOne {y : ℝ} (hy : 0 ≤ y) : expSubOne.inv y = Real.log (y + 1) := by
  have hlog : 0 ≤ Real.log (y + 1) := Real.log_nonneg (by linarith)
  have h := expSubOne.inv_apply hlog
  rw [expSubOne_apply, Real.exp_log (by linarith), add_sub_cancel_right] at h
  exact h

/-- Shifted exponential Orlicz function `t ↦ exp t - t - 1`. -/
@[expose]
def expSubOneSub : OrliczFun where
  toFun t := Real.exp t - t - 1
  continuousOn' := by
    exact ((Real.continuous_exp.sub continuous_id).sub continuous_const).continuousOn
  convexOn' := by
    have h1 : ConvexOn ℝ (Ici 0) (fun t : ℝ ↦ Real.exp t - t) :=
      (convexOn_exp.subset (subset_univ _) (convex_Ici 0)).sub (concaveOn_id (convex_Ici 0))
    exact h1.sub (concaveOn_const 1 (convex_Ici 0))
  map_zero' := by simp
  pos_of_pos' ht := by linarith [Real.add_one_lt_exp ht.ne']

@[simp]
theorem expSubOneSub_apply (t : ℝ) : expSubOneSub t = Real.exp t - t - 1 :=
  rfl

/-- Stretched exponential Orlicz function `t ↦ exp (t ^ β) - 1` for `1 ≤ β`. -/
@[expose]
def expPowerSubOne (β : ℝ) (hβ : 1 ≤ β) : OrliczFun where
  toFun t := Real.exp (t ^ β) - 1
  continuousOn' := by
    exact ((Real.continuous_exp.comp (Real.continuous_rpow_const (zero_le_one.trans hβ))).sub
      continuous_const).continuousOn
  convexOn' := by
    have hcomp : ConvexOn ℝ (Ici 0) (fun t : ℝ ↦ Real.exp (t ^ β)) := by
      refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have h1 : (a * x + b * y) ^ β ≤ a * x ^ β + b * y ^ β := by
        simpa only [smul_eq_mul] using (convexOn_rpow hβ).2 hx hy ha hb hab
      have h2 := convexOn_exp.2 (mem_univ (x ^ β)) (mem_univ (y ^ β)) ha hb hab
      simp only [smul_eq_mul] at h2
      exact (Real.exp_le_exp.2 h1).trans h2
    exact hcomp.sub (concaveOn_const 1 (convex_Ici 0))
  map_zero' := by simp [Real.zero_rpow (zero_lt_one.trans_le hβ).ne']
  pos_of_pos' ht := by exact sub_pos.2 (Real.one_lt_exp_iff.2 (Real.rpow_pos_of_pos ht β))

@[simp]
theorem expPowerSubOne_apply (β : ℝ) (hβ : 1 ≤ β) (t : ℝ) :
    expPowerSubOne β hβ t = Real.exp (t ^ β) - 1 :=
  rfl

/-- Explicit inverse of `expPowerSubOne β hβ`: `(log (y + 1)) ^ (1 / β)` for `y ≥ 0`. -/
theorem inv_expPowerSubOne (β : ℝ) (hβ : 1 ≤ β) {y : ℝ} (hy : 0 ≤ y) :
    (expPowerSubOne β hβ).inv y = (Real.log (y + 1)) ^ (1 / β) := by
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  have hlog : 0 ≤ Real.log (y + 1) := Real.log_nonneg (by linarith)
  have h := (expPowerSubOne β hβ).inv_apply (Real.rpow_nonneg hlog (1 / β))
  rw [expPowerSubOne_apply, ← Real.rpow_mul hlog, one_div_mul_cancel hβ0.ne', Real.rpow_one,
    Real.exp_log (by linarith), add_sub_cancel_right] at h
  exact h

/-- Argument-scaled Orlicz function `t ↦ Φ (a * t)` for `a > 0`. -/
@[expose]
def compMul (a : ℝ) (ha : 0 < a) (Φ : OrliczFun) : OrliczFun where
  toFun t := Φ (a * t)
  continuousOn' :=
    Φ.continuousOn.comp (continuousOn_const.mul continuousOn_id)
      (fun t ht ↦ mul_nonneg ha.le ht)
  convexOn' := by
    refine ⟨convex_Ici 0, fun x hx y hy c d hc hd hcd ↦ ?_⟩
    simp only [smul_eq_mul]
    rw [show a * (c * x + d * y) = c * (a * x) + d * (a * y) by ring]
    exact Φ.convex_comb_le hc hd hcd (mul_nonneg ha.le hx) (mul_nonneg ha.le hy)
  map_zero' := by simp
  pos_of_pos' ht := Φ.pos_of_pos (mul_pos ha ht)

@[simp]
theorem compMul_apply (a : ℝ) (ha : 0 < a) (Φ : OrliczFun) (t : ℝ) :
    (Φ.compMul a ha) t = Φ (a * t) :=
  rfl

private lemma tendsto_exp_sub_inv_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ Real.exp (t - t⁻¹)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t : ℝ ↦ -t⁻¹) (𝓝[>] 0) atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero
  exact Real.tendsto_exp_atBot.comp (by simpa only [sub_eq_add_neg] using h1.add_atBot h2)

private lemma continuousOn_expSubInvFun :
    ContinuousOn (fun t : ℝ ↦ if t ≤ 0 then (0 : ℝ) else Real.exp (t - t⁻¹))
      (Ici 0) := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | htpos
  · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
    have hval : (if (0 : ℝ) ≤ 0 then (0 : ℝ) else Real.exp (0 - 0⁻¹)) = 0 := by simp
    rw [hval]
    have h_eq : (fun s : ℝ ↦ if s ≤ 0 then 0 else Real.exp (s - s⁻¹)) =ᶠ[𝓝[>] 0]
        fun s : ℝ ↦ Real.exp (s - s⁻¹) := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      exact ite_eq_right (not_le.2 hs)
    exact tendsto_exp_sub_inv_nhdsGT_zero.congr' h_eq.symm
  · have h_eq : (fun s : ℝ ↦ if s ≤ 0 then 0 else Real.exp (s - s⁻¹)) =ᶠ[𝓝 t]
        fun s : ℝ ↦ Real.exp (s - s⁻¹) := by
      filter_upwards [Ioi_mem_nhds htpos] with s (hs : 0 < s)
      exact ite_eq_right (not_le.2 hs)
    have hcont : ContinuousAt (fun s : ℝ ↦ Real.exp (s - s⁻¹)) t :=
      Real.continuous_exp.continuousAt.comp
        (continuousAt_id.sub (continuousAt_inv₀ htpos.ne'))
    exact (hcont.congr h_eq.symm).continuousWithinAt

private lemma hasDerivAt_expSubInv_aux {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (s - s⁻¹))
      (Real.exp (t - t⁻¹) * (1 + t⁻¹ ^ 2)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s - s⁻¹) (1 - -(t ^ 2)⁻¹) t :=
    (hasDerivAt_id t).sub (hasDerivAt_inv ht.ne')
  have h1' : HasDerivAt (fun s : ℝ ↦ s - s⁻¹) (1 + t⁻¹ ^ 2) t := by
    convert h1 using 1
    ring
  simpa [mul_comm] using h1'.exp

private lemma hasDerivAt_expSubInv_deriv_aux {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (s - s⁻¹) * (1 + s⁻¹ ^ 2))
      (Real.exp (t - t⁻¹) * ((1 + t⁻¹ ^ 2) ^ 2 - 2 * t⁻¹ ^ 3)) t := by
  have h2 : HasDerivAt (fun s : ℝ ↦ 1 + s⁻¹ ^ 2) (0 + 2 * t⁻¹ ^ 1 * -(t ^ 2)⁻¹) t :=
    (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_inv ht.ne').pow 2)
  convert (hasDerivAt_expSubInv_aux ht).mul h2 using 1
  field_simp [ht.ne']
  ring

private lemma convexOn_expSubInvFun :
    ConvexOn ℝ (Ici 0)
      (fun t : ℝ ↦ if t ≤ 0 then (0 : ℝ) else Real.exp (t - t⁻¹)) := by
  set f : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else Real.exp (t - t⁻¹)
  set f' : ℝ → ℝ := fun t ↦ Real.exp (t - t⁻¹) * (1 + t⁻¹ ^ 2)
  set f'' : ℝ → ℝ := fun t ↦ Real.exp (t - t⁻¹) * ((1 + t⁻¹ ^ 2) ^ 2 - 2 * t⁻¹ ^ 3)
  have hf_eq : ∀ {t : ℝ}, 0 < t → f =ᶠ[𝓝 t] fun s ↦ Real.exp (s - s⁻¹) := by
    intro t ht
    filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
    exact ite_eq_right (not_le.2 hs)
  have hderiv1 : ∀ t ∈ interior (Ici (0 : ℝ)),
      HasDerivWithinAt f (f' t) (interior (Ici 0)) t := by
    intro t ht
    rw [interior_Ici] at ht
    exact ((hasDerivAt_expSubInv_aux ht).congr_of_eventuallyEq (hf_eq ht)).hasDerivWithinAt
  have hderiv2 : ∀ t ∈ interior (Ici (0 : ℝ)),
      HasDerivWithinAt f' (f'' t) (interior (Ici 0)) t := by
    intro t ht
    rw [interior_Ici] at ht
    exact (hasDerivAt_expSubInv_deriv_aux ht).hasDerivWithinAt
  have hnonneg : ∀ t ∈ interior (Ici (0 : ℝ)), 0 ≤ f'' t := by
    intro t ht
    rw [interior_Ici] at ht
    have hpoly : 0 ≤ (1 + t⁻¹ ^ 2) ^ 2 - 2 * t⁻¹ ^ 3 := by
      have hfactor : (1 + t⁻¹ ^ 2) ^ 2 - 2 * t⁻¹ ^ 3 =
          1 + t⁻¹ ^ 2 + t⁻¹ ^ 2 * (1 - t⁻¹) ^ 2 := by ring
      rw [hfactor]
      positivity
    exact mul_nonneg (Real.exp_pos _).le hpoly
  exact convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0) continuousOn_expSubInvFun
    hderiv1 hderiv2 hnonneg

/-- Exponential-barrier Orlicz function `t ↦ if t ≤ 0 then 0 else exp (t - t⁻¹)`, smooth and
flat at `0` while growing exponentially at `∞`. -/
@[expose]
def expSubInv : OrliczFun where
  toFun t := if t ≤ 0 then 0 else Real.exp (t - t⁻¹)
  continuousOn' := by exact continuousOn_expSubInvFun
  convexOn' := by exact convexOn_expSubInvFun
  map_zero' := ite_eq_left le_rfl
  pos_of_pos' ht := by
    rw [ite_eq_right (not_le.2 ht)]
    exact Real.exp_pos _

@[simp]
theorem expSubInv_apply_of_pos {t : ℝ} (ht : 0 < t) :
    expSubInv t = Real.exp (t - t⁻¹) :=
  ite_eq_right (not_le.2 ht)

end Constructors

/-! ### Right Derivative, Nice Orlicz Functions, and Legendre–Fenchel Conjugate -/

section RightDerivAndNice

variable (Φ : OrliczFun)

/-- The right derivative `p(t) = Φ'_+(t)` of an Orlicz function `Φ`. -/
@[expose]
def rightDeriv (t : ℝ) : ℝ :=
  derivWithin Φ (Ioi t) t

/-- Definitional unfolding of `OrliczFun.rightDeriv`. -/
theorem rightDeriv_def (t : ℝ) : Φ.rightDeriv t = derivWithin Φ (Ioi t) t :=
  rfl

/-- An Orlicz function `Φ` is a *nice Orlicz function* (or *N-function*) if `Φ'_+(0) = 0` and
`Φ'_+(t) → +∞` as `t → +∞`. -/
@[expose]
def IsNice : Prop :=
  Φ.rightDeriv 0 = 0 ∧ Tendsto Φ.rightDeriv atTop atTop

/-- Simp/grind equivalence characterization of `OrliczFun.IsNice`. -/
@[simp, grind =]
theorem isNice_iff :
    Φ.IsNice ↔ Φ.rightDeriv 0 = 0 ∧ Tendsto Φ.rightDeriv atTop atTop :=
  Iff.rfl

private lemma slope_zero_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ slope Φ 0 y := by
  rw [slope_def_field, Φ.map_zero, sub_zero, sub_zero]
  exact div_nonneg (Φ.nonneg hy.le) hy.le

/-- Right-differentiability of `Φ` at every `t ≥ 0`, including the left endpoint `t = 0`. -/
theorem hasDerivWithinAt_rightDeriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt Φ (Φ.rightDeriv t) (Ioi t) t := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · have hmono : MonotoneOn (slope Φ 0) (Ioi 0) :=
      (Φ.convexOn.monotoneOn_slope_gt (mem_Ici.2 le_rfl)).mono (fun _ hy ↦ ⟨hy.le, hy⟩)
    have hbdd : BddBelow (slope Φ 0 '' Ioi 0) :=
      ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact Φ.slope_zero_nonneg hy⟩
    have hsub : Ioo (0 : ℝ) 1 ⊆ Ioi 0 := fun _ hy ↦ hy.1
    have htend : Tendsto (slope Φ 0) (𝓝[>] 0) (𝓝 (sInf (slope Φ 0 '' Ioo 0 1))) :=
      (hmono.mono hsub).tendsto_nhdsWithin_Ioo_right (by norm_num) (hbdd.mono (image_mono hsub))
    have hhas : HasDerivWithinAt Φ (sInf (slope Φ 0 '' Ioo 0 1)) (Ioi 0) 0 := by
      rw [hasDerivWithinAt_iff_tendsto_slope]
      simpa only [mem_Ioi, lt_self_iff_false, not_false_eq_true, sdiff_singleton_eq_self]
        using htend
    have hderiv : Φ.rightDeriv 0 = sInf (slope Φ 0 '' Ioo 0 1) :=
      hhas.derivWithin (uniqueDiffWithinAt_Ioi 0)
    rwa [hderiv]
  · exact Φ.convexOn.hasDerivWithinAt_rightDeriv_of_mem_interior (by rwa [interior_Ici])

/-- Tangent lower bound: `Φ x + Φ.rightDeriv x * (y - x) ≤ Φ y` for `0 ≤ x` and `0 ≤ y`. -/
private lemma add_rightDeriv_mul_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Φ x + Φ.rightDeriv x * (y - x) ≤ Φ y := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have h := Φ.convexOn.le_slope_of_hasDerivWithinAt_Ioi hx hy hxy
      (Φ.hasDerivWithinAt_rightDeriv hx)
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hxy)] at h
    linarith
  · simp
  · have hxpos : 0 < x := hy.trans_lt hyx
    have h1 : slope Φ y x ≤ derivWithin Φ (Iio x) x :=
      Φ.convexOn.slope_le_leftDeriv_of_mem_interior hy (by rwa [interior_Ici]) hyx
    have h2 : derivWithin Φ (Iio x) x ≤ Φ.rightDeriv x :=
      Φ.convexOn.leftDeriv_le_rightDeriv_of_mem_interior (by rwa [interior_Ici])
    have h := h1.trans h2
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hyx)] at h
    linarith

/-- Characterization of `Φ'_+(0) = 0` via the zero-slope limit `Φ(t) / t → 0` (`t → 0⁺`). -/
theorem rightDeriv_zero_eq_zero_iff :
    Φ.rightDeriv 0 = 0 ↔ Tendsto (fun t ↦ Φ t / t) (𝓝[>] 0) (𝓝 0) := by
  have hslope : Tendsto (fun t ↦ Φ t / t) (𝓝[>] 0) (𝓝 (Φ.rightDeriv 0)) := by
    have h := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
      (Φ.hasDerivWithinAt_rightDeriv le_rfl)
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp [slope_def_field, Φ.map_zero]
  refine ⟨fun h0 ↦ ?_, fun htend ↦ tendsto_nhds_unique hslope htend⟩
  rwa [h0] at hslope

/-- Characterization of `Φ'_+(t) → +∞` via superlinear growth `Φ(t) / t → +∞` as
`t → +∞`. -/
theorem tendsto_rightDeriv_atTop_iff :
    Tendsto Φ.rightDeriv atTop atTop ↔ Tendsto (fun t ↦ Φ t / t) atTop atTop := by
  constructor
  · intro h
    rw [tendsto_atTop_atTop] at h ⊢
    intro M
    obtain ⟨t₀, ht₀⟩ := h (2 * max 0 M)
    refine ⟨max 1 (2 * max 0 t₀), fun t ht ↦ ?_⟩
    have ht0 : 0 < t := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
    have hhalf_ge : max 0 t₀ ≤ t / 2 := by linarith [(le_max_right _ _).trans ht]
    have hhalf0 : 0 ≤ t / 2 := (le_max_left 0 t₀).trans hhalf_ge
    have htan := Φ.add_rightDeriv_mul_sub_le hhalf0 ht0.le
    have hder : 2 * max 0 M ≤ Φ.rightDeriv (t / 2) :=
      ht₀ (t / 2) ((le_max_right 0 t₀).trans hhalf_ge)
    rw [show t - t / 2 = t / 2 by ring] at htan
    have hmul : (2 * max 0 M) * (t / 2) ≤ Φ t :=
      (mul_le_mul_of_nonneg_right hder hhalf0).trans
        ((le_add_of_nonneg_left (Φ.nonneg hhalf0)).trans htan)
    rw [le_div_iff₀ ht0]
    have hM : M * t ≤ (2 * max 0 M) * (t / 2) := by
      rw [show (2 * max 0 M) * (t / 2) = max 0 M * t by ring]
      exact mul_le_mul_of_nonneg_right (le_max_right 0 M) ht0.le
    exact hM.trans hmul
  · intro h
    rw [tendsto_atTop_atTop] at h ⊢
    intro M
    obtain ⟨t₀, ht₀⟩ := h M
    refine ⟨max 1 t₀, fun t ht ↦ ?_⟩
    have ht0 : 0 < t := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
    have htan := Φ.add_rightDeriv_mul_sub_le ht0.le le_rfl
    rw [Φ.map_zero, zero_sub] at htan
    have hdiv : Φ t / t ≤ Φ.rightDeriv t := by rw [div_le_iff₀ ht0]; linarith
    exact (ht₀ t ((le_max_right _ _).trans ht)).trans hdiv

/-- The Legendre–Fenchel conjugate value `Φ*(s) = sup_{t ≥ 0} (s * t - Φ t)`. -/
@[expose]
def conjugateVal (s : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ t ≥ 0, r = s * t - Φ t}

/-- Definitional unfolding of `OrliczFun.conjugateVal`. -/
theorem conjugateVal_def (s : ℝ) :
    Φ.conjugateVal s = sSup {r : ℝ | ∃ t ≥ 0, r = s * t - Φ t} :=
  rfl

private lemma zero_mem_conjugateSet (s : ℝ) :
    (0 : ℝ) ∈ {r : ℝ | ∃ t ≥ 0, r = s * t - Φ t} :=
  ⟨0, le_rfl, by simp⟩

/-- Coercive cutoff: for a nice Orlicz function `Φ` and any `s`, `s * t - Φ t ≤ 0` for all
sufficiently large `t`. -/
private lemma exists_cutoff_conjugate (hΦ : Φ.IsNice) (s : ℝ) :
    ∃ R > 0, ∀ t ≥ R, s * t - Φ t ≤ 0 := by
  have hsuper := Φ.tendsto_rightDeriv_atTop_iff.1 hΦ.2
  obtain ⟨R, hR⟩ := tendsto_atTop_atTop.1 hsuper (max 0 s)
  refine ⟨max 1 R, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t ht ↦ ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans ht)
  have hdiv : s ≤ Φ t / t := (le_max_right 0 s).trans (hR t ((le_max_right _ _).trans ht))
  linarith [(le_div_iff₀ ht0).1 hdiv]

/-- For a nice Orlicz function `Φ`, the Legendre–Fenchel defining set is bounded above for every
`s : ℝ`. -/
theorem bddAbove_conjugateSet (hΦ : Φ.IsNice) (s : ℝ) :
    BddAbove {r : ℝ | ∃ t ≥ 0, r = s * t - Φ t} := by
  obtain ⟨R, _, hR⟩ := Φ.exists_cutoff_conjugate hΦ s
  refine ⟨max 0 (|s| * R), ?_⟩
  rintro r ⟨t, ht0, rfl⟩
  rcases le_or_gt t R with htR | htR
  · have h1 : s * t - Φ t ≤ s * t := sub_le_self _ (Φ.nonneg ht0)
    have h2 : s * t ≤ |s| * R :=
      (mul_le_mul_of_nonneg_right (le_abs_self s) ht0).trans
        (mul_le_mul_of_nonneg_left htR (abs_nonneg s))
    exact (h1.trans h2).trans (le_max_right _ _)
  · exact (hR t htR.le).trans (le_max_left _ _)

/-- **Young's inequality** for a nice Orlicz function `Φ`:
`t * s ≤ Φ t + Φ.conjugateVal s` for all `t ≥ 0` and `s : ℝ`. -/
theorem mul_le_add_conjugateVal (hΦ : Φ.IsNice) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    t * s ≤ Φ t + Φ.conjugateVal s := by
  have hle : s * t - Φ t ≤ Φ.conjugateVal s :=
    le_csSup (Φ.bddAbove_conjugateSet hΦ s) ⟨t, ht, rfl⟩
  linarith

/-- **Attainment of the Legendre–Fenchel supremum**: for a nice Orlicz function `Φ` and any
`s : ℝ`, there exists `t ≥ 0` such that `Φ*(s) = s * t - Φ t`. -/
theorem exists_eq_mul_sub_conjugateVal (hΦ : Φ.IsNice) (s : ℝ) :
    ∃ t ≥ 0, Φ.conjugateVal s = s * t - Φ t := by
  obtain ⟨R, hRpos, hR⟩ := Φ.exists_cutoff_conjugate hΦ s
  have hcont : ContinuousOn (fun t : ℝ ↦ s * t - Φ t) (Icc 0 R) :=
    (continuousOn_const.mul continuousOn_id).sub (Φ.continuousOn.mono Icc_subset_Ici_self)
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hRpos.le⟩ hcont
  have hge : s * t₀ - Φ t₀ ≤ Φ.conjugateVal s :=
    le_csSup (Φ.bddAbove_conjugateSet hΦ s) ⟨t₀, ht₀_mem.1, rfl⟩
  refine ⟨t₀, ht₀_mem.1, le_antisymm ?_ hge⟩
  refine csSup_le ⟨0, Φ.zero_mem_conjugateSet s⟩ ?_
  rintro r ⟨t, ht0, rfl⟩
  rcases le_or_gt t R with htR | htR
  · exact ht₀_max ⟨ht0, htR⟩
  · have h0_le : (0 : ℝ) ≤ s * t₀ - Φ t₀ := by
      simpa [Φ.map_zero] using ht₀_max ⟨le_rfl, hRpos.le⟩
    exact (hR t htR.le).trans h0_le

private lemma conjugateVal_zero (hΦ : Φ.IsNice) : Φ.conjugateVal 0 = 0 := by
  refine le_antisymm ?_ (le_csSup (Φ.bddAbove_conjugateSet hΦ 0) (Φ.zero_mem_conjugateSet 0))
  refine csSup_le ⟨0, Φ.zero_mem_conjugateSet 0⟩ ?_
  rintro r ⟨t, ht0, rfl⟩
  simpa using Φ.nonneg ht0

private lemma conjugateVal_pos_of_pos (hΦ : Φ.IsNice) {s : ℝ} (hs : 0 < s) :
    0 < Φ.conjugateVal s := by
  have hev : ∀ᶠ t in 𝓝[>] 0, Φ t / t < s :=
    (Φ.rightDeriv_zero_eq_zero_iff.1 hΦ.1) (Iio_mem_nhds hs)
  obtain ⟨t, ht_lt, ht_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hlt : Φ t < s * t := (div_lt_iff₀ ht_pos).1 ht_lt
  have hmem : s * t - Φ t ≤ Φ.conjugateVal s :=
    le_csSup (Φ.bddAbove_conjugateSet hΦ s) ⟨t, ht_pos.le, rfl⟩
  linarith

private lemma convexOn_univ_conjugateVal (hΦ : Φ.IsNice) :
    ConvexOn ℝ univ Φ.conjugateVal := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  refine csSup_le ⟨0, Φ.zero_mem_conjugateSet (a * x + b * y)⟩ ?_
  rintro r ⟨t, ht0, rfl⟩
  have hx_le := le_csSup (Φ.bddAbove_conjugateSet hΦ x) ⟨t, ht0, rfl⟩
  have hy_le := le_csSup (Φ.bddAbove_conjugateSet hΦ y) ⟨t, ht0, rfl⟩
  have hcomb : (a * x + b * y) * t - Φ t = a * (x * t - Φ t) + b * (y * t - Φ t) := by
    calc (a * x + b * y) * t - Φ t
        = a * (x * t) + b * (y * t) - (a + b) * Φ t := by rw [hab, one_mul]; ring
      _ = a * (x * t - Φ t) + b * (y * t - Φ t) := by ring
  rw [hcomb]
  exact add_le_add (mul_le_mul_of_nonneg_left hx_le ha) (mul_le_mul_of_nonneg_left hy_le hb)

/-- The Legendre–Fenchel conjugate of a nice Orlicz function is an Orlicz function. -/
theorem isOrliczFunction_conjugateVal (hΦ : Φ.IsNice) :
    IsOrliczFunction Φ.conjugateVal := by
  have hconv := Φ.convexOn_univ_conjugateVal hΦ
  have hcont : ContinuousOn Φ.conjugateVal univ := by simpa using hconv.continuousOn_interior
  exact ⟨hcont.mono (subset_univ _), hconv.subset (subset_univ _) (convex_Ici 0),
    Φ.conjugateVal_zero hΦ, fun _ hs ↦ Φ.conjugateVal_pos_of_pos hΦ hs⟩

/-- The bundled Legendre–Fenchel conjugate `OrliczFun` of a nice Orlicz function `Φ`. -/
@[expose]
def conjugate (hΦ : Φ.IsNice) : OrliczFun :=
  ofIsOrliczFunction Φ.conjugateVal (Φ.isOrliczFunction_conjugateVal hΦ)

@[simp]
theorem conjugate_apply (hΦ : Φ.IsNice) (s : ℝ) :
    (Φ.conjugate hΦ) s = Φ.conjugateVal s :=
  rfl

/-- **Stability of nice Orlicz functions under Legendre–Fenchel conjugation**: if `Φ` is a nice
Orlicz function, then so is its conjugate `Φ.conjugate hΦ`. -/
theorem isNice_conjugate (hΦ : Φ.IsNice) : (Φ.conjugate hΦ).IsNice := by
  rw [isNice_iff, (Φ.conjugate hΦ).rightDeriv_zero_eq_zero_iff,
    (Φ.conjugate hΦ).tendsto_rightDeriv_atTop_iff]
  constructor
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hδ : 0 < Φ (ε / 2) / (ε / 2) := div_pos (Φ.pos_of_pos (half_pos hε)) (half_pos hε)
    filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
    rw [Real.dist_eq, sub_zero, conjugate_apply,
      abs_of_nonneg (div_nonneg (Φ.conjugateVal_pos_of_pos hΦ hs.1).le hs.1.le)]
    obtain ⟨t, ht0, ht_eq⟩ := Φ.exists_eq_mul_sub_conjugateVal hΦ s
    have ht_lt : t < ε / 2 := by
      by_contra hge
      push Not at hge
      have hsec : Φ (ε / 2) / (ε / 2) ≤ Φ t / t := by
        have h := Φ.convexOn.secant_mono (mem_Ici.2 le_rfl) (mem_Ici.2 (half_pos hε).le)
          (mem_Ici.2 ht0) (half_pos hε).ne' (lt_of_lt_of_le (half_pos hε) hge).ne' hge
        simpa [Φ.map_zero] using h
      have hΦt_gt : s * t < Φ t :=
        (lt_div_iff₀ (lt_of_lt_of_le (half_pos hε) hge)).1 (hs.2.trans_le hsec)
      have hpos : 0 < Φ.conjugateVal s := Φ.conjugateVal_pos_of_pos hΦ hs.1
      linarith
    have hle : Φ.conjugateVal s / s ≤ t := by
      rw [div_le_iff₀ hs.1, ht_eq]
      linarith [Φ.nonneg ht0]
    exact hle.trans_lt (ht_lt.trans (half_lt_self hε))
  · rw [tendsto_atTop_atTop]
    intro M
    set t₀ : ℝ := max 1 (M + 1)
    have ht₀ : 0 < t₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨max 1 (Φ t₀), fun s hs ↦ ?_⟩
    have hs0 : 0 < s := zero_lt_one.trans_le ((le_max_left _ _).trans hs)
    have hΦ_le : Φ t₀ ≤ s := (le_max_right _ _).trans hs
    have hconj_ge : s * t₀ - Φ t₀ ≤ Φ.conjugateVal s :=
      le_csSup (Φ.bddAbove_conjugateSet hΦ s) ⟨t₀, ht₀.le, rfl⟩
    rw [conjugate_apply, le_div_iff₀ hs0]
    have h1 : s * (M + 1) ≤ s * t₀ :=
      mul_le_mul_of_nonneg_left (le_max_right 1 (M + 1)) hs0.le
    linarith

end RightDerivAndNice

end OrliczFun

/-! ### Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: `t ↦ t ^ 2` is an Orlicz function. -/
theorem isOrliczFunction_sq : IsOrliczFunction (fun t : ℝ ↦ t ^ 2) := by
  have h := (OrliczFun.power 2 (by norm_num)).isOrliczFunction
  convert h using 1
  ext t
  simp

/-- Negative witness: the identically zero function is not an Orlicz function. -/
theorem not_isOrliczFunction_zero : ¬ IsOrliczFunction (fun _ : ℝ ↦ (0 : ℝ)) :=
  fun h ↦ lt_irrefl 0 (h.2.2.2 1 zero_lt_one)

/-- For every `α > 1`, `OrliczFun.power α` is a nice Orlicz function. -/
theorem isNice_power_of_one_lt {α : ℝ} (hα : 1 < α) :
    (OrliczFun.power α hα.le).IsNice := by
  rw [OrliczFun.isNice_iff, (OrliczFun.power α hα.le).rightDeriv_zero_eq_zero_iff,
    (OrliczFun.power α hα.le).tendsto_rightDeriv_atTop_iff]
  have hα1 : 0 < α - 1 := sub_pos.2 hα
  have hfun : ∀ {t : ℝ}, 0 < t → (OrliczFun.power α hα.le) t / t = t ^ (α - 1) := by
    intro t ht
    rw [OrliczFun.power_apply, Real.rpow_sub ht, Real.rpow_one]
  constructor
  · have hlim : Tendsto (fun t : ℝ ↦ t ^ (α - 1)) (𝓝[>] 0) (𝓝 0) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (α - 1)) 0 :=
        continuousAt_id.rpow_const (Or.inr hα1.le)
      have h0 : Tendsto (fun t : ℝ ↦ t ^ (α - 1)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (α - 1))) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      simpa [Real.zero_rpow hα1.ne'] using h0
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hfun ht).symm
  · refine (tendsto_rpow_atTop hα1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (hfun ht).symm

/-- Negative witness: `t ↦ t` (`OrliczFun.power 1`) is not a nice Orlicz function. -/
theorem not_isNice_power_one : ¬ (OrliczFun.power 1 le_rfl).IsNice := by
  intro h
  have hlim := (OrliczFun.power 1 le_rfl).rightDeriv_zero_eq_zero_iff.1 h.1
  have hconst : Tendsto (fun t : ℝ ↦ (OrliczFun.power 1 le_rfl) t / t) (𝓝[>] 0)
      (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [div_self ht.ne']
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hlim hconst
  norm_num at h01

/-- Negative witness: `t ↦ exp t - 1` is not a nice Orlicz function (its right derivative at `0`
is `1`, not `0`). -/
theorem not_isNice_expSubOne : ¬ OrliczFun.expSubOne.IsNice := by
  intro h
  have hhas : HasDerivAt (fun t : ℝ ↦ Real.exp t - 1) 1 0 := by
    simpa using (Real.hasDerivAt_exp 0).sub_const 1
  have hderiv : OrliczFun.expSubOne.rightDeriv 0 = 1 :=
    hhas.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)
  rw [h.1] at hderiv
  norm_num at hderiv

/-- Explicit conjugate computation witnessing failure of strict positivity when `Φ'_+(0) > 0`:
`expSubOne.conjugateVal 1 = 0`. -/
theorem conjugateVal_expSubOne_one : OrliczFun.expSubOne.conjugateVal 1 = 0 := by
  rw [OrliczFun.conjugateVal_def]
  have hle : ∀ r ∈ {r : ℝ | ∃ t ≥ 0, r = 1 * t - OrliczFun.expSubOne t}, r ≤ 0 := by
    rintro r ⟨t, _, rfl⟩
    rw [one_mul, OrliczFun.expSubOne_apply]
    linarith [Real.add_one_le_exp t]
  exact le_antisymm (csSup_le ⟨0, 0, le_rfl, by simp⟩ hle)
    (le_csSup ⟨0, hle⟩ ⟨0, le_rfl, by simp⟩)

/-- Witnessing unboundedness of the Legendre–Fenchel supremum when `Φ'_+(t)` does not diverge:
for `Φ(t) = t` and `s = 2`, the defining set `{2 * t - t | t ≥ 0}` is not bounded above. -/
theorem not_bddAbove_conjugateSet_power_one_two :
    ¬ BddAbove {r : ℝ | ∃ t ≥ 0, r = 2 * t - (OrliczFun.power 1 le_rfl) t} := by
  rintro ⟨M, hM⟩
  have hmem :
      max 0 M + 1 ∈ {r : ℝ | ∃ t ≥ 0, r = 2 * t - (OrliczFun.power 1 le_rfl) t} := by
    refine ⟨max 0 M + 1, by linarith [le_max_left (0 : ℝ) M], ?_⟩
    simp [OrliczFun.power_apply]
    ring
  linarith [hM hmem, le_max_right (0 : ℝ) M]

end Witnesses

end PaperLib.MusielakOrliczSeq
