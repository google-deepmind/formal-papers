/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Defs.Sequences

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences

/-!
# Fractional Programming: Quadratic and Lagrangian Dual Transforms

Shen–Yu quadratic transform and Lagrangian dual transform for multi-ratio and
sum-of-logarithms-of-ratios fractional programs, block-coordinate ascent monotonicity,
cluster-point stationarity, unscaled base-2 logarithm shift behavior, and `Fin 2` witnesses.

## Main declarations (in `namespace PaperLib.Optimization`)

* Quadratic transform: `quadTransformTerm`, `multiRatioObj`, `quadTransformObj`,
  `quadTransformTerm_eq_sub_sq`, `quadTransformTerm_le_div`, `quadTransformTerm_eq_div_iff`,
  `strictConcaveOn_quadTransformTerm`, `hasDerivAt_quadTransformTerm`, `deriv_quadTransformTerm`,
  `deriv_quadTransformTerm_eq_zero_iff`, `quadTransformObj_le_multiRatioObj`,
  `quadTransformObj_eq_multiRatioObj_iff`, `isMaxOn_quadTransformObj_iff`,
  `sSup_quadTransformObj_eq_sSup_multiRatioObj`.
* Lagrangian dual & joint quadratic-log transforms: `lagrangianDualLogTerm`,
  `lagrangianDualLogbTwoTerm`, `lagrangianDualLogbTwoTerm_eq_div_log`,
  `lagrangianDualLogbTwoUnscaledTerm`, `unscaledLogbShiftConst`, `jointQuadLogTerm`,
  `jointQuadLogUnscaledTerm`, `sumLogRatioObj`, `lagrangianDualObj`,
  `lagrangianDualUnscaledObj`, `jointQuadLogObj`, `jointQuadLogUnscaledObj`,
  `lagrangianDualLogTerm_le_log`, `lagrangianDualLogTerm_eq_log_iff`,
  `hasDerivAt_lagrangianDualLogTerm`, `deriv_lagrangianDualLogTerm`,
  `strictConcaveOn_lagrangianDualLogTerm`, `lagrangianDualLogbTwoTerm_le_logb`,
  `lagrangianDualLogbTwoTerm_eq_logb_iff`, `hasDerivAt_lagrangianDualLogbTwoTerm`,
  `deriv_lagrangianDualLogbTwoTerm`, `deriv_lagrangianDualLogbTwoTerm_eq_zero_iff`,
  `strictConcaveOn_lagrangianDualLogbTwoTerm`, `lagrangianDualLogbTwoUnscaledTerm_le`,
  `lagrangianDualLogbTwoUnscaledTerm_eq_iff`, `hasDerivAt_lagrangianDualLogbTwoUnscaledTerm`,
  `deriv_lagrangianDualLogbTwoUnscaledTerm`, `deriv_lagrangianDualLogbTwoUnscaledTerm_div_eq`,
  `deriv_lagrangianDualLogbTwoUnscaledTerm_div_pos`,
  `jointQuadLogTerm_le_lagrangianDualLogbTwoTerm`, `jointQuadLogTerm_eq_iff`,
  `hasDerivAt_jointQuadLogTerm_xi`, `deriv_jointQuadLogTerm_xi`,
  `deriv_jointQuadLogTerm_xi_eq_zero_iff`, `hasDerivAt_jointQuadLogTerm_chi`,
  `deriv_jointQuadLogTerm_chi`, `deriv_jointQuadLogTerm_chi_eq_zero`,
  `jointQuadLogUnscaledTerm_le_lagrangianDualLogbTwoUnscaledTerm`, `jointQuadLogUnscaledTerm_le`,
  `jointQuadLogUnscaledTerm_eq_iff`, `lagrangianDualObj_le_sumLogRatioObj`,
  `lagrangianDualObj_eq_sumLogRatioObj_iff`, `jointQuadLogObj_le_lagrangianDualObj`,
  `jointQuadLogObj_eq_lagrangianDualObj_iff`, `jointQuadLogObj_le_sumLogRatioObj`,
  `jointQuadLogObj_eq_sumLogRatioObj_iff`, `jointQuadLogUnscaledObj_le`,
  `jointQuadLogUnscaledObj_eq_iff`, `isMaxOn_lagrangianDualObj_iff`,
  `isMaxOn_jointQuadLogObj_iff`, `isMaxOn_jointQuadLogUnscaledObj_iff`.
* Block-coordinate ascent & cluster-point stationarity: `IsFPBlockAscentSeq`,
  `IsFPBlockAscentSeq.mem_X`, `IsFPBlockAscentSeq.chi_nonneg`,
  `IsFPBlockAscentSeq.jointQuadLogObj_succ_self`, `IsFPBlockAscentSeq.mono_sumLogRatioObj`,
  `IsFPBlockAscentSeq.mono_jointQuadLogObj`, `IsFPBlockAscentSeq.tendsto_sumLogRatioObj`,
  `IsFPBlockAscentSeq.exists_mapClusterPt`, `IsFPBlockAscentSeq.exists_clusterPt`,
  `IsFPBlockAscentSeq.exists_clusterPt_self`, `IsFPBlockAscentSeq.eq_ratio_of_clusterPt`,
  `IsFPBlockAscentSeq.eq_ratio_of_clusterPt_self`,
  `IsFPBlockAscentSeq.deriv_eq_zero_of_clusterPt`,
  `IsFPBlockAscentSeq.deriv_eq_zero_of_clusterPt_self`.
-/

public section

open Filter Set
open scoped BigOperators Topology

namespace PaperLib.Optimization

section Helpers

private lemma log_le_sub_one_and_eq_iff {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ u - 1 ∧ (Real.log u = u - 1 ↔ u = 1) := by
  refine ⟨Real.log_le_sub_one_of_pos hu, ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩⟩
  by_contra hu1
  have hlt := Real.add_one_lt_exp (Real.log_ne_zero.2 ⟨hu.ne', hu1, by linarith⟩)
  rw [Real.exp_log hu] at hlt; linarith

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

private lemma one_lt_one_div_log_two : 1 < 1 / Real.log 2 :=
  one_lt_one_div log_two_pos (by
    rw [Real.log_lt_iff_lt_exp zero_lt_two]
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])

private lemma hasDerivAt_log_linear_combo (a b k : ℝ) {χ : ℝ} (hχ : 0 ≤ χ) :
    HasDerivAt (fun c : ℝ ↦ Real.log (1 + c) * k - c + (1 + c) * a / (a + b))
      (k / (1 + χ) - 1 + a / (a + b)) χ := by
  have h0 : HasDerivAt (fun c : ℝ ↦ Real.log (1 + c)) (1 / (1 + χ)) χ :=
    (((hasDerivAt_const χ (1 : ℝ)).add (hasDerivAt_id χ)).log
      (by simp only [Pi.add_apply, id_eq]; linarith)).congr_deriv
      (by simp only [Pi.add_apply, id_eq, zero_add, one_div])
  have h1 : HasDerivAt (fun c : ℝ ↦ Real.log (1 + c) * k) (k / (1 + χ)) χ :=
    (h0.mul_const k).congr_deriv (by ring)
  have h2 : HasDerivAt (fun c : ℝ ↦ (1 + c) * a / (a + b)) ((0 + 1) * a / (a + b)) χ :=
    (((hasDerivAt_const χ (1 : ℝ)).add (hasDerivAt_id χ)).mul_const a).div_const (a + b)
  exact ((h1.sub (hasDerivAt_id χ)).add h2).congr_deriv (by ring)

private lemma finset_sum_le_and_eq_iff {ι : Type*} (s : Finset ι) (f g : ι → ℝ) (P : ι → Prop)
    (hle : ∀ i ∈ s, f i ≤ g i) (heq : ∀ i ∈ s, (f i = g i ↔ P i)) :
    (∑ i ∈ s, f i) ≤ (∑ i ∈ s, g i) ∧ ((∑ i ∈ s, f i) = (∑ i ∈ s, g i) ↔ ∀ i ∈ s, P i) :=
  ⟨Finset.sum_le_sum hle, (Finset.sum_eq_sum_iff_of_le hle).trans (forall₂_congr heq)⟩

private lemma isMaxOn_surrogate_prod_iff {E α : Type*} (X : Set E) (Y : Set α)
    (f : E → ℝ) (g : E → α → ℝ) (c : ℝ) (P : E → α → Prop) (opt : E → α)
    (h_le : ∀ x ∈ X, ∀ y ∈ Y, g x y ≤ f x + c)
    (h_eq : ∀ x ∈ X, ∀ y ∈ Y, (g x y = f x + c ↔ P x y))
    (h_opt_mem : ∀ x ∈ X, opt x ∈ Y) (h_opt_P : ∀ x ∈ X, P x (opt x))
    (h_P_mem : ∀ x ∈ X, ∀ y, P x y → y ∈ Y) (p : E × α) :
    p ∈ X ×ˢ Y ∧ IsMaxOn (fun q : E × α ↦ g q.1 q.2) (X ×ˢ Y) p ↔
      p.1 ∈ X ∧ IsMaxOn f X p.1 ∧ P p.1 p.2 := by
  refine ⟨fun ⟨⟨hp1, hp2⟩, hp_max⟩ ↦ ?_, fun ⟨hp1, hmax, hP⟩ ↦ ?_⟩
  · rw [isMaxOn_iff] at hp_max
    have hopt_eq := (h_eq p.1 hp1 (opt p.1) (h_opt_mem p.1 hp1)).2 (h_opt_P p.1 hp1)
    have h1 : g p.1 (opt p.1) ≤ g p.1 p.2 := hp_max (p.1, opt p.1) ⟨hp1, h_opt_mem p.1 hp1⟩
    refine ⟨hp1, fun x hx ↦ ?_, (h_eq p.1 hp1 p.2 hp2).1
      (le_antisymm (h_le p.1 hp1 p.2 hp2) (hopt_eq.symm.trans_le h1))⟩
    have hx_eq := (h_eq x hx (opt x) (h_opt_mem x hx)).2 (h_opt_P x hx)
    have h2 : g x (opt x) ≤ g p.1 p.2 := hp_max (x, opt x) ⟨hx, h_opt_mem x hx⟩
    exact (add_le_add_iff_right c).1 (hx_eq.symm.trans_le (h2.trans (h_le p.1 hp1 p.2 hp2)))
  · have hp2 : p.2 ∈ Y := h_P_mem p.1 hp1 p.2 hP
    exact ⟨⟨hp1, hp2⟩, fun q ⟨hq1, hq2⟩ ↦ (h_le q.1 hq1 q.2 hq2).trans
      ((add_le_add_left (hmax hq1) c).trans_eq ((h_eq p.1 hp1 p.2 hp2).2 hP).symm)⟩

end Helpers

/-! ### Section 1: Quadratic Transform (Shen–Yu) -/

section QuadraticTransform

/-- Scalar quadratic-transform surrogate `2 * y * √a - y ^ 2 * b` for `a / b`. -/
@[expose]
noncomputable def quadTransformTerm (a b y : ℝ) : ℝ := 2 * y * Real.sqrt a - y ^ 2 * b

/-- Defining formula for `PaperLib.Optimization.quadTransformTerm`. -/
theorem quadTransformTerm_def (a b y : ℝ) :
    quadTransformTerm a b y = 2 * y * Real.sqrt a - y ^ 2 * b := by rfl

/-- Evaluation rule for `PaperLib.Optimization.quadTransformTerm`. -/
@[simp, grind =] theorem quadTransformTerm_apply (a b y : ℝ) :
    quadTransformTerm a b y = 2 * y * Real.sqrt a - y ^ 2 * b := by rfl

/-- Completing-the-square identity `quadTransformTerm a b y = a / b - b * (y - √a / b) ^ 2`. -/
theorem quadTransformTerm_eq_sub_sq {a b : ℝ} (ha : 0 ≤ a) (hb : b ≠ 0) (y : ℝ) :
    quadTransformTerm a b y = a / b - b * (y - Real.sqrt a / b) ^ 2 := by
  have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  rw [quadTransformTerm_apply]; field_simp [hb]; linarith

section MultiQuad

variable {ι E : Type*} (s : Finset ι) (A B : ι → E → ℝ)

/-- Sum-of-ratios objective `∑ i ∈ s, A i x / B i x` over `s`. -/
noncomputable def multiRatioObj (x : E) : ℝ := ∑ i ∈ s, A i x / B i x

/-- Defining formula for `PaperLib.Optimization.multiRatioObj`. -/
theorem multiRatioObj_def : multiRatioObj s A B = fun x ↦ ∑ i ∈ s, A i x / B i x := by rfl

/-- Evaluation rule for `PaperLib.Optimization.multiRatioObj`. -/
@[simp, grind =] theorem multiRatioObj_apply (x : E) :
    multiRatioObj s A B x = ∑ i ∈ s, A i x / B i x := by rfl

/-- Quadratic-transform surrogate objective `∑ i ∈ s, quadTransformTerm (A i x) (B i x) (y i)`. -/
@[expose]
noncomputable def quadTransformObj (x : E) (y : ι → ℝ) : ℝ :=
  ∑ i ∈ s, quadTransformTerm (A i x) (B i x) (y i)

/-- Defining formula for `PaperLib.Optimization.quadTransformObj`. -/
theorem quadTransformObj_def (x : E) : quadTransformObj s A B x =
    fun y ↦ ∑ i ∈ s, quadTransformTerm (A i x) (B i x) (y i) := by rfl

/-- Evaluation rule for `PaperLib.Optimization.quadTransformObj`. -/
@[simp, grind =] theorem quadTransformObj_apply (x : E) (y : ι → ℝ) :
    quadTransformObj s A B x y = ∑ i ∈ s, quadTransformTerm (A i x) (B i x) (y i) := by rfl

end MultiQuad

/-- Upper bound `quadTransformTerm a b y ≤ a / b` for `0 ≤ a` and `0 < b`. -/
theorem quadTransformTerm_le_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (y : ℝ) :
    quadTransformTerm a b y ≤ a / b := by
  rw [quadTransformTerm_eq_sub_sq ha hb.ne' y]
  linarith [show 0 ≤ b * (y - Real.sqrt a / b) ^ 2 by positivity]

/-- Equality characterization `quadTransformTerm a b y = a / b ↔ y = √a / b`. -/
theorem quadTransformTerm_eq_div_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (y : ℝ) :
    quadTransformTerm a b y = a / b ↔ y = Real.sqrt a / b := by
  rw [quadTransformTerm_eq_sub_sq ha hb.ne' y]
  refine ⟨fun h ↦ sub_eq_zero.1 (sq_eq_zero_iff.1 ((mul_eq_zero.1 (by linarith)).resolve_left
    hb.ne')), by rintro rfl; simp⟩

/-- Derivative of `y ↦ quadTransformTerm a b y` at `y`. -/
theorem hasDerivAt_quadTransformTerm (a b y : ℝ) :
    HasDerivAt (quadTransformTerm a b) (2 * Real.sqrt a - 2 * y * b) y :=
  ((((hasDerivAt_id y).const_mul 2).mul_const (Real.sqrt a)).sub
    ((hasDerivAt_pow 2 y).mul_const b)).congr_deriv (by norm_num)

/-- `deriv` evaluation for `y ↦ quadTransformTerm a b y`. -/
theorem deriv_quadTransformTerm (a b y : ℝ) :
    deriv (quadTransformTerm a b) y = 2 * Real.sqrt a - 2 * y * b :=
  (hasDerivAt_quadTransformTerm a b y).deriv

/-- Unique stationary point `y = √a / b` of `quadTransformTerm a b` when `0 < b`. -/
theorem deriv_quadTransformTerm_eq_zero_iff {a b y : ℝ} (hb : 0 < b) :
    deriv (quadTransformTerm a b) y = 0 ↔ y = Real.sqrt a / b := by
  rw [deriv_quadTransformTerm, sub_eq_zero, eq_div_iff hb.ne']; constructor <;> intro h <;> linarith

/-- Strict concavity of `y ↦ quadTransformTerm a b y` on `ℝ` whenever `0 < b`. -/
theorem strictConcaveOn_quadTransformTerm {a b : ℝ} (hb : 0 < b) :
    StrictConcaveOn ℝ univ (quadTransformTerm a b) := by
  refine StrictAnti.strictConcaveOn_univ_of_deriv
    (((continuous_const.mul continuous_id).mul continuous_const).sub
      ((continuous_pow 2).mul continuous_const)) fun y₁ y₂ hy ↦ ?_
  rw [deriv_quadTransformTerm, deriv_quadTransformTerm]; nlinarith

private lemma quadTransformObj_le_and_eq_iff {ι E : Type*} {s : Finset ι} {A B : ι → E → ℝ}
    {x : E} (ha : ∀ i ∈ s, 0 ≤ A i x) (hb : ∀ i ∈ s, 0 < B i x) (y : ι → ℝ) :
    quadTransformObj s A B x y ≤ multiRatioObj s A B x ∧
      (quadTransformObj s A B x y = multiRatioObj s A B x ↔
        ∀ i ∈ s, y i = Real.sqrt (A i x) / B i x) :=
  finset_sum_le_and_eq_iff s _ _ (fun i ↦ y i = Real.sqrt (A i x) / B i x)
    (fun i hi ↦ quadTransformTerm_le_div (ha i hi) (hb i hi) (y i))
    (fun i hi ↦ quadTransformTerm_eq_div_iff (ha i hi) (hb i hi) (y i))

/-- Finite-sum majorization `quadTransformObj s A B x y ≤ multiRatioObj s A B x`. -/
theorem quadTransformObj_le_multiRatioObj {ι E : Type*} {s : Finset ι} {A B : ι → E → ℝ}
    {x : E} (ha : ∀ i ∈ s, 0 ≤ A i x) (hb : ∀ i ∈ s, 0 < B i x) (y : ι → ℝ) :
    quadTransformObj s A B x y ≤ multiRatioObj s A B x :=
  (quadTransformObj_le_and_eq_iff ha hb y).1

/-- Finite-sum equality `quadTransformObj s A B x y = multiRatioObj s A B x` iff
`y i = √(A i x) / B i x` for every `i ∈ s`. -/
theorem quadTransformObj_eq_multiRatioObj_iff {ι E : Type*} {s : Finset ι} {A B : ι → E → ℝ}
    {x : E} (ha : ∀ i ∈ s, 0 ≤ A i x) (hb : ∀ i ∈ s, 0 < B i x) (y : ι → ℝ) :
    quadTransformObj s A B x y = multiRatioObj s A B x ↔
      ∀ i ∈ s, y i = Real.sqrt (A i x) / B i x :=
  (quadTransformObj_le_and_eq_iff ha hb y).2

/-- Joint global optimality equivalence between `quadTransformObj` on `X ×ˢ univ` and
`multiRatioObj` on `X`. -/
theorem isMaxOn_quadTransformObj_iff {ι E : Type*} {s : Finset ι} {A B : ι → E → ℝ}
    {X : Set E} (ha : ∀ x ∈ X, ∀ i ∈ s, 0 ≤ A i x) (hb : ∀ x ∈ X, ∀ i ∈ s, 0 < B i x)
    (p : E × (ι → ℝ)) :
    p ∈ X ×ˢ univ ∧
      IsMaxOn (fun q : E × (ι → ℝ) ↦ quadTransformObj s A B q.1 q.2) (X ×ˢ univ) p ↔
    p.1 ∈ X ∧ IsMaxOn (multiRatioObj s A B) X p.1 ∧
      ∀ i ∈ s, p.2 i = Real.sqrt (A i p.1) / B i p.1 :=
  isMaxOn_surrogate_prod_iff X univ (multiRatioObj s A B) (quadTransformObj s A B) 0
    (fun x y ↦ ∀ i ∈ s, y i = Real.sqrt (A i x) / B i x) (fun x i ↦ Real.sqrt (A i x) / B i x)
    (fun x hx y _ ↦ by rw [add_zero]; exact quadTransformObj_le_multiRatioObj (ha x hx) (hb x hx) y)
    (fun x hx y _ ↦ by
      rw [add_zero]; exact quadTransformObj_eq_multiRatioObj_iff (ha x hx) (hb x hx) y)
    (fun _ _ ↦ mem_univ _) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ mem_univ _) p

/-- Equal suprema of `quadTransformObj` on `X ×ˢ univ` and `multiRatioObj` on `X`. -/
theorem sSup_quadTransformObj_eq_sSup_multiRatioObj {ι E : Type*} {s : Finset ι}
    {A B : ι → E → ℝ} {X : Set E} (hX : X.Nonempty)
    (ha : ∀ x ∈ X, ∀ i ∈ s, 0 ≤ A i x) (hb : ∀ x ∈ X, ∀ i ∈ s, 0 < B i x)
    (hbdd : BddAbove (multiRatioObj s A B '' X)) :
    sSup ((fun q : E × (ι → ℝ) ↦ quadTransformObj s A B q.1 q.2) '' (X ×ˢ univ)) =
      sSup (multiRatioObj s A B '' X) := by
  obtain ⟨x₀, hx₀⟩ := hX
  let img₁ := (fun q : E × (ι → ℝ) ↦ quadTransformObj s A B q.1 q.2) '' (X ×ˢ univ)
  have hne₁ : img₁.Nonempty := ⟨quadTransformObj s A B x₀ 0, ⟨(x₀, 0), ⟨hx₀, mem_univ _⟩, rfl⟩⟩
  have hne₂ : (multiRatioObj s A B '' X).Nonempty := ⟨multiRatioObj s A B x₀, ⟨x₀, hx₀, rfl⟩⟩
  have hbdd₁ : BddAbove img₁ :=
    let ⟨M, hM⟩ := hbdd; ⟨M, by rintro _ ⟨q, ⟨hq1, _⟩, rfl⟩; exact
      (quadTransformObj_le_multiRatioObj (ha q.1 hq1) (hb q.1 hq1) q.2).trans (hM ⟨q.1, hq1, rfl⟩)⟩
  refine le_antisymm (csSup_le hne₁ ?_) (csSup_le hne₂ ?_)
  · rintro _ ⟨q, ⟨hq1, _⟩, rfl⟩
    exact (quadTransformObj_le_multiRatioObj (ha q.1 hq1) (hb q.1 hq1) q.2).trans
      (le_csSup hbdd ⟨q.1, hq1, rfl⟩)
  · rintro _ ⟨x, hx, rfl⟩
    let y : ι → ℝ := fun i ↦ Real.sqrt (A i x) / B i x
    rw [← (quadTransformObj_eq_multiRatioObj_iff (ha x hx) (hb x hx) y).2 (fun _ _ ↦ rfl)]
    exact le_csSup hbdd₁ ⟨(x, y), ⟨hx, mem_univ _⟩, rfl⟩

end QuadraticTransform

/-! ### Section 2: Lagrangian Dual Transform & Joint Quadratic-Log Transform -/

section LagrangianDualTransform

/-- Natural-logarithm Lagrangian dual term `log (1 + χ) - χ + (1 + χ) * a / (a + b)`. -/
noncomputable def lagrangianDualLogTerm (a b χ : ℝ) : ℝ :=
  Real.log (1 + χ) - χ + (1 + χ) * a / (a + b)

/-- Defining formula for `PaperLib.Optimization.lagrangianDualLogTerm`. -/
theorem lagrangianDualLogTerm_def (a b χ : ℝ) : lagrangianDualLogTerm a b χ =
    Real.log (1 + χ) - χ + (1 + χ) * a / (a + b) := by rfl

/-- Evaluation rule for `PaperLib.Optimization.lagrangianDualLogTerm`. -/
@[simp, grind =] theorem lagrangianDualLogTerm_apply (a b χ : ℝ) :
    lagrangianDualLogTerm a b χ = Real.log (1 + χ) - χ + (1 + χ) * a / (a + b) := by rfl

/-- Base-2 logarithm Lagrangian dual term
`logb 2 (1 + χ) + (-χ + (1 + χ) * a / (a + b)) / log 2`. -/
noncomputable def lagrangianDualLogbTwoTerm (a b χ : ℝ) : ℝ :=
  Real.logb 2 (1 + χ) + (-χ + (1 + χ) * a / (a + b)) / Real.log 2

/-- Defining formula for `PaperLib.Optimization.lagrangianDualLogbTwoTerm`. -/
theorem lagrangianDualLogbTwoTerm_def (a b χ : ℝ) : lagrangianDualLogbTwoTerm a b χ =
    Real.logb 2 (1 + χ) + (-χ + (1 + χ) * a / (a + b)) / Real.log 2 := by rfl

/-- Evaluation rule for `PaperLib.Optimization.lagrangianDualLogbTwoTerm`. -/
@[simp, grind =] theorem lagrangianDualLogbTwoTerm_apply (a b χ : ℝ) :
    lagrangianDualLogbTwoTerm a b χ =
      Real.logb 2 (1 + χ) + (-χ + (1 + χ) * a / (a + b)) / Real.log 2 := by rfl

/-- Scaling identity `lagrangianDualLogbTwoTerm a b χ = lagrangianDualLogTerm a b χ / log 2`. -/
theorem lagrangianDualLogbTwoTerm_eq_div_log (a b χ : ℝ) :
    lagrangianDualLogbTwoTerm a b χ = lagrangianDualLogTerm a b χ / Real.log 2 := by
  rw [lagrangianDualLogbTwoTerm_apply, lagrangianDualLogTerm_apply, Real.logb]; ring

/-- Unscaled base-2 logarithm Lagrangian dual term `logb 2 (1 + χ) - χ + (1 + χ) * a / (a + b)`. -/
noncomputable def lagrangianDualLogbTwoUnscaledTerm (a b χ : ℝ) : ℝ :=
  Real.logb 2 (1 + χ) - χ + (1 + χ) * a / (a + b)

/-- Defining formula for `PaperLib.Optimization.lagrangianDualLogbTwoUnscaledTerm`. -/
theorem lagrangianDualLogbTwoUnscaledTerm_def (a b χ : ℝ) :
    lagrangianDualLogbTwoUnscaledTerm a b χ =
      Real.logb 2 (1 + χ) - χ + (1 + χ) * a / (a + b) := by rfl

/-- Evaluation rule for `PaperLib.Optimization.lagrangianDualLogbTwoUnscaledTerm`. -/
@[simp, grind =] theorem lagrangianDualLogbTwoUnscaledTerm_apply (a b χ : ℝ) :
    lagrangianDualLogbTwoUnscaledTerm a b χ =
      Real.logb 2 (1 + χ) - χ + (1 + χ) * a / (a + b) := by rfl

/-- Additive shift constant `1 - 1 / log 2 - logb 2 (log 2)` for the unscaled base-2 transform. -/
noncomputable def unscaledLogbShiftConst : ℝ := 1 - 1 / Real.log 2 - Real.logb 2 (Real.log 2)

/-- Defining formula for `PaperLib.Optimization.unscaledLogbShiftConst`. -/
theorem unscaledLogbShiftConst_def :
    unscaledLogbShiftConst = 1 - 1 / Real.log 2 - Real.logb 2 (Real.log 2) := by rfl

/-- Joint quadratic-log surrogate term
`logb 2 (1 + χ) + (-χ + 2 * ξ * √((1 + χ) * a) - ξ ^ 2 * (a + b)) / log 2`. -/
noncomputable def jointQuadLogTerm (a b χ ξ : ℝ) : ℝ :=
  Real.logb 2 (1 + χ) + (-χ + 2 * ξ * Real.sqrt ((1 + χ) * a) - ξ ^ 2 * (a + b)) / Real.log 2

/-- Defining formula for `PaperLib.Optimization.jointQuadLogTerm`. -/
theorem jointQuadLogTerm_def (a b χ ξ : ℝ) : jointQuadLogTerm a b χ ξ = Real.logb 2 (1 + χ) +
    (-χ + 2 * ξ * Real.sqrt ((1 + χ) * a) - ξ ^ 2 * (a + b)) / Real.log 2 := by rfl

/-- Evaluation rule for `PaperLib.Optimization.jointQuadLogTerm`. -/
@[simp, grind =] theorem jointQuadLogTerm_apply (a b χ ξ : ℝ) : jointQuadLogTerm a b χ ξ =
    Real.logb 2 (1 + χ) +
      (-χ + 2 * ξ * Real.sqrt ((1 + χ) * a) - ξ ^ 2 * (a + b)) / Real.log 2 := by rfl

/-- Unscaled joint quadratic-log surrogate term
`logb 2 (1 + χ) - χ + 2 * ξ * √((1 + χ) * a) - ξ ^ 2 * (a + b)`. -/
noncomputable def jointQuadLogUnscaledTerm (a b χ ξ : ℝ) : ℝ :=
  Real.logb 2 (1 + χ) - χ + 2 * ξ * Real.sqrt ((1 + χ) * a) - ξ ^ 2 * (a + b)

/-- Defining formula for `PaperLib.Optimization.jointQuadLogUnscaledTerm`. -/
theorem jointQuadLogUnscaledTerm_def (a b χ ξ : ℝ) : jointQuadLogUnscaledTerm a b χ ξ =
    Real.logb 2 (1 + χ) - χ + 2 * ξ * Real.sqrt ((1 + χ) * a) - ξ ^ 2 * (a + b) := by rfl

/-- Evaluation rule for `PaperLib.Optimization.jointQuadLogUnscaledTerm`. -/
@[simp, grind =] theorem jointQuadLogUnscaledTerm_apply (a b χ ξ : ℝ) :
    jointQuadLogUnscaledTerm a b χ ξ =
      Real.logb 2 (1 + χ) - χ + 2 * ξ * Real.sqrt ((1 + χ) * a) - ξ ^ 2 * (a + b) := by rfl

section MultiLogDefs

variable {ι E : Type*} (s : Finset ι) (A B : ι → E → ℝ)

/-- Sum-of-logarithms-of-ratios objective `∑ i ∈ s, logb 2 (1 + A i x / B i x)`. -/
noncomputable def sumLogRatioObj (x : E) : ℝ := ∑ i ∈ s, Real.logb 2 (1 + A i x / B i x)

/-- Defining formula for `PaperLib.Optimization.sumLogRatioObj`. -/
theorem sumLogRatioObj_def : sumLogRatioObj s A B =
    fun x ↦ ∑ i ∈ s, Real.logb 2 (1 + A i x / B i x) := by rfl

/-- Evaluation rule for `PaperLib.Optimization.sumLogRatioObj`. -/
@[simp, grind =] theorem sumLogRatioObj_apply (x : E) :
    sumLogRatioObj s A B x = ∑ i ∈ s, Real.logb 2 (1 + A i x / B i x) := by rfl

/-- Multi-ratio base-2 Lagrangian dual objective. -/
noncomputable def lagrangianDualObj (x : E) (χ : ι → ℝ) : ℝ :=
  ∑ i ∈ s, lagrangianDualLogbTwoTerm (A i x) (B i x) (χ i)

/-- Defining formula for `PaperLib.Optimization.lagrangianDualObj`. -/
theorem lagrangianDualObj_def (x : E) : lagrangianDualObj s A B x =
    fun χ ↦ ∑ i ∈ s, lagrangianDualLogbTwoTerm (A i x) (B i x) (χ i) := by rfl

/-- Evaluation rule for `PaperLib.Optimization.lagrangianDualObj`. -/
@[simp, grind =] theorem lagrangianDualObj_apply (x : E) (χ : ι → ℝ) :
    lagrangianDualObj s A B x χ = ∑ i ∈ s, lagrangianDualLogbTwoTerm (A i x) (B i x) (χ i) := by rfl

/-- Multi-ratio unscaled base-2 Lagrangian dual objective. -/
noncomputable def lagrangianDualUnscaledObj (x : E) (χ : ι → ℝ) : ℝ :=
  ∑ i ∈ s, lagrangianDualLogbTwoUnscaledTerm (A i x) (B i x) (χ i)

/-- Defining formula for `PaperLib.Optimization.lagrangianDualUnscaledObj`. -/
theorem lagrangianDualUnscaledObj_def (x : E) : lagrangianDualUnscaledObj s A B x =
    fun χ ↦ ∑ i ∈ s, lagrangianDualLogbTwoUnscaledTerm (A i x) (B i x) (χ i) := by rfl

/-- Evaluation rule for `PaperLib.Optimization.lagrangianDualUnscaledObj`. -/
@[simp, grind =] theorem lagrangianDualUnscaledObj_apply (x : E) (χ : ι → ℝ) :
    lagrangianDualUnscaledObj s A B x χ =
      ∑ i ∈ s, lagrangianDualLogbTwoUnscaledTerm (A i x) (B i x) (χ i) := by rfl

/-- Multi-ratio joint quadratic-log surrogate objective. -/
noncomputable def jointQuadLogObj (x : E) (χ ξ : ι → ℝ) : ℝ :=
  ∑ i ∈ s, jointQuadLogTerm (A i x) (B i x) (χ i) (ξ i)

/-- Defining formula for `PaperLib.Optimization.jointQuadLogObj`. -/
theorem jointQuadLogObj_def (x : E) (χ : ι → ℝ) : jointQuadLogObj s A B x χ =
    fun ξ ↦ ∑ i ∈ s, jointQuadLogTerm (A i x) (B i x) (χ i) (ξ i) := by rfl

/-- Evaluation rule for `PaperLib.Optimization.jointQuadLogObj`. -/
@[simp, grind =] theorem jointQuadLogObj_apply (x : E) (χ ξ : ι → ℝ) :
    jointQuadLogObj s A B x χ ξ = ∑ i ∈ s, jointQuadLogTerm (A i x) (B i x) (χ i) (ξ i) := by rfl

/-- Multi-ratio unscaled joint quadratic-log surrogate objective. -/
noncomputable def jointQuadLogUnscaledObj (x : E) (χ ξ : ι → ℝ) : ℝ :=
  ∑ i ∈ s, jointQuadLogUnscaledTerm (A i x) (B i x) (χ i) (ξ i)

/-- Defining formula for `PaperLib.Optimization.jointQuadLogUnscaledObj`. -/
theorem jointQuadLogUnscaledObj_def (x : E) (χ : ι → ℝ) : jointQuadLogUnscaledObj s A B x χ =
    fun ξ ↦ ∑ i ∈ s, jointQuadLogUnscaledTerm (A i x) (B i x) (χ i) (ξ i) := by rfl

/-- Evaluation rule for `PaperLib.Optimization.jointQuadLogUnscaledObj`. -/
@[simp, grind =] theorem jointQuadLogUnscaledObj_apply (x : E) (χ ξ : ι → ℝ) :
    jointQuadLogUnscaledObj s A B x χ ξ =
      ∑ i ∈ s, jointQuadLogUnscaledTerm (A i x) (B i x) (χ i) (ξ i) := by rfl

end MultiLogDefs

private lemma log_one_add_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Real.log (1 + a / b) = Real.log (a + b) - Real.log b := by
  have hab : 0 < a + b := by linarith
  rw [show 1 + a / b = (a + b) / b by field_simp [hb.ne']; ring, Real.log_div hab.ne' hb.ne']

private lemma log_sub_lagrangianDualLogTerm {a b χ : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hχ : 0 ≤ χ) :
    Real.log (1 + a / b) - lagrangianDualLogTerm a b χ =
      ((b * (1 + χ) / (a + b) - 1) - Real.log (b * (1 + χ) / (a + b))) / 1 := by
  have hab : 0 < a + b := by linarith
  have h1χ : 0 < 1 + χ := by linarith
  have hlog2 : Real.log (b * (1 + χ) / (a + b)) =
      Real.log b + Real.log (1 + χ) - Real.log (a + b) := by
    rw [Real.log_div (mul_pos hb h1χ).ne' hab.ne', Real.log_mul hb.ne' h1χ.ne']
  rw [div_one, lagrangianDualLogTerm_apply, log_one_add_div ha hb, hlog2]
  linarith [show χ - (1 + χ) * a / (a + b) = b * (1 + χ) / (a + b) - 1 by
    field_simp [hab.ne']; ring]

private lemma le_and_eq_iff_of_sub_eq_sub_log {f g u k : ℝ} (hu : 0 < u) (hk : 0 < k)
    (hdiff : f - g = (u - 1 - Real.log u) / k) :
    g ≤ f ∧ (g = f ↔ u = 1) := by
  obtain ⟨hle, heq⟩ := log_le_sub_one_and_eq_iff hu
  refine ⟨by linarith [div_nonneg (sub_nonneg.2 hle) hk.le], ?_⟩
  rw [eq_comm, ← sub_eq_zero, hdiff, div_eq_zero_iff]
  simp only [hk.ne', or_false, sub_eq_zero]
  exact ⟨fun h ↦ heq.1 h.symm, fun h ↦ (heq.2 h).symm⟩

/-- Majorization inequality `lagrangianDualLogTerm a b χ ≤ log (1 + a / b)`. -/
theorem lagrangianDualLogTerm_le_log {a b χ : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hχ : 0 ≤ χ) :
    lagrangianDualLogTerm a b χ ≤ Real.log (1 + a / b) :=
  (le_and_eq_iff_of_sub_eq_sub_log (div_pos (mul_pos hb (by linarith)) (by linarith)) zero_lt_one
    (log_sub_lagrangianDualLogTerm ha hb hχ)).1

/-- Equality condition `lagrangianDualLogTerm a b χ = log (1 + a / b) ↔ χ = a / b`. -/
theorem lagrangianDualLogTerm_eq_log_iff {a b χ : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hχ : 0 ≤ χ) :
    lagrangianDualLogTerm a b χ = Real.log (1 + a / b) ↔ χ = a / b := by
  have hab : 0 < a + b := by linarith
  rw [(le_and_eq_iff_of_sub_eq_sub_log (div_pos (mul_pos hb (by linarith)) hab) zero_lt_one
    (log_sub_lagrangianDualLogTerm ha hb hχ)).2, div_eq_one_iff_eq hab.ne', eq_div_iff hb.ne']
  constructor <;> intro h <;> linarith

/-- Derivative of `χ ↦ lagrangianDualLogTerm a b χ` at `χ`. -/
theorem hasDerivAt_lagrangianDualLogTerm (a b : ℝ) {χ : ℝ} (hχ : 0 ≤ χ) :
    HasDerivAt (lagrangianDualLogTerm a b) (1 / (1 + χ) - 1 + a / (a + b)) χ :=
  (hasDerivAt_log_linear_combo a b 1 hχ).congr_of_eventuallyEq
    (Eventually.of_forall fun c ↦ by simp [lagrangianDualLogTerm])

/-- `deriv` evaluation for `χ ↦ lagrangianDualLogTerm a b χ`. -/
theorem deriv_lagrangianDualLogTerm (a b : ℝ) {χ : ℝ} (hχ : 0 ≤ χ) :
    deriv (lagrangianDualLogTerm a b) χ = 1 / (1 + χ) - 1 + a / (a + b) :=
  (hasDerivAt_lagrangianDualLogTerm a b hχ).deriv

private lemma continuousOn_lagrangianDualLogTerm (a b : ℝ) :
    ContinuousOn (lagrangianDualLogTerm a b) (Ici 0) :=
  ((Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
    (fun c hc ↦ by change 1 + c ≠ 0; linarith [show 0 ≤ c from hc])).sub continuousOn_id).add
    (((continuous_const.add continuous_id).mul continuous_const).div_const (a + b)).continuousOn

/-- Strict concavity of `χ ↦ lagrangianDualLogTerm a b χ` on `[0, ∞)`. -/
theorem strictConcaveOn_lagrangianDualLogTerm (a b : ℝ) :
    StrictConcaveOn ℝ (Ici 0) (lagrangianDualLogTerm a b) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0)
    (continuousOn_lagrangianDualLogTerm a b) fun x hx y hy hxy ↦ ?_
  have hx' : 0 < x := by simpa [interior_Ici] using hx
  have hy' : 0 < y := by simpa [interior_Ici] using hy
  rw [deriv_lagrangianDualLogTerm a b hx'.le, deriv_lagrangianDualLogTerm a b hy'.le]
  linarith [one_div_lt_one_div_of_lt (by linarith : 0 < 1 + x) (by linarith : 1 + x < 1 + y)]

/-- Majorization inequality `lagrangianDualLogbTwoTerm a b χ ≤ logb 2 (1 + a / b)`. -/
theorem lagrangianDualLogbTwoTerm_le_logb {a b χ : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hχ : 0 ≤ χ) :
    lagrangianDualLogbTwoTerm a b χ ≤ Real.logb 2 (1 + a / b) := by
  rw [lagrangianDualLogbTwoTerm_eq_div_log, Real.logb]
  exact div_le_div_of_nonneg_right (lagrangianDualLogTerm_le_log ha hb hχ) log_two_pos.le

/-- Equality condition `lagrangianDualLogbTwoTerm a b χ = logb 2 (1 + a / b) ↔ χ = a / b`. -/
theorem lagrangianDualLogbTwoTerm_eq_logb_iff {a b χ : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hχ : 0 ≤ χ) :
    lagrangianDualLogbTwoTerm a b χ = Real.logb 2 (1 + a / b) ↔ χ = a / b := by
  rw [lagrangianDualLogbTwoTerm_eq_div_log, Real.logb,
    div_left_inj₀ log_two_pos.ne', lagrangianDualLogTerm_eq_log_iff ha hb hχ]

/-- Derivative of `χ ↦ lagrangianDualLogbTwoTerm a b χ` at `χ`. -/
theorem hasDerivAt_lagrangianDualLogbTwoTerm (a b : ℝ) {χ : ℝ} (hχ : 0 ≤ χ) :
    HasDerivAt (lagrangianDualLogbTwoTerm a b)
      ((1 / (1 + χ) - 1 + a / (a + b)) / Real.log 2) χ :=
  ((hasDerivAt_lagrangianDualLogTerm a b hχ).div_const (Real.log 2)).congr_of_eventuallyEq
    (Eventually.of_forall fun c ↦ lagrangianDualLogbTwoTerm_eq_div_log a b c)

/-- `deriv` evaluation for `χ ↦ lagrangianDualLogbTwoTerm a b χ`. -/
theorem deriv_lagrangianDualLogbTwoTerm (a b : ℝ) {χ : ℝ} (hχ : 0 ≤ χ) :
    deriv (lagrangianDualLogbTwoTerm a b) χ = (1 / (1 + χ) - 1 + a / (a + b)) / Real.log 2 :=
  (hasDerivAt_lagrangianDualLogbTwoTerm a b hχ).deriv

/-- Unique stationary point `χ = a / b` of `lagrangianDualLogbTwoTerm a b` on `[0, ∞)`. -/
theorem deriv_lagrangianDualLogbTwoTerm_eq_zero_iff {a b χ : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hχ : 0 ≤ χ) :
    deriv (lagrangianDualLogbTwoTerm a b) χ = 0 ↔ χ = a / b := by
  have hab : 0 < a + b := by linarith
  have h1χ : 0 < 1 + χ := by linarith
  rw [deriv_lagrangianDualLogbTwoTerm a b hχ, div_eq_zero_iff]
  simp only [log_two_pos.ne', or_false]
  refine ⟨fun h ↦ ?_, by rintro rfl; field_simp [hb.ne', hab.ne']; ring⟩
  rw [eq_div_iff hb.ne']; field_simp [h1χ.ne', hab.ne'] at h; linarith

/-- Strict concavity of `χ ↦ lagrangianDualLogbTwoTerm a b χ` on `[0, ∞)`. -/
theorem strictConcaveOn_lagrangianDualLogbTwoTerm (a b : ℝ) :
    StrictConcaveOn ℝ (Ici 0) (lagrangianDualLogbTwoTerm a b) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0)
    (((continuousOn_lagrangianDualLogTerm a b).div_const (Real.log 2)).congr
      fun c _ ↦ lagrangianDualLogbTwoTerm_eq_div_log a b c) fun x hx y hy hxy ↦ ?_
  have hx' : 0 < x := by simpa [interior_Ici] using hx
  have hy' : 0 < y := by simpa [interior_Ici] using hy
  rw [deriv_lagrangianDualLogbTwoTerm a b hx'.le, deriv_lagrangianDualLogbTwoTerm a b hy'.le]
  exact div_lt_div_of_pos_right (by
    linarith [one_div_lt_one_div_of_lt (by linarith : 0 < 1 + x) (by linarith : 1 + x < 1 + y)])
    log_two_pos

private lemma logb_shift_sub_unscaled {a b χ : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hχ : 0 ≤ χ) :
    (Real.logb 2 (1 + a / b) + unscaledLogbShiftConst) -
      lagrangianDualLogbTwoUnscaledTerm a b χ =
      ((1 + χ) * b * Real.log 2 / (a + b) - 1 -
        Real.log ((1 + χ) * b * Real.log 2 / (a + b))) / Real.log 2 := by
  have hab : 0 < a + b := by linarith
  have h1χ : 0 < 1 + χ := by linarith
  have hl2 : 0 < Real.log 2 := log_two_pos
  have hlog_v : Real.log ((1 + χ) * b * Real.log 2 / (a + b)) =
      Real.log (1 + χ) + Real.log b + Real.log (Real.log 2) - Real.log (a + b) := by
    rw [Real.log_div (mul_pos (mul_pos h1χ hb) hl2).ne' hab.ne',
      Real.log_mul (mul_pos h1χ hb).ne' hl2.ne', Real.log_mul h1χ.ne' hb.ne']
  rw [unscaledLogbShiftConst_def, lagrangianDualLogbTwoUnscaledTerm_apply,
    Real.logb, Real.logb, Real.logb, log_one_add_div ha hb, hlog_v]
  field_simp [hab.ne', hl2.ne']; ring

/-- Sharp upper bound on `lagrangianDualLogbTwoUnscaledTerm`. -/
theorem lagrangianDualLogbTwoUnscaledTerm_le {a b χ : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hχ : 0 ≤ χ) :
    lagrangianDualLogbTwoUnscaledTerm a b χ ≤
      Real.logb 2 (1 + a / b) + unscaledLogbShiftConst :=
  (le_and_eq_iff_of_sub_eq_sub_log
    (div_pos (mul_pos (mul_pos (by linarith) hb) log_two_pos) (by linarith))
    log_two_pos (logb_shift_sub_unscaled ha hb hχ)).1

/-- Equality characterization for `lagrangianDualLogbTwoUnscaledTerm_le`:
`χ = (1 + a / b) / log 2 - 1`. -/
theorem lagrangianDualLogbTwoUnscaledTerm_eq_iff {a b χ : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hχ : 0 ≤ χ) :
    lagrangianDualLogbTwoUnscaledTerm a b χ =
      Real.logb 2 (1 + a / b) + unscaledLogbShiftConst ↔
        χ = (1 + a / b) / Real.log 2 - 1 := by
  have hab : 0 < a + b := by linarith
  rw [(le_and_eq_iff_of_sub_eq_sub_log
    (div_pos (mul_pos (mul_pos (by linarith) hb) log_two_pos) hab)
    log_two_pos (logb_shift_sub_unscaled ha hb hχ)).2, div_eq_one_iff_eq hab.ne',
    show 1 + a / b = (a + b) / b by field_simp [hb.ne']; ring,
    eq_sub_iff_add_eq, eq_div_iff log_two_pos.ne', eq_div_iff hb.ne',
    show (χ + 1) * Real.log 2 * b = (1 + χ) * b * Real.log 2 by ring]

/-- Derivative of `χ ↦ lagrangianDualLogbTwoUnscaledTerm a b χ` at `χ`. -/
theorem hasDerivAt_lagrangianDualLogbTwoUnscaledTerm (a b : ℝ) {χ : ℝ} (hχ : 0 ≤ χ) :
    HasDerivAt (lagrangianDualLogbTwoUnscaledTerm a b)
      (1 / ((1 + χ) * Real.log 2) - 1 + a / (a + b)) χ :=
  ((hasDerivAt_log_linear_combo a b (Real.log 2)⁻¹ hχ).congr_of_eventuallyEq
    (Eventually.of_forall fun c ↦ by
      simp [lagrangianDualLogbTwoUnscaledTerm, Real.logb, div_eq_mul_inv])).congr_deriv
    (by rw [div_eq_inv_mul, one_div, mul_inv])

/-- `deriv` evaluation for `χ ↦ lagrangianDualLogbTwoUnscaledTerm a b χ`. -/
theorem deriv_lagrangianDualLogbTwoUnscaledTerm (a b : ℝ) {χ : ℝ} (hχ : 0 ≤ χ) :
    deriv (lagrangianDualLogbTwoUnscaledTerm a b) χ =
      1 / ((1 + χ) * Real.log 2) - 1 + a / (a + b) :=
  (hasDerivAt_lagrangianDualLogbTwoUnscaledTerm a b hχ).deriv

/-- At `χ = a / b`, the unscaled base-2 Lagrangian dual derivative equals
`(b / (a + b)) * (1 / log 2 - 1)`. -/
theorem deriv_lagrangianDualLogbTwoUnscaledTerm_div_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    deriv (lagrangianDualLogbTwoUnscaledTerm a b) (a / b) =
      (b / (a + b)) * (1 / Real.log 2 - 1) := by
  have hab : a + b ≠ 0 := by linarith
  rw [deriv_lagrangianDualLogbTwoUnscaledTerm a b (div_nonneg ha hb.le)]
  field_simp [hb.ne', hab, log_two_pos.ne']; ring

/-- At `χ = a / b`, the unscaled base-2 Lagrangian dual derivative is strictly positive. -/
theorem deriv_lagrangianDualLogbTwoUnscaledTerm_div_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    0 < deriv (lagrangianDualLogbTwoUnscaledTerm a b) (a / b) := by
  rw [deriv_lagrangianDualLogbTwoUnscaledTerm_div_eq ha hb]
  exact mul_pos (div_pos hb (by linarith)) (sub_pos.2 one_lt_one_div_log_two)

private lemma jointQuadLogTerm_sub_dual (a b χ ξ : ℝ) :
    jointQuadLogTerm a b χ ξ - lagrangianDualLogbTwoTerm a b χ =
      (quadTransformTerm ((1 + χ) * a) (a + b) ξ - (1 + χ) * a / (a + b)) / Real.log 2 := by
  simp only [jointQuadLogTerm_apply, lagrangianDualLogbTwoTerm_apply, quadTransformTerm_apply]
  ring

/-- Pointwise quadratic-transform bound
`jointQuadLogTerm a b χ ξ ≤ lagrangianDualLogbTwoTerm a b χ`. -/
theorem jointQuadLogTerm_le_lagrangianDualLogbTwoTerm {a b χ : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hχ : 0 ≤ χ) (ξ : ℝ) :
    jointQuadLogTerm a b χ ξ ≤ lagrangianDualLogbTwoTerm a b χ := by
  have hq := quadTransformTerm_le_div (a := (1 + χ) * a) (b := a + b)
    (mul_nonneg (by linarith) ha) (by linarith) ξ
  linarith [jointQuadLogTerm_sub_dual a b χ ξ, div_nonpos_of_nonpos_of_nonneg
    (by linarith : quadTransformTerm ((1 + χ) * a) (a + b) ξ - (1 + χ) * a / (a + b) ≤ 0)
    log_two_pos.le]

/-- Equality condition `jointQuadLogTerm a b χ ξ = lagrangianDualLogbTwoTerm a b χ ↔
ξ = √((1 + χ) * a) / (a + b)`. -/
theorem jointQuadLogTerm_eq_iff {a b χ : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hχ : 0 ≤ χ) (ξ : ℝ) :
    jointQuadLogTerm a b χ ξ = lagrangianDualLogbTwoTerm a b χ ↔
      ξ = Real.sqrt ((1 + χ) * a) / (a + b) := by
  rw [← quadTransformTerm_eq_div_iff (a := (1 + χ) * a) (b := a + b)
    (mul_nonneg (by linarith) ha) (by linarith) ξ, ← sub_eq_zero,
    jointQuadLogTerm_sub_dual a b χ ξ, div_eq_zero_iff]
  simp only [log_two_pos.ne', or_false, sub_eq_zero]

/-- Derivative of `ξ ↦ jointQuadLogTerm a b χ ξ` at `ξ`. -/
theorem hasDerivAt_jointQuadLogTerm_xi (a b χ ξ : ℝ) :
    HasDerivAt (jointQuadLogTerm a b χ)
      ((2 * Real.sqrt ((1 + χ) * a) - 2 * ξ * (a + b)) / Real.log 2) ξ :=
  (((hasDerivAt_const ξ (Real.logb 2 (1 + χ))).add
    (((hasDerivAt_const ξ (-χ)).add (hasDerivAt_quadTransformTerm ((1 + χ) * a) (a + b) ξ))
      |>.div_const (Real.log 2))).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ by simp [jointQuadLogTerm, quadTransformTerm]; ring)).congr_deriv
    (by ring)

/-- `deriv` evaluation for `ξ ↦ jointQuadLogTerm a b χ ξ`. -/
theorem deriv_jointQuadLogTerm_xi (a b χ ξ : ℝ) :
    deriv (jointQuadLogTerm a b χ) ξ =
      (2 * Real.sqrt ((1 + χ) * a) - 2 * ξ * (a + b)) / Real.log 2 :=
  (hasDerivAt_jointQuadLogTerm_xi a b χ ξ).deriv

/-- Unique stationary point `ξ = √((1 + χ) * a) / (a + b)` of `ξ ↦ jointQuadLogTerm a b χ ξ`
when `0 < a + b`. -/
theorem deriv_jointQuadLogTerm_xi_eq_zero_iff {a b χ ξ : ℝ} (hab : 0 < a + b) :
    deriv (jointQuadLogTerm a b χ) ξ = 0 ↔ ξ = Real.sqrt ((1 + χ) * a) / (a + b) := by
  rw [deriv_jointQuadLogTerm_xi, div_eq_zero_iff]
  simp only [log_two_pos.ne', or_false, sub_eq_zero, eq_div_iff hab.ne']
  constructor <;> intro h <;> linarith

/-- Derivative of `c ↦ jointQuadLogTerm a b c ξ` at `χ` for `0 ≤ a` and `0 ≤ χ`. -/
theorem hasDerivAt_jointQuadLogTerm_chi {a χ : ℝ} (b : ℝ) (ha : 0 ≤ a) (hχ : 0 ≤ χ) (ξ : ℝ) :
    HasDerivAt (fun c : ℝ ↦ jointQuadLogTerm a b c ξ)
      ((1 / (1 + χ) - 1 + ξ * a / Real.sqrt ((1 + χ) * a)) / Real.log 2) χ := by
  have h1χ : 1 + χ ≠ 0 := by linarith
  have hlog : HasDerivAt (fun c : ℝ ↦ Real.logb 2 (1 + c)) (1 / ((1 + χ) * Real.log 2)) χ :=
    (((((hasDerivAt_const χ (1 : ℝ)).add (hasDerivAt_id χ)).log
      (by simp only [Pi.add_apply, id_eq]; exact h1χ)).div_const (Real.log 2)).congr_deriv
      (by simp only [Pi.add_apply, id_eq, zero_add]; rw [div_div]))
  rcases ha.eq_or_lt with rfl | ha_pos
  · refine ((hlog.add (((hasDerivAt_id χ).neg.sub
      (hasDerivAt_const χ (ξ ^ 2 * (0 + b)))).div_const (Real.log 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun c ↦ by simp [jointQuadLogTerm])).congr_deriv ?_
    simp only [mul_zero, Real.sqrt_zero, zero_div, add_zero]
    field_simp [h1χ, log_two_pos.ne']; ring
  · have hprod_pos : 0 < (1 + χ) * a := mul_pos (by linarith) ha_pos
    have hinner : HasDerivAt (fun c : ℝ ↦ (1 + c) * a) a χ :=
      (((hasDerivAt_const χ (1 : ℝ)).add (hasDerivAt_id χ)).mul_const a).congr_deriv (by ring)
    have hnum := ((hasDerivAt_id χ).neg.add ((hinner.sqrt hprod_pos.ne').const_mul (2 * ξ))).sub
      (hasDerivAt_const χ (ξ ^ 2 * (a + b)))
    refine ((hlog.add (hnum.div_const (Real.log 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun c ↦ by simp [jointQuadLogTerm])).congr_deriv ?_
    have hsqrt_pos := Real.sqrt_pos.2 hprod_pos
    field_simp [hsqrt_pos.ne', h1χ, log_two_pos.ne']; ring

/-- `deriv` evaluation for `c ↦ jointQuadLogTerm a b c ξ`. -/
theorem deriv_jointQuadLogTerm_chi {a χ : ℝ} (b : ℝ) (ha : 0 ≤ a) (hχ : 0 ≤ χ) (ξ : ℝ) :
    deriv (fun c : ℝ ↦ jointQuadLogTerm a b c ξ) χ =
      (1 / (1 + χ) - 1 + ξ * a / Real.sqrt ((1 + χ) * a)) / Real.log 2 :=
  (hasDerivAt_jointQuadLogTerm_chi b ha hχ ξ).deriv

/-- Vanishing of the `χ`-derivative of `jointQuadLogTerm` at `χ = a / b` and
`ξ = √((1 + χ) * a) / (a + b)`. -/
theorem deriv_jointQuadLogTerm_chi_eq_zero {a b χ ξ : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hχ : χ = a / b) (hξ : ξ = Real.sqrt ((1 + χ) * a) / (a + b)) :
    deriv (fun c : ℝ ↦ jointQuadLogTerm a b c ξ) χ = 0 := by
  have hab : 0 < a + b := by linarith
  have hχ_nonneg : 0 ≤ χ := by rw [hχ]; exact div_nonneg ha hb.le
  rw [deriv_jointQuadLogTerm_chi b ha hχ_nonneg ξ]
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [hχ]
  · have hsqrt_pos : 0 < Real.sqrt ((1 + χ) * a) := Real.sqrt_pos.2 (mul_pos (by linarith) ha_pos)
    rw [hξ, show Real.sqrt ((1 + χ) * a) / (a + b) * a / Real.sqrt ((1 + χ) * a) =
      a / (a + b) by field_simp [hsqrt_pos.ne', hab.ne'], hχ]
    field_simp [hb.ne', hab.ne']; ring

/-- Majorization of the unscaled joint quadratic-log term by the unscaled Lagrangian dual term. -/
theorem jointQuadLogUnscaledTerm_le_lagrangianDualLogbTwoUnscaledTerm {a b χ : ℝ} (ha : 0 ≤ a)
    (hb : 0 < b) (hχ : 0 ≤ χ) (ξ : ℝ) :
    jointQuadLogUnscaledTerm a b χ ξ ≤ lagrangianDualLogbTwoUnscaledTerm a b χ := by
  have hq := quadTransformTerm_le_div (a := (1 + χ) * a) (b := a + b)
    (mul_nonneg (by linarith) ha) (by linarith) ξ
  rw [quadTransformTerm_apply] at hq
  rw [jointQuadLogUnscaledTerm_apply, lagrangianDualLogbTwoUnscaledTerm_apply]; linarith

/-- Sharp upper bound on `jointQuadLogUnscaledTerm`. -/
theorem jointQuadLogUnscaledTerm_le {a b χ : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hχ : 0 ≤ χ) (ξ : ℝ) :
    jointQuadLogUnscaledTerm a b χ ξ ≤ Real.logb 2 (1 + a / b) + unscaledLogbShiftConst :=
  (jointQuadLogUnscaledTerm_le_lagrangianDualLogbTwoUnscaledTerm ha hb hχ ξ).trans
    (lagrangianDualLogbTwoUnscaledTerm_le ha hb hχ)

/-- Equality condition for `jointQuadLogUnscaledTerm_le`. -/
theorem jointQuadLogUnscaledTerm_eq_iff {a b χ : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hχ : 0 ≤ χ)
    (ξ : ℝ) :
    jointQuadLogUnscaledTerm a b χ ξ = Real.logb 2 (1 + a / b) + unscaledLogbShiftConst ↔
      χ = (1 + a / b) / Real.log 2 - 1 ∧ ξ = Real.sqrt ((1 + χ) * a) / (a + b) := by
  have hq_iff : jointQuadLogUnscaledTerm a b χ ξ = lagrangianDualLogbTwoUnscaledTerm a b χ ↔
      ξ = Real.sqrt ((1 + χ) * a) / (a + b) := by
    have heq := quadTransformTerm_eq_div_iff (a := (1 + χ) * a) (b := a + b)
      (mul_nonneg (by linarith) ha) (by linarith) ξ
    rw [quadTransformTerm_apply] at heq
    rw [jointQuadLogUnscaledTerm_apply, lagrangianDualLogbTwoUnscaledTerm_apply, ← heq]
    constructor <;> intro h <;> linarith
  have h1 := jointQuadLogUnscaledTerm_le_lagrangianDualLogbTwoUnscaledTerm ha hb hχ ξ
  have h2 := lagrangianDualLogbTwoUnscaledTerm_le ha hb hχ
  exact ⟨fun h ↦ ⟨(lagrangianDualLogbTwoUnscaledTerm_eq_iff ha hb hχ).1 (by linarith),
    hq_iff.1 (by linarith)⟩, fun ⟨h1', h2'⟩ ↦ by
    rw [hq_iff.2 h2', (lagrangianDualLogbTwoUnscaledTerm_eq_iff ha hb hχ).2 h1']⟩

section MultiRatioObjectives

variable {ι E : Type*} {s : Finset ι} {A B : ι → E → ℝ}

private lemma lagrangianDualObj_le_and_eq_iff {x : E} {χ : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ A i x) (hb : ∀ i ∈ s, 0 < B i x) (hχ : ∀ i ∈ s, 0 ≤ χ i) :
    lagrangianDualObj s A B x χ ≤ sumLogRatioObj s A B x ∧
      (lagrangianDualObj s A B x χ = sumLogRatioObj s A B x ↔ ∀ i ∈ s, χ i = A i x / B i x) :=
  finset_sum_le_and_eq_iff s _ _ (fun i ↦ χ i = A i x / B i x)
    (fun i hi ↦ lagrangianDualLogbTwoTerm_le_logb (ha i hi) (hb i hi) (hχ i hi))
    (fun i hi ↦ lagrangianDualLogbTwoTerm_eq_logb_iff (ha i hi) (hb i hi) (hχ i hi))

/-- Finite-sum majorization `lagrangianDualObj s A B x χ ≤ sumLogRatioObj s A B x`. -/
theorem lagrangianDualObj_le_sumLogRatioObj {x : E} {χ : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ A i x) (hb : ∀ i ∈ s, 0 < B i x) (hχ : ∀ i ∈ s, 0 ≤ χ i) :
    lagrangianDualObj s A B x χ ≤ sumLogRatioObj s A B x :=
  (lagrangianDualObj_le_and_eq_iff ha hb hχ).1

/-- Finite-sum equality `lagrangianDualObj s A B x χ = sumLogRatioObj s A B x` iff
`χ i = A i x / B i x` for every `i ∈ s`. -/
theorem lagrangianDualObj_eq_sumLogRatioObj_iff {x : E} {χ : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ A i x) (hb : ∀ i ∈ s, 0 < B i x) (hχ : ∀ i ∈ s, 0 ≤ χ i) :
    lagrangianDualObj s A B x χ = sumLogRatioObj s A B x ↔ ∀ i ∈ s, χ i = A i x / B i x :=
  (lagrangianDualObj_le_and_eq_iff ha hb hχ).2

private lemma jointQuadLogObj_le_and_eq_iff {x : E} {χ : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ A i x) (hb : ∀ i ∈ s, 0 < B i x) (hχ : ∀ i ∈ s, 0 ≤ χ i) (ξ : ι → ℝ) :
    jointQuadLogObj s A B x χ ξ ≤ lagrangianDualObj s A B x χ ∧
      (jointQuadLogObj s A B x χ ξ = lagrangianDualObj s A B x χ ↔
        ∀ i ∈ s, ξ i = Real.sqrt ((1 + χ i) * A i x) / (A i x + B i x)) :=
  finset_sum_le_and_eq_iff s _ _ (fun i ↦ ξ i = Real.sqrt ((1 + χ i) * A i x) / (A i x + B i x))
    (fun i hi ↦ jointQuadLogTerm_le_lagrangianDualLogbTwoTerm (ha i hi) (hb i hi) (hχ i hi) (ξ i))
    (fun i hi ↦ jointQuadLogTerm_eq_iff (ha i hi) (hb i hi) (hχ i hi) (ξ i))

/-- Finite-sum majorization `jointQuadLogObj s A B x χ ξ ≤ lagrangianDualObj s A B x χ`. -/
theorem jointQuadLogObj_le_lagrangianDualObj {x : E} {χ : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ A i x) (hb : ∀ i ∈ s, 0 < B i x) (hχ : ∀ i ∈ s, 0 ≤ χ i) (ξ : ι → ℝ) :
    jointQuadLogObj s A B x χ ξ ≤ lagrangianDualObj s A B x χ :=
  (jointQuadLogObj_le_and_eq_iff ha hb hχ ξ).1

/-- Finite-sum equality `jointQuadLogObj s A B x χ ξ = lagrangianDualObj s A B x χ` iff
`ξ i = √((1 + χ i) * A i x) / (A i x + B i x)` for every `i ∈ s`. -/
theorem jointQuadLogObj_eq_lagrangianDualObj_iff {x : E} {χ : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ A i x) (hb : ∀ i ∈ s, 0 < B i x) (hχ : ∀ i ∈ s, 0 ≤ χ i) (ξ : ι → ℝ) :
    jointQuadLogObj s A B x χ ξ = lagrangianDualObj s A B x χ ↔
      ∀ i ∈ s, ξ i = Real.sqrt ((1 + χ i) * A i x) / (A i x + B i x) :=
  (jointQuadLogObj_le_and_eq_iff ha hb hχ ξ).2

/-- Finite-sum majorization `jointQuadLogObj s A B x χ ξ ≤ sumLogRatioObj s A B x`. -/
theorem jointQuadLogObj_le_sumLogRatioObj {x : E} {χ : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ A i x) (hb : ∀ i ∈ s, 0 < B i x) (hχ : ∀ i ∈ s, 0 ≤ χ i) (ξ : ι → ℝ) :
    jointQuadLogObj s A B x χ ξ ≤ sumLogRatioObj s A B x :=
  (jointQuadLogObj_le_lagrangianDualObj ha hb hχ ξ).trans
    (lagrangianDualObj_le_sumLogRatioObj ha hb hχ)

/-- Finite-sum equality `jointQuadLogObj s A B x χ ξ = sumLogRatioObj s A B x` iff
`χ i = A i x / B i x` and `ξ i = √((1 + χ i) * A i x) / (A i x + B i x)` for all `i ∈ s`. -/
theorem jointQuadLogObj_eq_sumLogRatioObj_iff {x : E} {χ : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ A i x) (hb : ∀ i ∈ s, 0 < B i x) (hχ : ∀ i ∈ s, 0 ≤ χ i) (ξ : ι → ℝ) :
    jointQuadLogObj s A B x χ ξ = sumLogRatioObj s A B x ↔
      (∀ i ∈ s, χ i = A i x / B i x) ∧
        (∀ i ∈ s, ξ i = Real.sqrt ((1 + χ i) * A i x) / (A i x + B i x)) := by
  have h1 := jointQuadLogObj_le_lagrangianDualObj ha hb hχ ξ
  have h2 := lagrangianDualObj_le_sumLogRatioObj ha hb hχ
  exact ⟨fun h ↦ ⟨(lagrangianDualObj_eq_sumLogRatioObj_iff ha hb hχ).1 (by linarith),
    (jointQuadLogObj_eq_lagrangianDualObj_iff ha hb hχ ξ).1 (by linarith)⟩, fun ⟨h1', h2'⟩ ↦ by
    rw [(jointQuadLogObj_eq_lagrangianDualObj_iff ha hb hχ ξ).2 h2',
      (lagrangianDualObj_eq_sumLogRatioObj_iff ha hb hχ).2 h1']⟩

private lemma sum_logb_add_shift (x : E) :
    ∑ i ∈ s, (Real.logb 2 (1 + A i x / B i x) + unscaledLogbShiftConst) =
      sumLogRatioObj s A B x + (s.card : ℝ) * unscaledLogbShiftConst := by
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, sumLogRatioObj_apply]

/-- Finite-sum upper bound on `jointQuadLogUnscaledObj`:
`jointQuadLogUnscaledObj s A B x χ ξ` is bounded above by
`sumLogRatioObj s A B x + (s.card : ℝ) * unscaledLogbShiftConst`. -/
theorem jointQuadLogUnscaledObj_le {x : E} {χ : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ A i x) (hb : ∀ i ∈ s, 0 < B i x) (hχ : ∀ i ∈ s, 0 ≤ χ i) (ξ : ι → ℝ) :
    jointQuadLogUnscaledObj s A B x χ ξ ≤
      sumLogRatioObj s A B x + (s.card : ℝ) * unscaledLogbShiftConst := by
  rw [← sum_logb_add_shift x, jointQuadLogUnscaledObj_apply]
  exact Finset.sum_le_sum fun i hi ↦
    jointQuadLogUnscaledTerm_le (ha i hi) (hb i hi) (hχ i hi) (ξ i)

/-- Finite-sum equality `jointQuadLogUnscaledObj s A B x χ ξ =
sumLogRatioObj s A B x + (s.card : ℝ) * unscaledLogbShiftConst` iff
`χ i = (1 + A i x / B i x) / log 2 - 1` and `ξ i = √((1 + χ i) * A i x) / (A i x + B i x)`. -/
theorem jointQuadLogUnscaledObj_eq_iff {x : E} {χ : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ A i x) (hb : ∀ i ∈ s, 0 < B i x) (hχ : ∀ i ∈ s, 0 ≤ χ i) (ξ : ι → ℝ) :
    jointQuadLogUnscaledObj s A B x χ ξ =
        sumLogRatioObj s A B x + (s.card : ℝ) * unscaledLogbShiftConst ↔
      (∀ i ∈ s, χ i = (1 + A i x / B i x) / Real.log 2 - 1) ∧
        (∀ i ∈ s, ξ i = Real.sqrt ((1 + χ i) * A i x) / (A i x + B i x)) := by
  rw [← sum_logb_add_shift x, jointQuadLogUnscaledObj_apply,
    (finset_sum_le_and_eq_iff s _ _ (fun i ↦ χ i = (1 + A i x / B i x) / Real.log 2 - 1 ∧
      ξ i = Real.sqrt ((1 + χ i) * A i x) / (A i x + B i x))
      (fun i hi ↦ jointQuadLogUnscaledTerm_le (ha i hi) (hb i hi) (hχ i hi) (ξ i))
      (fun i hi ↦ jointQuadLogUnscaledTerm_eq_iff (ha i hi) (hb i hi) (hχ i hi) (ξ i))).2]
  exact ⟨fun h ↦ ⟨fun i hi ↦ (h i hi).1, fun i hi ↦ (h i hi).2⟩,
    fun ⟨h1, h2⟩ i hi ↦ ⟨h1 i hi, h2 i hi⟩⟩

/-- Joint global optimality equivalence between `lagrangianDualObj` on
`X ×ˢ {χ | ∀ i ∈ s, 0 ≤ χ i}` and `sumLogRatioObj` on `X`. -/
theorem isMaxOn_lagrangianDualObj_iff {X : Set E}
    (ha : ∀ x ∈ X, ∀ i ∈ s, 0 ≤ A i x) (hb : ∀ x ∈ X, ∀ i ∈ s, 0 < B i x) (p : E × (ι → ℝ)) :
    p ∈ X ×ˢ {χ : ι → ℝ | ∀ i ∈ s, 0 ≤ χ i} ∧
      IsMaxOn (fun q : E × (ι → ℝ) ↦ lagrangianDualObj s A B q.1 q.2)
        (X ×ˢ {χ : ι → ℝ | ∀ i ∈ s, 0 ≤ χ i}) p ↔
    p.1 ∈ X ∧ IsMaxOn (sumLogRatioObj s A B) X p.1 ∧ ∀ i ∈ s, p.2 i = A i p.1 / B i p.1 :=
  isMaxOn_surrogate_prod_iff X {χ : ι → ℝ | ∀ i ∈ s, 0 ≤ χ i}
    (sumLogRatioObj s A B) (lagrangianDualObj s A B) 0
    (fun x y ↦ ∀ i ∈ s, y i = A i x / B i x) (fun x i ↦ A i x / B i x)
    (fun x hx y hy ↦ (add_zero (sumLogRatioObj s A B x)).symm ▸
      lagrangianDualObj_le_sumLogRatioObj (ha x hx) (hb x hx) hy)
    (fun x hx y hy ↦ (add_zero (sumLogRatioObj s A B x)).symm ▸
      lagrangianDualObj_eq_sumLogRatioObj_iff (ha x hx) (hb x hx) hy)
    (fun x hx i hi ↦ div_nonneg (ha x hx i hi) (hb x hx i hi).le) (fun _ _ _ _ ↦ rfl)
    (fun x hx y hP i hi ↦ by rw [hP i hi]; exact div_nonneg (ha x hx i hi) (hb x hx i hi).le) p

private lemma isMaxOn_jointQuadLog_aux {X : Set E}
    (g : E → (ι → ℝ) → (ι → ℝ) → ℝ) (c : ℝ) (f_chi : E → ι → ℝ)
    (h_le : ∀ x ∈ X, ∀ χ : ι → ℝ, (∀ i ∈ s, 0 ≤ χ i) → ∀ ξ : ι → ℝ,
      g x χ ξ ≤ sumLogRatioObj s A B x + c)
    (h_eq : ∀ x ∈ X, ∀ χ : ι → ℝ, (∀ i ∈ s, 0 ≤ χ i) → ∀ ξ : ι → ℝ,
      (g x χ ξ = sumLogRatioObj s A B x + c ↔ (∀ i ∈ s, χ i = f_chi x i) ∧
        (∀ i ∈ s, ξ i = Real.sqrt ((1 + χ i) * A i x) / (A i x + B i x))))
    (h_nonneg : ∀ x ∈ X, ∀ i ∈ s, 0 ≤ f_chi x i) (p : E × (ι → ℝ) × (ι → ℝ)) :
    p ∈ X ×ˢ {χ : ι → ℝ | ∀ i ∈ s, 0 ≤ χ i} ×ˢ univ ∧
      IsMaxOn (fun q : E × (ι → ℝ) × (ι → ℝ) ↦ g q.1 q.2.1 q.2.2)
        (X ×ˢ {χ : ι → ℝ | ∀ i ∈ s, 0 ≤ χ i} ×ˢ univ) p ↔
    p.1 ∈ X ∧ IsMaxOn (sumLogRatioObj s A B) X p.1 ∧ (∀ i ∈ s, p.2.1 i = f_chi p.1 i) ∧
      (∀ i ∈ s, p.2.2 i = Real.sqrt ((1 + p.2.1 i) * A i p.1) / (A i p.1 + B i p.1)) :=
  isMaxOn_surrogate_prod_iff X ({χ : ι → ℝ | ∀ i ∈ s, 0 ≤ χ i} ×ˢ univ)
    (sumLogRatioObj s A B) (fun x (y : (ι → ℝ) × (ι → ℝ)) ↦ g x y.1 y.2) c
    (fun x y ↦ (∀ i ∈ s, y.1 i = f_chi x i) ∧
      (∀ i ∈ s, y.2 i = Real.sqrt ((1 + y.1 i) * A i x) / (A i x + B i x)))
    (fun x ↦ (f_chi x, fun i ↦ Real.sqrt ((1 + f_chi x i) * A i x) / (A i x + B i x)))
    (fun x hx y hy ↦ h_le x hx y.1 hy.1 y.2) (fun x hx y hy ↦ h_eq x hx y.1 hy.1 y.2)
    (fun x hx ↦ ⟨h_nonneg x hx, mem_univ _⟩) (fun _ _ ↦ ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩)
    (fun x hx y hP ↦ ⟨fun i hi ↦ by rw [hP.1 i hi]; exact h_nonneg x hx i hi, mem_univ _⟩) p

/-- Joint global optimality equivalence between `jointQuadLogObj` on
`X ×ˢ {χ | ∀ i ∈ s, 0 ≤ χ i} ×ˢ univ` and `sumLogRatioObj` on `X`. -/
theorem isMaxOn_jointQuadLogObj_iff {X : Set E}
    (ha : ∀ x ∈ X, ∀ i ∈ s, 0 ≤ A i x) (hb : ∀ x ∈ X, ∀ i ∈ s, 0 < B i x)
    (p : E × (ι → ℝ) × (ι → ℝ)) :
    p ∈ X ×ˢ {χ : ι → ℝ | ∀ i ∈ s, 0 ≤ χ i} ×ˢ univ ∧
      IsMaxOn (fun q : E × (ι → ℝ) × (ι → ℝ) ↦ jointQuadLogObj s A B q.1 q.2.1 q.2.2)
        (X ×ˢ {χ : ι → ℝ | ∀ i ∈ s, 0 ≤ χ i} ×ˢ univ) p ↔
    p.1 ∈ X ∧ IsMaxOn (sumLogRatioObj s A B) X p.1 ∧ (∀ i ∈ s, p.2.1 i = A i p.1 / B i p.1) ∧
      (∀ i ∈ s, p.2.2 i = Real.sqrt ((1 + p.2.1 i) * A i p.1) / (A i p.1 + B i p.1)) :=
  isMaxOn_jointQuadLog_aux (jointQuadLogObj s A B) 0 (fun x i ↦ A i x / B i x)
    (fun x hx _ hχ ξ ↦ (add_zero (sumLogRatioObj s A B x)).symm ▸
      jointQuadLogObj_le_sumLogRatioObj (ha x hx) (hb x hx) hχ ξ)
    (fun x hx _ hχ ξ ↦ (add_zero (sumLogRatioObj s A B x)).symm ▸
      jointQuadLogObj_eq_sumLogRatioObj_iff (ha x hx) (hb x hx) hχ ξ)
    (fun x hx i hi ↦ div_nonneg (ha x hx i hi) (hb x hx i hi).le) p

/-- Joint global optimality equivalence between `jointQuadLogUnscaledObj` on
`X ×ˢ {χ | ∀ i ∈ s, 0 ≤ χ i} ×ˢ univ` and `sumLogRatioObj` on `X`. -/
theorem isMaxOn_jointQuadLogUnscaledObj_iff {X : Set E}
    (ha : ∀ x ∈ X, ∀ i ∈ s, 0 ≤ A i x) (hb : ∀ x ∈ X, ∀ i ∈ s, 0 < B i x)
    (p : E × (ι → ℝ) × (ι → ℝ)) :
    p ∈ X ×ˢ {χ : ι → ℝ | ∀ i ∈ s, 0 ≤ χ i} ×ˢ univ ∧
      IsMaxOn (fun q : E × (ι → ℝ) × (ι → ℝ) ↦ jointQuadLogUnscaledObj s A B q.1 q.2.1 q.2.2)
        (X ×ˢ {χ : ι → ℝ | ∀ i ∈ s, 0 ≤ χ i} ×ˢ univ) p ↔
    p.1 ∈ X ∧ IsMaxOn (sumLogRatioObj s A B) X p.1 ∧
      (∀ i ∈ s, p.2.1 i = (1 + A i p.1 / B i p.1) / Real.log 2 - 1) ∧
      (∀ i ∈ s, p.2.2 i = Real.sqrt ((1 + p.2.1 i) * A i p.1) / (A i p.1 + B i p.1)) :=
  isMaxOn_jointQuadLog_aux (jointQuadLogUnscaledObj s A B)
    ((s.card : ℝ) * unscaledLogbShiftConst) (fun x i ↦ (1 + A i x / B i x) / Real.log 2 - 1)
    (fun x hx _ hχ ξ ↦ jointQuadLogUnscaledObj_le (ha x hx) (hb x hx) hχ ξ)
    (fun x hx _ hχ ξ ↦ jointQuadLogUnscaledObj_eq_iff (ha x hx) (hb x hx) hχ ξ)
    (fun x hx i hi ↦ by
      linarith [one_lt_one_div_log_two.le.trans (div_le_div_of_nonneg_right
        (le_add_of_nonneg_right (div_nonneg (ha x hx i hi) (hb x hx i hi).le)) log_two_pos.le)]) p

end MultiRatioObjectives

end LagrangianDualTransform

/-! ### Section 3: Block-Coordinate Ascent & Cluster-Point Stationarity -/

section BlockAscent

/-- Block-coordinate ascent trajectory `(x, χ, ξ)` for `jointQuadLogObj s A B` over `X`. -/
def IsFPBlockAscentSeq {ι E : Type*} (s : Finset ι) (A B : ι → E → ℝ) (X : Set E)
    (x : ℕ → E) (χ ξ : ℕ → ι → ℝ) : Prop :=
  x 0 ∈ X ∧ (∀ t, ∀ i ∈ s, χ (t + 1) i = A i (x t) / B i (x t)) ∧
  (∀ t, ∀ i ∈ s, ξ (t + 1) i =
    Real.sqrt ((1 + χ (t + 1) i) * A i (x t)) / (A i (x t) + B i (x t))) ∧
  (∀ t, x (t + 1) ∈ X ∧
    IsMaxOn (fun z ↦ jointQuadLogObj s A B z (χ (t + 1)) (ξ (t + 1))) X (x (t + 1)))

/-- Defining formula for `PaperLib.Optimization.IsFPBlockAscentSeq`. -/
theorem isFPBlockAscentSeq_def {ι E : Type*} (s : Finset ι) (A B : ι → E → ℝ) (X : Set E)
    (x : ℕ → E) (χ ξ : ℕ → ι → ℝ) : IsFPBlockAscentSeq s A B X x χ ξ =
      (x 0 ∈ X ∧ (∀ t, ∀ i ∈ s, χ (t + 1) i = A i (x t) / B i (x t)) ∧
        (∀ t, ∀ i ∈ s, ξ (t + 1) i =
          Real.sqrt ((1 + χ (t + 1) i) * A i (x t)) / (A i (x t) + B i (x t))) ∧
        (∀ t, x (t + 1) ∈ X ∧ IsMaxOn
          (fun z ↦ jointQuadLogObj s A B z (χ (t + 1)) (ξ (t + 1))) X (x (t + 1)))) := by rfl

/-- Unfolding equivalence for `PaperLib.Optimization.IsFPBlockAscentSeq`. -/
@[grind =] theorem isFPBlockAscentSeq_iff {ι E : Type*} {s : Finset ι} {A B : ι → E → ℝ}
    {X : Set E} {x : ℕ → E} {χ ξ : ℕ → ι → ℝ} : IsFPBlockAscentSeq s A B X x χ ξ ↔
      x 0 ∈ X ∧ (∀ t, ∀ i ∈ s, χ (t + 1) i = A i (x t) / B i (x t)) ∧
      (∀ t, ∀ i ∈ s, ξ (t + 1) i =
        Real.sqrt ((1 + χ (t + 1) i) * A i (x t)) / (A i (x t) + B i (x t))) ∧
      (∀ t, x (t + 1) ∈ X ∧ IsMaxOn
        (fun z ↦ jointQuadLogObj s A B z (χ (t + 1)) (ξ (t + 1))) X (x (t + 1))) := by rfl

namespace IsFPBlockAscentSeq

section Monotone

variable {ι E : Type*} {s : Finset ι} {A B : ι → E → ℝ} {X : Set E} {x : ℕ → E} {χ ξ : ℕ → ι → ℝ}

/-- Every primal iterate `x t` of `IsFPBlockAscentSeq` stays in the feasible set `X`. -/
theorem mem_X (h : IsFPBlockAscentSeq s A B X x χ ξ) (t : ℕ) : x t ∈ X := by
  cases t with | zero => exact h.1 | succ n => exact (h.2.2.2 n).1

/-- Every updated dual multiplier `χ (t + 1) i` (`i ∈ s`) is nonnegative. -/
theorem chi_nonneg (h : IsFPBlockAscentSeq s A B X x χ ξ)
    (ha : ∀ z ∈ X, ∀ i ∈ s, 0 ≤ A i z) (hb : ∀ z ∈ X, ∀ i ∈ s, 0 < B i z)
    (t : ℕ) {i : ι} (hi : i ∈ s) : 0 ≤ χ (t + 1) i := by
  rw [h.2.1 t i hi]; exact div_nonneg (ha _ (h.mem_X t) i hi) (hb _ (h.mem_X t) i hi).le

/-- Exact touch identity `jointQuadLogObj s A B (x t) (χ (t + 1)) (ξ (t + 1)) =
sumLogRatioObj s A B (x t)` at step `t`. -/
theorem jointQuadLogObj_succ_self (h : IsFPBlockAscentSeq s A B X x χ ξ)
    (ha : ∀ z ∈ X, ∀ i ∈ s, 0 ≤ A i z) (hb : ∀ z ∈ X, ∀ i ∈ s, 0 < B i z) (t : ℕ) :
    jointQuadLogObj s A B (x t) (χ (t + 1)) (ξ (t + 1)) = sumLogRatioObj s A B (x t) :=
  (jointQuadLogObj_eq_sumLogRatioObj_iff (ha _ (h.mem_X t)) (hb _ (h.mem_X t))
    (fun _ hi ↦ h.chi_nonneg ha hb t hi) (ξ (t + 1))).2 ⟨h.2.1 t, h.2.2.1 t⟩

/-- Monotonicity of `sumLogRatioObj s A B (x t)` along a block-coordinate ascent trajectory. -/
theorem mono_sumLogRatioObj (h : IsFPBlockAscentSeq s A B X x χ ξ)
    (ha : ∀ z ∈ X, ∀ i ∈ s, 0 ≤ A i z) (hb : ∀ z ∈ X, ∀ i ∈ s, 0 < B i z) (t : ℕ) :
    sumLogRatioObj s A B (x t) ≤ sumLogRatioObj s A B (x (t + 1)) :=
  calc sumLogRatioObj s A B (x t)
      = jointQuadLogObj s A B (x t) (χ (t + 1)) (ξ (t + 1)) :=
        (h.jointQuadLogObj_succ_self ha hb t).symm
    _ ≤ jointQuadLogObj s A B (x (t + 1)) (χ (t + 1)) (ξ (t + 1)) := (h.2.2.2 t).2 (h.mem_X t)
    _ ≤ sumLogRatioObj s A B (x (t + 1)) := jointQuadLogObj_le_sumLogRatioObj
        (ha _ (h.mem_X (t + 1))) (hb _ (h.mem_X (t + 1)))
        (fun _ hi ↦ h.chi_nonneg ha hb t hi) (ξ (t + 1))

/-- Monotonicity of `jointQuadLogObj s A B (x t) (χ (t + 1)) (ξ (t + 1))` along a
block-coordinate ascent trajectory. -/
theorem mono_jointQuadLogObj (h : IsFPBlockAscentSeq s A B X x χ ξ)
    (ha : ∀ z ∈ X, ∀ i ∈ s, 0 ≤ A i z) (hb : ∀ z ∈ X, ∀ i ∈ s, 0 < B i z) (t : ℕ) :
    jointQuadLogObj s A B (x t) (χ (t + 1)) (ξ (t + 1)) ≤
      jointQuadLogObj s A B (x (t + 1)) (χ (t + 2)) (ξ (t + 2)) := by
  rw [h.jointQuadLogObj_succ_self ha hb t, h.jointQuadLogObj_succ_self ha hb (t + 1)]
  exact h.mono_sumLogRatioObj ha hb t

/-- Convergence of `sumLogRatioObj s A B (x t)` whenever `sumLogRatioObj s A B '' X` is bounded
above. -/
theorem tendsto_sumLogRatioObj (h : IsFPBlockAscentSeq s A B X x χ ξ)
    (ha : ∀ z ∈ X, ∀ i ∈ s, 0 ≤ A i z) (hb : ∀ z ∈ X, ∀ i ∈ s, 0 < B i z)
    (hbdd : BddAbove (sumLogRatioObj s A B '' X)) :
    ∃ L : ℝ, Tendsto (fun t ↦ sumLogRatioObj s A B (x t)) atTop (𝓝 L) :=
  ⟨_, tendsto_atTop_ciSup (monotone_nat_of_le_succ (h.mono_sumLogRatioObj ha hb))
    (let ⟨M, hM⟩ := hbdd; ⟨M, by rintro _ ⟨t, rfl⟩; exact hM ⟨x t, h.mem_X t, rfl⟩⟩)⟩

end Monotone

section Stationarity

private lemma tendsto_apply_of_continuousOn_comp {ι E : Type*} [TopologicalSpace E]
    {X : Set E} {f : ι → E → ℝ} {z : ℕ → E} {z_star : E}
    (hz_mem : ∀ m, z m ∈ X) (hz_star : z_star ∈ X) (hz_lim : Tendsto z atTop (𝓝 z_star))
    {i : ι} (hf : ContinuousOn (f i) X) :
    Tendsto (fun m ↦ f i (z m)) atTop (𝓝 (f i z_star)) :=
  (hf z_star hz_star).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_lim (Eventually.of_forall hz_mem))

private lemma tendsto_logb_one_add {u : ℕ → ℝ} {c : ℝ}
    (hu : Tendsto u atTop (𝓝 c)) (hc : 1 + c ≠ 0) :
    Tendsto (fun m ↦ Real.logb 2 (1 + u m)) atTop (𝓝 (Real.logb 2 (1 + c))) := by
  simp only [Real.logb]
  exact ((Real.continuousAt_log hc).tendsto.comp
    ((tendsto_const_nhds (x := (1 : ℝ))).add hu)).div_const (Real.log 2)

private lemma tendsto_ratio_and_sqrt_of_comp {ι E : Type*} [TopologicalSpace E]
    {s : Finset ι} {A B : ι → E → ℝ} {X : Set E} {z : ℕ → E} {z_star : E}
    (hz_mem : ∀ m, z m ∈ X) (hz_star : z_star ∈ X) (hz_lim : Tendsto z atTop (𝓝 z_star))
    (hA : ∀ i ∈ s, ContinuousOn (A i) X) (hB : ∀ i ∈ s, ContinuousOn (B i) X)
    (ha : ∀ w ∈ X, ∀ i ∈ s, 0 ≤ A i w) (hb : ∀ w ∈ X, ∀ i ∈ s, 0 < B i w)
    {χ_seq ξ_seq : ℕ → ι → ℝ} (hχ_def : ∀ m, ∀ i ∈ s, χ_seq m i = A i (z m) / B i (z m))
    (hξ_def : ∀ m, ∀ i ∈ s, ξ_seq m i =
      Real.sqrt ((1 + χ_seq m i) * A i (z m)) / (A i (z m) + B i (z m))) :
    (∀ i ∈ s, Tendsto (fun m ↦ χ_seq m i) atTop (𝓝 (A i z_star / B i z_star))) ∧
      (∀ i ∈ s, Tendsto (fun m ↦ ξ_seq m i) atTop
        (𝓝 (Real.sqrt ((1 + A i z_star / B i z_star) * A i z_star) /
          (A i z_star + B i z_star)))) := by
  have hχ : ∀ i ∈ s, Tendsto (fun m ↦ χ_seq m i) atTop (𝓝 (A i z_star / B i z_star)) := fun i hi ↦
    ((tendsto_apply_of_continuousOn_comp hz_mem hz_star hz_lim (hA i hi)).div
      (tendsto_apply_of_continuousOn_comp hz_mem hz_star hz_lim (hB i hi))
      (hb z_star hz_star i hi).ne').congr fun m ↦ (hχ_def m i hi).symm
  refine ⟨hχ, fun i hi ↦ ?_⟩
  have hA_lim := tendsto_apply_of_continuousOn_comp hz_mem hz_star hz_lim (hA i hi)
  have hB_lim := tendsto_apply_of_continuousOn_comp hz_mem hz_star hz_lim (hB i hi)
  have hab : A i z_star + B i z_star ≠ 0 := by
    linarith [ha z_star hz_star i hi, hb z_star hz_star i hi]
  exact ((Real.continuous_sqrt.continuousAt.tendsto.comp
    (((tendsto_const_nhds (x := (1 : ℝ))).add (hχ i hi)).mul hA_lim)).div
    (hA_lim.add hB_lim) hab).congr fun m ↦ (hξ_def m i hi).symm

private lemma tendsto_subseq_gap_zero {ι E : Type*} {s : Finset ι} {A B : ι → E → ℝ}
    {x : ℕ → E} {χ ξ : ℕ → ι → ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hφ_pos : ∀ m, 1 ≤ φ m)
    {i : ι} (hi : i ∈ s) {u : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hu_nonneg : ∀ j ∈ s, ∀ t,
      0 ≤ u (A j (x (t + 1))) (B j (x (t + 1))) (χ (t + 1) j) (ξ (t + 1) j))
    {S : ℕ → ℝ} (hsum_eq : ∀ t,
      ∑ j ∈ s, u (A j (x (t + 1))) (B j (x (t + 1))) (χ (t + 1) j) (ξ (t + 1) j) = S t)
    (hS_zero : Tendsto S atTop (𝓝 0)) :
    Tendsto (fun m ↦ u (A i (x (φ m))) (B i (x (φ m))) (χ (φ m) i) (ξ (φ m) i)) atTop (𝓝 0) :=
  ((tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS_zero (hu_nonneg i hi)
    (fun t ↦ by rw [← hsum_eq t]; exact Finset.single_le_sum (fun j hj ↦ hu_nonneg j hj t) hi)).comp
    ((tendsto_atTop_atTop (f := fun m ↦ φ m - 1)).2 fun b ↦
      let ⟨N, hN⟩ := tendsto_atTop_atTop.1 hφ.tendsto_atTop (b + 1)
      ⟨N, fun m hm ↦ by have := hN m hm; omega⟩)).congr
    fun m ↦ by simp [Nat.sub_add_cancel (hφ_pos m)]

private lemma tendsto_sumLogRatioObj_gaps {ι E : Type*} {s : Finset ι} {A B : ι → E → ℝ}
    {X : Set E} {x : ℕ → E} {χ ξ : ℕ → ι → ℝ} (h : IsFPBlockAscentSeq s A B X x χ ξ)
    (ha : ∀ z ∈ X, ∀ i ∈ s, 0 ≤ A i z) (hb : ∀ z ∈ X, ∀ i ∈ s, 0 < B i z)
    (hbdd : BddAbove (sumLogRatioObj s A B '' X)) :
    Tendsto (fun t ↦ sumLogRatioObj s A B (x (t + 1)) -
        lagrangianDualObj s A B (x (t + 1)) (χ (t + 1))) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ lagrangianDualObj s A B (x (t + 1)) (χ (t + 1)) -
        jointQuadLogObj s A B (x (t + 1)) (χ (t + 1)) (ξ (t + 1))) atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := h.tendsto_sumLogRatioObj ha hb hbdd
  have hL_succ := hL.comp (tendsto_add_atTop_nat 1)
  have hFJ t := (h.jointQuadLogObj_succ_self ha hb t).symm.trans_le ((h.2.2.2 t).2 (h.mem_X t))
  have hJD t := jointQuadLogObj_le_lagrangianDualObj (ha _ (h.mem_X (t + 1)))
    (hb _ (h.mem_X (t + 1))) (fun _ hi ↦ h.chi_nonneg ha hb t hi) (ξ (t + 1))
  have hDF t := lagrangianDualObj_le_sumLogRatioObj (ha _ (h.mem_X (t + 1)))
    (hb _ (h.mem_X (t + 1))) (fun _ hi ↦ h.chi_nonneg ha hb t hi)
  have hD_lim :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hL hL_succ (fun t ↦ (hFJ t).trans (hJD t)) hDF
  have hJ_lim :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hL hL_succ hFJ (fun t ↦ (hJD t).trans (hDF t))
  exact ⟨(hL_succ.sub hD_lim).trans_eq (congrArg 𝓝 (sub_self L)),
    (hD_lim.sub hJ_lim).trans_eq (congrArg 𝓝 (sub_self L))⟩

private lemma deriv_eq_zero_of_eq_ratio {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hc : c = a / b) (hd : d = Real.sqrt ((1 + c) * a) / (a + b)) :
    deriv (lagrangianDualLogbTwoTerm a b) c = 0 ∧
      deriv (fun u ↦ jointQuadLogTerm a b u d) c = 0 ∧ deriv (jointQuadLogTerm a b c) d = 0 :=
  ⟨(deriv_lagrangianDualLogbTwoTerm_eq_zero_iff ha hb (by rw [hc]; exact div_nonneg ha hb.le)).2 hc,
    deriv_jointQuadLogTerm_chi_eq_zero ha hb hc hd,
    (deriv_jointQuadLogTerm_xi_eq_zero_iff (by linarith)).2 hd⟩

variable {ι E : Type*} [TopologicalSpace E] {s : Finset ι} {A B : ι → E → ℝ} {X : Set E}
  {x : ℕ → E} {χ ξ : ℕ → ι → ℝ}

/-- Existence of a topological cluster point `x* ∈ X` of `x` on any compact set `X` without
requiring first-countability. -/
theorem exists_mapClusterPt (h : IsFPBlockAscentSeq s A B X x χ ξ) (hX : IsCompact X) :
    ∃ x_star ∈ X, MapClusterPt x_star atTop x :=
  hX (f := map x atTop) (tendsto_principal.2 (Eventually.of_forall h.mem_X))

/-- Existence of a convergent subsequence `(x (φ m), χ (φ m + 1), ξ (φ m + 1))` (with coordinatewise
convergence of `χ` and `ξ` on `s`) on any compact set `X` in a first-countable space `E`. -/
theorem exists_clusterPt [FirstCountableTopology E] (h : IsFPBlockAscentSeq s A B X x χ ξ)
    (hX : IsCompact X) (hA : ∀ i ∈ s, ContinuousOn (A i) X) (hB : ∀ i ∈ s, ContinuousOn (B i) X)
    (ha : ∀ z ∈ X, ∀ i ∈ s, 0 ≤ A i z) (hb : ∀ z ∈ X, ∀ i ∈ s, 0 < B i z) :
    ∃ x_star ∈ X, ∃ χ_star ξ_star : ι → ℝ, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (fun m ↦ x (φ m)) atTop (𝓝 x_star) ∧
      (∀ i ∈ s, Tendsto (fun m ↦ χ (φ m + 1) i) atTop (𝓝 (χ_star i))) ∧
      (∀ i ∈ s, Tendsto (fun m ↦ ξ (φ m + 1) i) atTop (𝓝 (ξ_star i))) :=
  let ⟨x_star, hx_star, φ, hφ, hx_lim⟩ := hX.tendsto_subseq h.mem_X
  let ⟨hχ_lim, hξ_lim⟩ := tendsto_ratio_and_sqrt_of_comp (fun m ↦ h.mem_X (φ m)) hx_star
    hx_lim hA hB ha hb (fun m i hi ↦ h.2.1 (φ m) i hi) (fun m i hi ↦ h.2.2.1 (φ m) i hi)
  ⟨x_star, hx_star, _, _, φ, hφ, hx_lim, hχ_lim, hξ_lim⟩

/-- Existence of a convergent unshifted subsequence `(x (φ m), χ (φ m), ξ (φ m))` with
`1 ≤ φ m` (and coordinatewise convergence of `χ` and `ξ` on `s`) on any compact set `X` in a
first-countable space `E`. -/
theorem exists_clusterPt_self [FirstCountableTopology E] (h : IsFPBlockAscentSeq s A B X x χ ξ)
    (hX : IsCompact X) (hA : ∀ i ∈ s, ContinuousOn (A i) X) (hB : ∀ i ∈ s, ContinuousOn (B i) X)
    (ha : ∀ z ∈ X, ∀ i ∈ s, 0 ≤ A i z) (hb : ∀ z ∈ X, ∀ i ∈ s, 0 < B i z) :
    ∃ x_star ∈ X, ∃ χ_star ξ_star : ι → ℝ, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ (∀ m, 1 ≤ φ m) ∧ Tendsto (fun m ↦ x (φ m)) atTop (𝓝 x_star) ∧
      (∀ i ∈ s, Tendsto (fun m ↦ χ (φ m) i) atTop (𝓝 (χ_star i))) ∧
      (∀ i ∈ s, Tendsto (fun m ↦ ξ (φ m) i) atTop (𝓝 (ξ_star i))) :=
  let ⟨⟨x_star, _⟩, ⟨hx_star, hx_prev⟩, ψ, hψ, hpair_lim⟩ :=
    (hX.prod hX).tendsto_subseq (x := fun n ↦ (x (n + 1), x n)) (fun _ ↦ ⟨h.mem_X _, h.mem_X _⟩)
  let ⟨hχ_lim, hξ_lim⟩ := tendsto_ratio_and_sqrt_of_comp (fun m ↦ h.mem_X (ψ m)) hx_prev
    (continuous_snd.continuousAt.tendsto.comp hpair_lim) hA hB ha hb
    (fun m i hi ↦ h.2.1 (ψ m) i hi) (fun m i hi ↦ h.2.2.1 (ψ m) i hi)
  ⟨x_star, hx_star, _, _, fun m ↦ ψ m + 1, fun _ _ hmn ↦ Nat.add_lt_add_right (hψ hmn) 1,
    fun _ ↦ Nat.le_add_left 1 _, continuous_fst.continuousAt.tendsto.comp hpair_lim, hχ_lim, hξ_lim⟩

/-- Fixed-point ratio characterization at any limit point `(x*, χ*, ξ*)` of a shifted
subsequence `(x (φ m), χ (φ m + 1), ξ (φ m + 1))`. -/
theorem eq_ratio_of_clusterPt (h : IsFPBlockAscentSeq s A B X x χ ξ)
    (hA : ∀ i ∈ s, ContinuousOn (A i) X) (hB : ∀ i ∈ s, ContinuousOn (B i) X)
    (ha : ∀ z ∈ X, ∀ i ∈ s, 0 ≤ A i z) (hb : ∀ z ∈ X, ∀ i ∈ s, 0 < B i z)
    {φ : ℕ → ℕ} {x_star : E} {χ_star ξ_star : ι → ℝ} (hx_star : x_star ∈ X)
    (hx_lim : Tendsto (fun m ↦ x (φ m)) atTop (𝓝 x_star))
    (hχ_lim : ∀ i ∈ s, Tendsto (fun m ↦ χ (φ m + 1) i) atTop (𝓝 (χ_star i)))
    (hξ_lim : ∀ i ∈ s, Tendsto (fun m ↦ ξ (φ m + 1) i) atTop (𝓝 (ξ_star i))) :
    (∀ i ∈ s, χ_star i = A i x_star / B i x_star) ∧
      (∀ i ∈ s, ξ_star i =
        Real.sqrt ((1 + χ_star i) * A i x_star) / (A i x_star + B i x_star)) :=
  let ⟨hχ_auto, hξ_auto⟩ := tendsto_ratio_and_sqrt_of_comp (fun m ↦ h.mem_X (φ m)) hx_star
    hx_lim hA hB ha hb (fun m i hi ↦ h.2.1 (φ m) i hi) (fun m i hi ↦ h.2.2.1 (φ m) i hi)
  ⟨fun i hi ↦ tendsto_nhds_unique (hχ_lim i hi) (hχ_auto i hi), fun i hi ↦
    tendsto_nhds_unique (hχ_lim i hi) (hχ_auto i hi) ▸
      tendsto_nhds_unique (hξ_lim i hi) (hξ_auto i hi)⟩

/-- Fixed-point ratio characterization at any limit point `(x*, χ*, ξ*)` of an unshifted
subsequence `(x (φ m), χ (φ m), ξ (φ m))` with `StrictMono φ` and `∀ m, 1 ≤ φ m`. -/
theorem eq_ratio_of_clusterPt_self (h : IsFPBlockAscentSeq s A B X x χ ξ) (hX : IsCompact X)
    (hA : ∀ i ∈ s, ContinuousOn (A i) X) (hB : ∀ i ∈ s, ContinuousOn (B i) X)
    (ha : ∀ z ∈ X, ∀ i ∈ s, 0 ≤ A i z) (hb : ∀ z ∈ X, ∀ i ∈ s, 0 < B i z)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hφ_pos : ∀ m, 1 ≤ φ m)
    {x_star : E} {χ_star ξ_star : ι → ℝ} (hx_star : x_star ∈ X)
    (hx_lim : Tendsto (fun m ↦ x (φ m)) atTop (𝓝 x_star))
    (hχ_lim : ∀ i ∈ s, Tendsto (fun m ↦ χ (φ m) i) atTop (𝓝 (χ_star i)))
    (hξ_lim : ∀ i ∈ s, Tendsto (fun m ↦ ξ (φ m) i) atTop (𝓝 (ξ_star i))) :
    (∀ i ∈ s, χ_star i = A i x_star / B i x_star) ∧
      (∀ i ∈ s, ξ_star i =
        Real.sqrt ((1 + χ_star i) * A i x_star) / (A i x_star + B i x_star)) := by
  have hcont_sum : ContinuousOn (sumLogRatioObj s A B) X := continuousOn_finsetSum s fun i hi ↦ by
    have hratio : ContinuousOn (fun z : E ↦ 1 + A i z / B i z) X :=
      continuousOn_const.add ((hA i hi).div (hB i hi) fun z hz ↦ (hb z hz i hi).ne')
    have hlog : ContinuousOn (fun z : E ↦ Real.log (1 + A i z / B i z)) X :=
      Real.continuousOn_log.comp hratio fun z hz ↦
        (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (ha z hz i hi) (hb z hz i hi).le)).ne'
    simpa only [Real.logb] using hlog.div_const (Real.log 2)
  obtain ⟨hgap1_lim, hgap2_lim⟩ :=
    tendsto_sumLogRatioObj_gaps h ha hb (hX.bddAbove_image hcont_sum)
  have hχ_nonneg : ∀ i ∈ s, 0 ≤ χ_star i := fun i hi ↦ ge_of_tendsto (hχ_lim i hi)
    (Eventually.of_forall fun m ↦ by
      rw [← Nat.sub_add_cancel (hφ_pos m)]; exact h.chi_nonneg ha hb (φ m - 1) hi)
  have hA_lim : ∀ i ∈ s, Tendsto (fun m ↦ A i (x (φ m))) atTop (𝓝 (A i x_star)) := fun i hi ↦
    tendsto_apply_of_continuousOn_comp (fun m ↦ h.mem_X (φ m)) hx_star hx_lim (hA i hi)
  have hB_lim : ∀ i ∈ s, Tendsto (fun m ↦ B i (x (φ m))) atTop (𝓝 (B i x_star)) := fun i hi ↦
    tendsto_apply_of_continuousOn_comp (fun m ↦ h.mem_X (φ m)) hx_star hx_lim (hB i hi)
  have h1χ_lim : ∀ i ∈ s, Tendsto (fun m ↦ 1 + χ (φ m) i) atTop (𝓝 (1 + χ_star i)) := fun i hi ↦
    (tendsto_const_nhds (x := (1 : ℝ))).add (hχ_lim i hi)
  have hχ_eq : ∀ i ∈ s, χ_star i = A i x_star / B i x_star := fun i hi ↦ by
    let g : ℝ → ℝ → ℝ → ℝ → ℝ := fun a b c _ ↦
      Real.logb 2 (1 + a / b) - lagrangianDualLogbTwoTerm a b c
    have hg_zero := tendsto_subseq_gap_zero (ξ := ξ) hφ hφ_pos hi (u := g)
      (fun j hj t ↦ sub_nonneg.2 (lagrangianDualLogbTwoTerm_le_logb
        (ha _ (h.mem_X (t + 1)) j hj) (hb _ (h.mem_X (t + 1)) j hj) (h.chi_nonneg ha hb t hj)))
      (fun t ↦ by simp only [sumLogRatioObj_apply, lagrangianDualObj_apply, g,
        Finset.sum_sub_distrib]) hgap1_lim
    have hlog1 := tendsto_logb_one_add
      ((hA_lim i hi).div (hB_lim i hi) (hb x_star hx_star i hi).ne')
      (add_pos_of_pos_of_nonneg zero_lt_one
        (div_nonneg (ha x_star hx_star i hi) (hb x_star hx_star i hi).le)).ne'
    have hlog2 := tendsto_logb_one_add (hχ_lim i hi) (by linarith [hχ_nonneg i hi])
    have hlin := (((hχ_lim i hi).neg.add (((h1χ_lim i hi).mul (hA_lim i hi)).div
      ((hA_lim i hi).add (hB_lim i hi))
      (by linarith [ha x_star hx_star i hi, hb x_star hx_star i hi])))) |>.div_const (Real.log 2)
    exact (lagrangianDualLogbTwoTerm_eq_logb_iff (ha x_star hx_star i hi)
      (hb x_star hx_star i hi) (hχ_nonneg i hi)).1
      (sub_eq_zero.1 (tendsto_nhds_unique (hlog1.sub (hlog2.add hlin)) hg_zero)).symm
  refine ⟨hχ_eq, fun i hi ↦ ?_⟩
  let q a b c d :=
    ((1 + c) * a / (a + b) - (2 * d * Real.sqrt ((1 + c) * a) - d ^ 2 * (a + b))) / Real.log 2
  have hq_eq a b c d : lagrangianDualLogbTwoTerm a b c - jointQuadLogTerm a b c d = q a b c d := by
    simp only [q, lagrangianDualLogbTwoTerm_apply, jointQuadLogTerm_apply]; ring
  have hq_zero := tendsto_subseq_gap_zero hφ hφ_pos hi (u := q)
    (fun j hj t ↦ by rw [← hq_eq]; exact sub_nonneg.2 (jointQuadLogTerm_le_lagrangianDualLogbTwoTerm
      (ha _ (h.mem_X (t + 1)) j hj) (hb _ (h.mem_X (t + 1)) j hj)
      (h.chi_nonneg ha hb t hj) (ξ (t + 1) j)))
    (fun t ↦ by simp only [lagrangianDualObj_apply, jointQuadLogObj_apply, ← hq_eq,
      Finset.sum_sub_distrib]) hgap2_lim
  have hq_lim := ((((h1χ_lim i hi).mul (hA_lim i hi)).div ((hA_lim i hi).add (hB_lim i hi))
    (by linarith [ha x_star hx_star i hi, hb x_star hx_star i hi])).sub
    (((tendsto_const_nhds (x := (2 : ℝ))).mul (hξ_lim i hi)).mul
      (Real.continuous_sqrt.continuousAt.tendsto.comp ((h1χ_lim i hi).mul (hA_lim i hi))) |>.sub
      (((hξ_lim i hi).pow 2).mul ((hA_lim i hi).add (hB_lim i hi))))).div_const (Real.log 2)
  exact (jointQuadLogTerm_eq_iff (ha x_star hx_star i hi) (hb x_star hx_star i hi)
    (hχ_nonneg i hi) (ξ_star i)).1
    (sub_eq_zero.1 ((hq_eq _ _ _ _).trans (tendsto_nhds_unique hq_lim hq_zero))).symm

/-- Coordinatewise stationarity at any limit point `(x*, χ*, ξ*)` of a shifted subsequence
`(x (φ m), χ (φ m + 1), ξ (φ m + 1))`. -/
theorem deriv_eq_zero_of_clusterPt (h : IsFPBlockAscentSeq s A B X x χ ξ)
    (hA : ∀ i ∈ s, ContinuousOn (A i) X) (hB : ∀ i ∈ s, ContinuousOn (B i) X)
    (ha : ∀ z ∈ X, ∀ i ∈ s, 0 ≤ A i z) (hb : ∀ z ∈ X, ∀ i ∈ s, 0 < B i z)
    {φ : ℕ → ℕ} {x_star : E} {χ_star ξ_star : ι → ℝ} (hx_star : x_star ∈ X)
    (hx_lim : Tendsto (fun m ↦ x (φ m)) atTop (𝓝 x_star))
    (hχ_lim : ∀ i ∈ s, Tendsto (fun m ↦ χ (φ m + 1) i) atTop (𝓝 (χ_star i)))
    (hξ_lim : ∀ i ∈ s, Tendsto (fun m ↦ ξ (φ m + 1) i) atTop (𝓝 (ξ_star i))) :
    ∀ i ∈ s, deriv (lagrangianDualLogbTwoTerm (A i x_star) (B i x_star)) (χ_star i) = 0 ∧
      deriv (fun c ↦ jointQuadLogTerm (A i x_star) (B i x_star) c (ξ_star i)) (χ_star i) = 0 ∧
      deriv (jointQuadLogTerm (A i x_star) (B i x_star) (χ_star i)) (ξ_star i) = 0 :=
  let ⟨hχ, hξ⟩ := h.eq_ratio_of_clusterPt hA hB ha hb hx_star hx_lim hχ_lim hξ_lim
  fun i hi ↦ deriv_eq_zero_of_eq_ratio (ha x_star hx_star i hi) (hb x_star hx_star i hi)
    (hχ i hi) (hξ i hi)

/-- Coordinatewise stationarity at any limit point `(x*, χ*, ξ*)` of an unshifted subsequence
`(x (φ m), χ (φ m), ξ (φ m))` with `StrictMono φ` and `∀ m, 1 ≤ φ m`. -/
theorem deriv_eq_zero_of_clusterPt_self (h : IsFPBlockAscentSeq s A B X x χ ξ) (hX : IsCompact X)
    (hA : ∀ i ∈ s, ContinuousOn (A i) X) (hB : ∀ i ∈ s, ContinuousOn (B i) X)
    (ha : ∀ z ∈ X, ∀ i ∈ s, 0 ≤ A i z) (hb : ∀ z ∈ X, ∀ i ∈ s, 0 < B i z)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hφ_pos : ∀ m, 1 ≤ φ m)
    {x_star : E} {χ_star ξ_star : ι → ℝ} (hx_star : x_star ∈ X)
    (hx_lim : Tendsto (fun m ↦ x (φ m)) atTop (𝓝 x_star))
    (hχ_lim : ∀ i ∈ s, Tendsto (fun m ↦ χ (φ m) i) atTop (𝓝 (χ_star i)))
    (hξ_lim : ∀ i ∈ s, Tendsto (fun m ↦ ξ (φ m) i) atTop (𝓝 (ξ_star i))) :
    ∀ i ∈ s, deriv (lagrangianDualLogbTwoTerm (A i x_star) (B i x_star)) (χ_star i) = 0 ∧
      deriv (fun c ↦ jointQuadLogTerm (A i x_star) (B i x_star) c (ξ_star i)) (χ_star i) = 0 ∧
      deriv (jointQuadLogTerm (A i x_star) (B i x_star) (χ_star i)) (ξ_star i) = 0 :=
  let ⟨hχ, hξ⟩ := h.eq_ratio_of_clusterPt_self hX hA hB ha hb hφ hφ_pos hx_star hx_lim hχ_lim hξ_lim
  fun i hi ↦ deriv_eq_zero_of_eq_ratio (ha x_star hx_star i hi) (hb x_star hx_star i hi)
    (hχ i hi) (hξ i hi)

end Stationarity

end IsFPBlockAscentSeq

end BlockAscent

/-! ### Section 4: Concrete `Fin 2` Witnesses -/

section Witnesses

private noncomputable def fin2QuadA (i : Fin 2) (x : ℝ) : ℝ := if i = 0 then 4 * x else 1 - x

private noncomputable def fin2QuadB (i : Fin 2) (x : ℝ) : ℝ := if i = 0 then x + 1 else 2

private noncomputable def fin2LogA (i : Fin 2) (x : ℝ) : ℝ := if i = 0 then 3 * x else 1 - x

private noncomputable def fin2LogB (i : Fin 2) (x : ℝ) : ℝ := if i = 0 then 1 else 1 + x

private noncomputable def fin2ChiStar (i : Fin 2) : ℝ := if i = 0 then 3 else 0

private lemma sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma logb_two_four : Real.logb 2 4 = 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one one_lt_two]; norm_num

private lemma fin2Quad_pos {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (i : Fin 2) :
    0 ≤ fin2QuadA i x ∧ 0 < fin2QuadB i x := by
  fin_cases i
  · exact ⟨by simp [fin2QuadA]; linarith [hx.1], by simp [fin2QuadB]; linarith [hx.1]⟩
  · exact ⟨by simp [fin2QuadA]; linarith [hx.2], by simp [fin2QuadB]⟩

private lemma fin2Log_pos {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (i : Fin 2) :
    0 ≤ fin2LogA i x ∧ 0 < fin2LogB i x := by
  fin_cases i
  · exact ⟨by simp [fin2LogA]; linarith [hx.1], by simp [fin2LogB]⟩
  · exact ⟨by simp [fin2LogA]; linarith [hx.2], by simp [fin2LogB]; linarith [hx.1]⟩

private lemma fin2ChiStar_eq (i : Fin 2) : fin2ChiStar i = fin2LogA i 1 / fin2LogB i 1 := by
  fin_cases i <;> simp [fin2ChiStar, fin2LogA, fin2LogB]

private lemma fin2Log_sum_one : sumLogRatioObj Finset.univ fin2LogA fin2LogB 1 = 2 := by
  simp only [sumLogRatioObj_apply, Fin.sum_univ_two, fin2LogA, fin2LogB,
    Fin.isValue, ↓reduceIte, Fin.reduceEq]; norm_num; exact logb_two_four

private lemma fin2Log_isMaxOn :
    IsMaxOn (sumLogRatioObj Finset.univ fin2LogA fin2LogB) (Icc (0 : ℝ) 1) 1 := by
  rw [isMaxOn_iff]; intro x hx
  rw [fin2Log_sum_one, sumLogRatioObj_apply, Fin.sum_univ_two]
  simp only [fin2LogA, fin2LogB, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  have hx1 : 0 < 1 + x := by linarith [hx.1]
  have ht1 : 0 < 1 + 3 * x / 1 := by linarith [hx.1]
  have ht2 : 0 < 1 + (1 - x) / (1 + x) :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (by linarith [hx.2]) hx1.le)
  rw [← Real.logb_mul ht1.ne' ht2.ne']
  refine (Real.logb_le_logb_of_le one_lt_two (mul_pos ht1 ht2) ?_).trans_eq logb_two_four
  linarith [div_nonneg (by linarith [hx.2] : 0 ≤ 2 * (1 - x)) hx1.le,
    show 4 - (1 + 3 * x / 1) * (1 + (1 - x) / (1 + x)) = 2 * (1 - x) / (1 + x) by
      field_simp [hx1.ne']; ring]

private lemma unitIcc_one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

private lemma fin2QuadA_nonneg (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (i : Fin 2)
    (_ : i ∈ Finset.univ) : 0 ≤ fin2QuadA i x := (fin2Quad_pos hx i).1

private lemma fin2QuadB_pos (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (i : Fin 2)
    (_ : i ∈ Finset.univ) : 0 < fin2QuadB i x := (fin2Quad_pos hx i).2

private lemma fin2LogA_nonneg (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (i : Fin 2)
    (_ : i ∈ Finset.univ) : 0 ≤ fin2LogA i x := (fin2Log_pos hx i).1

private lemma fin2LogB_pos (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (i : Fin 2)
    (_ : i ∈ Finset.univ) : 0 < fin2LogB i x := (fin2Log_pos hx i).2

/-- Concrete `Fin 2` quadratic-transform witness on `Icc (0 : ℝ) 1` with `A₀(x) = 4 x`,
`B₀(x) = x + 1`, `A₁(x) = 1 - x`, `B₁(x) = 2`, achieving the global maximum `2` at `x* = 1`,
`y* = (1, 0)`. -/
private theorem quadTransform_fin2_witness :
    ∃ (A B : Fin 2 → ℝ → ℝ) (x_star : ℝ) (y_star : Fin 2 → ℝ),
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ i : Fin 2, 0 ≤ A i x ∧ 0 < B i x) ∧
      x_star = 1 ∧ y_star 0 = 1 ∧ y_star 1 = 0 ∧
      multiRatioObj Finset.univ A B x_star = 2 ∧
      quadTransformObj Finset.univ A B x_star y_star = 2 ∧
      IsMaxOn (multiRatioObj Finset.univ A B) (Icc (0 : ℝ) 1) x_star ∧
      IsMaxOn (fun q : ℝ × (Fin 2 → ℝ) ↦ quadTransformObj Finset.univ A B q.1 q.2)
        (Icc (0 : ℝ) 1 ×ˢ univ) (x_star, y_star) ∧
      sSup ((fun q : ℝ × (Fin 2 → ℝ) ↦ quadTransformObj Finset.univ A B q.1 q.2) ''
        (Icc (0 : ℝ) 1 ×ˢ univ)) = 2 := by
  let y_star : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hmulti_1 : multiRatioObj Finset.univ fin2QuadA fin2QuadB 1 = 2 := by
    simp only [multiRatioObj_apply, Fin.sum_univ_two, fin2QuadA, fin2QuadB,
      Fin.isValue, ↓reduceIte, Fin.reduceEq]; norm_num
  have hy_eq : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      y_star i = Real.sqrt (fin2QuadA i 1) / fin2QuadB i 1 := fun i _ ↦ by
    fin_cases i
    · simp only [y_star, fin2QuadA, fin2QuadB, Fin.zero_eta, Fin.isValue, ↓reduceIte]
      norm_num; rw [sqrt_four]; norm_num
    · simp [y_star, fin2QuadA, fin2QuadB]
  have hmax_multi : IsMaxOn (multiRatioObj Finset.univ fin2QuadA fin2QuadB) (Icc (0 : ℝ) 1) 1 := by
    rw [isMaxOn_iff]; intro x hx
    rw [hmulti_1, multiRatioObj_apply, Fin.sum_univ_two]
    simp only [fin2QuadA, fin2QuadB, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    have hx1 : 0 < x + 1 := by linarith [hx.1]
    linarith [div_nonneg (mul_nonneg (by linarith [hx.2] : 0 ≤ 1 - x)
      (by linarith [hx.2] : 0 ≤ 3 - x)) (by linarith : 0 ≤ 2 * (x + 1)),
      show 2 - (4 * x / (x + 1) + (1 - x) / 2) = (1 - x) * (3 - x) / (2 * (x + 1)) by
        field_simp [hx1.ne']; ring]
  let hub : ∀ y ∈ multiRatioObj Finset.univ fin2QuadA fin2QuadB '' Icc (0 : ℝ) 1, y ≤ 2 :=
    by rintro _ ⟨x, hx, rfl⟩; exact hmulti_1 ▸ hmax_multi hx
  refine ⟨fin2QuadA, fin2QuadB, 1, y_star, fun x hx i ↦ fin2Quad_pos hx i, rfl,
    by simp [y_star], by simp [y_star], hmulti_1,
    by rw [(quadTransformObj_eq_multiRatioObj_iff (fin2QuadA_nonneg 1 unitIcc_one)
      (fin2QuadB_pos 1 unitIcc_one) y_star).2 hy_eq, hmulti_1], hmax_multi,
    ((isMaxOn_quadTransformObj_iff fin2QuadA_nonneg fin2QuadB_pos (1, y_star)).2
      ⟨unitIcc_one, hmax_multi, hy_eq⟩).2,
    (sSup_quadTransformObj_eq_sSup_multiRatioObj ⟨1, unitIcc_one⟩ fin2QuadA_nonneg
      fin2QuadB_pos ⟨2, hub⟩).trans (le_antisymm (csSup_le ⟨_, ⟨1, unitIcc_one, rfl⟩⟩ hub)
      (hmulti_1 ▸ le_csSup ⟨2, hub⟩ ⟨1, unitIcc_one, rfl⟩))⟩

/-- Concrete `Fin 2` sum-of-log-ratios witness on `Icc (0 : ℝ) 1` with `A₀(x) = 3 x`,
`B₀(x) = 1`, `A₁(x) = 1 - x`, `B₁(x) = 1 + x`, achieving the global maximum `2` across
`sumLogRatioObj`, `lagrangianDualObj`, and `jointQuadLogObj`. -/
private theorem lagrangianDual_fin2_witness :
    ∃ (A B : Fin 2 → ℝ → ℝ) (x_star : ℝ) (χ_star ξ_star : Fin 2 → ℝ),
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ i : Fin 2, 0 ≤ A i x ∧ 0 < B i x) ∧
      x_star = 1 ∧ χ_star 0 = 3 ∧ χ_star 1 = 0 ∧
      ξ_star 0 = Real.sqrt 3 / 2 ∧ ξ_star 1 = 0 ∧
      sumLogRatioObj Finset.univ A B x_star = 2 ∧
      lagrangianDualObj Finset.univ A B x_star χ_star = 2 ∧
      jointQuadLogObj Finset.univ A B x_star χ_star ξ_star = 2 ∧
      IsMaxOn (sumLogRatioObj Finset.univ A B) (Icc (0 : ℝ) 1) x_star ∧
      IsMaxOn (fun q : ℝ × (Fin 2 → ℝ) ↦ lagrangianDualObj Finset.univ A B q.1 q.2)
        (Icc (0 : ℝ) 1 ×ˢ {χ : Fin 2 → ℝ | ∀ i ∈ Finset.univ, 0 ≤ χ i}) (x_star, χ_star) ∧
      IsMaxOn (fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
          jointQuadLogObj Finset.univ A B q.1 q.2.1 q.2.2)
        (Icc (0 : ℝ) 1 ×ˢ {χ : Fin 2 → ℝ | ∀ i ∈ Finset.univ, 0 ≤ χ i} ×ˢ univ)
        (x_star, χ_star, ξ_star) :=
  let ξ_star : Fin 2 → ℝ := fun i ↦ if i = 0 then Real.sqrt 3 / 2 else 0
  have hξ_eq : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ξ_star i =
      Real.sqrt ((1 + fin2ChiStar i) * fin2LogA i 1) / (fin2LogA i 1 + fin2LogB i 1) := by
    intro i _; fin_cases i
    · simp only [ξ_star, fin2ChiStar, fin2LogA, fin2LogB, Fin.zero_eta, Fin.isValue, ↓reduceIte]
      rw [show (1 + 3 : ℝ) * (3 * 1) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num) 3,
        Real.sqrt_sq (by norm_num)]; ring
    · simp [ξ_star, fin2ChiStar, fin2LogA, fin2LogB]
  let hχ_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ fin2ChiStar i := fun i _ ↦
    fin2ChiStar_eq i ▸ div_nonneg (fin2Log_pos unitIcc_one i).1 (fin2Log_pos unitIcc_one i).2.le
  let hχ_eq : ∀ i ∈ (Finset.univ : Finset (Fin 2)), fin2ChiStar i = fin2LogA i 1 / fin2LogB i 1 :=
    fun i _ ↦ fin2ChiStar_eq i
  ⟨fin2LogA, fin2LogB, 1, fin2ChiStar, ξ_star, fun x hx i ↦ fin2Log_pos hx i, rfl,
    by simp [fin2ChiStar], by simp [fin2ChiStar], by simp [ξ_star], by simp [ξ_star],
    fin2Log_sum_one, by rw [(lagrangianDualObj_eq_sumLogRatioObj_iff (fin2LogA_nonneg 1 unitIcc_one)
      (fin2LogB_pos 1 unitIcc_one) hχ_nonneg).2 hχ_eq, fin2Log_sum_one],
    by rw [(jointQuadLogObj_eq_sumLogRatioObj_iff (fin2LogA_nonneg 1 unitIcc_one)
      (fin2LogB_pos 1 unitIcc_one) hχ_nonneg ξ_star).2 ⟨hχ_eq, hξ_eq⟩, fin2Log_sum_one],
    fin2Log_isMaxOn,
    ((isMaxOn_lagrangianDualObj_iff fin2LogA_nonneg fin2LogB_pos (1, fin2ChiStar)).2
      ⟨unitIcc_one, fin2Log_isMaxOn, hχ_eq⟩).2,
    ((isMaxOn_jointQuadLogObj_iff fin2LogA_nonneg fin2LogB_pos (1, fin2ChiStar, ξ_star)).2
      ⟨unitIcc_one, fin2Log_isMaxOn, hχ_eq, hξ_eq⟩).2⟩

/-- Concrete `Fin 2` witness illustrating the unscaled base-2 logarithm shift: at `x* = 1` and
`χ* = (3, 0)`, the scaled Lagrangian dual derivative vanishes on both coordinates whereas the
unscaled derivative is strictly positive on both coordinates, and the shifted pair `(χ†, ξ†)`
still pairs with `x* = 1` to globally maximize `jointQuadLogUnscaledObj`. -/
private theorem unscaledLogb_deriv_pos_witness :
    ∃ (A B : Fin 2 → ℝ → ℝ) (x_star : ℝ) (χ_star χ_shift ξ_shift : Fin 2 → ℝ),
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ i : Fin 2, 0 ≤ A i x ∧ 0 < B i x) ∧
      x_star = 1 ∧ χ_star 0 = 3 ∧ χ_star 1 = 0 ∧
      (∀ i : Fin 2, deriv (lagrangianDualLogbTwoTerm (A i x_star) (B i x_star))
        (χ_star i) = 0) ∧
      (∀ i : Fin 2, 0 < deriv (lagrangianDualLogbTwoUnscaledTerm (A i x_star) (B i x_star))
        (χ_star i)) ∧
      (∀ i : Fin 2, χ_shift i = (1 + A i x_star / B i x_star) / Real.log 2 - 1) ∧
      (∀ i : Fin 2, ξ_shift i =
        Real.sqrt ((1 + χ_shift i) * A i x_star) / (A i x_star + B i x_star)) ∧
      IsMaxOn (fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
          jointQuadLogUnscaledObj Finset.univ A B q.1 q.2.1 q.2.2)
        (Icc (0 : ℝ) 1 ×ˢ {χ : Fin 2 → ℝ | ∀ i ∈ Finset.univ, 0 ≤ χ i} ×ˢ univ)
        (x_star, χ_shift, ξ_shift) :=
  let χ_shift i := (1 + fin2LogA i 1 / fin2LogB i 1) / Real.log 2 - 1
  let ξ_shift i := Real.sqrt ((1 + χ_shift i) * fin2LogA i 1) / (fin2LogA i 1 + fin2LogB i 1)
  ⟨fin2LogA, fin2LogB, 1, fin2ChiStar, χ_shift, ξ_shift, fun x hx i ↦ fin2Log_pos hx i, rfl,
    by simp [fin2ChiStar], by simp [fin2ChiStar],
    fun i ↦ let ⟨hA, hB⟩ := fin2Log_pos unitIcc_one i; (deriv_lagrangianDualLogbTwoTerm_eq_zero_iff
      hA hB (fin2ChiStar_eq i ▸ div_nonneg hA hB.le)).2 (fin2ChiStar_eq i),
    fun i ↦ let ⟨hA, hB⟩ := fin2Log_pos unitIcc_one i;
      fin2ChiStar_eq i ▸ deriv_lagrangianDualLogbTwoUnscaledTerm_div_pos hA hB,
    fun _ ↦ rfl, fun _ ↦ rfl, ((isMaxOn_jointQuadLogUnscaledObj_iff fin2LogA_nonneg fin2LogB_pos
      (1, χ_shift, ξ_shift)).2 ⟨unitIcc_one, fin2Log_isMaxOn, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩).2⟩

end Witnesses

end PaperLib.Optimization
