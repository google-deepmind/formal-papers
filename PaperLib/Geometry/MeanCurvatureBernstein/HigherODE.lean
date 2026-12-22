/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.MeanCurvatureBernstein.HigherSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.OrderClosed

/-!
# Global Smooth ODE Extension, Barrier Trapping, and the Simons-Cone Barrier Solution

Develops reusable ordinary differential equation extension and comparison machinery together with
their instantiation to the Bombieri–De Giorgi–Giusti Simons-cone barrier ODE:

1. **First-crossing strict barrier lemmas**: `ode_strict_lower_trap` and `ode_strict_upper_trap`
   on compact intervals `[a, b]`.
2. **Iterated Picard–Lindelöf stepping and `C^∞` bootstrap**: `exists_picardLindelof_step`,
   `exists_forward_ode_of_invariant`, `ode_contDiffOn_succ`, and `ode_contDiffOn_infty` on real
   Banach spaces.
3. **Logarithmic-time radial ODE gluing and dimension-parameterized Simons-cone RHS**:
   `logTimeOdeField`, `logTimeOdeField_contDiffOn`, `logTimeOdeField_glue`, and
   `simonsBarrierRhs` (with dimension-general barrier sign theorems for `n ≥ 2` and `n ≥ 8`).
4. **Global `C^∞` Simons-cone barrier solution (`n = 8`)**: extends the local analytic series
   `PaperLib.Geometry.MeanCurvatureBernstein.barrierSeriesW` near `c = 1` to
   `PaperLib.Geometry.MeanCurvatureBernstein.barrierW` on an open interval `(0, 1 + r)` (`r > 0`)
   covering `(0, 1]`.

## Main declarations
- `PaperLib.Geometry.MeanCurvatureBernstein.ode_strict_lower_trap`,
  `PaperLib.Geometry.MeanCurvatureBernstein.ode_strict_upper_trap`.
- `PaperLib.Geometry.MeanCurvatureBernstein.exists_picardLindelof_step`,
  `PaperLib.Geometry.MeanCurvatureBernstein.exists_forward_ode_of_invariant`,
  `PaperLib.Geometry.MeanCurvatureBernstein.ode_contDiffOn_succ`,
  `PaperLib.Geometry.MeanCurvatureBernstein.ode_contDiffOn_infty`.
- `PaperLib.Geometry.MeanCurvatureBernstein.logTimeOdeField`,
  `PaperLib.Geometry.MeanCurvatureBernstein.logTimeOdeField_contDiffOn`,
  `PaperLib.Geometry.MeanCurvatureBernstein.logTimeOdeField_glue`.
- `PaperLib.Geometry.MeanCurvatureBernstein.simonsBarrierRhs`,
  `PaperLib.Geometry.MeanCurvatureBernstein.simonsBarrierRhs_eight`,
  `PaperLib.Geometry.MeanCurvatureBernstein.simonsBarrierRhs_at_endpoint_neg`,
  `PaperLib.Geometry.MeanCurvatureBernstein.simonsBarrierRhs_at_upper_pos`,
  `PaperLib.Geometry.MeanCurvatureBernstein.simonsBarrierRhs_at_neg_two_thirds_pos`,
  `PaperLib.Geometry.MeanCurvatureBernstein.simonsBarrierRhs_traps_on_Icc`.
- `PaperLib.Geometry.MeanCurvatureBernstein.barrierW`,
  `PaperLib.Geometry.MeanCurvatureBernstein.barrierW_one`,
  `PaperLib.Geometry.MeanCurvatureBernstein.barrierW_contDiffAt`,
  `PaperLib.Geometry.MeanCurvatureBernstein.barrierW_exists_contDiffOn`,
  `PaperLib.Geometry.MeanCurvatureBernstein.barrierW_ode`,
  `PaperLib.Geometry.MeanCurvatureBernstein.barrierW_mem_bounds`,
  `PaperLib.Geometry.MeanCurvatureBernstein.barrierW_lower_sharp`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ContDiff NNReal

namespace PaperLib.Geometry.MeanCurvatureBernstein

/-! ### Part 1: General First-Crossing Barriers, Forward ODE Gluing, and `C^∞` Bootstrap -/

section GeneralODE

/-- General first-crossing strict lower barrier lemma on `[a, b]`: if `h : ℝ → ℝ` is continuous
on `[a, b]`, differentiable within `[a, b]` on `(a, b]` with derivative `h'`, strictly positive
at `a`, and satisfies `0 < h' t` at every crossing `t ∈ (a, b]` with `h t = 0`, then `0 < h t`
for all `t ∈ [a, b]`. -/
theorem ode_strict_lower_trap {a b : ℝ} {h h' : ℝ → ℝ}
    (hcont : ContinuousOn h (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioc a b, HasDerivWithinAt h (h' t) (Set.Icc a b) t)
    (ha : 0 < h a)
    (hpos : ∀ t ∈ Set.Ioc a b, h t = 0 → 0 < h' t) :
    ∀ t ∈ Set.Icc a b, 0 < h t := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨t₁, ht₁, hle₁⟩
  let S : Set ℝ := {t ∈ Set.Icc a b | h t ≤ 0}
  have hS_ne : S.Nonempty := ⟨t₁, ht₁, hle₁⟩
  have hS_bdd : BddBelow S := ⟨a, fun t ht ↦ ht.1.1⟩
  have hS_closed : IsClosed S :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tstar : ℝ := sInf S
  have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have htstar_gt : a < tstar := by
    rcases eq_or_lt_of_le htstar_mem.1.1 with heq | hlt
    · exfalso; linarith [heq ▸ htstar_mem.2]
    · exact hlt
  have hlt_pos : ∀ t ∈ Set.Ico a tstar, 0 < h t := by
    intro t ht
    by_contra hle
    push Not at hle
    have hmem : t ∈ S := ⟨⟨ht.1, ht.2.le.trans htstar_mem.1.2⟩, hle⟩
    exact absurd (csInf_le hS_bdd hmem) (not_le_of_gt ht.2)
  have hne : (𝓝[Set.Ico a tstar] tstar).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ico htstar_gt.ne]; exact ⟨htstar_gt.le, le_rfl⟩)
  have htstar_zero : h tstar = 0 := by
    refine le_antisymm htstar_mem.2 ?_
    have hlim : Tendsto h (𝓝[Set.Ico a tstar] tstar) (𝓝 (h tstar)) :=
      (hcont tstar htstar_mem.1).mono_left
        (nhdsWithin_mono tstar fun t ht ↦ ⟨ht.1, ht.2.le.trans htstar_mem.1.2⟩)
    exact @ge_of_tendsto _ _ _ _ _ _ _ _ _ hne hlim
      (eventually_nhdsWithin_of_forall fun t ht ↦ (hlt_pos t ht).le)
  have hslope_le : ∀ t ∈ Set.Ico a tstar, (h t - h tstar) / (t - tstar) ≤ 0 := by
    intro t ht
    exact (div_neg_of_pos_of_neg (by linarith [hlt_pos t ht]) (by linarith [ht.2])).le
  have hd_left : HasDerivWithinAt h (h' tstar) (Set.Ico a tstar) tstar :=
    (hderiv tstar ⟨htstar_gt, htstar_mem.1.2⟩).mono
      fun t ht ↦ ⟨ht.1, ht.2.le.trans htstar_mem.1.2⟩
  have hslope_tendsto :
      Tendsto (fun t ↦ (h t - h tstar) / (t - tstar))
        (𝓝[Set.Ico a tstar] tstar) (𝓝 (h' tstar)) := by
    refine ((hasDerivWithinAt_iff_tendsto_slope.mp hd_left).mono_left
      (nhdsWithin_mono tstar fun t ht ↦ ⟨ht, ht.2.ne⟩)).congr fun t ↦ ?_
    rw [slope_def_field]
  have hderiv_nonpos : h' tstar ≤ 0 :=
    @le_of_tendsto _ _ _ _ _ _ _ _ _ hne hslope_tendsto (eventually_nhdsWithin_of_forall hslope_le)
  exact absurd (hpos tstar ⟨htstar_gt, htstar_mem.1.2⟩ htstar_zero) (not_lt_of_ge hderiv_nonpos)

/-- General first-crossing strict upper barrier lemma on `[a, b]`: if `h : ℝ → ℝ` is continuous
on `[a, b]`, differentiable within `[a, b]` on `(a, b]` with derivative `h'`, strictly negative
at `a`, and satisfies `h' t < 0` at every crossing `t ∈ (a, b]` with `h t = 0`, then `h t < 0`
for all `t ∈ [a, b]`. -/
theorem ode_strict_upper_trap {a b : ℝ} {h h' : ℝ → ℝ}
    (hcont : ContinuousOn h (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioc a b, HasDerivWithinAt h (h' t) (Set.Icc a b) t)
    (ha : h a < 0)
    (hneg : ∀ t ∈ Set.Ioc a b, h t = 0 → h' t < 0) :
    ∀ t ∈ Set.Icc a b, h t < 0 := by
  have hpos := ode_strict_lower_trap (h := fun t ↦ -h t) (h' := fun t ↦ -h' t)
    hcont.neg (fun t ht ↦ (hderiv t ht).neg) (neg_pos.mpr ha)
    (fun t ht hz ↦ neg_pos.mpr (hneg t ht (neg_eq_zero.mp hz)))
  intro t ht
  exact neg_pos.mp (hpos t ht)

/-- Single-step Picard–Lindelöf existence on `[t₀, t₀ + δ]` inside a uniform safe domain `K`. -/
theorem exists_picardLindelof_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : ℝ → E → E} {t₀ : ℝ} {z₀ : E} {K : Set E}
    {a M L : ℝ≥0} {δ : ℝ}
    (hδ : 0 < δ)
    (hstep : (M : ℝ) * δ ≤ (a : ℝ))
    (hball : Metric.closedBall z₀ (a : ℝ) ⊆ K)
    (hlip : ∀ t ∈ Set.Icc t₀ (t₀ + δ), LipschitzOnWith L (v t) K)
    (hcont : ∀ z ∈ Metric.closedBall z₀ (a : ℝ),
      ContinuousOn (fun t ↦ v t z) (Set.Icc t₀ (t₀ + δ)))
    (hbound : ∀ t ∈ Set.Icc t₀ (t₀ + δ), ∀ z ∈ K, ‖v t z‖ ≤ (M : ℝ)) :
    ∃ f : ℝ → E,
      f t₀ = z₀ ∧
      ∀ t ∈ Set.Icc t₀ (t₀ + δ),
        HasDerivWithinAt f (v t (f t)) (Set.Icc t₀ (t₀ + δ)) t := by
  have ht₀_mem : t₀ ∈ Set.Icc t₀ (t₀ + δ) := ⟨le_rfl, by linarith⟩
  have hpl : IsPicardLindelof v (⟨t₀, ht₀_mem⟩ : Set.Icc t₀ (t₀ + δ)) z₀ a 0 M L := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      exact (hlip t ht).mono hball
    · intro z hz
      exact hcont z (by simpa using hz)
    · intro t ht z hz
      exact hbound t ht z (hball hz)
    · have hmax : max (t₀ + δ - t₀) (t₀ - t₀) = δ := by simp [hδ.le]
      rw [hmax]
      simpa using hstep
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private noncomputable def forwardStepNode (t₀ δ : ℝ) (n : ℕ) : ℝ :=
  t₀ + (n : ℝ) * δ

private lemma forwardStepNode_succ (t₀ δ : ℝ) (n : ℕ) :
    forwardStepNode t₀ δ (n + 1) = forwardStepNode t₀ δ n + δ := by
  unfold forwardStepNode; push_cast; ring

private lemma forwardStepNode_ge (t₀ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    t₀ ≤ forwardStepNode t₀ δ n := by
  unfold forwardStepNode
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hδ)

private lemma forwardStepZeroHex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {v : ℝ → E → E} {t₀ : ℝ} {z₀ : E} {K : Set E}
    {S : ℝ → Set E} {a M L : ℝ≥0} {δ : ℝ}
    (hδ : 0 < δ) (hstep : (M : ℝ) * δ ≤ (a : ℝ)) (hz₀ : z₀ ∈ S t₀)
    (hball : ∀ t, t₀ ≤ t → ∀ z ∈ S t, Metric.closedBall z (a : ℝ) ⊆ K)
    (hlip : ∀ t, t₀ ≤ t → LipschitzOnWith L (v t) K)
    (hcont : ∀ z ∈ K, ContinuousOn (fun t ↦ v t z) (Set.Ici t₀))
    (hbound : ∀ t, t₀ ≤ t → ∀ z ∈ K, ‖v t z‖ ≤ (M : ℝ)) :
    ∃ f : ℝ → E, f t₀ = z₀ ∧
      ∀ t ∈ Set.Icc t₀ (t₀ + δ), HasDerivWithinAt f (v t (f t)) (Set.Icc t₀ (t₀ + δ)) t :=
  exists_picardLindelof_step (v := v) (t₀ := t₀) (z₀ := z₀) (K := K) (a := a) (M := M) (L := L)
    hδ hstep (hball t₀ le_rfl z₀ hz₀)
    (fun t ht ↦ hlip t ht.1)
    (fun z hz ↦ (hcont z (hball t₀ le_rfl z₀ hz₀ hz)).mono fun _t ht ↦ ht.1)
    (fun t ht z hz ↦ hbound t ht.1 z hz)

private lemma forwardStepSuccHex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {v : ℝ → E → E} {t₀ : ℝ} {K : Set E}
    {S : ℝ → Set E} {a M L : ℝ≥0} {δ : ℝ}
    (hδ : 0 < δ) (hstep : (M : ℝ) * δ ≤ (a : ℝ))
    (hball : ∀ t, t₀ ≤ t → ∀ z ∈ S t, Metric.closedBall z (a : ℝ) ⊆ K)
    (hlip : ∀ t, t₀ ≤ t → LipschitzOnWith L (v t) K)
    (hcont : ∀ z ∈ K, ContinuousOn (fun t ↦ v t z) (Set.Ici t₀))
    (hbound : ∀ t, t₀ ≤ t → ∀ z ∈ K, ‖v t z‖ ≤ (M : ℝ))
    {t₁ : ℝ} {z₁ : E} (ht₁ : t₀ ≤ t₁) (hz₁ : z₁ ∈ S t₁) :
    ∃ f : ℝ → E, f t₁ = z₁ ∧
      ∀ t ∈ Set.Icc t₁ (t₁ + δ), HasDerivWithinAt f (v t (f t)) (Set.Icc t₁ (t₁ + δ)) t :=
  exists_picardLindelof_step (v := v) (t₀ := t₁) (z₀ := z₁) (K := K) (a := a) (M := M) (L := L)
    hδ hstep (hball t₁ ht₁ z₁ hz₁)
    (fun t ht ↦ hlip t (ht₁.trans ht.1))
    (fun z hz ↦ (hcont z (hball t₁ ht₁ z₁ hz₁ hz)).mono fun _t ht ↦ ht₁.trans ht.1)
    (fun t ht z hz ↦ hbound t (ht₁.trans ht.1) z hz)

private noncomputable def forwardStepSol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : ℝ → E → E} {t₀ : ℝ} {z₀ : E} {K : Set E} {S : ℝ → Set E}
    {a M L : ℝ≥0} {δ : ℝ}
    (hδ : 0 < δ) (hstep : (M : ℝ) * δ ≤ (a : ℝ)) (hz₀ : z₀ ∈ S t₀)
    (hball : ∀ t, t₀ ≤ t → ∀ z ∈ S t, Metric.closedBall z (a : ℝ) ⊆ K)
    (hlip : ∀ t, t₀ ≤ t → LipschitzOnWith L (v t) K)
    (hcont : ∀ z ∈ K, ContinuousOn (fun t ↦ v t z) (Set.Ici t₀))
    (hbound : ∀ t, t₀ ≤ t → ∀ z ∈ K, ‖v t z‖ ≤ (M : ℝ))
    (htrap : ∀ t₁ z₁, t₀ ≤ t₁ → z₁ ∈ S t₁ →
      ∀ f : ℝ → E, f t₁ = z₁ →
      (∀ t ∈ Set.Icc t₁ (t₁ + δ), HasDerivWithinAt f (v t (f t)) (Set.Icc t₁ (t₁ + δ)) t) →
      ∀ t ∈ Set.Icc t₁ (t₁ + δ), f t ∈ S t) :
    (n : ℕ) →
      { f : ℝ → E //
        (∀ t ∈ Set.Icc (forwardStepNode t₀ δ n) (forwardStepNode t₀ δ (n + 1)),
          HasDerivWithinAt f (v t (f t))
            (Set.Icc (forwardStepNode t₀ δ n) (forwardStepNode t₀ δ (n + 1))) t) ∧
        (∀ t ∈ Set.Icc (forwardStepNode t₀ δ n) (forwardStepNode t₀ δ (n + 1)), f t ∈ S t) }
  | 0 =>
    let hex := forwardStepZeroHex hδ hstep hz₀ hball hlip hcont hbound
    ⟨Classical.choose hex, by
      have hspec := Classical.choose_spec hex
      have h0 : forwardStepNode t₀ δ 0 = t₀ := by simp [forwardStepNode]
      have h1 : forwardStepNode t₀ δ 1 = t₀ + δ := by simp [forwardStepNode]
      rw [h0, h1]
      exact ⟨hspec.2, htrap t₀ z₀ le_rfl hz₀ _ hspec.1 hspec.2⟩⟩
  | n + 1 =>
    let prev := forwardStepSol hδ hstep hz₀ hball hlip hcont hbound htrap n
    have hmem : forwardStepNode t₀ δ (n + 1) ∈
        Set.Icc (forwardStepNode t₀ δ n) (forwardStepNode t₀ δ (n + 1)) :=
      ⟨by rw [forwardStepNode_succ]; linarith, le_rfl⟩
    have ht_ge : t₀ ≤ forwardStepNode t₀ δ (n + 1) := forwardStepNode_ge t₀ hδ.le (n + 1)
    have hprev : prev.val (forwardStepNode t₀ δ (n + 1)) ∈ S (forwardStepNode t₀ δ (n + 1)) :=
      prev.property.2 (forwardStepNode t₀ δ (n + 1)) hmem
    let hex := forwardStepSuccHex hδ hstep hball hlip hcont hbound ht_ge hprev
    ⟨Classical.choose hex, by
      have hspec := Classical.choose_spec hex
      have hsucc : forwardStepNode t₀ δ (n + 1 + 1) = forwardStepNode t₀ δ (n + 1) + δ :=
        forwardStepNode_succ t₀ δ (n + 1)
      rw [hsucc]
      exact ⟨hspec.2, htrap _ _ ht_ge hprev _ hspec.1 hspec.2⟩⟩

private lemma forwardStepSol_zero_init {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : ℝ → E → E} {t₀ : ℝ} {z₀ : E} {K : Set E} {S : ℝ → Set E}
    {a M L : ℝ≥0} {δ : ℝ}
    (hδ : 0 < δ) (hstep : (M : ℝ) * δ ≤ (a : ℝ)) (hz₀ : z₀ ∈ S t₀)
    (hball : ∀ t, t₀ ≤ t → ∀ z ∈ S t, Metric.closedBall z (a : ℝ) ⊆ K)
    (hlip : ∀ t, t₀ ≤ t → LipschitzOnWith L (v t) K)
    (hcont : ∀ z ∈ K, ContinuousOn (fun t ↦ v t z) (Set.Ici t₀))
    (hbound : ∀ t, t₀ ≤ t → ∀ z ∈ K, ‖v t z‖ ≤ (M : ℝ))
    (htrap : ∀ t₁ z₁, t₀ ≤ t₁ → z₁ ∈ S t₁ →
      ∀ f : ℝ → E, f t₁ = z₁ →
      (∀ t ∈ Set.Icc t₁ (t₁ + δ), HasDerivWithinAt f (v t (f t)) (Set.Icc t₁ (t₁ + δ)) t) →
      ∀ t ∈ Set.Icc t₁ (t₁ + δ), f t ∈ S t) :
    (forwardStepSol hδ hstep hz₀ hball hlip hcont hbound htrap 0).val t₀ = z₀ :=
  (Classical.choose_spec (forwardStepZeroHex hδ hstep hz₀ hball hlip hcont hbound)).1

private lemma forwardStepSol_succ_init {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : ℝ → E → E} {t₀ : ℝ} {z₀ : E} {K : Set E} {S : ℝ → Set E}
    {a M L : ℝ≥0} {δ : ℝ}
    (hδ : 0 < δ) (hstep : (M : ℝ) * δ ≤ (a : ℝ)) (hz₀ : z₀ ∈ S t₀)
    (hball : ∀ t, t₀ ≤ t → ∀ z ∈ S t, Metric.closedBall z (a : ℝ) ⊆ K)
    (hlip : ∀ t, t₀ ≤ t → LipschitzOnWith L (v t) K)
    (hcont : ∀ z ∈ K, ContinuousOn (fun t ↦ v t z) (Set.Ici t₀))
    (hbound : ∀ t, t₀ ≤ t → ∀ z ∈ K, ‖v t z‖ ≤ (M : ℝ))
    (htrap : ∀ t₁ z₁, t₀ ≤ t₁ → z₁ ∈ S t₁ →
      ∀ f : ℝ → E, f t₁ = z₁ →
      (∀ t ∈ Set.Icc t₁ (t₁ + δ), HasDerivWithinAt f (v t (f t)) (Set.Icc t₁ (t₁ + δ)) t) →
      ∀ t ∈ Set.Icc t₁ (t₁ + δ), f t ∈ S t)
    (n : ℕ) :
    (forwardStepSol hδ hstep hz₀ hball hlip hcont hbound htrap (n + 1)).val
        (forwardStepNode t₀ δ (n + 1)) =
      (forwardStepSol hδ hstep hz₀ hball hlip hcont hbound htrap n).val
        (forwardStepNode t₀ δ (n + 1)) := by
  let prev := forwardStepSol hδ hstep hz₀ hball hlip hcont hbound htrap n
  have hmem : forwardStepNode t₀ δ (n + 1) ∈
      Set.Icc (forwardStepNode t₀ δ n) (forwardStepNode t₀ δ (n + 1)) :=
    ⟨by rw [forwardStepNode_succ]; linarith, le_rfl⟩
  have ht_ge : t₀ ≤ forwardStepNode t₀ δ (n + 1) := forwardStepNode_ge t₀ hδ.le (n + 1)
  have hprev : prev.val (forwardStepNode t₀ δ (n + 1)) ∈ S (forwardStepNode t₀ δ (n + 1)) :=
    prev.property.2 (forwardStepNode t₀ δ (n + 1)) hmem
  exact (Classical.choose_spec
    (forwardStepSuccHex hδ hstep hball hlip hcont hbound ht_ge hprev)).1

private lemma forwardStepNode_floor_mem {t₀ δ t : ℝ} (hδ : 0 < δ) (ht : t₀ ≤ t) :
    let n := ⌊(t - t₀) / δ⌋₊
    forwardStepNode t₀ δ n ≤ t ∧ t < forwardStepNode t₀ δ (n + 1) := by
  intro n
  have hn_le : (n : ℝ) ≤ (t - t₀) / δ :=
    Nat.floor_le (div_nonneg (sub_nonneg.mpr ht) hδ.le)
  have hn_lt : (t - t₀) / δ < (n + 1 : ℕ) := by
    simpa [Nat.cast_add] using Nat.lt_floor_add_one ((t - t₀) / δ)
  unfold forwardStepNode
  exact ⟨by linarith [(le_div_iff₀ hδ).mp hn_le], by linarith [(div_lt_iff₀ hδ).mp hn_lt]⟩

/-- Global forward ODE existence on `[t₀, ∞)` for a vector field `v : ℝ → E → E` on a real
Banach space `E`, obtained by iterated Picard–Lindelöf stepping of uniform step `δ > 0` inside a
safe domain `K` and a forward-invariant family `S : ℝ → Set E`. -/
theorem exists_forward_ode_of_invariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : ℝ → E → E} {t₀ : ℝ} {z₀ : E} {K : Set E} {S : ℝ → Set E}
    {a M L : ℝ≥0} {δ : ℝ}
    (hδ : 0 < δ)
    (hstep : (M : ℝ) * δ ≤ (a : ℝ))
    (hz₀ : z₀ ∈ S t₀)
    (hball : ∀ t, t₀ ≤ t → ∀ z ∈ S t, Metric.closedBall z (a : ℝ) ⊆ K)
    (hlip : ∀ t, t₀ ≤ t → LipschitzOnWith L (v t) K)
    (hcont : ∀ z ∈ K, ContinuousOn (fun t ↦ v t z) (Set.Ici t₀))
    (hbound : ∀ t, t₀ ≤ t → ∀ z ∈ K, ‖v t z‖ ≤ (M : ℝ))
    (htrap : ∀ t₁ z₁, t₀ ≤ t₁ → z₁ ∈ S t₁ →
      ∀ f : ℝ → E, f t₁ = z₁ →
      (∀ t ∈ Set.Icc t₁ (t₁ + δ), HasDerivWithinAt f (v t (f t)) (Set.Icc t₁ (t₁ + δ)) t) →
      ∀ t ∈ Set.Icc t₁ (t₁ + δ), f t ∈ S t) :
    ∃ z : ℝ → E,
      z t₀ = z₀ ∧
      (∀ t, t₀ ≤ t → z t ∈ S t) ∧
      (∀ t, t₀ ≤ t → HasDerivWithinAt z (v t (z t)) (Set.Ici t) t) ∧
      (∀ t, t₀ < t → HasDerivAt z (v t (z t)) t) := by
  let sol := forwardStepSol hδ hstep hz₀ hball hlip hcont hbound htrap
  let z : ℝ → E := fun t ↦ if t < t₀ then z₀ else (sol ⌊(t - t₀) / δ⌋₊).val t
  have hz_eq : ∀ {n : ℕ} {t : ℝ},
      t ∈ Set.Icc (forwardStepNode t₀ δ n) (forwardStepNode t₀ δ (n + 1)) →
      z t = (sol n).val t := by
    intro n t ht
    have ht0 : ¬ t < t₀ := not_lt_of_ge ((forwardStepNode_ge t₀ hδ.le n).trans ht.1)
    dsimp only [z]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht0]
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · have hdiv : (forwardStepNode t₀ δ (n + 1) - t₀) / δ = (n + 1 : ℕ) := by
        unfold forwardStepNode; field_simp [hδ.ne']; ring
      rw [hdiv, Nat.floor_natCast]
      exact forwardStepSol_succ_init hδ hstep hz₀ hball hlip hcont hbound htrap n
    · have hfloor : ⌊(t - t₀) / δ⌋₊ = n := by
        refine (Nat.floor_eq_iff (div_nonneg (by linarith [not_lt.mp ht0]) hδ.le)).mpr ?_
        constructor
        · rw [le_div_iff₀ hδ]; unfold forwardStepNode at ht; linarith [ht.1]
        · rw [div_lt_iff₀ hδ]; unfold forwardStepNode at hlt; push_cast at hlt; linarith
      rw [hfloor]
  have hz_init : z t₀ = z₀ := by
    have hmem : t₀ ∈ Set.Icc (forwardStepNode t₀ δ 0) (forwardStepNode t₀ δ 1) := by
      unfold forwardStepNode; simp [hδ.le]
    rw [hz_eq hmem]
    exact forwardStepSol_zero_init hδ hstep hz₀ hball hlip hcont hbound htrap
  have hz_in : ∀ t, t₀ ≤ t → z t ∈ S t := by
    intro t ht
    let n := ⌊(t - t₀) / δ⌋₊
    have ⟨hlo, hhi⟩ := forwardStepNode_floor_mem hδ ht
    have hmem : t ∈ Set.Icc (forwardStepNode t₀ δ n) (forwardStepNode t₀ δ (n + 1)) :=
      ⟨hlo, hhi.le⟩
    rw [hz_eq hmem]
    exact (sol n).property.2 t hmem
  have hz_right : ∀ t, t₀ ≤ t → HasDerivWithinAt z (v t (z t)) (Set.Ici t) t := by
    intro t ht
    let n := ⌊(t - t₀) / δ⌋₊
    have ⟨hlo, hlt_right⟩ := forwardStepNode_floor_mem hδ ht
    have hmem : t ∈ Set.Icc (forwardStepNode t₀ δ n) (forwardStepNode t₀ δ (n + 1)) :=
      ⟨hlo, hlt_right.le⟩
    have hd : HasDerivWithinAt z (v t (z t))
        (Set.Icc (forwardStepNode t₀ δ n) (forwardStepNode t₀ δ (n + 1))) t := by
      rw [hz_eq hmem]
      exact ((sol n).property.1 t hmem).congr (fun s hs ↦ hz_eq hs) (hz_eq hmem)
    have hd_sub : HasDerivWithinAt z (v t (z t))
        (Set.Icc t (forwardStepNode t₀ δ (n + 1))) t :=
      hd.mono fun s (hs : s ∈ Set.Icc t (forwardStepNode t₀ δ (n + 1))) ↦
        ⟨hmem.1.trans hs.1, hs.2⟩
    exact hd_sub.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hlt_right)
  have hz_deriv : ∀ t, t₀ < t → HasDerivAt z (v t (z t)) t := by
    intro t ht
    have hd_right := hz_right t ht.le
    let n := ⌊(t - t₀) / δ⌋₊
    have ⟨hlo, hhi⟩ := forwardStepNode_floor_mem hδ ht.le
    have hmem : t ∈ Set.Icc (forwardStepNode t₀ δ n) (forwardStepNode t₀ δ (n + 1)) := ⟨hlo, hhi.le⟩
    have hd_left : HasDerivWithinAt z (v t (z t)) (Set.Iic t) t := by
      rcases eq_or_lt_of_le hmem.1 with heq | hgt
      · cases hn_eq : n with
        | zero =>
          rw [hn_eq, forwardStepNode] at heq; simp at heq; linarith
        | succ m =>
          rw [hn_eq] at heq
          have hlt_left : forwardStepNode t₀ δ m < t := by
            rw [← heq, forwardStepNode_succ]; linarith
          have hmem' : t ∈ Set.Icc (forwardStepNode t₀ δ m) (forwardStepNode t₀ δ (m + 1)) :=
            ⟨hlt_left.le, heq.symm.le⟩
          have hd : HasDerivWithinAt z (v t (z t))
              (Set.Icc (forwardStepNode t₀ δ m) (forwardStepNode t₀ δ (m + 1))) t := by
            rw [hz_eq hmem']
            exact ((sol m).property.1 t hmem').congr (fun s hs ↦ hz_eq hs) (hz_eq hmem')
          have hd_sub : HasDerivWithinAt z (v t (z t)) (Set.Icc (forwardStepNode t₀ δ m) t) t :=
            hd.mono fun s (hs : s ∈ Set.Icc (forwardStepNode t₀ δ m) t) ↦
              ⟨hs.1, hs.2.trans hmem'.2⟩
          exact hd_sub.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hlt_left)
      · have hd : HasDerivWithinAt z (v t (z t))
            (Set.Icc (forwardStepNode t₀ δ n) (forwardStepNode t₀ δ (n + 1))) t := by
          rw [hz_eq hmem]
          exact ((sol n).property.1 t hmem).congr (fun s hs ↦ hz_eq hs) (hz_eq hmem)
        have hd_sub : HasDerivWithinAt z (v t (z t)) (Set.Icc (forwardStepNode t₀ δ n) t) t :=
          hd.mono fun s (hs : s ∈ Set.Icc (forwardStepNode t₀ δ n) t) ↦ ⟨hs.1, hs.2.trans hmem.2⟩
        exact hd_sub.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hgt)
    simpa [Set.Iic_union_Ici, hasDerivWithinAt_univ] using hd_left.union hd_right
  exact ⟨z, hz_init, hz_in, hz_right, hz_deriv⟩

/-- Finite-order regularity bootstrap for ODE solutions on an open set `I ⊆ ℝ`: if `z' = v(t, z)`
on `I` and `(t, x) ↦ v t x` is `C^k` on a domain `U` containing `{(t, z t) | t ∈ I}`, then `z` is
`C^{k+1}` on `I`. -/
theorem ode_contDiffOn_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E → E} {z : ℝ → E} {I : Set ℝ} {U : Set (ℝ × E)} {k : ℕ}
    (hI : IsOpen I)
    (hU : ContDiffOn ℝ k (Function.uncurry v) U)
    (hmem : ∀ t ∈ I, (t, z t) ∈ U)
    (hderiv : ∀ t ∈ I, HasDerivAt z (v t (z t)) t) :
    ContDiffOn ℝ (k + 1 : ℕ) z I := by
  have hz_le : ∀ j ≤ k, ContDiffOn ℝ j z I := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Nat.cast_zero, contDiffOn_zero]
      exact fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
    | succ m ih =>
      intro hm
      have hzm : ContDiffOn ℝ m z I := ih (Nat.le_of_succ_le hm)
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen hI]
      refine ⟨fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      have hUm : ContDiffOn ℝ m (Function.uncurry v) U :=
        hU.of_le (Nat.cast_le.mpr (Nat.le_of_succ_le hm))
      have hcomp : ContDiffOn ℝ m (fun t ↦ Function.uncurry v (t, z t)) I :=
        hUm.comp (contDiffOn_id.prodMk hzm) hmem
      exact hcomp.congr fun t ht ↦ (hderiv t ht).deriv
  have hzk : ContDiffOn ℝ k z I := hz_le k le_rfl
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen hI]
  refine ⟨fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  have hcomp : ContDiffOn ℝ k (fun t ↦ Function.uncurry v (t, z t)) I :=
    hU.comp (contDiffOn_id.prodMk hzk) hmem
  exact hcomp.congr fun t ht ↦ (hderiv t ht).deriv

/-- Smooth (`C^∞`) bootstrap for ODE solutions on an open set `I ⊆ ℝ`: if `z' = v(t, z)` on `I`
and `(t, x) ↦ v t x` is `C^∞` on a domain `U` containing `{(t, z t) | t ∈ I}`, then `z` is
`C^∞` on `I`. -/
theorem ode_contDiffOn_infty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E → E} {z : ℝ → E} {I : Set ℝ} {U : Set (ℝ × E)}
    (hI : IsOpen I)
    (hU : ContDiffOn ℝ ∞ (Function.uncurry v) U)
    (hmem : ∀ t ∈ I, (t, z t) ∈ U)
    (hderiv : ∀ t ∈ I, HasDerivAt z (v t (z t)) t) :
    ContDiffOn ℝ ∞ z I := by
  rw [contDiffOn_infty]
  intro k
  cases k with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  | succ m =>
    exact ode_contDiffOn_succ hI (hU.of_le (by simp)) hmem hderiv

end GeneralODE

/-! ### Part 2: Logarithmic-Time Radial ODE Transformation and Gluing -/

section LogTimeODE

/-- Logarithmic-time transformed vector field
`v_F(t, z) = -F(e^{-t}, z) / (2 (1 - e^{-2t}))` associated to the singular radial ODE
`2 c (1 - c²) w'(c) = F(c, w(c))` via `c = e^{-t}`. -/
def logTimeOdeField (F : ℝ → ℝ → ℝ) (t z : ℝ) : ℝ :=
  -F (Real.exp (-t)) z / (2 * (1 - Real.exp (-2 * t)))

/-- Definitional formula for `logTimeOdeField`. -/
@[simp] theorem logTimeOdeField_apply (F : ℝ → ℝ → ℝ) (t z : ℝ) :
    logTimeOdeField F t z = -F (Real.exp (-t)) z / (2 * (1 - Real.exp (-2 * t))) := by
  unfold logTimeOdeField; rfl

private lemma one_sub_exp_neg_two_pos {t : ℝ} (ht : 0 < t) :
    0 < 1 - Real.exp (-2 * t) := by
  have : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

/-- Smoothness of `logTimeOdeField F` on `(0, ∞) × ℝ` whenever `F` is `C^∞` on `(0, ∞) × ℝ`. -/
theorem logTimeOdeField_contDiffOn {F : ℝ → ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞ (Function.uncurry (logTimeOdeField F)) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  have hnum : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ ↦ -F (Real.exp (-p.1)) p.2) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ Real.exp (-p.1)) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
      (Real.contDiff_exp.comp contDiff_fst.neg).contDiffOn
    have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ p.2) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
      contDiff_snd.contDiffOn
    exact (hF.comp (h1.prodMk h2) fun p _ ↦ ⟨Real.exp_pos _, trivial⟩).neg
  have hden : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ ↦ 2 * (1 - Real.exp (-2 * p.1))) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    contDiffOn_const.mul (contDiffOn_const.sub
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).contDiffOn)
  exact hnum.div hden fun p hp ↦ by
    have : 0 < 1 - Real.exp (-2 * p.1) := one_sub_exp_neg_two_pos hp.1
    linarith

/-- Uniqueness gluing on `[c₂, c₀]` and global `C^∞` extension on `(0, 1 + r)` for the radial ODE
`2 c (1 - c²) w'(c) = F(c, w(c))`, combining a local smooth solution `wLoc` on `ball 1 r` with a
logarithmic-time solution `z` of `logTimeOdeField F` on `[-log c₀, ∞)`. -/
theorem logTimeOdeField_glue {F : ℝ → ℝ → ℝ} {wLoc z : ℝ → ℝ}
    {r c₂ c₁ c₀ : ℝ} {K : Set ℝ} {L : ℝ≥0}
    (hc₂_pos : 0 < c₂) (hc₂_lt : c₂ < c₁) (hc₁_lt : c₁ < c₀) (hc₀_lt : c₀ < 1)
    (h1c₂ : 1 - c₂ < r)
    (hwLoc_cont : ContDiffOn ℝ ∞ wLoc (Metric.ball (1 : ℝ) r))
    (hwLoc_ode : ∀ {c : ℝ}, |1 - c| ≤ 1 - c₂ →
      2 * c * (1 - c ^ 2) * deriv wLoc c = F c (wLoc c))
    (hwLoc_in : ∀ {c : ℝ}, c ∈ Set.Icc c₂ c₀ → wLoc c ∈ K)
    (hz_init : z (-Real.log c₀) = wLoc c₀)
    (hz_cont : ContDiffOn ℝ ∞ z (Set.Ioi (-Real.log c₀)))
    (hz_deriv_Ici : ∀ {t : ℝ}, -Real.log c₀ ≤ t →
      HasDerivWithinAt z (logTimeOdeField F t (z t)) (Set.Ici t) t)
    (hz_deriv : ∀ {t : ℝ}, -Real.log c₀ < t →
      HasDerivAt z (logTimeOdeField F t (z t)) t)
    (hz_in : ∀ {t : ℝ}, -Real.log c₀ ≤ t → z t ∈ K)
    (hlip : ∀ {t : ℝ}, -Real.log c₀ ≤ t → LipschitzOnWith L (logTimeOdeField F t) K) :
    let w : ℝ → ℝ := fun c ↦ if c < c₁ then z (-Real.log c) else wLoc c
    (∀ {c : ℝ}, c < c₀ → w c = z (-Real.log c)) ∧
    (∀ {c : ℝ}, c₂ < c → w c = wLoc c) ∧
    ContDiffOn ℝ ∞ w (Set.Ioo (0 : ℝ) (1 + r)) ∧
    (∀ {c : ℝ}, c ∈ Set.Ioc (0 : ℝ) 1 → 2 * c * (1 - c ^ 2) * deriv w c = F c (w c)) := by
  intro w
  let t₀ : ℝ := -Real.log c₀
  let t₂ : ℝ := -Real.log c₂
  have hc₀_pos : 0 < c₀ := hc₂_pos.trans (hc₂_lt.trans hc₁_lt)
  have ht₀_pos : 0 < t₀ := by
    dsimp only [t₀]; linarith [Real.log_neg hc₀_pos hc₀_lt]
  have ht₀_le : t₀ ≤ t₂ := by
    dsimp only [t₀, t₂]
    linarith [Real.log_le_log hc₂_pos (hc₂_lt.trans hc₁_lt).le]
  have hoverlap : ∀ {c : ℝ}, c ∈ Set.Icc c₂ c₀ → z (-Real.log c) = wLoc c := by
    intro c hc
    let g : ℝ → ℝ := fun t ↦ wLoc (Real.exp (-t))
    have hg_mem_rad : ∀ t ∈ Set.Icc t₀ t₂, |1 - Real.exp (-t)| ≤ 1 - c₂ := by
      intro t ht
      have hexp_ge : c₂ ≤ Real.exp (-t) := by
        calc c₂ = Real.exp (-t₂) := by dsimp only [t₂]; rw [neg_neg, Real.exp_log hc₂_pos]
          _ ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith [ht.2])
      have hexp_le : Real.exp (-t) ≤ c₀ := by
        calc Real.exp (-t) ≤ Real.exp (-t₀) := Real.exp_le_exp.mpr (by linarith [ht.1])
          _ = c₀ := by dsimp only [t₀]; rw [neg_neg, Real.exp_log hc₀_pos]
      rw [abs_of_nonneg (by linarith [hc₀_lt])]
      linarith
    have hg_deriv : ∀ t ∈ Set.Icc t₀ t₂,
        HasDerivAt g (logTimeOdeField F t (g t)) t := by
      intro t ht
      have hrad := hg_mem_rad t ht
      have hball : Real.exp (-t) ∈ Metric.ball (1 : ℝ) r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]
        exact hrad.trans_lt h1c₂
      have hW_d : HasDerivAt wLoc (deriv wLoc (Real.exp (-t))) (Real.exp (-t)) :=
        ((hwLoc_cont.contDiffAt (Metric.isOpen_ball.mem_nhds hball)).differentiableAt
          (by simp)).hasDerivAt
      have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      have hcomp : HasDerivAt g (deriv wLoc (Real.exp (-t)) * -Real.exp (-t)) t :=
        hW_d.comp t hexp_d
      have hode := hwLoc_ode hrad
      have ht_pos : 0 < t := lt_of_lt_of_le ht₀_pos ht.1
      have hden : 2 * (1 - Real.exp (-2 * t)) ≠ 0 := by
        linarith [one_sub_exp_neg_two_pos ht_pos]
      have hexp2 : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
        rw [sq, ← Real.exp_add]; ring_nf
      have heq : deriv wLoc (Real.exp (-t)) * -Real.exp (-t) =
          logTimeOdeField F t (g t) := by
        rw [logTimeOdeField, eq_div_iff hden]
        dsimp only [g]
        rw [← hexp2]
        linear_combination -hode
      rwa [heq] at hcomp
    have hg_in : ∀ t ∈ Set.Ico t₀ t₂, g t ∈ K := by
      intro t ht
      have hexp_ge : c₂ ≤ Real.exp (-t) := by
        calc c₂ = Real.exp (-t₂) := by dsimp only [t₂]; rw [neg_neg, Real.exp_log hc₂_pos]
          _ ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith [ht.2.le])
      have hexp_le : Real.exp (-t) ≤ c₀ := by
        calc Real.exp (-t) ≤ Real.exp (-t₀) := Real.exp_le_exp.mpr (by linarith [ht.1])
          _ = c₀ := by dsimp only [t₀]; rw [neg_neg, Real.exp_log hc₀_pos]
      exact hwLoc_in ⟨hexp_ge, hexp_le⟩
    have hz_cont_Icc : ContinuousOn z (Set.Icc t₀ t₂) := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · exact (hz_deriv_Ici le_rfl).continuousWithinAt.mono fun s hs ↦ hs.1
      · exact (hz_deriv hgt).continuousAt.continuousWithinAt
    have hinit : z t₀ = g t₀ := by
      rw [hz_init]
      dsimp only [g, t₀]; rw [neg_neg, Real.exp_log hc₀_pos]
    have heq_on := ODE_solution_unique_of_mem_Icc_right
      (v := logTimeOdeField F) (s := fun _ ↦ K)
      (fun t ht ↦ hlip ht.1)
      hz_cont_Icc (fun t ht ↦ hz_deriv_Ici ht.1) (fun t ht ↦ hz_in ht.1)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) hg_in hinit
    have hc_pos : 0 < c := lt_of_lt_of_le hc₂_pos hc.1
    have ht_mem : -Real.log c ∈ Set.Icc t₀ t₂ := by
      dsimp only [t₀, t₂]
      exact ⟨by linarith [Real.log_le_log hc_pos hc.2],
        by linarith [Real.log_le_log hc₂_pos hc.1]⟩
    have hres := heq_on ht_mem
    dsimp only [g] at hres
    rwa [neg_neg, Real.exp_log hc_pos] at hres
  have hw_z : ∀ {c : ℝ}, c < c₀ → w c = z (-Real.log c) := by
    intro c hc
    dsimp only [w]
    split_ifs with h
    · rfl
    · push Not at h
      exact (hoverlap ⟨hc₂_lt.le.trans h, hc.le⟩).symm
  have hw_loc : ∀ {c : ℝ}, c₂ < c → w c = wLoc c := by
    intro c hc
    dsimp only [w]
    split_ifs with h
    · exact hoverlap ⟨hc.le, h.le.trans hc₁_lt.le⟩
    · rfl
  have hw_cont : ContDiffOn ℝ ∞ w (Set.Ioo (0 : ℝ) (1 + r)) := by
    intro c hc
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hlt : c < c₀
    · have hopen : Set.Ioo (0 : ℝ) c₀ ∈ 𝓝 c := isOpen_Ioo.mem_nhds ⟨hc.1, hlt⟩
      have hlog : ContDiffAt ℝ ∞ (fun s : ℝ ↦ -Real.log s) c :=
        (Real.contDiffAt_log.mpr hc.1.ne').neg
      have hmem : -Real.log c ∈ Set.Ioi t₀ := by
        dsimp only [t₀]; exact neg_lt_neg (Real.log_lt_log hc.1 hlt)
      have hz_at : ContDiffAt ℝ ∞ z (-Real.log c) :=
        hz_cont.contDiffAt (isOpen_Ioi.mem_nhds hmem)
      exact (hz_at.comp c hlog).congr_of_eventuallyEq
        (Filter.eventually_of_mem hopen fun s hs ↦ by
          simpa only [Function.comp_apply] using hw_z hs.2)
    · push Not at hlt
      have hgt : c₂ < c := lt_of_lt_of_le (hc₂_lt.trans hc₁_lt) hlt
      have hopen : Set.Ioi c₂ ∈ 𝓝 c := isOpen_Ioi.mem_nhds hgt
      have hball : c ∈ Metric.ball (1 : ℝ) r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [h1c₂], by linarith [hc.2]⟩
      have hS : ContDiffAt ℝ ∞ wLoc c :=
        hwLoc_cont.contDiffAt (Metric.isOpen_ball.mem_nhds hball)
      exact hS.congr_of_eventuallyEq
        (Filter.eventually_of_mem hopen fun s hs ↦ hw_loc hs)
  have hw_ode : ∀ {c : ℝ}, c ∈ Set.Ioc (0 : ℝ) 1 →
      2 * c * (1 - c ^ 2) * deriv w c = F c (w c) := by
    intro c hc
    by_cases hlt : c < c₀
    · have hopen : Set.Ioo (0 : ℝ) c₀ ∈ 𝓝 c := isOpen_Ioo.mem_nhds ⟨hc.1, hlt⟩
      have heq : w =ᶠ[𝓝 c] fun s ↦ z (-Real.log s) :=
        Filter.eventually_of_mem hopen fun s hs ↦ hw_z hs.2
      have ht : t₀ < -Real.log c := by
        dsimp only [t₀]; exact neg_lt_neg (Real.log_lt_log hc.1 hlt)
      have hlog : HasDerivAt (fun s : ℝ ↦ -Real.log s) (-c⁻¹) c :=
        (Real.hasDerivAt_log hc.1.ne').neg
      have hcomp : HasDerivAt (fun s : ℝ ↦ z (-Real.log s))
          (logTimeOdeField F (-Real.log c) (z (-Real.log c)) * -c⁻¹) c :=
        HasDerivAt.comp c (hz_deriv ht) hlog
      rw [heq.deriv_eq, hcomp.deriv, hw_z hlt, logTimeOdeField]
      have hexp1 : Real.exp (- -Real.log c) = c := by rw [neg_neg, Real.exp_log hc.1]
      have hexp2 : Real.exp (-2 * -Real.log c) = c ^ 2 := by
        rw [show -2 * -Real.log c = Real.log c + Real.log c by ring,
          Real.exp_add, Real.exp_log hc.1, sq]
      rw [hexp1, hexp2]
      have h1c2 : 1 - c ^ 2 ≠ 0 := by
        have : c < 1 := hlt.trans hc₀_lt
        nlinarith [hc.1]
      field_simp [hc.1.ne', h1c2]
    · push Not at hlt
      have hgt : c₂ < c := lt_of_lt_of_le (hc₂_lt.trans hc₁_lt) hlt
      have hopen : Set.Ioi c₂ ∈ 𝓝 c := isOpen_Ioi.mem_nhds hgt
      have heq : w =ᶠ[𝓝 c] wLoc :=
        Filter.eventually_of_mem hopen fun s hs ↦ hw_loc hs
      have hrad : |1 - c| ≤ 1 - c₂ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hc.2)]
        linarith [hc₂_lt, hc₁_lt]
      rw [heq.deriv_eq, hw_loc hgt]
      exact hwLoc_ode hrad
  exact ⟨hw_z, hw_loc, hw_cont, hw_ode⟩

end LogTimeODE

/-! ### Part 3: Dimension-Parameterized Simons-Cone Barrier ODE -/

section SimonsBarrierODE

/-- Dimension-parameterized right-hand side
`F_n(c, w) = ((n - 1) + n w) - (1 - c²)((n - 1) + (n - 2) w)(1 - w²)`
of the Bombieri–De Giorgi–Giusti Simons-cone barrier ODE `2 c (1 - c²) w'(c) = F_n(c, w)`. -/
def simonsBarrierRhs (n c w : ℝ) : ℝ :=
  ((n - 1) + n * w) - (1 - c ^ 2) * ((n - 1) + (n - 2) * w) * (1 - w ^ 2)

/-- Definitional formula for `simonsBarrierRhs`. -/
@[simp] theorem simonsBarrierRhs_apply (n c w : ℝ) :
    simonsBarrierRhs n c w =
      ((n - 1) + n * w) - (1 - c ^ 2) * ((n - 1) + (n - 2) * w) * (1 - w ^ 2) := by
  unfold simonsBarrierRhs; rfl

/-- Polynomial factorization of `simonsBarrierRhs` around `c = 1` and `c = 0`. -/
theorem simonsBarrierRhs_eq_factor (n c w : ℝ) :
    simonsBarrierRhs n c w =
      c ^ 2 * ((n - 1) + n * w) + (1 - c ^ 2) * w * ((n - 2) * w ^ 2 + (n - 1) * w + 2) := by
  rw [simonsBarrierRhs_apply]; ring

/-- At dimension `n = 8`, `simonsBarrierRhs 8` coincides with `barrierOdeRhs`. -/
theorem simonsBarrierRhs_eight (c w : ℝ) :
    simonsBarrierRhs 8 c w = barrierOdeRhs c w := by
  rw [simonsBarrierRhs_apply, barrierOdeRhs_apply]; norm_num

/-- Smoothness of `simonsBarrierRhs n` on `ℝ × ℝ` for every dimension parameter `n : ℝ`. -/
theorem simonsBarrierRhs_contDiff (n : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (simonsBarrierRhs n)) := by
  have hfun : Function.uncurry (simonsBarrierRhs n) = fun p : ℝ × ℝ ↦
      ((n - 1) + n * p.2) - (1 - p.1 ^ 2) * ((n - 1) + (n - 2) * p.2) * (1 - p.2 ^ 2) := by
    ext p; rfl
  rw [hfun]
  exact ((contDiff_const.add (contDiff_const.mul contDiff_snd)).sub
    (((contDiff_const.sub (contDiff_fst.pow 2)).mul
      (contDiff_const.add (contDiff_const.mul contDiff_snd))).mul
      (contDiff_const.sub (contDiff_snd.pow 2))))

/-- For every `n ≥ 2` and `c ∈ [0, 1)`, the Simons-cone barrier RHS is strictly negative at the
regular-singular endpoint value `w = -(n - 1) / n` (forcing forward logarithmic-time trajectories
above `-(n - 1) / n`). -/
theorem simonsBarrierRhs_at_endpoint_neg {n c : ℝ} (hn : 2 ≤ n) (hc0 : 0 ≤ c) (hc1 : c < 1) :
    simonsBarrierRhs n c (-((n - 1) / n)) < 0 := by
  have hn_pos : 0 < n := by linarith
  rw [simonsBarrierRhs_eq_factor]
  have hlin : (n - 1) + n * (-((n - 1) / n)) = 0 := by
    field_simp [hn_pos.ne']; ring
  have hpoly : (n - 2) * (-((n - 1) / n)) ^ 2 + (n - 1) * (-((n - 1) / n)) + 2 =
      (2 * (2 * n - 1)) / n ^ 2 := by
    field_simp [hn_pos.ne']; ring
  rw [hlin, hpoly, mul_zero, zero_add]
  have h1c2 : 0 < 1 - c ^ 2 := by nlinarith
  have hw_neg : -((n - 1) / n) < 0 := neg_lt_zero.mpr (div_pos (by linarith) hn_pos)
  have hpoly_pos : 0 < (2 * (2 * n - 1)) / n ^ 2 := div_pos (by linarith) (sq_pos_of_pos hn_pos)
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1c2 hw_neg) hpoly_pos

/-- For any `n > 0` and `c ∈ (0, 1]`, any negative level `w ∈ (-(n - 1)/n, 0)` where
`(n - 2) w² + (n - 1) w + 2 ≤ 0` gives `0 < simonsBarrierRhs n c w` (an upper barrier for
forward logarithmic-time trajectories). -/
theorem simonsBarrierRhs_at_upper_pos {n c w : ℝ} (hn : 0 < n) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hw_neg : w < 0) (hw_lo : -((n - 1) / n) < w)
    (hw_poly : (n - 2) * w ^ 2 + (n - 1) * w + 2 ≤ 0) :
    0 < simonsBarrierRhs n c w := by
  rw [simonsBarrierRhs_eq_factor]
  have h1 : 0 < c ^ 2 * ((n - 1) + n * w) := by
    have hlin : 0 < (n - 1) + n * w := by
      have := (mul_lt_mul_iff_right₀ hn).mpr hw_lo
      have hmul : n * (-((n - 1) / n)) = -(n - 1) := by field_simp [hn.ne']
      linarith
    exact mul_pos (sq_pos_of_pos hc0) hlin
  have h2 : 0 ≤ (1 - c ^ 2) * w * ((n - 2) * w ^ 2 + (n - 1) * w + 2) := by
    have h1c2 : 0 ≤ 1 - c ^ 2 := by nlinarith
    have hprod : 0 ≤ w * ((n - 2) * w ^ 2 + (n - 1) * w + 2) :=
      mul_nonneg_of_nonpos_of_nonpos hw_neg.le hw_poly
    rw [mul_assoc]
    exact mul_nonneg h1c2 hprod
  linarith

/-- For every dimension `n ≥ 8` and `c ∈ (0, 1]`, `0 < simonsBarrierRhs n c (-2 / 3)`. -/
theorem simonsBarrierRhs_at_neg_two_thirds_pos {n c : ℝ} (hn : 8 ≤ n)
    (hc0 : 0 < c) (hc1 : c ≤ 1) :
    0 < simonsBarrierRhs n c (-(2 / 3 : ℝ)) := by
  refine simonsBarrierRhs_at_upper_pos (by linarith) hc0 hc1 (by norm_num) ?_ ?_
  · rw [neg_lt_neg_iff, lt_div_iff₀ (by linarith : (0 : ℝ) < n)]
    linarith
  · have hpoly : (n - 2) * (-(2 / 3 : ℝ)) ^ 2 + (n - 1) * (-(2 / 3 : ℝ)) + 2 =
        (16 - 2 * n) / 9 := by ring
    rw [hpoly]
    linarith

/-- Dimension-general invariant-band trapping for `logTimeOdeField (simonsBarrierRhs n)` on
`[a, b]`: for every `n ≥ 8` and `a > 0`, any solution entering `(-(n - 1) / n, -2 / 3)` at `a`
remains strictly inside `(-(n - 1) / n, -2 / 3)` throughout `[a, b]`. -/
theorem simonsBarrierRhs_traps_on_Icc {n a b : ℝ} (hn : 8 ≤ n) (ha : 0 < a) {f : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt f (logTimeOdeField (simonsBarrierRhs n) t (f t)) (Set.Icc a b) t)
    (hlo : -((n - 1) / n) < f a) (hhi : f a < -(2 / 3 : ℝ)) :
    ∀ t ∈ Set.Icc a b, -((n - 1) / n) < f t ∧ f t < -(2 / 3 : ℝ) := by
  have hcont : ContinuousOn f (Set.Icc a b) := fun t ht ↦ (hderiv t ht).continuousWithinAt
  have h1 : ∀ t ∈ Set.Icc a b, 0 < f t + (n - 1) / n := by
    refine ode_strict_lower_trap (hcont.add continuousOn_const)
      (fun t ht ↦ (hderiv t ⟨ht.1.le, ht.2⟩).add_const ((n - 1) / n))
      (by linarith) fun t ht hzero ↦ ?_
    have hft : f t = -((n - 1) / n) := by linarith
    rw [hft, logTimeOdeField_apply]
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1.le
    have hden : 0 < 2 * (1 - Real.exp (-2 * t)) := by linarith [one_sub_exp_neg_two_pos ht_pos]
    have hnum : 0 < -simonsBarrierRhs n (Real.exp (-t)) (-((n - 1) / n)) :=
      neg_pos.mpr (simonsBarrierRhs_at_endpoint_neg (by linarith) (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith)))
    exact div_pos hnum hden
  have h2 : ∀ t ∈ Set.Icc a b, 0 < -(2 / 3 : ℝ) - f t := by
    refine ode_strict_lower_trap (continuousOn_const.sub hcont)
      (fun t ht ↦ (hasDerivWithinAt_const t (Set.Icc a b) (-(2 / 3 : ℝ))).sub
        (hderiv t ⟨ht.1.le, ht.2⟩))
      (by linarith) fun t ht hzero ↦ ?_
    have hft : f t = -(2 / 3 : ℝ) := by linarith
    rw [zero_sub, hft, logTimeOdeField_apply]
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1.le
    have hden : 0 < 2 * (1 - Real.exp (-2 * t)) := by linarith [one_sub_exp_neg_two_pos ht_pos]
    have hnum : 0 < simonsBarrierRhs n (Real.exp (-t)) (-(2 / 3 : ℝ)) :=
      simonsBarrierRhs_at_neg_two_thirds_pos hn (Real.exp_pos _)
        (Real.exp_le_one_iff.mpr (by linarith))
    linarith [div_neg_of_neg_of_pos (neg_neg_of_pos hnum) hden]
  intro t ht
  exact ⟨by linarith [h1 t ht], by linarith [h2 t ht]⟩

end SimonsBarrierODE

/-! ### Part 4: Global Smooth Solution of the `n = 8` Simons-Cone Barrier ODE -/

section EightDimBarrierW

private noncomputable def odeField (t z : ℝ) : ℝ :=
  logTimeOdeField barrierOdeRhs t z

private noncomputable def glueRadius : ℝ := barrierSeriesW_bounds.choose

private lemma glueRadius_pos : 0 < glueRadius :=
  barrierSeriesW_bounds.choose_spec.1

private lemma glueRadius_lt : glueRadius < 1 / 10000 :=
  barrierSeriesW_bounds.choose_spec.2.1

private lemma glueRadius_bounds {c : ℝ} (hc0 : 1 - glueRadius ≤ c) (hc1 : c ≤ 1) :
    -(7 / 8 : ℝ) ≤ barrierSeriesW c ∧
      barrierSeriesW c ≤ -(7 / 8 : ℝ) + (1 / 10 : ℝ) * (1 - c) ∧
      (c < 1 → -(7 / 8 : ℝ) < barrierSeriesW c) :=
  barrierSeriesW_bounds.choose_spec.2.2 hc0 hc1

private noncomputable def glueC0 : ℝ := 1 - glueRadius / 4

private noncomputable def glueC1 : ℝ := 1 - glueRadius / 2

private noncomputable def glueC2 : ℝ := 1 - 3 * glueRadius / 4

private noncomputable def glueT0 : ℝ := -Real.log glueC0

private lemma glueC_bounds :
    0 < glueC2 ∧ glueC2 < glueC1 ∧ glueC1 < glueC0 ∧ glueC0 < 1 ∧
      1 - glueC2 < glueRadius := by
  unfold glueC0 glueC1 glueC2
  have h1 := glueRadius_pos
  have h2 := glueRadius_lt
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma glueT0_pos : 0 < glueT0 := by
  unfold glueT0
  have hlt := glueC_bounds.2.2.2.1
  have hpos : 0 < glueC0 := by linarith [glueC_bounds.1, glueC_bounds.2.1, glueC_bounds.2.2.1]
  linarith [Real.log_neg hpos hlt]

private lemma exp_neg_two_mul_le_of_ge {t : ℝ} (ht : glueT0 ≤ t) :
    Real.exp (-2 * t) ≤ glueC0 ^ 2 := by
  have h2 : Real.exp (-2 * t) ≤ Real.exp (-2 * glueT0) := Real.exp_le_exp.mpr (by linarith)
  have hpos : 0 < glueC0 := by linarith [glueC_bounds.1, glueC_bounds.2.1, glueC_bounds.2.2.1]
  have h3 : Real.exp (-2 * glueT0) = glueC0 ^ 2 := by
    rw [glueT0, show -2 * -Real.log glueC0 = Real.log glueC0 + Real.log glueC0 by ring,
      Real.exp_add, Real.exp_log hpos, sq]
  rwa [h3] at h2

private lemma odeField_denom_ge {t : ℝ} (ht : glueT0 ≤ t) :
    2 * (1 - glueC0 ^ 2) ≤ 2 * (1 - Real.exp (-2 * t)) := by
  linarith [exp_neg_two_mul_le_of_ge ht]

private lemma one_sub_glueC0_sq_pos : 0 < 1 - glueC0 ^ 2 := by
  have h1 := glueC_bounds.2.2.2.1
  have h0 : 0 < glueC0 := by linarith [glueC_bounds.1, glueC_bounds.2.1, glueC_bounds.2.2.1]
  nlinarith

private lemma odeField_norm_le {t z : ℝ} (ht : glueT0 ≤ t) (hz : z ∈ Set.Icc (-1 : ℝ) 0) :
    ‖odeField t z‖ ≤ 20 / (2 * (1 - glueC0 ^ 2)) := by
  have hden_ge := odeField_denom_ge ht
  have hden0 : 0 < 2 * (1 - glueC0 ^ 2) := by linarith [one_sub_glueC0_sq_pos]
  have hden_pos : 0 < 2 * (1 - Real.exp (-2 * t)) := lt_of_lt_of_le hden0 hden_ge
  have he_pos : 0 < Real.exp (-t) := Real.exp_pos _
  have he_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [glueT0_pos])
  have hc2 : 0 ≤ 1 - Real.exp (-t) ^ 2 ∧ 1 - Real.exp (-t) ^ 2 ≤ 1 := by
    constructor <;> nlinarith
  have hz1 : -1 ≤ z ∧ z ≤ 0 := hz
  have hF_abs : |barrierOdeRhs (Real.exp (-t)) z| ≤ 20 := by
    rw [barrierOdeRhs_apply]
    have h1 : |7 + 8 * z| ≤ 7 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |7 + 6 * z| ≤ 7 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h3 : |1 - z ^ 2| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have h23 : |7 + 6 * z| * |1 - z ^ 2| ≤ 7 := by nlinarith [abs_nonneg (7 + 6 * z)]
    have h4 : |(1 - Real.exp (-t) ^ 2) * (7 + 6 * z) * (1 - z ^ 2)| ≤ 7 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hc2.1, mul_assoc]
      nlinarith [mul_nonneg (abs_nonneg (7 + 6 * z)) (abs_nonneg (1 - z ^ 2))]
    have htri := abs_sub (7 + 8 * z) ((1 - Real.exp (-t) ^ 2) * (7 + 6 * z) * (1 - z ^ 2))
    linarith
  rw [odeField, logTimeOdeField_apply, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hden_pos]
  calc |barrierOdeRhs (Real.exp (-t)) z| / (2 * (1 - Real.exp (-2 * t)))
      ≤ 20 / (2 * (1 - Real.exp (-2 * t))) := div_le_div_of_nonneg_right hF_abs hden_pos.le
    _ ≤ 20 / (2 * (1 - glueC0 ^ 2)) := div_le_div_of_nonneg_left (by norm_num) hden0 hden_ge

private lemma odeField_lipschitzOn {t : ℝ} (ht : glueT0 ≤ t) :
    LipschitzOnWith ⟨40 / (2 * (1 - glueC0 ^ 2)),
      by have := one_sub_glueC0_sq_pos; positivity⟩ (odeField t) (Set.Icc (-1 : ℝ) 0) := by
  refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
  have hden_ge := odeField_denom_ge ht
  have hden0 : 0 < 2 * (1 - glueC0 ^ 2) := by linarith [one_sub_glueC0_sq_pos]
  have hden_pos : 0 < 2 * (1 - Real.exp (-2 * t)) := lt_of_lt_of_le hden0 hden_ge
  have he_pos : 0 < Real.exp (-t) := Real.exp_pos _
  have he_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [glueT0_pos])
  have hc2 : 0 ≤ 1 - Real.exp (-t) ^ 2 ∧ 1 - Real.exp (-t) ^ 2 ≤ 1 := by
    constructor <;> nlinarith
  rw [Real.dist_eq, Real.dist_eq, odeField, odeField, logTimeOdeField_apply,
    logTimeOdeField_apply, ← sub_div, abs_div, abs_of_pos hden_pos]
  have hdiff : -barrierOdeRhs (Real.exp (-t)) z₁ - -barrierOdeRhs (Real.exp (-t)) z₂ =
      (z₁ - z₂) * (-8 + (1 - Real.exp (-t) ^ 2) *
        (6 - 7 * (z₁ + z₂) - 6 * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2))) := by
    rw [barrierOdeRhs_apply, barrierOdeRhs_apply]; ring
  rw [hdiff, abs_mul]
  have hz1 : -1 ≤ z₁ ∧ z₁ ≤ 0 := hz₁
  have hz2 : -1 ≤ z₂ ∧ z₂ ≤ 0 := hz₂
  have hfac : |-8 + (1 - Real.exp (-t) ^ 2) *
      (6 - 7 * (z₁ + z₂) - 6 * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2))| ≤ 40 := by
    have hpoly : |6 - 7 * (z₁ + z₂) - 6 * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2)| ≤ 32 := by
      refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith
    have hmul : |(1 - Real.exp (-t) ^ 2) *
        (6 - 7 * (z₁ + z₂) - 6 * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2))| ≤ 32 := by
      rw [abs_mul, abs_of_nonneg hc2.1]
      nlinarith [abs_nonneg (6 - 7 * (z₁ + z₂) - 6 * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2))]
    have htri := abs_add_le (-8 : ℝ) ((1 - Real.exp (-t) ^ 2) *
        (6 - 7 * (z₁ + z₂) - 6 * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2)))
    have h8 : |(-8 : ℝ)| = 8 := by norm_num
    linarith
  have h1 : |z₁ - z₂| * |-8 + (1 - Real.exp (-t) ^ 2) *
      (6 - 7 * (z₁ + z₂) - 6 * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2))| ≤ 40 * |z₁ - z₂| := by
    nlinarith [abs_nonneg (z₁ - z₂)]
  calc |z₁ - z₂| * |-8 + (1 - Real.exp (-t) ^ 2) *
        (6 - 7 * (z₁ + z₂) - 6 * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2))| /
        (2 * (1 - Real.exp (-2 * t)))
      ≤ (40 * |z₁ - z₂|) / (2 * (1 - Real.exp (-2 * t))) :=
        div_le_div_of_nonneg_right h1 hden_pos.le
    _ ≤ (40 * |z₁ - z₂|) / (2 * (1 - glueC0 ^ 2)) :=
        div_le_div_of_nonneg_left (by positivity) hden0 hden_ge
    _ = (40 / (2 * (1 - glueC0 ^ 2))) * |z₁ - z₂| := by ring

private lemma odeField_contDiffOn :
    ContDiffOn ℝ ∞ (Function.uncurry odeField) (Set.Ioi 0 ×ˢ Set.univ) := by
  have heq : Function.uncurry odeField =
      Function.uncurry (logTimeOdeField (simonsBarrierRhs 8)) := by
    ext p
    dsimp only [Function.uncurry_def, odeField]
    rw [logTimeOdeField_apply, logTimeOdeField_apply, simonsBarrierRhs_eight]
  rw [heq]
  exact logTimeOdeField_contDiffOn (simonsBarrierRhs_contDiff 8).contDiffOn

private lemma sharp_lower_trap_ineq {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    barrierOdeRhs (u ^ 3) (-(2 / 3 : ℝ) - (1 / 4 : ℝ) * u) +
      (1 / 6 : ℝ) * u * (1 - u ^ 6) < 0 := by
  have hident :
      barrierOdeRhs (u ^ 3) (-(2 / 3 : ℝ) - (1 / 4 : ℝ) * u) +
        (1 / 6 : ℝ) * u * (1 - u ^ 6) =
      u ^ 2 * (-(5 / 16 : ℝ) * (1 - u ^ 6) - (3 / 32 : ℝ) * u * (1 - u ^ 6) +
        u ^ 4 * ((5 / 3 : ℝ) - 2 * u)) := by rw [barrierOdeRhs_apply]; ring
  rw [hident]
  refine mul_neg_of_pos_of_neg (sq_pos_of_pos hu0) ?_
  have h1u6 : 0 < 1 - u ^ 6 := by
    have : u ^ 6 < 1 := pow_lt_one₀ hu0.le hu1 (by norm_num)
    linarith
  rcases le_or_gt (5 / 6 : ℝ) u with hge | hlt
  · have hlast : u ^ 4 * ((5 / 3 : ℝ) - 2 * u) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    nlinarith
  · have hsos : (16 / 243 : ℝ) - u ^ 4 * ((5 / 3 : ℝ) - 2 * u) =
        ((3 * u - 2) ^ 2 * (54 * u ^ 3 + 27 * u ^ 2 + 12 * u + 4)) / 243 := by ring
    have hpoly : u ^ 4 * ((5 / 3 : ℝ) - 2 * u) ≤ 16 / 243 := by
      have hnn : 0 ≤ (3 * u - 2) ^ 2 * (54 * u ^ 3 + 27 * u ^ 2 + 12 * u + 4) := by positivity
      linarith
    have hu6 : u ^ 6 ≤ (5 / 6 : ℝ) ^ 6 := pow_le_pow_left₀ hu0.le hlt.le 6
    have h516 : (16 / 243 : ℝ) < (5 / 16 : ℝ) * (1 - u ^ 6) := by
      have : (5 / 6 : ℝ) ^ 6 = 15625 / 46656 := by norm_num
      linarith
    nlinarith

private lemma ode_traps_on_Icc {a b : ℝ} (ha : glueT0 ≤ a) {f : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt f (odeField t (f t)) (Set.Icc a b) t)
    (hlo : -(7 / 8 : ℝ) < f a) (hhi : f a < -(2 / 3 : ℝ))
    (hsharp : -(2 / 3 : ℝ) - (1 / 4 : ℝ) * Real.exp (-a / 3) < f a) :
    ∀ t ∈ Set.Icc a b,
      -(7 / 8 : ℝ) < f t ∧ f t < -(2 / 3 : ℝ) ∧
        -(2 / 3 : ℝ) - (1 / 4 : ℝ) * Real.exp (-t / 3) < f t := by
  have hderiv8 : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt f (logTimeOdeField (simonsBarrierRhs 8) t (f t)) (Set.Icc a b) t := by
    intro t ht
    simpa only [odeField, logTimeOdeField_apply, simonsBarrierRhs_eight] using hderiv t ht
  have hband := simonsBarrierRhs_traps_on_Icc (n := 8) (by norm_num)
    (lt_of_lt_of_le glueT0_pos ha) hderiv8 (by linarith) hhi
  have hcont : ContinuousOn f (Set.Icc a b) := fun t ht ↦ (hderiv t ht).continuousWithinAt
  have h3 : ∀ t ∈ Set.Icc a b,
      0 < f t - (-(2 / 3 : ℝ) - (1 / 4 : ℝ) * Real.exp (-t / 3)) := by
    let g : ℝ → ℝ := fun t ↦ -(2 / 3 : ℝ) - (1 / 4 : ℝ) * Real.exp (-t / 3)
    have hg_deriv : ∀ t : ℝ, HasDerivAt g ((1 / 12 : ℝ) * Real.exp (-t / 3)) t := fun t ↦ by
      have h1' : HasDerivAt (fun s : ℝ ↦ -s / 3) (-(1 / 3 : ℝ)) t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id t).neg.div_const (3 : ℝ)
      have h2' : HasDerivAt (fun s : ℝ ↦ Real.exp (-s / 3))
          (Real.exp (-t / 3) * -(1 / 3 : ℝ)) t := h1'.exp
      convert (hasDerivAt_const t (-(2 / 3 : ℝ))).sub (h2'.const_mul (1 / 4 : ℝ)) using 1; ring
    refine ode_strict_lower_trap
      (hcont.sub (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt))
      (fun t ht ↦ (hderiv t ⟨ht.1.le, ht.2⟩).sub (hg_deriv t).hasDerivWithinAt)
      (by linarith) fun t ht hzero ↦ ?_
    have hft : f t = -(2 / 3 : ℝ) - (1 / 4 : ℝ) * Real.exp (-t / 3) := by linarith
    rw [hft]
    have ht_pos : 0 < t := lt_of_lt_of_le glueT0_pos (ha.trans ht.1.le)
    set u := Real.exp (-t / 3)
    have hu0 : 0 < u := Real.exp_pos _
    have hu1 : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hu3 : u ^ 3 = Real.exp (-t) := by
      rw [show u ^ 3 = u * u * u by ring, ← Real.exp_add, ← Real.exp_add]; ring_nf
    have hu6 : u ^ 6 = Real.exp (-2 * t) := by
      rw [show u ^ 6 = (u ^ 3) ^ 2 by ring, hu3, sq, ← Real.exp_add]; ring_nf
    have hden : 0 < 2 * (1 - u ^ 6) := by
      rw [hu6]; linarith [one_sub_exp_neg_two_pos ht_pos]
    have hden' : 1 - u ^ 6 ≠ 0 := by linarith
    rw [odeField, logTimeOdeField_apply, ← hu3, ← hu6]
    have hcalc : -barrierOdeRhs (u ^ 3) (-(2 / 3 : ℝ) - (1 / 4 : ℝ) * u) / (2 * (1 - u ^ 6)) -
        (1 / 12 : ℝ) * u =
        -(barrierOdeRhs (u ^ 3) (-(2 / 3 : ℝ) - (1 / 4 : ℝ) * u) +
          (1 / 6 : ℝ) * u * (1 - u ^ 6)) / (2 * (1 - u ^ 6)) := by
      field_simp [hden']; ring
    rw [hcalc]
    exact div_pos (neg_pos.mpr (sharp_lower_trap_ineq hu0 hu1)) hden
  intro t ht
  have hb := hband t ht
  exact ⟨by linarith [hb.1], hb.2, by linarith [h3 t ht]⟩

private noncomputable def odeStep : ℝ := (1 - glueC0 ^ 2) / 160

private lemma odeStep_pos : 0 < odeStep := by
  unfold odeStep; linarith [one_sub_glueC0_sq_pos]

private lemma barrierSeriesW_at_glueC0_bounds :
    -(7 / 8 : ℝ) < barrierSeriesW glueC0 ∧ barrierSeriesW glueC0 < -(2 / 3 : ℝ) ∧
      -(2 / 3 : ℝ) - (1 / 4 : ℝ) * Real.exp (-glueT0 / 3) < barrierSeriesW glueC0 := by
  have hc0_ge : 1 - glueRadius ≤ glueC0 := by
    unfold glueC0; linarith [glueRadius_pos]
  have hc0_lt : glueC0 < 1 := glueC_bounds.2.2.2.1
  have ⟨_, hhi, hpos⟩ := glueRadius_bounds hc0_ge hc0_lt.le
  have hWlo : -(7 / 8 : ℝ) < barrierSeriesW glueC0 := hpos hc0_lt
  have hWhi : barrierSeriesW glueC0 < -(2 / 3 : ℝ) := by
    have : 1 - glueC0 < 1 := by unfold glueC0; linarith [glueRadius_pos, glueRadius_lt]
    linarith
  have hWsharp : -(2 / 3 : ℝ) - (1 / 4 : ℝ) * Real.exp (-glueT0 / 3) < barrierSeriesW glueC0 := by
    have hc0_pos : 0 < glueC0 := by linarith [glueC_bounds.1, glueC_bounds.2.1, glueC_bounds.2.2.1]
    have hexp_ge : (9 / 10 : ℝ) < Real.exp (-glueT0 / 3) := by
      have hcube : (Real.exp (-glueT0 / 3)) ^ 3 = glueC0 := by
        rw [show (Real.exp (-glueT0 / 3)) ^ 3 =
          Real.exp (-glueT0 / 3) * Real.exp (-glueT0 / 3) * Real.exp (-glueT0 / 3) by ring,
          ← Real.exp_add, ← Real.exp_add, show -glueT0 / 3 + -glueT0 / 3 + -glueT0 / 3 =
            Real.log glueC0 by unfold glueT0; ring, Real.exp_log hc0_pos]
      have hc0_gt : (9 / 10 : ℝ) ^ 3 < glueC0 := by
        unfold glueC0; linarith [glueRadius_lt]
      by_contra hle
      push Not at hle
      have : (Real.exp (-glueT0 / 3)) ^ 3 ≤ (9 / 10 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hle 3
      linarith
    linarith
  exact ⟨hWlo, hWhi, hWsharp⟩

private noncomputable def barrierInvariant (t : ℝ) : Set ℝ :=
  {z : ℝ | -(7 / 8 : ℝ) < z ∧ z < -(2 / 3 : ℝ) ∧
    -(2 / 3 : ℝ) - (1 / 4 : ℝ) * Real.exp (-t / 3) < z}

private lemma zGlobal_exists :
    ∃ z : ℝ → ℝ,
      z glueT0 = barrierSeriesW glueC0 ∧
      (∀ t, glueT0 ≤ t → z t ∈ barrierInvariant t) ∧
      (∀ t, glueT0 ≤ t → HasDerivWithinAt z (odeField t (z t)) (Set.Ici t) t) ∧
      (∀ t, glueT0 < t → HasDerivAt z (odeField t (z t)) t) := by
  let a : ℝ≥0 := ⟨1 / 16, by norm_num⟩
  let M : ℝ≥0 := ⟨20 / (2 * (1 - glueC0 ^ 2)), by have := one_sub_glueC0_sq_pos; positivity⟩
  let L : ℝ≥0 := ⟨40 / (2 * (1 - glueC0 ^ 2)), by have := one_sub_glueC0_sq_pos; positivity⟩
  refine exists_forward_ode_of_invariant (E := ℝ) (v := odeField)
    (t₀ := glueT0) (z₀ := barrierSeriesW glueC0) (K := Set.Icc (-1 : ℝ) 0)
    (S := barrierInvariant) (a := a) (M := M) (L := L) (δ := odeStep)
    odeStep_pos ?_ barrierSeriesW_at_glueC0_bounds ?_
    (fun _ ht ↦ odeField_lipschitzOn ht) ?_ (fun _ ht _ hz ↦ odeField_norm_le ht hz) ?_
  · change (20 / (2 * (1 - glueC0 ^ 2))) * odeStep ≤ 1 / 16
    unfold odeStep
    have hpos : 0 < 1 - glueC0 ^ 2 := one_sub_glueC0_sq_pos
    have : 20 / (2 * (1 - glueC0 ^ 2)) * ((1 - glueC0 ^ 2) / 160) = 1 / 16 := by
      field_simp [hpos.ne']; ring
    linarith
  · intro _ _ z hz z' hz'
    rw [Metric.mem_closedBall, Real.dist_eq] at hz'
    change |z' - z| ≤ (1 / 16 : ℝ) at hz'
    have ⟨h1, h2⟩ := abs_le.mp hz'
    exact ⟨by linarith [hz.1], by linarith [hz.2.1]⟩
  · intro z _
    exact odeField_contDiffOn.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun t ht ↦ ⟨lt_of_lt_of_le glueT0_pos ht, trivial⟩
  · intro t₁ z₁ ht₁ hz₁ f hf0 hfd
    exact ode_traps_on_Icc ht₁ hfd (hf0.symm ▸ hz₁.1) (hf0.symm ▸ hz₁.2.1) (hf0.symm ▸ hz₁.2.2)

private noncomputable def zGlobal : ℝ → ℝ :=
  Classical.choose zGlobal_exists

private lemma zGlobal_init : zGlobal glueT0 = barrierSeriesW glueC0 :=
  (Classical.choose_spec zGlobal_exists).1

private lemma zGlobal_bounds {t : ℝ} (ht : glueT0 ≤ t) :
    -(7 / 8 : ℝ) < zGlobal t ∧ zGlobal t < -(2 / 3 : ℝ) ∧
      -(2 / 3 : ℝ) - (1 / 4 : ℝ) * Real.exp (-t / 3) < zGlobal t :=
  (Classical.choose_spec zGlobal_exists).2.1 t ht

private lemma zGlobal_hasDerivWithinAt_Ici {t : ℝ} (ht : glueT0 ≤ t) :
    HasDerivWithinAt zGlobal (odeField t (zGlobal t)) (Set.Ici t) t :=
  (Classical.choose_spec zGlobal_exists).2.2.1 t ht

private lemma zGlobal_hasDerivAt {t : ℝ} (ht : glueT0 < t) :
    HasDerivAt zGlobal (odeField t (zGlobal t)) t :=
  (Classical.choose_spec zGlobal_exists).2.2.2 t ht

private lemma zGlobal_contDiffOn : ContDiffOn ℝ ∞ zGlobal (Set.Ioi glueT0) :=
  ode_contDiffOn_infty isOpen_Ioi odeField_contDiffOn
    (fun _ ht ↦ ⟨glueT0_pos.trans ht, trivial⟩) (fun _ ht ↦ zGlobal_hasDerivAt ht)

/-- Global smooth (`C^∞`) solution `w : (0, 1 + r) → ℝ` (for a positive extension radius `r > 0`)
of the Bombieri–De Giorgi–Giusti Simons-cone barrier ODE
`2 c (1 - c²) w'(c) = barrierOdeRhs c (w(c))` with `w(1) = -7 / 8`. -/
noncomputable def barrierW (c : ℝ) : ℝ :=
  if c < glueC1 then zGlobal (-Real.log c) else barrierSeriesW c

private lemma barrierW_glue_props :
    (∀ {c : ℝ}, c < glueC0 → barrierW c = zGlobal (-Real.log c)) ∧
    (∀ {c : ℝ}, glueC2 < c → barrierW c = barrierSeriesW c) ∧
    ContDiffOn ℝ ∞ barrierW (Set.Ioo (0 : ℝ) (1 + glueRadius)) ∧
    (∀ {c : ℝ}, c ∈ Set.Ioc (0 : ℝ) 1 →
      2 * c * (1 - c ^ 2) * deriv barrierW c = barrierOdeRhs c (barrierW c)) := by
  let L : ℝ≥0 := ⟨40 / (2 * (1 - glueC0 ^ 2)), by have := one_sub_glueC0_sq_pos; positivity⟩
  refine logTimeOdeField_glue (F := barrierOdeRhs) (wLoc := barrierSeriesW) (z := zGlobal)
    (r := glueRadius) (c₂ := glueC2) (c₁ := glueC1) (c₀ := glueC0)
    (K := Set.Icc (-1 : ℝ) 0) (L := L)
    glueC_bounds.1 glueC_bounds.2.1 glueC_bounds.2.2.1 glueC_bounds.2.2.2.1
    glueC_bounds.2.2.2.2
    (barrierSeriesW_contDiffOn.mono (Metric.ball_subset_ball glueRadius_lt.le))
    ?_ ?_ zGlobal_init
    zGlobal_contDiffOn (fun {t} ht ↦ zGlobal_hasDerivWithinAt_Ici ht)
    (fun {t} ht ↦ zGlobal_hasDerivAt ht) ?_ (fun {t} ht ↦ odeField_lipschitzOn ht)
  · intro c hc
    refine barrierSeriesW_ode ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]
    exact hc.trans_lt (glueC_bounds.2.2.2.2.trans glueRadius_lt)
  · intro c hc
    have hc_ge : 1 - glueRadius ≤ c := by linarith [hc.1, glueC_bounds.2.2.2.2]
    have hc_le : c ≤ 1 := hc.2.trans glueC_bounds.2.2.2.1.le
    have ⟨hlo, hhi, _⟩ := glueRadius_bounds hc_ge hc_le
    have hr1 : 1 - c ≤ 1 := by linarith [glueC_bounds.1, hc.1]
    exact ⟨by linarith, by linarith⟩
  · intro t ht
    have ⟨h1, h2, _⟩ := zGlobal_bounds ht
    exact ⟨by linarith, by linarith⟩

private lemma barrierW_eq_zGlobal {c : ℝ} (hc : c < glueC0) :
    barrierW c = zGlobal (-Real.log c) :=
  barrierW_glue_props.1 hc

private lemma barrierW_eq_barrierSeriesW {c : ℝ} (hc : glueC2 < c) :
    barrierW c = barrierSeriesW c :=
  barrierW_glue_props.2.1 hc

/-- Value at the regular singular endpoint: `barrierW 1 = -7 / 8`. -/
theorem barrierW_one : barrierW 1 = -(7 / 8 : ℝ) := by
  rw [barrierW_eq_barrierSeriesW
    (by linarith [glueC_bounds.2.1, glueC_bounds.2.2.1, glueC_bounds.2.2.2.1])]
  exact barrierSeriesW_one

/-- `barrierW` is `C^∞` on `(0, 1 + r)` for some positive extension radius `r > 0`. -/
theorem barrierW_exists_contDiffOn :
    ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ ∞ barrierW (Set.Ioo (0 : ℝ) (1 + r)) :=
  ⟨glueRadius, glueRadius_pos, barrierW_glue_props.2.2.1⟩

/-- Smoothness of `barrierW` at every point of `(0, 1]`. -/
theorem barrierW_contDiffAt {c : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ barrierW c := by
  obtain ⟨r, hr, hcont⟩ := barrierW_exists_contDiffOn
  exact hcont.contDiffAt (isOpen_Ioo.mem_nhds ⟨hc.1, by linarith [hc.2]⟩)

/-- `barrierW` satisfies the barrier ODE `2 c (1 - c²) w'(c) = F(c, w(c))` on `(0, 1]`. -/
theorem barrierW_ode {c : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1) :
    2 * c * (1 - c ^ 2) * deriv barrierW c = barrierOdeRhs c (barrierW c) :=
  barrierW_glue_props.2.2.2 hc

/-- Global invariant bounds `-7 / 8 ≤ barrierW c < -2 / 3` for all `c ∈ (0, 1]`. -/
theorem barrierW_mem_bounds {c : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1) :
    -(7 / 8 : ℝ) ≤ barrierW c ∧ barrierW c < -(2 / 3 : ℝ) := by
  by_cases hlt : c < glueC0
  · rw [barrierW_eq_zGlobal hlt]
    have ht : glueT0 ≤ -Real.log c := by
      unfold glueT0; linarith [Real.log_lt_log hc.1 hlt]
    have ⟨h1, h2, _⟩ := zGlobal_bounds ht
    exact ⟨h1.le, h2⟩
  · push Not at hlt
    have hgt : glueC2 < c := lt_of_lt_of_le (glueC_bounds.2.1.trans glueC_bounds.2.2.1) hlt
    rw [barrierW_eq_barrierSeriesW hgt]
    have hc0 : 1 - glueRadius ≤ c := by linarith [glueC_bounds.2.2.2.2]
    have ⟨hlo, hhi, _⟩ := glueRadius_bounds hc0 hc.2
    have hr1 : 1 - c < 1 := by linarith [hc.1]
    exact ⟨hlo, by linarith⟩

/-- Sharp lower trap `-(2 / 3) - (1 / 4) * c ^ (1 / 3) ≤ barrierW c` for all `c ∈ (0, 1]`. -/
theorem barrierW_lower_sharp {c : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1) :
    -(2 / 3 : ℝ) - (1 / 4 : ℝ) * c ^ ((1 : ℝ) / 3) ≤ barrierW c := by
  by_cases hlt : c < glueC0
  · rw [barrierW_eq_zGlobal hlt]
    have ht : glueT0 ≤ -Real.log c := by
      unfold glueT0; linarith [Real.log_lt_log hc.1 hlt]
    have ⟨_, _, h3⟩ := zGlobal_bounds ht
    have hrpow : Real.exp (-(-Real.log c) / 3) = c ^ ((1 : ℝ) / 3) := by
      rw [Real.rpow_def_of_pos hc.1]; congr 1; ring
    rw [hrpow] at h3
    exact h3.le
  · push Not at hlt
    have hc_ge : (9 / 10 : ℝ) ≤ c ^ ((1 : ℝ) / 3) := by
      have hc0_gt : (9 / 10 : ℝ) ^ 3 ≤ c := by
        have : (9 / 10 : ℝ) ^ 3 < glueC0 := by
          unfold glueC0; linarith [glueRadius_lt]
        linarith
      have h1 : ((9 / 10 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) ≤ c ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (by norm_num) hc0_gt (by norm_num)
      have h2 : ((9 / 10 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) = 9 / 10 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    linarith [(barrierW_mem_bounds hc).1]

end EightDimBarrierW

end PaperLib.Geometry.MeanCurvatureBernstein
