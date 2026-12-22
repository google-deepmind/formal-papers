/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Semigroups.AccretiveOperator.MildSolution
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import PaperLib.Analysis.Semigroups.AccretiveOperator.CrandallLiggett
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Strong Solutions, Classical Solutions, and Continuous-Operator Regularity

This module develops strong (`W^{1,1}_{\mathrm{loc}}((0, T); E)`) and classical (`C^1((0, T); E)`)
solutions for the nonlinear Cauchy inclusion `u'(t) + A u(t) ∋ f(t)` (`u(0) = u₀`) on general real
Banach spaces `E`, using `TauCeti.HasWeakLineDerivOn` as the canonical distributional time
derivative on `(0, T)` and `(0, ∞)`.

We define `IsStrongSolutionOn`, `IsGlobalStrongSolution`, `IsClassicalSolutionOn`, and
`IsGlobalClassicalSolution` with full `_def`, `_iff`, accessor, restriction, and
global-vs-compact-interval equivalence APIs, then prove:
* every classical solution is a strong solution (`IsClassicalSolutionOn.isStrongSolutionOn`,
  `IsGlobalClassicalSolution.isGlobalStrongSolution`),
* every strong (hence every classical) solution satisfies the fundamental theorem of calculus
  (`IsStrongSolutionOn.integral_eq_sub`), is a.e. differentiable with `deriv u = u'`
  (`IsStrongSolutionOn.ae_hasDerivAt`), and is a mild solution — and a sampled mild solution under
  accretivity plus a cone-invariant range condition or $m$-accretivity — without requiring
  `IsAccretive A` for strong-to-mild (`IsStrongSolutionOn.isMildSolutionOn`,
  `IsClassicalSolutionOn.isMildSolutionOn`),
* Crandall–Bénilan regularity for closed continuous partial operators `ofPartFun D L`
  (`eq_add_intervalIntegral_sub_of_isMildSolutionOn_of_continuousOn`,
  `isStrongSolutionOn_of_isMildSolutionOn_of_continuousOn`,
  `isClassicalSolutionOn_of_isMildSolutionOn_of_continuousOn`, plus global `[0, ∞)` versions),
* positive and negative witnesses on `ℝ` (`isGlobalClassicalSolution_id_realSignum_two`,
  `not_isStrongSolutionOn_zero_realSignum_two`).

## Main declarations

* `IsStrongSolutionOn`, `IsGlobalStrongSolution`: compact and global strong solutions.
* `IsClassicalSolutionOn`, `IsGlobalClassicalSolution`: compact and global `C^1` solutions.
* `isGlobalStrongSolution_iff_forall`, `isGlobalClassicalSolution_iff_forall`: exact
  equivalences between global `(0, ∞)` solutions and families of compact `[0, a]` solutions.
* `IsClassicalSolutionOn.isStrongSolutionOn`, `IsStrongSolutionOn.integral_eq_sub`,
  `IsStrongSolutionOn.ae_hasDerivAt`, `IsStrongSolutionOn.isMildSolutionOn`,
  `IsClassicalSolutionOn.isMildSolutionOn`: classical → strong → mild compatibility.
* `eq_add_intervalIntegral_sub_of_isMildSolutionOn_of_continuousOn`,
  `isStrongSolutionOn_of_isMildSolutionOn_of_continuousOn`,
  `isClassicalSolutionOn_of_isMildSolutionOn_of_continuousOn`: regularity of mild solutions for
  closed continuous partial single-valued operators `ofPartFun D L`.
* `isGlobalStrongSolution_of_isGlobalMildSolution_of_continuousOn`,
  `isGlobalClassicalSolution_of_isGlobalMildSolution_of_continuousOn`: global `[0, ∞)` regularity.
* `isGlobalClassicalSolution_id_realSignum_two`, `not_isStrongSolutionOn_zero_realSignum_two`:
  nontrivial positive and negative witnesses on `ℝ`.

## References

* V. Barbu, *Nonlinear Differential Equations of Monotone Types in Banach Spaces*, Springer, 2010.
* P. Bénilan, M. G. Crandall, and A. Pazy, *Nonlinear Evolution Equations Governed by Accretive
  Operators*, 1988.
* M. G. Crandall, *Nonlinear semigroups and evolution governed by accretive operators*,
  Proc. Sympos. Pure Math. 45 (1986), 305–337.
* Davide Bianchi, Alberto G. Setti, Radosław K. Wojciechowski, *The generalized porous medium
  equation on graphs: existence and uniqueness of solutions with ℓ^1 data*, arXiv:2112.01733
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

namespace AccretiveOperator

/-! ### Strong and classical solution definitions -/

section SolutionDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function `u : ℝ → E` is a **strong solution** of `u' + A u ∋ f` on `[0, T]` with initial
value `u₀` if `u r ∈ closure (dom A)` for all `r ∈ [0, T]`, `u` is continuous on `[0, T]`,
`u 0 = u₀`, and `u` has a weak time derivative `u'` on `(0, T)` (in particular `CompleteSpace E`
and `LocallyIntegrableOn u' (Ioo 0 T)`) satisfying `f r - u' r ∈ A (u r)` a.e. on `(0, T)`. -/
def IsStrongSolutionOn (A : E → Set E) (f : ℝ → E) (T : ℝ) (u₀ : E) (u : ℝ → E) : Prop :=
  (∀ r ∈ Set.Icc 0 T, u r ∈ closure (dom A)) ∧
    ContinuousOn u (Set.Icc 0 T) ∧
    u 0 = u₀ ∧
    ∃ u' : ℝ → E,
      TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ u u' 1 ∧
      ∀ᵐ r ∂volume.restrict (Set.Ioo 0 T), f r - u' r ∈ A (u r)

/-- Defining characterization of `IsStrongSolutionOn`. -/
theorem isStrongSolutionOn_def {A : E → Set E} {f : ℝ → E} {T : ℝ} {u₀ : E} {u : ℝ → E} :
    IsStrongSolutionOn A f T u₀ u ↔
      (∀ r ∈ Set.Icc 0 T, u r ∈ closure (dom A)) ∧
        ContinuousOn u (Set.Icc 0 T) ∧
        u 0 = u₀ ∧
        ∃ u' : ℝ → E,
          TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ u u' 1 ∧
          ∀ᵐ r ∂volume.restrict (Set.Ioo 0 T), f r - u' r ∈ A (u r) := Iff.rfl

/-- Unfolding equivalence for `IsStrongSolutionOn`. -/
theorem isStrongSolutionOn_iff {A : E → Set E} {f : ℝ → E} {T : ℝ} {u₀ : E} {u : ℝ → E} :
    IsStrongSolutionOn A f T u₀ u ↔
      (∀ r ∈ Set.Icc 0 T, u r ∈ closure (dom A)) ∧
        ContinuousOn u (Set.Icc 0 T) ∧
        u 0 = u₀ ∧
        ∃ u' : ℝ → E,
          TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ u u' 1 ∧
          ∀ᵐ r ∂volume.restrict (Set.Ioo 0 T), f r - u' r ∈ A (u r) := Iff.rfl

/-- Closure-domain membership along `[0, T]` for any strong solution. -/
theorem IsStrongSolutionOn.mem_closure_dom {A : E → Set E} {f : ℝ → E} {T : ℝ} {u₀ : E}
    {u : ℝ → E} (hu : IsStrongSolutionOn A f T u₀ u) {r : ℝ} (hr : r ∈ Set.Icc 0 T) :
    u r ∈ closure (dom A) := hu.1 r hr

/-- Continuity on `Set.Icc 0 T` for any strong solution. -/
theorem IsStrongSolutionOn.continuousOn {A : E → Set E} {f : ℝ → E} {T : ℝ} {u₀ : E} {u : ℝ → E}
    (hu : IsStrongSolutionOn A f T u₀ u) : ContinuousOn u (Set.Icc 0 T) := hu.2.1

/-- Initial value `u 0 = u₀` for any strong solution. -/
theorem IsStrongSolutionOn.initial {A : E → Set E} {f : ℝ → E} {T : ℝ} {u₀ : E} {u : ℝ → E}
    (hu : IsStrongSolutionOn A f T u₀ u) : u 0 = u₀ := hu.2.2.1

/-- Extracts a weak derivative `u'` satisfying the inclusion a.e. on `(0, T)`. -/
theorem IsStrongSolutionOn.exists_weakDeriv {A : E → Set E} {f : ℝ → E} {T : ℝ} {u₀ : E}
    {u : ℝ → E} (hu : IsStrongSolutionOn A f T u₀ u) :
    ∃ u' : ℝ → E,
      TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ u u' 1 ∧
      ∀ᵐ r ∂volume.restrict (Set.Ioo 0 T), f r - u' r ∈ A (u r) := hu.2.2.2

/-- Subinterval restriction for `IsStrongSolutionOn` (`a ≤ b`). -/
theorem IsStrongSolutionOn.mono_interval {A : E → Set E} {f : ℝ → E} {a b : ℝ} {u₀ : E}
    {u : ℝ → E} (hab : a ≤ b) (hu : IsStrongSolutionOn A f b u₀ u) :
    IsStrongSolutionOn A f a u₀ u := by
  obtain ⟨u', hw, hae⟩ := hu.exists_weakDeriv
  have hIoo : Set.Ioo 0 a ⊆ Set.Ioo 0 b := Set.Ioo_subset_Ioo_right hab
  exact ⟨fun r hr ↦ hu.mem_closure_dom (r := r) ⟨hr.1, hr.2.trans hab⟩,
    hu.continuousOn.mono (Set.Icc_subset_Icc_right hab), hu.initial,
    u', hw.mono hIoo, ae_restrict_of_ae_restrict_of_subset hIoo hae⟩

/-- Congruence of `IsStrongSolutionOn` for functions agreeing on `Set.Icc 0 T` when `0 ≤ T`. -/
theorem IsStrongSolutionOn.congr_eqOn {A : E → Set E} {f : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    {u₀ : E} {u v : ℝ → E} (hu : IsStrongSolutionOn A f T u₀ u)
    (huv : Set.EqOn u v (Set.Icc 0 T)) :
    IsStrongSolutionOn A f T u₀ v := by
  obtain ⟨u', hw, hae⟩ := hu.exists_weakDeriv
  have hIoo : u =ᵐ[volume.restrict (Set.Ioo 0 T)] v :=
    (ae_restrict_iff' measurableSet_Ioo).mpr
      (Eventually.of_forall fun r hr ↦ huv (Set.Ioo_subset_Icc_self hr))
  refine ⟨fun r hr ↦ huv hr ▸ hu.mem_closure_dom (r := r) hr, hu.continuousOn.congr huv.symm,
    by rw [← huv ⟨le_rfl, hT⟩, hu.initial], u', hw.congr_ae hIoo, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hae] with r hr_mem hr_ae
  rwa [← huv (Set.Ioo_subset_Icc_self hr_mem)]

/-- Automatic `closure (dom A)` constructor for `IsStrongSolutionOn` when `0 < T`. -/
theorem isStrongSolutionOn_of_hasWeakLineDerivOn {A : E → Set E} {f : ℝ → E} {T : ℝ}
    (hT : 0 < T) {u₀ : E} {u u' : ℝ → E} (hcont : ContinuousOn u (Set.Icc 0 T)) (hu₀ : u 0 = u₀)
    (hw : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ u u' 1)
    (hae : ∀ᵐ r ∂volume.restrict (Set.Ioo 0 T), f r - u' r ∈ A (u r)) :
    IsStrongSolutionOn A f T u₀ u := by
  refine ⟨fun r hr ↦ Metric.mem_closure_iff.mpr fun δ hδ ↦ ?_, hcont, hu₀, u', hw, hae⟩
  obtain ⟨η, hη, hball⟩ := Metric.continuousOn_iff.mp hcont r hr δ hδ
  let a : ℝ := max 0 (r - η)
  let b : ℝ := min T (r + η)
  have hab : a < b := by
    dsimp [a, b]
    exact max_lt (lt_min hT (by linarith [hr.1])) (lt_min (by linarith [hr.2]) (by linarith))
  have hsub : Set.Ioo a b ⊆ Set.Ioo 0 T :=
    Set.Ioo_subset_Ioo (le_max_left 0 (r - η)) (min_le_left T (r + η))
  have hne : (ae (volume.restrict (Set.Ioo a b))).NeBot := ae_restrict_neBot.mpr (by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne')
  obtain ⟨s, hs_ab, hs_ae⟩ :=
    ((ae_restrict_mem measurableSet_Ioo).and
      (ae_restrict_of_ae_restrict_of_subset hsub hae)).exists
  have hs_Icc : s ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self (hsub hs_ab)
  have hs_dist : dist s r < η := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_max_right 0 (r - η)).trans_lt hs_ab.1],
      by linarith [hs_ab.2.trans_le (min_le_right T (r + η))]⟩
  exact ⟨u s, ⟨f s - u' s, hs_ae⟩, (dist_comm (u r) (u s)).trans_lt (hball s hs_Icc hs_dist)⟩

/-- A function `u : ℝ → E` is a **global strong solution** on `[0, ∞)` if `u r ∈ closure (dom A)`
for all `r ≥ 0`, `u` is continuous on `[0, ∞)`, `u 0 = u₀`, and `u` admits a weak derivative `u'`
on `(0, ∞)` satisfying `f r - u' r ∈ A (u r)` a.e. on `(0, ∞)`. -/
def IsGlobalStrongSolution (A : E → Set E) (f : ℝ → E) (u₀ : E) (u : ℝ → E) : Prop :=
  (∀ r ≥ 0, u r ∈ closure (dom A)) ∧
    ContinuousOn u (Set.Ici 0) ∧
    u 0 = u₀ ∧
    ∃ u' : ℝ → E,
      TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioi 0, isOpen_Ioi⟩ u u' 1 ∧
      ∀ᵐ r ∂volume.restrict (Set.Ioi 0), f r - u' r ∈ A (u r)

/-- Defining characterization of `IsGlobalStrongSolution`. -/
theorem isGlobalStrongSolution_def {A : E → Set E} {f : ℝ → E} {u₀ : E} {u : ℝ → E} :
    IsGlobalStrongSolution A f u₀ u ↔
      (∀ r ≥ 0, u r ∈ closure (dom A)) ∧
        ContinuousOn u (Set.Ici 0) ∧
        u 0 = u₀ ∧
        ∃ u' : ℝ → E,
          TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioi 0, isOpen_Ioi⟩ u u' 1 ∧
          ∀ᵐ r ∂volume.restrict (Set.Ioi 0), f r - u' r ∈ A (u r) := Iff.rfl

/-- Unfolding equivalence for `IsGlobalStrongSolution`. -/
theorem isGlobalStrongSolution_iff {A : E → Set E} {f : ℝ → E} {u₀ : E} {u : ℝ → E} :
    IsGlobalStrongSolution A f u₀ u ↔
      (∀ r ≥ 0, u r ∈ closure (dom A)) ∧
        ContinuousOn u (Set.Ici 0) ∧
        u 0 = u₀ ∧
        ∃ u' : ℝ → E,
          TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioi 0, isOpen_Ioi⟩ u u' 1 ∧
          ∀ᵐ r ∂volume.restrict (Set.Ioi 0), f r - u' r ∈ A (u r) := Iff.rfl

/-- Restriction of a global strong solution to any compact interval `[0, a]`. -/
theorem IsGlobalStrongSolution.isStrongSolutionOn {A : E → Set E} {f : ℝ → E} {u₀ : E}
    {u : ℝ → E} (hu : IsGlobalStrongSolution A f u₀ u) (a : ℝ) :
    IsStrongSolutionOn A f a u₀ u := by
  obtain ⟨hdom, hcont, hu₀, u', hw, hae⟩ := hu
  exact ⟨fun r hr ↦ hdom r hr.1, hcont.mono (fun _ hr ↦ hr.1), hu₀, u',
    hw.mono Set.Ioo_subset_Ioi_self,
    ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioi_self hae⟩

/-- Equivalence between `IsGlobalStrongSolution` on `[0, ∞)` and being a strong solution on every
bounded interval `[0, a]` (`a > 0`). -/
theorem isGlobalStrongSolution_iff_forall {A : E → Set E} {f : ℝ → E} {u₀ : E} {u : ℝ → E} :
    IsGlobalStrongSolution A f u₀ u ↔ ∀ ⦃a : ℝ⦄, 0 < a → IsStrongSolutionOn A f a u₀ u := by
  refine ⟨fun h a _ ↦ h.isStrongSolutionOn a, fun h ↦ ?_⟩
  have h1 := h zero_lt_one
  obtain ⟨u'₀, hw₀, _⟩ := h1.exists_weakDeriv
  have := hw₀.completeSpace
  have hdom : ∀ r ≥ 0, u r ∈ closure (dom A) := fun r hr ↦
    (h (by linarith : 0 < r + 1)).mem_closure_dom (r := r) ⟨hr, by linarith⟩
  have hcont : ContinuousOn u (Set.Ici 0) := fun r hr ↦ by
    have hr_mem : r ∈ Set.Icc 0 (r + 1) := ⟨hr, by linarith⟩
    have hc := (h (by linarith [show 0 ≤ r from hr] : 0 < r + 1)).continuousOn
    have hw_at : ContinuousWithinAt u (Set.Ici 0 ∩ Set.Ioo (-1) (r + 1)) r :=
      (hc r hr_mem).mono fun s hs ↦ ⟨hs.1, hs.2.2.le⟩
    have hnhds : Set.Ioo (-1) (r + 1) ∈ nhds r :=
      Ioo_mem_nhds (by linarith [show 0 ≤ r from hr]) (by linarith)
    exact (continuousWithinAt_inter' (nhdsWithin_le_nhds hnhds)).mp hw_at
  have hex_nat : ∀ n : ℕ, ∃ v : ℝ → E,
      TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 ((n : ℝ) + 1), isOpen_Ioo⟩ u v 1 ∧
      ∀ᵐ r ∂volume.restrict (Set.Ioo 0 ((n : ℝ) + 1)), f r - v r ∈ A (u r) := fun n ↦
    (h (by positivity : (0 : ℝ) < (n : ℝ) + 1)).exists_weakDeriv
  choose uSeq hwSeq haeSeq using hex_nat
  let u' : ℝ → E := fun r ↦ uSeq (Nat.floor (max r 0)) r
  have h_ae_on : ∀ K : ℕ, u' =ᵐ[volume.restrict (Set.Ioo 0 ((K : ℝ) + 1))] uSeq K := fun K ↦ by
    have hcompat : ∀ m ≤ K,
        uSeq m =ᵐ[volume.restrict (Set.Ioo 0 ((m : ℝ) + 1))] uSeq K := fun m hm ↦ by
      have hmK : (m : ℝ) + 1 ≤ (K : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hm
      exact (hwSeq m).ae_eq ((hwSeq K).mono (Set.Ioo_subset_Ioo_right hmK))
    have hall : ∀ᵐ r ∂volume.restrict (Set.Ioo 0 ((K : ℝ) + 1)),
        ∀ m : Fin (K + 1), r ∈ Set.Ioo 0 ((m.val : ℝ) + 1) → uSeq m.val r = uSeq K r := by
      rw [ae_all_iff]
      intro m
      have h1 := (ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp
        (hcompat m.val (Nat.le_of_lt_succ m.isLt))
      exact ae_restrict_of_ae h1
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hall] with r hr hmr
    have hm_le : Nat.floor (max r 0) ≤ K := by
      have hrmax : max r 0 = r := max_eq_left hr.1.le
      rw [hrmax]
      have hfl : (Nat.floor r : ℝ) ≤ r := Nat.floor_le hr.1.le
      have hlt : (Nat.floor r : ℝ) < (K : ℝ) + 1 := hfl.trans_lt hr.2
      exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
    have hr_in_m : r ∈ Set.Ioo 0 ((Nat.floor (max r 0) : ℝ) + 1) := by
      have hrmax : max r 0 = r := max_eq_left hr.1.le
      exact ⟨hr.1, by simpa [hrmax] using Nat.lt_floor_add_one r⟩
    exact hmr ⟨Nat.floor (max r 0), Nat.lt_succ_of_le hm_le⟩ hr_in_m
  have hloc_u : LocallyIntegrableOn u (Set.Ioi 0) := fun r hr ↦ by
    let K : ℕ := Nat.floor (max r 0) + 1
    have hK_mem : r ∈ Set.Ioo 0 ((K : ℝ) + 1) := by
      have hlt : r < (K : ℝ) + 1 := by
        have hlt0 := Nat.lt_floor_add_one r
        dsimp [K]; rw [max_eq_left (le_of_lt hr)]; push_cast; linarith
      exact ⟨hr, hlt⟩
    obtain ⟨t, ht_nhds, ht_int⟩ := (hwSeq K).locallyIntegrableOn r hK_mem
    change t ∈ 𝓝[Set.Ioo 0 ((K : ℝ) + 1)] r at ht_nhds
    rw [IsOpen.nhdsWithin_eq isOpen_Ioo hK_mem] at ht_nhds
    exact ⟨t ∩ Set.Ioo 0 ((K : ℝ) + 1),
      nhdsWithin_le_nhds (inter_mem ht_nhds (isOpen_Ioo.mem_nhds hK_mem)),
      ht_int.mono_set inter_subset_left⟩
  have hloc_u' : LocallyIntegrableOn u' (Set.Ioi 0) := fun r hr ↦ by
    let K : ℕ := Nat.floor (max r 0) + 1
    have hK_mem : r ∈ Set.Ioo 0 ((K : ℝ) + 1) := by
      have hlt : r < (K : ℝ) + 1 := by
        have hlt0 := Nat.lt_floor_add_one r
        dsimp [K]; rw [max_eq_left (le_of_lt hr)]; push_cast; linarith
      exact ⟨hr, hlt⟩
    obtain ⟨t, ht_nhds, ht_int⟩ := (hwSeq K).locallyIntegrableOn_deriv r hK_mem
    change t ∈ 𝓝[Set.Ioo 0 ((K : ℝ) + 1)] r at ht_nhds
    rw [IsOpen.nhdsWithin_eq isOpen_Ioo hK_mem] at ht_nhds
    refine ⟨t ∩ Set.Ioo 0 ((K : ℝ) + 1),
      nhdsWithin_le_nhds (inter_mem ht_nhds (isOpen_Ioo.mem_nhds hK_mem)), ?_⟩
    exact (ht_int.mono_set inter_subset_left).congr_fun_ae
      ((ae_restrict_of_ae_restrict_of_subset inter_subset_right (h_ae_on K)).mono fun _ h ↦ h.symm)
  have hweak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioi 0, isOpen_Ioi⟩ u u' 1 := by
    refine (TauCeti.hasWeakLineDerivOn_iff_testFunction).2 ⟨‹_›, hloc_u, hloc_u', fun φ ↦ ?_⟩
    obtain ⟨b, hb⟩ := IsCompact.bddAbove φ.hasCompactSupport
    let K : ℕ := Nat.floor (max b 0) + 1
    have hφ_sub : tsupport (φ : ℝ → ℝ) ⊆ Set.Ioo 0 ((K : ℝ) + 1) := fun r hr ↦ by
      refine ⟨φ.tsupport_subset hr, ?_⟩
      have hrb : r ≤ b := hb hr
      have hlt0 := Nat.lt_floor_add_one (max b 0)
      have h1 : b ≤ max b 0 := le_max_left b 0
      dsimp [K]; push_cast; linarith
    let ψ : TestFunction (⟨Set.Ioo 0 ((K : ℝ) + 1), isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ℝ ⊤ :=
      ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ_sub⟩
    exact ((hwSeq K).congr_ae_deriv (h_ae_on K).symm).integral_lineDeriv_smul_eq_neg_integral_smul ψ
  have hae_glob : ∀ᵐ r ∂volume.restrict (Set.Ioi 0), f r - u' r ∈ A (u r) := by
    have hU : Set.Ioi (0 : ℝ) = ⋃ K : ℕ, Set.Ioo 0 ((K : ℝ) + 1) := by
      ext r; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioo]
      constructor
      · intro hr; obtain ⟨K, hK⟩ := exists_nat_gt r; exact ⟨K, hr, by linarith⟩
      · rintro ⟨_, hr, _⟩; exact hr
    rw [hU, ae_restrict_iUnion_iff]
    intro K
    filter_upwards [haeSeq K, h_ae_on K] with r hr_ae hr_eq
    rwa [hr_eq]
  exact ⟨hdom, hcont, h1.initial, u', hweak, hae_glob⟩

/-- A function `u : ℝ → E` is a **classical solution** of `u' + A u ∋ f` on `[0, T]` with initial
value `u₀` if `u r ∈ closure (dom A)` for all `r ∈ [0, T]`, `u` is continuous on `[0, T]`,
`u 0 = u₀`, `u` is `C^1` on `(0, T)`, and `f r - deriv u r ∈ A (u r)` for every `r ∈ (0, T)`. -/
def IsClassicalSolutionOn (A : E → Set E) (f : ℝ → E) (T : ℝ) (u₀ : E) (u : ℝ → E) : Prop :=
  (∀ r ∈ Set.Icc 0 T, u r ∈ closure (dom A)) ∧
    ContinuousOn u (Set.Icc 0 T) ∧
    u 0 = u₀ ∧
    ContDiffOn ℝ 1 u (Set.Ioo 0 T) ∧
    ∀ r ∈ Set.Ioo 0 T, f r - deriv u r ∈ A (u r)

/-- Defining characterization of `IsClassicalSolutionOn`. -/
theorem isClassicalSolutionOn_def {A : E → Set E} {f : ℝ → E} {T : ℝ} {u₀ : E} {u : ℝ → E} :
    IsClassicalSolutionOn A f T u₀ u ↔
      (∀ r ∈ Set.Icc 0 T, u r ∈ closure (dom A)) ∧
        ContinuousOn u (Set.Icc 0 T) ∧
        u 0 = u₀ ∧
        ContDiffOn ℝ 1 u (Set.Ioo 0 T) ∧
        ∀ r ∈ Set.Ioo 0 T, f r - deriv u r ∈ A (u r) := Iff.rfl

/-- Unfolding equivalence for `IsClassicalSolutionOn`. -/
theorem isClassicalSolutionOn_iff {A : E → Set E} {f : ℝ → E} {T : ℝ} {u₀ : E} {u : ℝ → E} :
    IsClassicalSolutionOn A f T u₀ u ↔
      (∀ r ∈ Set.Icc 0 T, u r ∈ closure (dom A)) ∧
        ContinuousOn u (Set.Icc 0 T) ∧
        u 0 = u₀ ∧
        ContDiffOn ℝ 1 u (Set.Ioo 0 T) ∧
        ∀ r ∈ Set.Ioo 0 T, f r - deriv u r ∈ A (u r) := Iff.rfl

/-- Closure-domain membership along `[0, T]` for any classical solution. -/
theorem IsClassicalSolutionOn.mem_closure_dom {A : E → Set E} {f : ℝ → E} {T : ℝ} {u₀ : E}
    {u : ℝ → E} (hu : IsClassicalSolutionOn A f T u₀ u) {r : ℝ} (hr : r ∈ Set.Icc 0 T) :
    u r ∈ closure (dom A) := hu.1 r hr

/-- Continuity on `Set.Icc 0 T` for any classical solution. -/
theorem IsClassicalSolutionOn.continuousOn {A : E → Set E} {f : ℝ → E} {T : ℝ} {u₀ : E}
    {u : ℝ → E} (hu : IsClassicalSolutionOn A f T u₀ u) : ContinuousOn u (Set.Icc 0 T) := hu.2.1

/-- Initial value `u 0 = u₀` for any classical solution. -/
theorem IsClassicalSolutionOn.initial {A : E → Set E} {f : ℝ → E} {T : ℝ} {u₀ : E} {u : ℝ → E}
    (hu : IsClassicalSolutionOn A f T u₀ u) : u 0 = u₀ := hu.2.2.1

/-- `C¹` regularity on `Set.Ioo 0 T` for any classical solution. -/
theorem IsClassicalSolutionOn.contDiffOn {A : E → Set E} {f : ℝ → E} {T : ℝ} {u₀ : E}
    {u : ℝ → E} (hu : IsClassicalSolutionOn A f T u₀ u) :
    ContDiffOn ℝ 1 u (Set.Ioo 0 T) := hu.2.2.2.1

/-- Pointwise differential inclusion on `Set.Ioo 0 T` for any classical solution. -/
theorem IsClassicalSolutionOn.mem_of_mem_Ioo {A : E → Set E} {f : ℝ → E} {T : ℝ} {u₀ : E}
    {u : ℝ → E} (hu : IsClassicalSolutionOn A f T u₀ u) {r : ℝ} (hr : r ∈ Set.Ioo 0 T) :
    f r - deriv u r ∈ A (u r) := hu.2.2.2.2 r hr

/-- Subinterval restriction for `IsClassicalSolutionOn` (`a ≤ b`). -/
theorem IsClassicalSolutionOn.mono_interval {A : E → Set E} {f : ℝ → E} {a b : ℝ} {u₀ : E}
    {u : ℝ → E} (hab : a ≤ b) (hu : IsClassicalSolutionOn A f b u₀ u) :
    IsClassicalSolutionOn A f a u₀ u :=
  ⟨fun r hr ↦ hu.mem_closure_dom (r := r) ⟨hr.1, hr.2.trans hab⟩,
    hu.continuousOn.mono (Set.Icc_subset_Icc_right hab), hu.initial,
    hu.contDiffOn.mono (Set.Ioo_subset_Ioo_right hab),
    fun r hr ↦ hu.mem_of_mem_Ioo (r := r) (Set.Ioo_subset_Ioo_right hab hr)⟩

/-- Congruence of `IsClassicalSolutionOn` for functions agreeing on `Set.Icc 0 T` when `0 ≤ T`. -/
theorem IsClassicalSolutionOn.congr_eqOn {A : E → Set E} {f : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    {u₀ : E} {u v : ℝ → E} (hu : IsClassicalSolutionOn A f T u₀ u)
    (huv : Set.EqOn u v (Set.Icc 0 T)) :
    IsClassicalSolutionOn A f T u₀ v := by
  have huv_ev : ∀ r ∈ Set.Ioo 0 T, u =ᶠ[nhds r] v := fun r hr ↦
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hr) fun s hs ↦
      huv (Set.Ioo_subset_Icc_self hs)
  refine ⟨fun r hr ↦ huv hr ▸ hu.mem_closure_dom (r := r) hr, hu.continuousOn.congr huv.symm,
    by rw [← huv ⟨le_rfl, hT⟩, hu.initial],
    hu.contDiffOn.congr fun r hr ↦ (huv (Set.Ioo_subset_Icc_self hr)).symm, fun r hr ↦ ?_⟩
  rw [← huv (Set.Ioo_subset_Icc_self hr), ← (huv_ev r hr).deriv_eq]
  exact hu.mem_of_mem_Ioo (r := r) hr

/-- Automatic `closure (dom A)` constructor for `IsClassicalSolutionOn` when `0 < T`. -/
theorem isClassicalSolutionOn_of_contDiffOn {A : E → Set E} {f : ℝ → E} {T : ℝ} (hT : 0 < T)
    {u₀ : E} {u : ℝ → E} (hcont : ContinuousOn u (Set.Icc 0 T)) (hu₀ : u 0 = u₀)
    (hcd : ContDiffOn ℝ 1 u (Set.Ioo 0 T)) (hpt : ∀ r ∈ Set.Ioo 0 T, f r - deriv u r ∈ A (u r)) :
    IsClassicalSolutionOn A f T u₀ u := by
  refine ⟨fun r hr ↦ ?_, hcont, hu₀, hcd, hpt⟩
  have hIoo_sub : u '' Set.Ioo 0 T ⊆ dom A := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨f s - deriv u s, hpt s hs⟩
  have hr_clo : r ∈ closure (Set.Ioo 0 T) := by rw [closure_Ioo hT.ne]; exact hr
  have hu_clo : u r ∈ closure (u '' Set.Ioo 0 T) :=
    ((hcont r hr).mono Set.Ioo_subset_Icc_self).mem_closure_image hr_clo
  exact closure_mono hIoo_sub hu_clo

/-- A function `u : ℝ → E` is a **global classical solution** on `[0, ∞)` if `u r ∈ closure (dom A)`
for all `r ≥ 0`, `u` is continuous on `[0, ∞)`, `u 0 = u₀`, `u` is `C¹` on `(0, ∞)`, and
`f r - deriv u r ∈ A (u r)` for every `r ∈ (0, ∞)`. -/
def IsGlobalClassicalSolution (A : E → Set E) (f : ℝ → E) (u₀ : E) (u : ℝ → E) : Prop :=
  (∀ r ≥ 0, u r ∈ closure (dom A)) ∧
    ContinuousOn u (Set.Ici 0) ∧
    u 0 = u₀ ∧
    ContDiffOn ℝ 1 u (Set.Ioi 0) ∧
    ∀ r ∈ Set.Ioi 0, f r - deriv u r ∈ A (u r)

/-- Defining characterization of `IsGlobalClassicalSolution`. -/
theorem isGlobalClassicalSolution_def {A : E → Set E} {f : ℝ → E} {u₀ : E} {u : ℝ → E} :
    IsGlobalClassicalSolution A f u₀ u ↔
      (∀ r ≥ 0, u r ∈ closure (dom A)) ∧
        ContinuousOn u (Set.Ici 0) ∧
        u 0 = u₀ ∧
        ContDiffOn ℝ 1 u (Set.Ioi 0) ∧
        ∀ r ∈ Set.Ioi 0, f r - deriv u r ∈ A (u r) := Iff.rfl

/-- Unfolding equivalence for `IsGlobalClassicalSolution`. -/
theorem isGlobalClassicalSolution_iff {A : E → Set E} {f : ℝ → E} {u₀ : E} {u : ℝ → E} :
    IsGlobalClassicalSolution A f u₀ u ↔
      (∀ r ≥ 0, u r ∈ closure (dom A)) ∧
        ContinuousOn u (Set.Ici 0) ∧
        u 0 = u₀ ∧
        ContDiffOn ℝ 1 u (Set.Ioi 0) ∧
        ∀ r ∈ Set.Ioi 0, f r - deriv u r ∈ A (u r) := Iff.rfl

/-- Restriction of a global classical solution to any compact interval `[0, a]`. -/
theorem IsGlobalClassicalSolution.isClassicalSolutionOn {A : E → Set E} {f : ℝ → E} {u₀ : E}
    {u : ℝ → E} (hu : IsGlobalClassicalSolution A f u₀ u) (a : ℝ) :
    IsClassicalSolutionOn A f a u₀ u :=
  ⟨fun r hr ↦ hu.1 r hr.1, hu.2.1.mono (fun _ hr ↦ hr.1), hu.2.2.1,
    hu.2.2.2.1.mono Set.Ioo_subset_Ioi_self, fun r hr ↦ hu.2.2.2.2 r (Set.Ioo_subset_Ioi_self hr)⟩

/-- Equivalence between `IsGlobalClassicalSolution` on `[0, ∞)` and being a classical solution on
every bounded interval `[0, a]` (`a > 0`). -/
theorem isGlobalClassicalSolution_iff_forall {A : E → Set E} {f : ℝ → E} {u₀ : E} {u : ℝ → E} :
    IsGlobalClassicalSolution A f u₀ u ↔
      ∀ ⦃a : ℝ⦄, 0 < a → IsClassicalSolutionOn A f a u₀ u := by
  refine ⟨fun h a _ ↦ h.isClassicalSolutionOn a, fun h ↦ ?_⟩
  have h1 := h zero_lt_one
  refine ⟨fun r hr ↦ (h (by linarith : 0 < r + 1)).mem_closure_dom (r := r) ⟨hr, by linarith⟩,
    fun r hr ↦ ?_, h1.initial, fun r hr ↦ ?_,
    fun r hr ↦ (h (by linarith [show 0 < r from hr] : 0 < r + 1)).mem_of_mem_Ioo (r := r)
      ⟨hr, by linarith⟩⟩
  · have hr_mem : r ∈ Set.Icc 0 (r + 1) := ⟨hr, by linarith⟩
    have hc := (h (by linarith [show 0 ≤ r from hr] : 0 < r + 1)).continuousOn
    have hw_at : ContinuousWithinAt u (Set.Ici 0 ∩ Set.Ioo (-1) (r + 1)) r :=
      (hc r hr_mem).mono fun s hs ↦ ⟨hs.1, hs.2.2.le⟩
    have hnhds : Set.Ioo (-1) (r + 1) ∈ nhds r :=
      Ioo_mem_nhds (by linarith [show 0 ≤ r from hr]) (by linarith)
    exact (continuousWithinAt_inter' (nhdsWithin_le_nhds hnhds)).mp hw_at
  · have hcd := (h (by linarith [show 0 < r from hr] : 0 < r + 1)).contDiffOn
    have hmem : r ∈ Set.Ioo 0 (r + 1) := ⟨hr, by linarith⟩
    exact (hcd.contDiffAt (isOpen_Ioo.mem_nhds hmem)).contDiffWithinAt

end SolutionDefs

/-! ### Classical → Strong → Mild compatibility -/

section Compatibility

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every classical solution on `[0, T]` in a Banach space is a strong solution. -/
theorem IsClassicalSolutionOn.isStrongSolutionOn [CompleteSpace E] {A : E → Set E} {f : ℝ → E}
    {T : ℝ} {u₀ : E} {u : ℝ → E} (hu : IsClassicalSolutionOn A f T u₀ u) :
    IsStrongSolutionOn A f T u₀ u := by
  refine ⟨hu.1, hu.2.1, hu.initial, deriv u, ?_,
    (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hu.2.2.2.2)⟩
  have hdiff : ∀ r ∈ Set.Ioo 0 T, DifferentiableAt ℝ u r := fun r hr ↦
    ((hu.contDiffOn.differentiableOn one_ne_zero) r hr).differentiableAt (isOpen_Ioo.mem_nhds hr)
  have hcont_d : ContinuousOn (deriv u) (Set.Ioo 0 T) :=
    hu.contDiffOn.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  exact TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
    ((hu.continuousOn.mono Set.Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
    (hcont_d.locallyIntegrableOn measurableSet_Ioo)
    fun r hr ↦ by simpa using ((hdiff r hr).hasDerivAt.hasFDerivAt).hasLineDerivAt 1

/-- Every global classical solution on `[0, ∞)` in a Banach space is a global strong solution. -/
theorem IsGlobalClassicalSolution.isGlobalStrongSolution [CompleteSpace E] {A : E → Set E}
    {f : ℝ → E} {u₀ : E} {u : ℝ → E} (hu : IsGlobalClassicalSolution A f u₀ u) :
    IsGlobalStrongSolution A f u₀ u :=
  isGlobalStrongSolution_iff_forall.mpr fun a _ ↦ (hu.isClassicalSolutionOn a).isStrongSolutionOn

/-- **Fundamental theorem of calculus for strong solutions**: for any strong solution `u` with weak
derivative `u'` on `(0, T)`, `∫ r in s..t, u' r = u t - u s` holds for all `s, t ∈ (0, T)`. -/
theorem IsStrongSolutionOn.integral_eq_sub {A : E → Set E} {f : ℝ → E} {T : ℝ} {u₀ : E}
    {u u' : ℝ → E} (hu : IsStrongSolutionOn A f T u₀ u)
    (hw : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ u u' 1)
    {s t : ℝ} (hs : s ∈ Set.Ioo 0 T) (ht : t ∈ Set.Ioo 0 T) :
    ∫ r in s..t, u' r = u t - u s := by
  let a : ℝ := min s t / 2
  let b : ℝ := (max s t + T) / 2
  have ha0 : 0 < a := by dsimp [a]; linarith [lt_min hs.1 ht.1]
  have has : a < min s t := by dsimp [a]; linarith [lt_min hs.1 ht.1]
  have hbt : max s t < b := by dsimp [b]; linarith [max_lt hs.2 ht.2]
  have hbT : b < T := by dsimp [b]; linarith [max_lt hs.2 ht.2]
  have hab_sub : Set.Icc a b ⊆ Set.Ioo 0 T := Set.Icc_subset_Ioo ha0 hbT
  have hw_sub : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u u' 1 :=
    hw.mono (Set.Ioo_subset_Ioo ha0.le hbT.le)
  have hu'_int : IntegrableOn u' (Set.Ioo a b) :=
    (hw.locallyIntegrableOn_deriv.integrableOn_compact_subset hab_sub isCompact_Icc).mono_set
      Set.Ioo_subset_Icc_self
  have hcont_sub : ContinuousOn u (Set.Icc a b) :=
    hu.continuousOn.mono (hab_sub.trans Set.Ioo_subset_Icc_self)
  exact hw_sub.integral_eq_sub hu'_int hcont_sub EventuallyEq.rfl
    ⟨has.le.trans (min_le_left s t), (le_max_left s t).trans hbt.le⟩
    ⟨has.le.trans (min_le_right s t), (le_max_right s t).trans hbt.le⟩

/-- **A.e. classical differentiability of strong solutions**: for a strong solution `u` with weak
derivative `u'` on `(0, T)`, `u` is differentiable with `deriv u r = u' r` and
`f r - deriv u r ∈ A (u r)` for almost every `r ∈ (0, T)`. -/
theorem IsStrongSolutionOn.ae_hasDerivAt {A : E → Set E} {f : ℝ → E} {T : ℝ} (hT : 0 < T)
    {u₀ : E} {u u' : ℝ → E} (hu : IsStrongSolutionOn A f T u₀ u)
    (hw : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ u u' 1)
    (hae : ∀ᵐ r ∂volume.restrict (Set.Ioo 0 T), f r - u' r ∈ A (u r)) :
    ∀ᵐ r ∂volume.restrict (Set.Ioo 0 T),
      HasDerivAt u (u' r) r ∧ deriv u r = u' r ∧ f r - deriv u r ∈ A (u r) := by
  have hdiff :=
    hw.ae_hasDerivAt (hu.continuousOn.mono Set.Ioo_subset_Icc_self) EventuallyEq.rfl hT.le
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hdiff, ae_imp_of_ae_restrict hae] with r hd haer hr
  have hdr := hd (Set.uIoc_of_le hT.le ▸ Set.Ioo_subset_Ioc_self hr)
  refine ⟨hdr, hdr.deriv, ?_⟩
  rw [hdr.deriv]
  exact haer hr

/-- **Bénilan–Crandall–Pazy strong-to-mild theorem**: every strong solution of an arbitrary operator
`A` on `[0, T]` (`0 < T`) with integrable forcing `f` is a mild solution on `[0, T]`. -/
theorem IsStrongSolutionOn.isMildSolutionOn {A : E → Set E} {f : ℝ → E} {T : ℝ} (hT : 0 < T)
    (hf : IntegrableOn f (Set.Icc 0 T)) {u₀ : E} {u : ℝ → E}
    (hu : IsStrongSolutionOn A f T u₀ u) :
    IsMildSolutionOn A f T u₀ u := by
  refine ⟨hu.continuousOn, hu.initial, fun ε hε ↦ ?_⟩
  obtain ⟨u', hw, hae⟩ := hu.exists_weakDeriv
  have := hw.completeSpace
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousOn_iff.mp hu.continuousOn 0 ⟨le_rfl, hT.le⟩
    (ε / 2) (half_pos hε)
  obtain ⟨δ_u, hδu_pos, hδu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hu.continuousOn) (ε / 2) (half_pos hε)
  let γ : ℝ := min (T / 4) (min (ε / 2) (min (δ₀ / 2) (δ_u / 2)))
  have hγ_pos : 0 < γ := by positivity
  let a : ℝ := γ
  let b : ℝ := T - γ
  have ha_pos : 0 < a := hγ_pos
  have hab : a < b := by
    dsimp [a, b, γ]
    linarith [hT, min_le_left (T / 4) (min (ε / 2) (min (δ₀ / 2) (δ_u / 2)))]
  have hbT : b < T := by dsimp [b]; linarith
  have hγ_eps : γ ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hγ_δ0 : γ < δ₀ := ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _))).trans_lt (half_lt_self hδ₀_pos)
  have hγ_δu : γ ≤ δ_u / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _))
  have hab_Ioo : Set.Icc a b ⊆ Set.Ioo 0 T := Set.Icc_subset_Ioo ha_pos hbT
  have hab_Icc : Set.Icc a b ⊆ Set.Icc 0 T := hab_Ioo.trans Set.Ioo_subset_Icc_self
  have hu'_ab : IntegrableOn u' (Set.Icc a b) :=
    hw.locallyIntegrableOn_deriv.integrableOn_compact_subset hab_Ioo isCompact_Icc
  have hf_ab : IntegrableOn f (Set.Icc a b) := hf.mono_set hab_Icc
  let h : ℝ → E × E := fun r ↦ (f r, u' r)
  have hh_ab : IntegrableOn h (Set.Icc a b) := hf_ab.prodMk hu'_ab
  let S : Set ℝ := {r ∈ Set.Ioo 0 T | f r - u' r ∉ A (u r)}
  have hS : volume S = 0 := by
    have heq : volume ({r | f r - u' r ∉ A (u r)} ∩ Set.Ioo 0 T) = 0 := by
      rw [← Measure.restrict_apply' measurableSet_Ioo]
      exact ae_iff.mp hae
    rwa [Set.inter_comm] at heq
  let ε₁ : ℝ := min (ε / 2) (δ_u / 2)
  have hε₁_pos : 0 < ε₁ := lt_min (half_pos hε) (half_pos hδu_pos)
  obtain ⟨n, t, h_disc, _, ht0, ht_mono, ht_last, ht_mem, ht_step, ht_gap, hh_samp, hh_int,
    ht_avoid⟩ := exists_sampledEpsDiscretization_Icc hab (half_pos hε₁_pos) hh_ab hS
  let f_disc : Fin n → E := fun i ↦
    f (t i.succ) - u' (t i.succ) + (stepSize t i)⁻¹ • (u (t i.succ) - u (t i.castSucc))
  let u_disc : Fin (n + 1) → E := fun k ↦ u (t k)
  have ht_Ioo : ∀ k : Fin (n + 1), t k ∈ Set.Ioo 0 T := fun k ↦ hab_Ioo (ht_mem k)
  have hstep_eps : ∀ i : Fin n, stepSize t i ≤ ε := fun i ↦
    (ht_step i).trans ((half_le_self hε₁_pos.le).trans ((min_le_left _ _).trans
      (half_le_self hε.le)))
  have hstep_δu : ∀ i : Fin n, stepSize t i < δ_u := fun i ↦
    ((ht_step i).trans ((half_le_self hε₁_pos.le).trans (min_le_right _ _))).trans_lt
      (half_lt_self hδu_pos)
  have hint_f : (∑ i : Fin n, ∫ r in t i.castSucc..t i.succ, ‖f r - f_disc i‖) ≤ ε := by
    have hi_bd : ∀ i : Fin n, ∫ r in t i.castSucc..t i.succ, ‖f r - f_disc i‖ ≤
        2 * ∫ r in t i.castSucc..t i.succ, ‖h r - h_disc i‖ := fun i ↦ by
      have hpos : 0 < stepSize t i := stepSize_pos ht_mono i
      have hle : t i.castSucc ≤ t i.succ := (ht_mono (Fin.castSucc_lt_succ (i := i))).le
      have hftc : u (t i.succ) - u (t i.castSucc) = ∫ s in t i.castSucc..t i.succ, u' s :=
        (hu.integral_eq_sub hw (ht_Ioo i.castSucc) (ht_Ioo i.succ)).symm
      have hu'_ii : IntervalIntegrable u' volume (t i.castSucc) (t i.succ) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr
          (hu'_ab.mono_set (Set.Icc_subset_Icc (ht_mem i.castSucc).1 (ht_mem i.succ).2))
      have hf_ii : IntervalIntegrable f volume (t i.castSucc) (t i.succ) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr
          (hf_ab.mono_set (Set.Icc_subset_Icc (ht_mem i.castSucc).1 (ht_mem i.succ).2))
      have h_sub_err : ‖(stepSize t i)⁻¹ • (u (t i.succ) - u (t i.castSucc)) - u' (t i.succ)‖ ≤
          (stepSize t i)⁻¹ * ∫ s in t i.castSucc..t i.succ, ‖u' s - u' (t i.succ)‖ := by
        have hconst : (t i.succ - t i.castSucc) • u' (t i.succ) =
            ∫ _ in t i.castSucc..t i.succ, u' (t i.succ) := by
          rw [intervalIntegral.integral_const]
        have heq_int :
            (stepSize t i)⁻¹ • (u (t i.succ) - u (t i.castSucc)) - u' (t i.succ) =
              (stepSize t i)⁻¹ • ∫ s in t i.castSucc..t i.succ, (u' s - u' (t i.succ)) := by
          rw [hftc, intervalIntegral.integral_sub hu'_ii intervalIntegrable_const,
            ← hconst, ← stepSize_apply, smul_sub, inv_smul_smul₀ hpos.ne']
        rw [heq_int, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
        exact mul_le_mul_of_nonneg_left
          (intervalIntegral.norm_integral_le_integral_norm hle) (inv_nonneg.mpr hpos.le)
      let C_i : ℝ := ‖(stepSize t i)⁻¹ • (u (t i.succ) - u (t i.castSucc)) - u' (t i.succ)‖
      have hpt : ∀ r : ℝ, ‖f r - f_disc i‖ ≤ ‖f r - f (t i.succ)‖ + C_i := fun r ↦ by
        have heq : f r - f_disc i = (f r - f (t i.succ)) -
            ((stepSize t i)⁻¹ • (u (t i.succ) - u (t i.castSucc)) - u' (t i.succ)) := by
          dsimp [f_disc]; abel
        rw [heq]
        exact norm_sub_le _ _
      have hi1 : IntervalIntegrable (fun r ↦ ‖f r - f_disc i‖) volume (t i.castSucc) (t i.succ) :=
        (hf_ii.sub intervalIntegrable_const).norm
      have hi2 : IntervalIntegrable (fun r ↦ ‖f r - f (t i.succ)‖ + C_i) volume
          (t i.castSucc) (t i.succ) :=
        (hf_ii.sub intervalIntegrable_const).norm.add intervalIntegrable_const
      have h_int_1 := intervalIntegral.integral_mono_on hle hi1 hi2 fun r _ ↦ hpt r
      rw [intervalIntegral.integral_add (hf_ii.sub intervalIntegrable_const).norm
          intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at h_int_1
      have h_int_C : (t i.succ - t i.castSucc) * C_i ≤
          ∫ s in t i.castSucc..t i.succ, ‖u' s - u' (t i.succ)‖ := by
        have h1 := mul_le_mul_of_nonneg_left h_sub_err hpos.le
        rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h1
        rwa [← stepSize_apply]
      have h_norm_prod : ∀ r : ℝ, ‖f r - f (t i.succ)‖ + ‖u' r - u' (t i.succ)‖ ≤
          2 * ‖h r - h_disc i‖ := fun r ↦ by
        rw [hh_samp i]
        change ‖f r - f (t i.succ)‖ + ‖u' r - u' (t i.succ)‖ ≤
          2 * max ‖f r - f (t i.succ)‖ ‖u' r - u' (t i.succ)‖
        linarith [le_max_left ‖f r - f (t i.succ)‖ ‖u' r - u' (t i.succ)‖,
          le_max_right ‖f r - f (t i.succ)‖ ‖u' r - u' (t i.succ)‖]
      have hi3 : IntervalIntegrable (fun r ↦ ‖f r - f (t i.succ)‖ + ‖u' r - u' (t i.succ)‖)
          volume (t i.castSucc) (t i.succ) :=
        (hf_ii.sub intervalIntegrable_const).norm.add
          (hu'_ii.sub intervalIntegrable_const).norm
      have hi4 : IntervalIntegrable (fun r ↦ 2 * ‖h r - h_disc i‖) volume
          (t i.castSucc) (t i.succ) := by
        have hh_ii : IntervalIntegrable h volume (t i.castSucc) (t i.succ) :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr
            (hh_ab.mono_set (Set.Icc_subset_Icc (ht_mem i.castSucc).1 (ht_mem i.succ).2))
        exact (hh_ii.sub intervalIntegrable_const).norm.const_mul 2
      have h_int_2 := intervalIntegral.integral_mono_on hle hi3 hi4 fun r _ ↦ h_norm_prod r
      rw [intervalIntegral.integral_add (hf_ii.sub intervalIntegrable_const).norm
          (hu'_ii.sub intervalIntegrable_const).norm,
        intervalIntegral.integral_const_mul] at h_int_2
      linarith
    calc ∑ i : Fin n, ∫ r in t i.castSucc..t i.succ, ‖f r - f_disc i‖
        ≤ ∑ i : Fin n, 2 * ∫ r in t i.castSucc..t i.succ, ‖h r - h_disc i‖ :=
          Finset.sum_le_sum fun i _ ↦ hi_bd i
      _ = 2 * ∑ i : Fin n, ∫ r in t i.castSucc..t i.succ, ‖h r - h_disc i‖ := by
          rw [Finset.mul_sum]
      _ ≤ 2 * (ε₁ / 2) := by gcongr
      _ = ε₁ := by ring
      _ ≤ ε := (min_le_left _ _).trans (half_le_self hε.le)
  have hdisc : IsIntervalEpsDiscretization f T ε t f_disc := by
    rw [isIntervalEpsDiscretization_iff]
    refine ⟨ht0 ▸ ha_pos.le, ht0 ▸ hγ_eps.trans (half_le_self hε.le), ht_mono,
      ht_last.trans hbT.le, hstep_eps, ?_, hint_f⟩
    dsimp [b] at ht_gap
    have hε1 : ε₁ / 2 ≤ ε / 2 := (half_le_self hε₁_pos.le).trans (min_le_left _ _)
    linarith [ht_gap, hγ_eps, hε1]
  have hu_init : ‖u_disc 0 - u₀‖ < ε := by
    have ha_Icc : a ∈ Set.Icc 0 T := ⟨ha_pos.le, (hab.trans hbT).le⟩
    have ha_dist : dist a 0 < δ₀ := by
      dsimp [a]; rw [Real.dist_eq, sub_zero, abs_of_pos ha_pos]; exact hγ_δ0
    dsimp [u_disc]
    rw [ht0, ← hu.initial, ← dist_eq_norm]
    exact (hδ₀ a ha_Icc ha_dist).trans (half_lt_self hε)
  have hchain : IsImplicitEulerChain A f_disc t u_disc := by
    rw [isImplicitEulerChain_iff_div ht_mono]
    intro i
    have hnot : t i.succ ∉ S := ht_avoid i
    have hi_mem : t i.succ ∈ Set.Ioo 0 T := ht_Ioo i.succ
    have hmemA : f (t i.succ) - u' (t i.succ) ∈ A (u (t i.succ)) := by
      by_contra hnotA; exact hnot ⟨hi_mem, hnotA⟩
    have heq : f_disc i - (stepSize t i)⁻¹ • (u_disc i.succ - u_disc i.castSucc) =
        f (t i.succ) - u' (t i.succ) := by
      dsimp [f_disc, u_disc]; abel
    rwa [heq]
  refine ⟨n, t, f_disc, u_disc, hdisc, hu_init, hchain, fun r hr ↦ ?_⟩
  obtain ⟨k, hk_app, hk_le, _, hk_cases⟩ :=
    exists_node_of_mem_Icc ht_mono hε.le hstep_eps u_disc hr
  rw [hk_app]
  rcases hk_cases with ⟨rfl, rfl⟩ | ⟨i, rfl, hi_Ioc⟩
  · simpa [u_disc] using hε
  · have hr_Icc : r ∈ Set.Icc 0 T := hab_Icc ⟨(ht_mem 0).1.trans hr.1, hr.2.trans (ht_mem _).2⟩
    have hti_Icc : t i.succ ∈ Set.Icc 0 T := hab_Icc (ht_mem i.succ)
    have hdist : dist r (t i.succ) < δ_u := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hi_Ioc.2), neg_sub]
      have h1 : t i.succ - r ≤ stepSize t i := by rw [stepSize_apply]; linarith [hi_Ioc.1]
      exact h1.trans_lt (hstep_δu i)
    rw [← dist_eq_norm]
    exact (hδu r hr_Icc (t i.succ) hti_Icc hdist).trans (half_lt_self hε)

/-- Every global strong solution of an arbitrary operator `A` on `[0, ∞)` with locally integrable
forcing `f` is a global mild solution. -/
theorem IsGlobalStrongSolution.isGlobalMildSolution {A : E → Set E} {f : ℝ → E}
    (hf : ∀ a > 0, IntegrableOn f (Set.Icc 0 a)) {u₀ : E} {u : ℝ → E}
    (hu : IsGlobalStrongSolution A f u₀ u) :
    IsGlobalMildSolution A f u₀ u :=
  fun _ ha ↦ (hu.isStrongSolutionOn _).isMildSolutionOn ha (hf _ ha)

/-- Every classical solution on `[0, T]` (`0 < T`) in a Banach space with integrable forcing `f`
is a mild solution on `[0, T]`. -/
theorem IsClassicalSolutionOn.isMildSolutionOn [CompleteSpace E] {A : E → Set E} {f : ℝ → E}
    {T : ℝ} (hT : 0 < T) (hf : IntegrableOn f (Set.Icc 0 T)) {u₀ : E} {u : ℝ → E}
    (hu : IsClassicalSolutionOn A f T u₀ u) :
    IsMildSolutionOn A f T u₀ u :=
  hu.isStrongSolutionOn.isMildSolutionOn hT hf

/-- Every global classical solution on `[0, ∞)` in a Banach space with locally integrable forcing
`f` is a global mild solution. -/
theorem IsGlobalClassicalSolution.isGlobalMildSolution [CompleteSpace E] {A : E → Set E}
    {f : ℝ → E} (hf : ∀ a > 0, IntegrableOn f (Set.Icc 0 a)) {u₀ : E} {u : ℝ → E}
    (hu : IsGlobalClassicalSolution A f u₀ u) :
    IsGlobalMildSolution A f u₀ u :=
  hu.isGlobalStrongSolution.isGlobalMildSolution hf

/-- Under accretivity and a cone-invariant range condition `HasRangeConditionOn A C`, every
strong solution is also a sampled mild solution on `[0, T]`. -/
theorem IsStrongSolutionOn.isSampledMildSolutionOn_of_hasRangeConditionOn
    {A : E → Set E} (hA : IsAccretive A) {C : Set E} (hRC : HasRangeConditionOn A C)
    (hC : ∀ ⦃x y : E⦄, x ∈ C → y ∈ C → ∀ ⦃r : ℝ⦄, 0 < r → x + r • y ∈ C)
    {f : ℝ → E} {T : ℝ} (hT : 0 < T) (hf : IntegrableOn f (Set.Icc 0 T))
    {u₀ : E} (hu₀C : u₀ ∈ C) (hfC : ∀ᵐ r ∂volume.restrict (Set.Icc 0 T), f r ∈ C)
    {u : ℝ → E} (hu : IsStrongSolutionOn A f T u₀ u) :
    IsSampledMildSolutionOn A f T u₀ u := by
  obtain ⟨_, hw, _⟩ := hu.exists_weakDeriv
  have := hw.completeSpace
  obtain ⟨v, hv, _, huniq⟩ := existsUnique_sampledMildSolutionOn_of_hasRangeConditionOn hA hRC hC hT
    hf hu₀C (hu.initial ▸ hu.mem_closure_dom (r := 0) ⟨le_rfl, hT.le⟩) hfC
  exact hv.congr_eqOn hT.le ((huniq u (hu.isMildSolutionOn hT hf)).symm)

/-- Under $m$-accretivity, every strong solution is a sampled mild solution on `[0, T]`. -/
theorem IsStrongSolutionOn.isSampledMildSolutionOn_of_isMAccretive
    {A : E → Set E} (hA : IsMAccretive A) {f : ℝ → E} {T : ℝ} (hT : 0 < T)
    (hf : IntegrableOn f (Set.Icc 0 T)) {u₀ : E} {u : ℝ → E}
    (hu : IsStrongSolutionOn A f T u₀ u) :
    IsSampledMildSolutionOn A f T u₀ u :=
  hu.isSampledMildSolutionOn_of_hasRangeConditionOn hA.isAccretive hA.hasRangeConditionOn_univ
    (fun _ _ _ _ _ _ ↦ Set.mem_univ _) hT hf (Set.mem_univ u₀) (ae_of_all _ fun _ ↦ Set.mem_univ _)

/-- Under accretivity and a cone-invariant range condition `HasRangeConditionOn A C`, every
global strong solution is a global sampled mild solution on `[0, ∞)`. -/
theorem IsGlobalStrongSolution.isGlobalSampledMildSolution_of_hasRangeConditionOn
    {A : E → Set E} (hA : IsAccretive A) {C : Set E} (hRC : HasRangeConditionOn A C)
    (hC : ∀ ⦃x y : E⦄, x ∈ C → y ∈ C → ∀ ⦃r : ℝ⦄, 0 < r → x + r • y ∈ C)
    {f : ℝ → E} (hf : ∀ a > 0, IntegrableOn f (Set.Icc 0 a))
    {u₀ : E} (hu₀C : u₀ ∈ C) (hfC : ∀ a > 0, ∀ᵐ r ∂volume.restrict (Set.Icc 0 a), f r ∈ C)
    {u : ℝ → E} (hu : IsGlobalStrongSolution A f u₀ u) :
    IsGlobalSampledMildSolution A f u₀ u := fun _ ha ↦
  (hu.isStrongSolutionOn _).isSampledMildSolutionOn_of_hasRangeConditionOn hA hRC hC ha (hf _ ha)
    hu₀C (hfC _ ha)

/-- Under $m$-accretivity, every global strong solution is a global sampled mild solution on
`[0, ∞)`. -/
theorem IsGlobalStrongSolution.isGlobalSampledMildSolution_of_isMAccretive
    {A : E → Set E} (hA : IsMAccretive A) {f : ℝ → E}
    (hf : ∀ a > 0, IntegrableOn f (Set.Icc 0 a)) {u₀ : E} {u : ℝ → E}
    (hu : IsGlobalStrongSolution A f u₀ u) :
    IsGlobalSampledMildSolution A f u₀ u := fun _ ha ↦
  (hu.isStrongSolutionOn _).isSampledMildSolutionOn_of_isMAccretive hA ha (hf _ ha)

end Compatibility

/-! ### Regularity of mild solutions for closed continuous operators -/

section ContinuityHelpers

variable {E : Type*} [NormedAddCommGroup E]

private lemma finite_subcover_ball_dist_lt {L : E → E} {D K : Set E}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hKD : K ⊆ D) (hL : ContinuousOn L D)
    {η₁ : ℝ} (hη₁ : 0 < η₁) :
    ∃ ρ > 0, ∀ z ∈ K, ∀ y ∈ D, dist y z < ρ → ‖L y - L z‖ < 2 * η₁ := by
  have hx_r : ∀ x : K, ∃ rx > 0, ∀ y ∈ D, dist y x < rx → dist (L y) (L x) < η₁ := fun x ↦
    Metric.continuousWithinAt_iff.mp (hL x (hKD x.property)) η₁ hη₁
  choose rx hrx_pos hrx using hx_r
  have hcov : K ⊆ ⋃ x : K, Metric.ball (x : E) (rx x / 2) := fun z hz ↦
    Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hrx_pos ⟨z, hz⟩))⟩
  obtain ⟨t_cov, ht_cov⟩ := hK_comp.elim_finite_subcover
    (fun x : K ↦ Metric.ball (x : E) (rx x / 2)) (fun _ ↦ isOpen_ball) hcov
  obtain ⟨z₀, hz₀⟩ := hK_ne
  have hz₀_cov : z₀ ∈ ⋃ x ∈ t_cov, Metric.ball (x : E) (rx x / 2) := ht_cov hz₀
  simp only [Set.mem_iUnion, exists_prop] at hz₀_cov
  obtain ⟨x₀, hx₀, _⟩ := hz₀_cov
  have ht_ne : t_cov.Nonempty := ⟨x₀, hx₀⟩
  let ρ : ℝ := t_cov.inf' ht_ne (fun x ↦ rx x / 2)
  have hρ_pos : 0 < ρ := (Finset.lt_inf'_iff ht_ne).mpr fun x _ ↦ half_pos (hrx_pos x)
  refine ⟨ρ, hρ_pos, fun z hz y hyD hyz ↦ ?_⟩
  have hz_cov := ht_cov hz
  simp only [Set.mem_iUnion, exists_prop] at hz_cov
  obtain ⟨x, hx, hzx⟩ := hz_cov
  have hρ_le : ρ ≤ rx x / 2 := Finset.inf'_le (fun x ↦ rx x / 2) hx
  have hzx' : dist z x < rx x := (Metric.mem_ball.mp hzx).trans (half_lt_self (hrx_pos x))
  have hyx : dist y x < rx x := calc
    dist y x ≤ dist y z + dist z x := dist_triangle y z x
    _ < ρ + rx x / 2 := add_lt_add hyz (Metric.mem_ball.mp hzx)
    _ ≤ rx x / 2 + rx x / 2 := by gcongr
    _ = rx x := add_halves _
  have hLy := hrx x y hyD hyx
  have hLz := hrx x z (hKD hz) hzx'
  rw [← dist_eq_norm]
  exact (dist_triangle_right (L y) (L z) (L x)).trans_lt (by linarith)

private lemma eulerChain_telescope {n : ℕ} (u_disc : Fin (n + 1) → E)
    (m : ℕ) (hm : m ≤ n) :
    u_disc ⟨m, Nat.lt_succ_of_le hm⟩ - u_disc 0 =
      ∑ j : Fin m, (u_disc ⟨j.val + 1, by omega⟩ - u_disc ⟨j.val, by omega⟩) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih (Nat.le_of_lt hm)]
    have h0 : (u_disc ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hm)⟩ - u_disc 0) +
        (u_disc ⟨m + 1, Nat.lt_succ_of_le hm⟩ -
          u_disc ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hm)⟩) =
        u_disc ⟨m + 1, Nat.lt_succ_of_le hm⟩ - u_disc 0 := by abel
    exact h0.symm

private lemma integral_telescope [NormedSpace ℝ E] {n : ℕ} {t : Fin (n + 1) → ℝ} {g : ℝ → E}
    (hg : ∀ j k : Fin (n + 1), IntervalIntegrable g volume (t j) (t k))
    (m : ℕ) (hm : m ≤ n) :
    ∫ τ in t 0..t ⟨m, Nat.lt_succ_of_le hm⟩, g τ =
      ∑ j : Fin m, ∫ τ in t ⟨j.val, by omega⟩..t ⟨j.val + 1, by omega⟩, g τ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih (Nat.le_of_lt hm)]
    symm
    exact intervalIntegral.integral_add_adjacent_intervals (hg 0 ⟨m, by omega⟩)
      (hg ⟨m, by omega⟩ ⟨m + 1, Nat.lt_succ_of_le hm⟩)

end ContinuityHelpers

section ContinuityRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Bochner integral equation for mild solutions of closed continuous operators**: if
`D : Set E` is closed, `ContinuousOn L D`, `f` is integrable on `[0, T]` (`0 < T`), and `u` is a
mild solution of `ofPartFun D L` on `[0, T]`, then
`u r = u₀ + ∫ τ in 0..r, (f τ - L (u τ))` for every `r ∈ [0, T]`. -/
theorem eq_add_intervalIntegral_sub_of_isMildSolutionOn_of_continuousOn
    {D : Set E} (hD : IsClosed D) {L : E → E} (hL : ContinuousOn L D)
    {f : ℝ → E} {T : ℝ} (hT : 0 < T) (hf : IntegrableOn f (Set.Icc 0 T))
    {u₀ : E} {u : ℝ → E} (hu : IsMildSolutionOn (ofPartFun D L) f T u₀ u) :
    ∀ r ∈ Set.Icc 0 T, u r = u₀ + ∫ τ in (0 : ℝ)..r, (f τ - L (u τ)) := by
  have hu_D : ∀ s ∈ Set.Icc 0 T, u s ∈ D := fun s hs ↦ by
    have hmem := hu.mem_closure_dom hT s hs
    rwa [dom_ofPartFun, hD.closure_eq] at hmem
  let g : ℝ → E := fun τ ↦ f τ - L (u τ)
  have hLu_cont : ContinuousOn (fun τ ↦ L (u τ)) (Set.Icc 0 T) :=
    hL.comp hu.continuousOn hu_D
  have hg_int : IntegrableOn g (Set.Icc 0 T) :=
    hf.sub (hLu_cont.integrableOn_compact isCompact_Icc)
  have hg_ii : IntervalIntegrable g volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hg_int
  have hf_ii_full : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hf
  let P : ℝ → E := fun t ↦ ∫ τ in (0 : ℝ)..t, g τ
  have hP_cont : ContinuousOn P (Set.Icc 0 T) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' hg_ii left_mem_uIcc
    rwa [Set.uIcc_of_le hT.le] at h1
  have hIoo_eq : ∀ r ∈ Set.Ioo 0 T, u r = u₀ + P r := fun r hr ↦ by
    refine eq_of_forall_dist_le fun η hη ↦ ?_
    rw [dist_eq_norm]
    let K : Set E := u '' Set.Icc 0 T
    let η₁ : ℝ := η / (8 * (T + 1))
    have hη₁ : 0 < η₁ := by positivity
    obtain ⟨ρ, hρ_pos, hρ⟩ := finite_subcover_ball_dist_lt
      (isCompact_Icc.image_of_continuousOn hu.continuousOn)
      ⟨u 0, ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩⟩ (Set.image_subset_iff.mpr hu_D) hL hη₁
    obtain ⟨δ_P, hδP_pos, hδP⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hP_cont) (η / 8) (by positivity)
    let ε : ℝ := min (min (r / 2) ((T - r) / 2)) (min (ρ / 2) (min (δ_P / 2) (η / 8)))
    have hε_pos : 0 < ε := by
      have h1 : 0 < r := hr.1
      have h2 : 0 < T - r := sub_pos.mpr hr.2
      positivity
    have hε_r : ε < r := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr.1)
    have hε_Tr : ε < T - r := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt
      (half_lt_self (sub_pos.mpr hr.2))
    have hε_ρ : ε < ρ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt
      (half_lt_self hρ_pos)
    have hε_δP : ε < δ_P := ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _))).trans_lt (half_lt_self hδP_pos)
    have hε_η : ε ≤ η / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _))
    obtain ⟨n, t, f_disc, u_disc, hdisc, hu0_dist, hchain, hu_app⟩ := hu.approx hε_pos
    have hr_t : r ∈ Set.Icc (t 0) (t (Fin.last n)) :=
      ⟨hdisc.first_le.trans hε_r.le, by linarith [hdisc.gap_le, hε_Tr]⟩
    obtain ⟨k, hk_app, hk_le, hk_eps, hk_cases⟩ :=
      exists_node_of_mem_Icc hdisc.strictMono hε_pos.le hdisc.stepSize_le u_disc hr_t
    rcases hk_cases with ⟨rfl, hr_t0⟩ | ⟨i₀, rfl, hi₀_Ioc⟩
    · exfalso; linarith [hdisc.first_le, hε_r]
    · have hk_val : i₀.succ.val ≤ n := Nat.lt_succ_iff.mp i₀.succ.isLt
      have h_step_eq : ∀ j : Fin n, u_disc j.succ - u_disc j.castSucc =
          ∫ τ in t j.castSucc..t j.succ, (f_disc j - L (u_disc j.succ)) := fun j ↦ by
        obtain ⟨v, hv, hstep⟩ := hchain j
        have hv' : u_disc j.succ ∈ D ∧ v = L (u_disc j.succ) := mem_ofPartFun_iff.mp hv
        have hdiff : u_disc j.succ - u_disc j.castSucc =
            stepSize t j • (f_disc j - L (u_disc j.succ)) := by
          rw [smul_sub, ← hv'.2]; exact eq_sub_of_add_eq hstep
        rw [hdiff, intervalIntegral.integral_const, ← stepSize_apply]
      have h_step_err : ∀ j : Fin n,
          ‖(u_disc j.succ - u_disc j.castSucc) - ∫ τ in t j.castSucc..t j.succ, g τ‖ ≤
            (∫ τ in t j.castSucc..t j.succ, ‖f τ - f_disc j‖) +
              stepSize t j * (2 * η₁) := fun j ↦ by
        have hpos : 0 < stepSize t j := stepSize_pos hdisc.strictMono j
        have hle : t j.castSucc ≤ t j.succ := (hdisc.strictMono (Fin.castSucc_lt_succ (i := j))).le
        have h_sub_ii : IntervalIntegrable g volume (t j.castSucc) (t j.succ) :=
          hg_ii.mono_set (by
            rw [Set.uIcc_of_le hT.le]
            exact Set.uIcc_subset_Icc (hdisc.mem_Icc _) (hdisc.mem_Icc _))
        have h_cst_ii : IntervalIntegrable (fun _ ↦ f_disc j - L (u_disc j.succ)) volume
            (t j.castSucc) (t j.succ) := intervalIntegrable_const
        rw [h_step_eq j, ← intervalIntegral.integral_sub h_cst_ii h_sub_ii]
        have hf_norm_ii : IntervalIntegrable (fun τ ↦ ‖f τ - f_disc j‖) volume
            (t j.castSucc) (t j.succ) :=
          ((hf_ii_full.mono_set (by
            rw [Set.uIcc_of_le hT.le]
            exact Set.uIcc_subset_Icc (hdisc.mem_Icc _) (hdisc.mem_Icc _))).sub
              intervalIntegrable_const).norm
        have h_pt : ∀ τ ∈ Set.Ioo (t j.castSucc) (t j.succ),
            ‖(f_disc j - L (u_disc j.succ)) - g τ‖ ≤ ‖f τ - f_disc j‖ + 2 * η₁ :=
          fun τ hτ ↦ by
            have hτ_Ioc : τ ∈ Set.Ioc (t j.castSucc) (t j.succ) := Set.Ioo_subset_Ioc_self hτ
            dsimp [g]
            have htri : ‖(f_disc j - L (u_disc j.succ)) - (f τ - L (u τ))‖ ≤
                ‖f τ - f_disc j‖ + ‖L (u_disc j.succ) - L (u τ)‖ := by
              calc ‖(f_disc j - L (u_disc j.succ)) - (f τ - L (u τ))‖
                  = ‖(f_disc j - f τ) - (L (u_disc j.succ) - L (u τ))‖ := by congr 1; abel
                _ ≤ ‖f_disc j - f τ‖ + ‖L (u_disc j.succ) - L (u τ)‖ := norm_sub_le _ _
                _ = ‖f τ - f_disc j‖ + ‖L (u_disc j.succ) - L (u τ)‖ := by rw [norm_sub_rev]
            have hτ_t : τ ∈ Set.Icc (t 0) (t (Fin.last n)) :=
              ⟨(hdisc.strictMono.monotone (Fin.zero_le _)).trans hτ_Ioc.1.le,
                hτ_Ioc.2.trans (hdisc.strictMono.monotone (Fin.le_last _))⟩
            have hτ_Icc : τ ∈ Set.Icc 0 T := ⟨(hdisc.mem_Icc 0).1.trans hτ_t.1,
              hτ_t.2.trans (hdisc.mem_Icc (Fin.last n)).2⟩
            have h_dist : dist (u_disc j.succ) (u τ) < ρ := by
              rw [← piecewiseConstApprox_of_mem_Ioc hdisc.strictMono u_disc hτ_Ioc,
                dist_comm, dist_eq_norm]
              exact (hu_app τ hτ_t).trans hε_ρ
            have huD : u_disc j.succ ∈ D := by
              obtain ⟨v, hv, _⟩ := hchain j
              exact (mem_ofPartFun_iff.mp hv).1
            exact htri.trans (by linarith [hρ (u τ) ⟨τ, hτ_Icc, rfl⟩ (u_disc j.succ) huD h_dist])
        have h_norm_int :
            ‖∫ τ in t j.castSucc..t j.succ, ((f_disc j - L (u_disc j.succ)) - g τ)‖ ≤
              ∫ τ in t j.castSucc..t j.succ, ‖(f_disc j - L (u_disc j.succ)) - g τ‖ :=
          intervalIntegral.norm_integral_le_integral_norm hle
        have h_mono := intervalIntegral.integral_mono_on_of_le_Ioo hle
          (h_cst_ii.sub h_sub_ii).norm (hf_norm_ii.add intervalIntegrable_const) h_pt
        rw [intervalIntegral.integral_add hf_norm_ii intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul, ← stepSize_apply] at h_mono
        exact h_norm_int.trans h_mono
      have h_tele_u : u_disc i₀.succ - u_disc 0 =
          ∑ j : Fin i₀.succ.val,
            (u_disc ⟨j.val + 1, by omega⟩ - u_disc ⟨j.val, by omega⟩) :=
        eulerChain_telescope u_disc i₀.succ.val hk_val
      have h_tele_P : P (t i₀.succ) - P (t 0) =
          ∑ j : Fin i₀.succ.val,
            ∫ τ in t ⟨j.val, by omega⟩..t ⟨j.val + 1, by omega⟩, g τ := by
        have hg_nodes : ∀ a b : Fin (n + 1), IntervalIntegrable g volume (t a) (t b) :=
          fun a b ↦ hg_ii.mono_set (by
            rw [Set.uIcc_of_le hT.le]
            exact Set.uIcc_subset_Icc (hdisc.mem_Icc a) (hdisc.mem_Icc b))
        have h_adj := (integral_telescope hg_nodes i₀.succ.val hk_val).symm
        change (∑ j : Fin i₀.succ.val,
            ∫ τ in t ⟨j.val, by omega⟩..t ⟨j.val + 1, by omega⟩, g τ) =
            ∫ τ in t 0..t i₀.succ, g τ at h_adj
        rw [h_adj]
        dsimp [P]
        rw [intervalIntegral.integral_interval_sub_left
          (hg_ii.mono_set (by
            rw [Set.uIcc_of_le hT.le]
            exact Set.uIcc_subset_Icc ⟨le_rfl, hT.le⟩ (hdisc.mem_Icc _)))
          (hg_ii.mono_set (by
            rw [Set.uIcc_of_le hT.le]
            exact Set.uIcc_subset_Icc ⟨le_rfl, hT.le⟩ (hdisc.mem_Icc 0)))]
      have h_norm_tele : ‖(u_disc i₀.succ - u_disc 0) - (P (t i₀.succ) - P (t 0))‖ ≤
          ε + (t i₀.succ - t 0) * (2 * η₁) := by
        rw [h_tele_u, h_tele_P, ← Finset.sum_sub_distrib]
        refine (norm_sum_le Finset.univ _).trans ?_
        have hsum_bd : ∑ j : Fin i₀.succ.val,
            ‖(u_disc ⟨j.val + 1, by omega⟩ - u_disc ⟨j.val, by omega⟩) -
              ∫ τ in t ⟨j.val, by omega⟩..t ⟨j.val + 1, by omega⟩, g τ‖ ≤
            ∑ j : Fin i₀.succ.val,
              ((∫ τ in t ⟨j.val, by omega⟩..t ⟨j.val +
                  1, by omega⟩, ‖f τ - f_disc ⟨j.val, by omega⟩‖) +
                stepSize t ⟨j.val, by omega⟩ * (2 * η₁)) :=
          Finset.sum_le_sum fun j _ ↦ h_step_err ⟨j.val, by omega⟩
        let emb : Fin i₀.succ.val ↪ Fin n := ⟨fun j ↦ ⟨j.val, by omega⟩, fun a b h ↦ by
          ext; exact Fin.mk.inj h⟩
        have h1 : (∑ j : Fin i₀.succ.val, ∫ τ in t ⟨j.val, by omega⟩..t ⟨j.val + 1, by omega⟩,
            ‖f τ - f_disc ⟨j.val, by omega⟩‖) ≤ ε := by
          have h_eq : (∑ j : Fin i₀.succ.val,
              ∫ τ in t ⟨j.val, by omega⟩..t ⟨j.val +
                  1, by omega⟩, ‖f τ - f_disc ⟨j.val, by omega⟩‖) =
              ∑ j : Fin i₀.succ.val,
                ∫ τ in t (emb j).castSucc..t (emb j).succ, ‖f τ - f_disc (emb j)‖ := rfl
          rw [h_eq, ← Finset.sum_map Finset.univ emb
            (fun i ↦ ∫ τ in t i.castSucc..t i.succ, ‖f τ - f_disc i‖)]
          refine (Finset.sum_le_univ_sum_of_nonneg fun i ↦ ?_).trans hdisc.integral_err_le
          exact intervalIntegral.integral_nonneg
            (hdisc.strictMono (Fin.castSucc_lt_succ (i := i))).le fun _ _ ↦ norm_nonneg _
        have h2 : (∑ j : Fin i₀.succ.val, stepSize t ⟨j.val, by omega⟩ * (2 * η₁)) =
            (t i₀.succ - t 0) * (2 * η₁) := by
          rw [← Finset.sum_mul]
          have hsum_s : ∑ j : Fin i₀.succ.val, stepSize t ⟨j.val, by omega⟩ = t i₀.succ - t 0 := by
            have heq : ∑ j : Fin i₀.succ.val, stepSize t ⟨j.val, by omega⟩ =
                ∑ j : Fin i₀.succ.val, (t ⟨j.val + 1, by omega⟩ - t ⟨j.val, by omega⟩) := rfl
            rw [heq]
            exact (eulerChain_telescope t i₀.succ.val hk_val).symm
          rw [hsum_s]
        rw [Finset.sum_add_distrib] at hsum_bd
        linarith
      have hT_bd : (t i₀.succ - t 0) * (2 * η₁) ≤ η / 4 := by
        have hlen : t i₀.succ - t 0 ≤ T := by linarith [(hdisc.mem_Icc i₀.succ).2, hdisc.1]
        calc (t i₀.succ - t 0) * (2 * η₁) ≤ T * (2 * η₁) :=
              mul_le_mul_of_nonneg_right hlen (by positivity)
          _ = (η / 4) * (T / (T + 1)) := by dsimp [η₁]; field_simp; ring
          _ ≤ (η / 4) * 1 :=
              mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith))
                (by positivity)
          _ = η / 4 := by ring
      have hur_k : ‖u r - u_disc i₀.succ‖ < ε := by
        rw [← piecewiseConstApprox_of_mem_Ioc hdisc.strictMono u_disc hi₀_Ioc]
        exact hu_app r hr_t
      have hPt0 : ‖P (t 0)‖ < η / 8 := by
        have hd : dist (t 0) 0 < δ_P := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hdisc.1]; exact hdisc.first_le.trans_lt hε_δP
        simpa [P, dist_eq_norm] using hδP (t 0) (hdisc.mem_Icc 0) 0 ⟨le_rfl, hT.le⟩ hd
      have hPtk : ‖P (t i₀.succ) - P r‖ < η / 8 := by
        have hd : dist (t i₀.succ) r < δ_P := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hk_le)]; exact hk_eps.trans_lt hε_δP
        simpa [dist_eq_norm] using hδP (t i₀.succ) (hdisc.mem_Icc i₀.succ) r
          ⟨hr.1.le, hr.2.le⟩ hd
      have htri : ‖u r - (u₀ + P r)‖ ≤
          ‖u r - u_disc i₀.succ‖ + ‖(u_disc i₀.succ - u_disc 0) - (P (t i₀.succ) - P (t 0))‖ +
            ‖u_disc 0 - u₀‖ + ‖P (t i₀.succ) - P r‖ + ‖P (t 0)‖ := by
        have hid : u r - (u₀ + P r) = (u r - u_disc i₀.succ) +
            ((u_disc i₀.succ - u_disc 0) - (P (t i₀.succ) - P (t 0))) +
            (u_disc 0 - u₀) + (P (t i₀.succ) - P r) - P (t 0) := by abel
        rw [hid]
        have h1 := norm_sub_le ((u r - u_disc i₀.succ) +
          ((u_disc i₀.succ - u_disc 0) - (P (t i₀.succ) - P (t 0))) +
          (u_disc 0 - u₀) + (P (t i₀.succ) - P r)) (P (t 0))
        have h2 := norm_add_le ((u r - u_disc i₀.succ) +
          ((u_disc i₀.succ - u_disc 0) - (P (t i₀.succ) - P (t 0))) + (u_disc 0 - u₀))
          (P (t i₀.succ) - P r)
        have h3 := norm_add_le ((u r - u_disc i₀.succ) +
          ((u_disc i₀.succ - u_disc 0) - (P (t i₀.succ) - P (t 0)))) (u_disc 0 - u₀)
        have h4 := norm_add_le (u r - u_disc i₀.succ)
          ((u_disc i₀.succ - u_disc 0) - (P (t i₀.succ) - P (t 0)))
        linarith
      linarith
  have hIcc_eq : Set.EqOn u (fun r ↦ u₀ + P r) (Set.Icc 0 T) :=
    Set.EqOn.of_subset_closure (fun r hr ↦ hIoo_eq r hr) hu.continuousOn
      (continuousOn_const.add hP_cont) Set.Ioo_subset_Icc_self (closure_Ioo hT.ne).ge
  exact fun r hr ↦ hIcc_eq hr

/-- **Continuous-operator mild-to-strong regularity**: under the hypotheses of
`eq_add_intervalIntegral_sub_of_isMildSolutionOn_of_continuousOn`, any mild solution of
`ofPartFun D L` on `[0, T]` (`0 < T`) is a strong solution on `[0, T]`. -/
theorem isStrongSolutionOn_of_isMildSolutionOn_of_continuousOn
    {D : Set E} (hD : IsClosed D) {L : E → E} (hL : ContinuousOn L D)
    {f : ℝ → E} {T : ℝ} (hT : 0 < T) (hf : IntegrableOn f (Set.Icc 0 T))
    {u₀ : E} {u : ℝ → E} (hu : IsMildSolutionOn (ofPartFun D L) f T u₀ u) :
    IsStrongSolutionOn (ofPartFun D L) f T u₀ u := by
  have hu_D : ∀ s ∈ Set.Icc 0 T, u s ∈ D := fun s hs ↦ by
    have hmem := hu.mem_closure_dom hT s hs
    rwa [dom_ofPartFun, hD.closure_eq] at hmem
  have heq := eq_add_intervalIntegral_sub_of_isMildSolutionOn_of_continuousOn hD hL hT hf hu
  let g : ℝ → E := fun τ ↦ f τ - L (u τ)
  have hg_int : IntegrableOn g (Set.Ioo 0 T) :=
    (hf.sub ((hL.comp hu.continuousOn hu_D).integrableOn_compact isCompact_Icc)).mono_set
      Set.Ioo_subset_Icc_self
  have hweak_g : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
      (fun r ↦ u₀ + ∫ τ in (0 : ℝ)..r, g τ) g 1 := by
    have h1 := (TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Set.Ioo 0 T, isOpen_Ioo⟩)
      (v := 1) u₀).add (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hg_int)
    exact h1.congr_ae_deriv (EventuallyEq.of_eq (zero_add g))
  have hweak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ u g 1 :=
    hweak_g.congr_ae ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun r hr ↦
      (heq r (Set.Ioo_subset_Icc_self hr)).symm))
  refine ⟨fun r hr ↦ subset_closure ((dom_ofPartFun D L).symm ▸ hu_D r hr), hu.continuousOn,
    hu.initial, g, hweak, (ae_restrict_iff' measurableSet_Ioo).mpr
      (Eventually.of_forall fun r hr ↦ ?_)⟩
  rw [mem_ofPartFun_iff]
  exact ⟨hu_D r (Set.Ioo_subset_Icc_self hr), by dsimp [g]; abel⟩

/-- **Continuous-operator mild-to-classical regularity**: if `D` is closed, `ContinuousOn L D`,
`IntegrableOn f (Set.Icc 0 T)` (`0 < T`), and `ContinuousOn f (Set.Ioo 0 T)`, then any mild
solution of `ofPartFun D L` on `[0, T]` is a classical solution on `[0, T]`. -/
theorem isClassicalSolutionOn_of_isMildSolutionOn_of_continuousOn
    {D : Set E} (hD : IsClosed D) {L : E → E} (hL : ContinuousOn L D)
    {f : ℝ → E} {T : ℝ} (hT : 0 < T) (hf : IntegrableOn f (Set.Icc 0 T))
    (hf_cont : ContinuousOn f (Set.Ioo 0 T))
    {u₀ : E} {u : ℝ → E} (hu : IsMildSolutionOn (ofPartFun D L) f T u₀ u) :
    IsClassicalSolutionOn (ofPartFun D L) f T u₀ u := by
  have hu_D : ∀ s ∈ Set.Icc 0 T, u s ∈ D := fun s hs ↦ by
    have hmem := hu.mem_closure_dom hT s hs
    rwa [dom_ofPartFun, hD.closure_eq] at hmem
  have heq := eq_add_intervalIntegral_sub_of_isMildSolutionOn_of_continuousOn hD hL hT hf hu
  let g : ℝ → E := fun τ ↦ f τ - L (u τ)
  have hg_int : IntegrableOn g (Set.Icc 0 T) :=
    hf.sub ((hL.comp hu.continuousOn hu_D).integrableOn_compact isCompact_Icc)
  have hg_cont : ContinuousOn g (Set.Ioo 0 T) :=
    hf_cont.sub (hL.comp (hu.continuousOn.mono Set.Ioo_subset_Icc_self)
      fun s hs ↦ hu_D s (Set.Ioo_subset_Icc_self hs))
  have hderiv : ∀ r ∈ Set.Ioo 0 T, HasDerivAt u (g r) r := fun r hr ↦ by
    have hg_ii : IntervalIntegrable g volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1.le).mpr
        (hg_int.mono_set (Set.Icc_subset_Icc_right hr.2.le))
    have hcont_at : ContinuousAt g r := hg_cont.continuousAt (isOpen_Ioo.mem_nhds hr)
    have hsm : StronglyMeasurableAtFilter g (𝓝 r) volume :=
      hg_cont.stronglyMeasurableAtFilter isOpen_Ioo r hr
    have hftc := (intervalIntegral.integral_hasDerivAt_right hg_ii hsm hcont_at).const_add u₀
    refine hftc.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hr)
      fun s hs ↦ ?_)
    exact heq s (Set.Ioo_subset_Icc_self hs)
  have hcd : ContDiffOn ℝ 1 u (Set.Ioo 0 T) := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun r hr ↦ (hderiv r hr).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (contDiffOn_zero (𝕜 := ℝ)).mpr (hg_cont.congr fun r hr ↦ (hderiv r hr).deriv)
  refine ⟨fun r hr ↦ subset_closure ((dom_ofPartFun D L).symm ▸ hu_D r hr), hu.continuousOn,
    hu.initial, hcd, fun r hr ↦ ?_⟩
  rw [mem_ofPartFun_iff, (hderiv r hr).deriv]
  exact ⟨hu_D r (Set.Ioo_subset_Icc_self hr), by dsimp [g]; abel⟩

/-- Global `[0, ∞)` mild-to-strong regularity for closed continuous partial operators
`ofPartFun D L`. -/
theorem isGlobalStrongSolution_of_isGlobalMildSolution_of_continuousOn
    {D : Set E} (hD : IsClosed D) {L : E → E} (hL : ContinuousOn L D)
    {f : ℝ → E} (hf : ∀ a > 0, IntegrableOn f (Set.Icc 0 a))
    {u₀ : E} {u : ℝ → E} (hu : IsGlobalMildSolution (ofPartFun D L) f u₀ u) :
    IsGlobalStrongSolution (ofPartFun D L) f u₀ u :=
  isGlobalStrongSolution_iff_forall.mpr fun a ha ↦
    isStrongSolutionOn_of_isMildSolutionOn_of_continuousOn hD hL ha (hf a ha) (hu ha)

/-- Global `[0, ∞)` mild-to-classical regularity for closed continuous partial operators
`ofPartFun D L` with continuous forcing on `(0, ∞)`. -/
theorem isGlobalClassicalSolution_of_isGlobalMildSolution_of_continuousOn
    {D : Set E} (hD : IsClosed D) {L : E → E} (hL : ContinuousOn L D)
    {f : ℝ → E} (hf : ∀ a > 0, IntegrableOn f (Set.Icc 0 a))
    (hf_cont : ContinuousOn f (Set.Ioi 0))
    {u₀ : E} {u : ℝ → E} (hu : IsGlobalMildSolution (ofPartFun D L) f u₀ u) :
    IsGlobalClassicalSolution (ofPartFun D L) f u₀ u :=
  isGlobalClassicalSolution_iff_forall.mpr fun a ha ↦
    isClassicalSolutionOn_of_isMildSolutionOn_of_continuousOn hD hL ha (hf a ha)
      (hf_cont.mono Set.Ioo_subset_Ioi_self) (hu ha)

end ContinuityRegularity

/-! ### Non-vacuity and separation witnesses on `ℝ` -/

section RealWitnesses

/-- Non-vacuity witness: `u r = r` is a global classical (hence strong and mild) solution of
`u' + realSignum u ∋ 2` with `u 0 = 0` on `[0, ∞)`. -/
theorem isGlobalClassicalSolution_id_realSignum_two :
    IsGlobalClassicalSolution realSignum (fun _ : ℝ ↦ (2 : ℝ)) 0 (fun r : ℝ ↦ r) := by
  have hdom : ∀ r : ℝ, r ∈ closure (dom realSignum) := fun r ↦
    subset_closure (by
      rcases lt_trichotomy r 0 with h | rfl | h
      · exact ⟨-1, (mem_realSignum_iff).mpr ⟨fun _ ↦ rfl, fun h' ↦ by linarith, by norm_num⟩⟩
      · exact ⟨0, (mem_realSignum_iff).mpr ⟨fun h' ↦ by linarith, fun h' ↦ by linarith,
          by norm_num⟩⟩
      · exact ⟨1, (mem_realSignum_iff).mpr ⟨fun h' ↦ by linarith, fun _ ↦ rfl, by norm_num⟩⟩)
  refine ⟨fun r _ ↦ hdom r, continuousOn_id, rfl, contDiffOn_id, fun r hr ↦ ?_⟩
  rw [deriv_id'']
  simp only [Set.mem_Ioi] at hr
  exact (mem_realSignum_iff).mpr ⟨fun hneg ↦ by linarith, fun _ ↦ by norm_num, by norm_num⟩

/-- Non-tautology witness: the constant `0` is not a strong solution of `u' + realSignum u ∋ 2`,
`u 0 = 0` on `[0, 1]`. -/
theorem not_isStrongSolutionOn_zero_realSignum_two :
    ¬ IsStrongSolutionOn realSignum (fun _ : ℝ ↦ (2 : ℝ)) 1 0 (fun _ : ℝ ↦ (0 : ℝ)) := by
  rintro ⟨_, _, _, u', hw, hae⟩
  have hzero : u' =ᵐ[volume.restrict (Set.Ioo 0 1)] 0 := hw.ae_eq TauCeti.hasWeakLineDerivOn_zero
  have hne : (ae (volume.restrict (Set.Ioo (0 : ℝ) 1))).NeBot := ae_restrict_neBot.mpr (by simp)
  obtain ⟨r, hr0, hr_mem⟩ := (hzero.and hae).exists
  have h0 : u' r = 0 := hr0
  rw [h0, sub_zero, mem_realSignum_iff] at hr_mem
  have hle : (2 : ℝ) ≤ 1 := hr_mem.2.2.2
  linarith

end RealWitnesses

end AccretiveOperator
