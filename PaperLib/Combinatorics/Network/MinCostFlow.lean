/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Network.Potential
public import Mathlib.Algebra.Order.Module.Defs
public import TauCeti.Combinatorics.Network.Shift

import PaperLib.Optimization.Combinatorial.ShortestPath
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Network.Decomposition
import TauCeti.Combinatorics.Network.Hoffman

/-!
# Minimum-Cost Flows, Klein's Cycle Criterion, and Complementary Slackness

Optimality, LP strong duality, cyclic-subgroup integrality, successive shortest-path augmentation,
and value-profile slope convexity for minimum-cost prescribed-excess assignments, circulations, and
terminal flows (`TauCeti.Assignment`, `TauCeti.ExcessFlow`, `TauCeti.BoundedFlow`, `TauCeti.Flow`).

## Main declarations

* `TauCeti.ExcessFlow.IsMinCost`, `TauCeti.IsMinCostCirculation`, `TauCeti.BoundedFlow.IsMinCost`,
  `TauCeti.Flow.IsMinCost`, `TauCeti.ExcessFlow.klein_isMinCost_tfae`.
* `TauCeti.IsComplementarySlack`, `TauCeti.ExcessFlow.tfae_isMinCost`,
  `TauCeti.minCostDualObjective`,
  `TauCeti.minCostDualObjective_eq_assignmentCost_iff_isComplementarySlack`.
* `TauCeti.ExcessFlow.exists_isMinCost_mem_zmultiples`, `TauCeti.ExcessFlow.exists_int_isMinCost`,
  `TauCeti.BoundedFlow.isComplementarySlack_update_walkAssignment`,
  `TauCeti.BoundedFlow.exists_shortest_augmenting_path_potential`,
  `TauCeti.BoundedFlow.slope_mono_of_isMinCost`, `TauCeti.Flow.slope_mono_of_isMinCost`.

## References

* Devansh Jalota, Karthik Gopalakrishnan, Navid Azizan, Ramesh Johari, Marco Pavone, *Online
  Learning for Traffic Routing under Unknown Preferences*, arXiv:2203.17150 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section
namespace TauCeti
open Finset
universe u v w z

/-! ### Positive-capacity walk embeddings and ordered walk-cost helpers -/

section PositiveWalk
variable {V : Type u} {Q : V → V → Type v} {K : Type w} {L : Type z}
private lemma walkCost_mapPath_incl [Zero K] [LT K] [AddCommMonoid L] {cap : Assignment Q K}
    (c : Assignment Q L) {s t : V} (p : ArrowWalk (PositiveHom cap) s t) :
    walkCost c (@Prefunctor.mapPath V ⟨PositiveHom cap⟩ V ⟨Q⟩ (PositiveHom.incl cap) s t p) =
      walkCost (fun _ _ e ↦ c e.val) p := by
  induction p with
  | nil => simp
  | cons p e ih =>
    change walkCost c (ArrowWalk.cons _ e.val) =
      walkCost (fun _ _ e ↦ c e.val) (ArrowWalk.cons p e)
    rw [walkCost_cons, walkCost_cons, ih]
private lemma walkCost_eq_addWeight [AddCommMonoid L] (c : Assignment Q L) {s t : V}
    (p : ArrowWalk Q s t) : walkCost c p = @Quiver.Path.addWeight V ⟨Q⟩ L _ (@c) s t p := by
  induction p with
  | nil => exact (walkCost_nil c s).trans (@Quiver.Path.addWeight_nil V ⟨Q⟩ L _ (@c) s).symm
  | cons p e ih =>
    change walkCost c (ArrowWalk.cons p e) =
      @Quiver.Path.addWeight V ⟨Q⟩ L _ (@c) s _ (@Quiver.Path.cons V ⟨Q⟩ _ _ _ p e)
    rw [walkCost_cons, @Quiver.Path.addWeight_cons V ⟨Q⟩ L _ (@c) _ _ _ p e, ih]

/-- Nonnegative arrow costs along a walk yield nonnegative walk cost. -/
theorem walkCost_nonneg [AddCommMonoid L] [PartialOrder L] [IsOrderedAddMonoid L]
    {c : Assignment Q L} {s t : V} {p : ArrowWalk Q s t} (hc : ∀ a ∈ p.arrows, 0 ≤ c a.2.2) :
    0 ≤ walkCost c p := by
  rw [walkCost_eq_addWeight]
  induction p with
  | nil => exact (@Quiver.Path.addWeight_nil V ⟨Q⟩ L _ (@c) s).ge
  | cons p e ih =>
    change ∀ a ∈ (ArrowWalk.cons p e).arrows, 0 ≤ c a.2.2 at hc
    simp only [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at hc
    rw [@Quiver.Path.addWeight_cons V ⟨Q⟩ L _ (@c) _ _ _ p e]
    exact add_nonneg (ih fun a ha ↦ hc a (.inl ha)) (hc _ (.inr rfl))

/-- For arrowwise nonnegative costs on `p`, `walkCost c p = 0` iff all its arrows have cost `0`. -/
theorem walkCost_eq_zero_iff_forall_mem_arrows_of_nonneg [AddCommMonoid L] [PartialOrder L]
    [IsOrderedAddMonoid L] {c : Assignment Q L} {s t : V} {p : ArrowWalk Q s t}
    (hc : ∀ a ∈ p.arrows, 0 ≤ c a.2.2) : walkCost c p = 0 ↔ ∀ a ∈ p.arrows, c a.2.2 = 0 := by
  induction p with
  | nil => simp
  | cons p e ih =>
    change walkCost c (ArrowWalk.cons p e) = 0 ↔ ∀ a ∈ (ArrowWalk.cons p e).arrows, c a.2.2 = 0
    change ∀ a ∈ (ArrowWalk.cons p e).arrows, 0 ≤ c a.2.2 at hc
    simp only [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at hc ⊢
    rw [walkCost_cons, add_eq_zero_iff_of_nonneg (walkCost_nonneg fun a ha ↦ hc a (.inl ha))
      (hc _ (.inr rfl)), ih fun a ha ↦ hc a (.inl ha)]
    exact ⟨fun ⟨hp, he⟩ a ha ↦ ha.elim (hp a) fun h ↦ h ▸ he,
      fun h ↦ ⟨fun a ha ↦ h a (.inl ha), h _ (.inr rfl)⟩⟩

/-- Nonnegative costs on simple directed cycles imply nonnegative costs on all closed walks. -/
theorem walkCost_nonneg_of_forall_isCycle_nonneg [AddCommMonoid L] [PartialOrder L]
    [IsOrderedAddMonoid L] {c : Assignment Q L}
    (hcyc : ∀ (w : V) (γ : ArrowWalk Q w w), γ.IsCycle → 0 ≤ walkCost c γ)
    (v : V) (p : ArrowWalk Q v v) : 0 ≤ walkCost c p := by
  induction hn : p.length using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    cases p with
    | nil => exact (walkCost_nil c v).ge
    | @cons u _ q e =>
      change 0 ≤ walkCost c (ArrowWalk.cons q e)
      change ArrowWalk.length (ArrowWalk.cons q e) = n at hn
      change ArrowWalk Q v u at q; change Q u v at e
      if hqp : q.IsPath then exact hcyc v (q.cons e) (hqp.isCycle_cons e) else
        obtain ⟨w, q₁, loop, q₂, hq_eq, hloop_pos⟩ :=
          ArrowWalk.exists_closed_split_of_not_isPath hqp
        have hlen_q : q.length = q₁.length + loop.length + q₂.length :=
          (congrArg ArrowWalk.length hq_eq).trans
            ((@Quiver.Path.length_comp V ⟨Q⟩ v w (q₁.comp loop) u q₂).trans
              (congrArg (· + q₂.length) (@Quiver.Path.length_comp V ⟨Q⟩ v w q₁ w loop)))
        have hlen_cons : ArrowWalk.length (ArrowWalk.cons q e) = q.length + 1 := rfl
        have hrem_len : ArrowWalk.length (ArrowWalk.cons (q₁.comp q₂) e) =
            q₁.length + q₂.length + 1 :=
          congrArg (· + 1) (@Quiver.Path.length_comp V ⟨Q⟩ v w q₁ u q₂)
        have hsum := add_nonneg (ih _ (by omega) w loop rfl)
          (ih _ (by omega) v ((q₁.comp q₂).cons e) rfl)
        rw [hq_eq, walkCost_cons, walkCost_comp, walkCost_comp]
        rw [walkCost_cons, walkCost_comp] at hsum
        exact hsum.trans_eq (by simp only [add_assoc, add_left_comm])
end PositiveWalk

/-! ### Minimum-cost prescribed-excess assignments, circulations, and terminal flows -/

section MinCostDefs
variable {V : Type u} {Q : V → V → Type v} {K : Type w} {L : Type z}
  [Fintype V] [∀ u v, Fintype (Q u v)] [Ring K] [Preorder K]
  [AddCommMonoid L] [Preorder L] [Module K L]
/-- `f : ExcessFlow lo hi b` has *minimum cost* if it minimizes `assignmentCost c` on the fiber. -/
def ExcessFlow.IsMinCost {lo hi : Assignment Q K} {b : V → K} (c : Assignment Q L)
    (f : ExcessFlow lo hi b) : Prop :=
  ∀ g : ExcessFlow lo hi b, assignmentCost c f.val ≤ assignmentCost c g.val

/-- Definitional unfolding of `TauCeti.ExcessFlow.IsMinCost`. -/
theorem ExcessFlow.isMinCost_def {lo hi : Assignment Q K} {b : V → K} (c : Assignment Q L)
    (f : ExcessFlow lo hi b) : ExcessFlow.IsMinCost c f =
      ∀ g : ExcessFlow lo hi b, assignmentCost c f.val ≤ assignmentCost c g.val := rfl

/-- Characterization of `TauCeti.ExcessFlow.IsMinCost` by fiberwise cost minimality. -/
@[simp, grind =] theorem ExcessFlow.isMinCost_iff {lo hi : Assignment Q K} {b : V → K}
    {c : Assignment Q L} {f : ExcessFlow lo hi b} : ExcessFlow.IsMinCost c f ↔
      ∀ g : ExcessFlow lo hi b, assignmentCost c f.val ≤ assignmentCost c g.val := Iff.rfl

/-- `f` is a *minimum-cost circulation* if it minimizes `assignmentCost c` on `Set.Icc lo hi`. -/
def IsMinCostCirculation (lo hi : Assignment Q K) (c : Assignment Q L) (f : Assignment Q K) :
    Prop := f ∈ Set.Icc lo hi ∧ IsCirculation f ∧
  ∀ g ∈ Set.Icc lo hi, IsCirculation g → assignmentCost c f ≤ assignmentCost c g

/-- Definitional unfolding of `TauCeti.IsMinCostCirculation`. -/
theorem isMinCostCirculation_def (lo hi : Assignment Q K) (c : Assignment Q L)
    (f : Assignment Q K) : IsMinCostCirculation lo hi c f = (f ∈ Set.Icc lo hi ∧ IsCirculation f ∧
      ∀ g ∈ Set.Icc lo hi, IsCirculation g → assignmentCost c f ≤ assignmentCost c g) := rfl

/-- Characterization of `TauCeti.IsMinCostCirculation` by feasibility and cost minimality. -/
@[simp, grind =] theorem isMinCostCirculation_iff {lo hi : Assignment Q K} {c : Assignment Q L}
    {f : Assignment Q K} : IsMinCostCirculation lo hi c f ↔ f ∈ Set.Icc lo hi ∧ IsCirculation f ∧
      ∀ g ∈ Set.Icc lo hi, IsCirculation g → assignmentCost c f ≤ assignmentCost c g := Iff.rfl

/-- Minimum-cost circulations coincide with minimum-cost prescribed-excess flows at `b = 0`. -/
theorem ExcessFlow.isMinCost_zero_iff_isMinCostCirculation {lo hi : Assignment Q K}
    {c : Assignment Q L} (f : ExcessFlow lo hi 0) :
    ExcessFlow.IsMinCost c f ↔ IsMinCostCirculation lo hi c f.val :=
  ⟨fun hf ↦ ⟨f.mem_Icc, (isCirculation_iff _).mpr f.excessAt_eq, fun g hg hc ↦
    hf ⟨g, hg, funext ((isCirculation_iff g).mp hc)⟩⟩,
   fun ⟨_, _, hf⟩ g ↦ hf g.val g.mem_Icc ((isCirculation_iff _).mpr g.excessAt_eq)⟩

/-- `f : BoundedFlow lo hi s t` has *minimum cost* among bounded flows of equal terminal value. -/
def BoundedFlow.IsMinCost {lo hi : Assignment Q K} {s t : V} (c : Assignment Q L)
    (f : BoundedFlow lo hi s t) : Prop :=
  ∀ g : BoundedFlow lo hi s t, g.val = f.val → assignmentCost c f.toFun ≤ assignmentCost c g.toFun

/-- Definitional unfolding of `TauCeti.BoundedFlow.IsMinCost`. -/
theorem BoundedFlow.isMinCost_def {lo hi : Assignment Q K} {s t : V} (c : Assignment Q L)
    (f : BoundedFlow lo hi s t) : f.IsMinCost c = ∀ g : BoundedFlow lo hi s t,
      g.val = f.val → assignmentCost c f.toFun ≤ assignmentCost c g.toFun := rfl

/-- Characterization of `TauCeti.BoundedFlow.IsMinCost` by equal-value cost minimality. -/
@[simp, grind =] theorem BoundedFlow.isMinCost_iff {lo hi : Assignment Q K} {s t : V}
    {c : Assignment Q L} {f : BoundedFlow lo hi s t} : f.IsMinCost c ↔ ∀ g : BoundedFlow lo hi s t,
      g.val = f.val → assignmentCost c f.toFun ≤ assignmentCost c g.toFun := Iff.rfl

/-- Canonical prescribed-excess bundle associated to a `BoundedFlow`. -/
def BoundedFlow.toExcessFlow {lo hi : Assignment Q K} {s t : V} (f : BoundedFlow lo hi s t) :
    ExcessFlow lo hi (excessAt f.toFun) := ⟨f.toFun, f.mem_Icc, rfl⟩

/-- The underlying assignment of `f.toExcessFlow` is `f.toFun`. -/
@[simp, grind =] theorem BoundedFlow.toExcessFlow_val {lo hi : Assignment Q K} {s t : V}
    (f : BoundedFlow lo hi s t) : f.toExcessFlow.val = f.toFun := rfl

/-- `BoundedFlow.IsMinCost` is equivalent to `ExcessFlow.IsMinCost` on `f.toExcessFlow`. -/
theorem BoundedFlow.isMinCost_iff_excessFlow {lo hi : Assignment Q K} {s t : V}
    (c : Assignment Q L) (f : BoundedFlow lo hi s t) :
    f.IsMinCost c ↔ ExcessFlow.IsMinCost c f.toExcessFlow := by
  classical
  refine ⟨fun hf g ↦ hf ⟨g.val, g.mem_Icc, fun v hvs hvt ↦ ?_⟩ ?_, fun hf g hg ↦ hf ⟨g.toFun,
    g.mem_Icc, by rw [g.excessAt_eq_single_sub_single, f.excessAt_eq_single_sub_single, hg]⟩⟩
  · rw [g.excessAt_eq, f.conserve v hvs hvt]
  · rw [BoundedFlow.val_def, g.excessAt_eq, BoundedFlow.val_def]

/-- `f : Flow cap s t` has *minimum cost* among ordinary `s`--`t` flows of equal terminal value. -/
def Flow.IsMinCost {cap : Assignment Q K} {s t : V} (c : Assignment Q L) (f : Flow cap s t) :
    Prop := ∀ g : Flow cap s t, g.val = f.val → assignmentCost c f.toFun ≤ assignmentCost c g.toFun

/-- Definitional unfolding of `TauCeti.Flow.IsMinCost`. -/
theorem Flow.isMinCost_def {cap : Assignment Q K} {s t : V} (c : Assignment Q L)
    (f : Flow cap s t) : f.IsMinCost c = ∀ g : Flow cap s t,
      g.val = f.val → assignmentCost c f.toFun ≤ assignmentCost c g.toFun := rfl

/-- Characterization of `TauCeti.Flow.IsMinCost` by equal-value cost minimality. -/
@[simp, grind =] theorem Flow.isMinCost_iff {cap : Assignment Q K} {s t : V} {c : Assignment Q L}
    {f : Flow cap s t} : f.IsMinCost c ↔ ∀ g : Flow cap s t,
      g.val = f.val → assignmentCost c f.toFun ≤ assignmentCost c g.toFun := Iff.rfl

/-- `Flow.IsMinCost` coincides with `BoundedFlow.IsMinCost` on `f.toBoundedFlow`. -/
theorem Flow.isMinCost_iff_toBoundedFlow {cap : Assignment Q K} {s t : V} (c : Assignment Q L)
    (f : Flow cap s t) : f.IsMinCost c ↔ f.toBoundedFlow.IsMinCost c :=
  ⟨fun hf g hg ↦ hf ⟨g, by rw [← BoundedFlow.val_def, hg]; exact f.val_nonneg⟩ hg,
   fun hf g hg ↦ hf g.toBoundedFlow hg⟩
end MinCostDefs

/-! ### Klein's negative-cost residual cycle optimality theorem -/

section Klein
variable {V : Type u} {Q : V → V → Type v} {K : Type w} {L : Type z}
private lemma assignmentCost_sum_right [Fintype V] [∀ u v, Fintype (Q u v)] [Semiring K]
    [AddCommMonoid L] [Module K L] (c : Assignment Q L) (l : List (Assignment Q K)) :
    assignmentCost c l.sum = (l.map (assignmentCost c)).sum := by
  induction l with
  | nil => simp
  | cons f l ih => rw [List.sum_cons, List.map_cons, List.sum_cons, assignmentCost_add_right, ih]
variable [Fintype V] [∀ u v, Fintype (Q u v)] [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup L] [LinearOrder L] [IsOrderedAddMonoid L] [Module K L] [PosSMulStrictMono K L]
/-- **Klein's negative-cost simple residual cycle criterion.** `f` has minimum cost iff every simple
directed cycle of positive-capacity residual arrows has nonnegative signed residual cost. -/
theorem ExcessFlow.isMinCost_iff_forall_isCycle_nonneg {lo hi : Assignment Q K} {b : V → K}
    {c : Assignment Q L} (f : ExcessFlow lo hi b) :
    ExcessFlow.IsMinCost c f ↔ ∀ (v : V) (γ : ArrowWalk (ResidualHom Q) v v),
      γ.IsCycle → (∀ a ∈ γ.arrows, 0 < residualCapacity lo hi f.val a.2.2) →
        0 ≤ walkCost (residualCost c) γ := by
  constructor
  · intro hmin v γ hcyc hpos
    let δ : K := γ.bottleneck (residualCapacity lo hi f.val) hcyc.arrows_ne_nil
    have hδ : 0 < δ := ArrowWalk.lt_bottleneck_iff.2 hpos
    have hg_mem := residualUpdate_walkAssignment_mem_Icc f.mem_Icc hcyc.nodup_arrows hδ.le
      fun _ ha ↦ ArrowWalk.bottleneck_le ha
    have hle := hmin ⟨residualUpdate f.val (walkAssignment γ δ), hg_mem,
      funext fun w ↦ by rw [excessAt_residualUpdate_walkAssignment_self, f.excessAt_eq]⟩
    rw [assignmentCost_residualUpdate, assignmentCost_walkAssignment] at hle
    by_contra hneg; rw [not_le] at hneg
    exact (by simpa using smul_lt_smul_of_pos_left hneg hδ :
      δ • walkCost (residualCost c) γ < 0).not_ge
        (le_of_add_le_add_left (a := assignmentCost c f.val) (by simpa using hle))
  · intro hcyc g
    have hr_mem := residualDifference_mem_Icc f.mem_Icc g.mem_Icc
    obtain ⟨D⟩ := nonempty_pathCycleDecomposition hr_mem.1
    have hpaths := D.paths_eq_nil_iff.mpr
      (isCirculation_residualDifference fun v ↦ by rw [f.excessAt_eq, g.excessAt_eq])
    have hr_sum : residualDifference f.val g.val =
        (D.cycles.map WeightedClosedWalk.assignment).sum :=
      by have := D.sum_paths_add_sum_cycles; simpa [hpaths] using this.symm
    rw [(residualUpdate_residualDifference f.val g.val).symm, assignmentCost_residualUpdate]
    refine le_add_of_nonneg_right ?_; rw [hr_sum, assignmentCost_sum_right]
    refine List.sum_nonneg fun x hx ↦ ?_
    obtain ⟨_, hm, rfl⟩ := List.mem_map.1 hx; obtain ⟨γ, hγ_mem, rfl⟩ := List.mem_map.1 hm
    rw [WeightedClosedWalk.assignment_def, assignmentCost_walkAssignment]
    exact smul_nonneg (D.weight_pos_of_mem_cycles γ hγ_mem).le
      (hcyc γ.base γ.walk (D.isCycle_walk γ hγ_mem) fun a ha ↦
        (D.pos_of_mem_arrows_of_mem_cycles hγ_mem ha).trans_le (hr_mem.2 a.1 a.2.1 a.2.2))

/-- Closed-walk form of Klein's theorem on `PositiveHom (residualCapacity lo hi f.val)`. -/
theorem ExcessFlow.isMinCost_iff_forall_closed_positive_walkCost_nonneg
    {lo hi : Assignment Q K} {b : V → K} {c : Assignment Q L} (f : ExcessFlow lo hi b) :
    ExcessFlow.IsMinCost c f ↔
      ∀ (v : V) (p : ArrowWalk (PositiveHom (residualCapacity lo hi f.val)) v v),
        0 ≤ walkCost (fun _ _ a ↦ residualCost c a.val) p := by
  rw [ExcessFlow.isMinCost_iff_forall_isCycle_nonneg]
  refine ⟨fun hcyc v p ↦ ?_, fun hclosed v γ _ hpos ↦ ?_⟩
  · refine walkCost_nonneg_of_forall_isCycle_nonneg (fun w γ hγ ↦ ?_) v p
    rw [← walkCost_mapPath_incl]
    exact hcyc w _ (PositiveHom.isCycle_mapPath_incl_iff.mpr hγ)
      fun _ ha ↦ PositiveHom.pos_of_mem_arrows_mapPath_incl γ ha
  · obtain ⟨p, rfl⟩ := PositiveHom.exists_mapPath_incl_eq γ hpos
    rw [walkCost_mapPath_incl]; exact hclosed v p

/-- **Klein's Negative-Cost Residual Cycle Optimality Theorem (`List.TFAE`).** -/
theorem ExcessFlow.klein_isMinCost_tfae {lo hi : Assignment Q K} {b : V → K}
    (c : Assignment Q L) (f : ExcessFlow lo hi b) :
    [ExcessFlow.IsMinCost c f,
     ∀ v (p : ArrowWalk (PositiveHom (residualCapacity lo hi f.val)) v v),
       0 ≤ walkCost (fun _ _ a ↦ residualCost c a.val) p,
     ∀ v (γ : ArrowWalk (ResidualHom Q) v v), γ.IsCycle →
       (∀ a ∈ γ.arrows, 0 < residualCapacity lo hi f.val a.2.2) →
         0 ≤ walkCost (residualCost c) γ].TFAE := by
  tfae_have 1 ↔ 2 := ExcessFlow.isMinCost_iff_forall_closed_positive_walkCost_nonneg f
  tfae_have 1 ↔ 3 := ExcessFlow.isMinCost_iff_forall_isCycle_nonneg f; tfae_finish

/-- **Klein's Optimality Theorem for Bounded Terminal Assignments (`List.TFAE`).** -/
theorem BoundedFlow.klein_isMinCost_tfae {lo hi : Assignment Q K} {s t : V}
    (c : Assignment Q L) (f : BoundedFlow lo hi s t) :
    [f.IsMinCost c,
     ∀ v (p : ArrowWalk (PositiveHom (residualCapacity lo hi f.toFun)) v v),
       0 ≤ walkCost (fun _ _ a ↦ residualCost c a.val) p,
     ∀ v (γ : ArrowWalk (ResidualHom Q) v v), γ.IsCycle →
       (∀ a ∈ γ.arrows, 0 < residualCapacity lo hi f.toFun a.2.2) →
         0 ≤ walkCost (residualCost c) γ].TFAE := by
  rw [f.isMinCost_iff_excessFlow]; exact ExcessFlow.klein_isMinCost_tfae c f.toExcessFlow

/-- **Klein's Optimality Theorem for Ordinary Terminal Flows (`List.TFAE`).** -/
theorem Flow.klein_isMinCost_tfae {cap : Assignment Q K} {s t : V}
    (c : Assignment Q L) (f : Flow cap s t) :
    [f.IsMinCost c,
     ∀ v (p : ArrowWalk (PositiveHom (residualCapacity 0 cap f.toFun)) v v),
       0 ≤ walkCost (fun _ _ a ↦ residualCost c a.val) p,
     ∀ v (γ : ArrowWalk (ResidualHom Q) v v), γ.IsCycle →
       (∀ a ∈ γ.arrows, 0 < residualCapacity 0 cap f.toFun a.2.2) →
         0 ≤ walkCost (residualCost c) γ].TFAE := by
  rw [f.isMinCost_iff_toBoundedFlow]; exact f.toBoundedFlow.klein_isMinCost_tfae c
end Klein

/-! ### Complementary slackness, optimal potentials, and strong duality -/

section ComplementarySlackness
variable {V : Type u} {Q : V → V → Type v} {K : Type w} {L : Type z}
/-- Reduced-cost *complementary slackness*: `f e < hi e → 0 ≤ c.reducedCost π e` and
`lo e < f e → c.reducedCost π e ≤ 0` on every arrow `e`. -/
def IsComplementarySlack [LT K] [AddGroup L] [LE L] (lo hi : Assignment Q K)
    (c : Assignment Q L) (f : Assignment Q K) (π : V → L) : Prop :=
  (∀ ⦃x y : V⦄ (e : Q x y), f e < hi e → 0 ≤ c.reducedCost π e) ∧
    ∀ ⦃x y : V⦄ (e : Q x y), lo e < f e → c.reducedCost π e ≤ 0

/-- Definitional unfolding of `TauCeti.IsComplementarySlack`. -/
theorem isComplementarySlack_def [LT K] [AddGroup L] [LE L] (lo hi : Assignment Q K)
    (c : Assignment Q L) (f : Assignment Q K) (π : V → L) : IsComplementarySlack lo hi c f π =
      ((∀ ⦃x y : V⦄ (e : Q x y), f e < hi e → 0 ≤ c.reducedCost π e) ∧
        ∀ ⦃x y : V⦄ (e : Q x y), lo e < f e → c.reducedCost π e ≤ 0) := rfl

/-- Characterization of `TauCeti.IsComplementarySlack` by arrowwise reduced-cost signs. -/
@[simp, grind =] theorem isComplementarySlack_iff [LT K] [AddGroup L] [LE L]
    {lo hi : Assignment Q K} {c : Assignment Q L} {f : Assignment Q K} {π : V → L} :
    IsComplementarySlack lo hi c f π ↔
      (∀ ⦃x y : V⦄ (e : Q x y), f e < hi e → 0 ≤ c.reducedCost π e) ∧
        ∀ ⦃x y : V⦄ (e : Q x y), lo e < f e → c.reducedCost π e ≤ 0 := Iff.rfl

/-- Over linear orders with `f ∈ Set.Icc lo hi`, complementary slackness is equivalent to
`c.reducedCost π e < 0 → f e = hi e` and `0 < c.reducedCost π e → f e = lo e`. -/
theorem isComplementarySlack_iff_eq_of_neg_pos [LinearOrder K] [AddGroup L] [LinearOrder L]
    {lo hi f : Assignment Q K} (hf : f ∈ Set.Icc lo hi) {c : Assignment Q L} {π : V → L} :
    IsComplementarySlack lo hi c f π ↔
      (∀ ⦃x y : V⦄ (e : Q x y), c.reducedCost π e < 0 → f e = hi e) ∧
        ∀ ⦃x y : V⦄ (e : Q x y), 0 < c.reducedCost π e → f e = lo e :=
  ⟨fun ⟨hhi, hlo⟩ ↦
    ⟨fun x y e hneg ↦ le_antisymm (hf.2 x y e) (not_lt.mp fun hlt ↦ hneg.not_ge (hhi e hlt)),
     fun x y e hpos ↦ le_antisymm (not_lt.mp fun hlt ↦ hpos.not_ge (hlo e hlt)) (hf.1 x y e)⟩,
   fun ⟨hhi, hlo⟩ ↦ ⟨fun _ _ e hlt ↦ not_lt.mp fun hneg ↦ hlt.ne (hhi e hneg),
     fun _ _ e hlt ↦ not_lt.mp fun hpos ↦ hlt.ne' (hlo e hpos)⟩⟩

/-- Complementary slackness is equivalent to `0 ≤ (residualCost c).reducedCost π` on all
positive-capacity residual arrows. -/
theorem isComplementarySlack_iff_residual_reducedCost_nonneg
    [AddCommGroup K] [PartialOrder K] [IsOrderedAddMonoid K]
    [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L]
    {lo hi : Assignment Q K} {c : Assignment Q L} {f : Assignment Q K} {π : V → L} :
    IsComplementarySlack lo hi c f π ↔ ∀ ⦃x y : V⦄ (a : ResidualHom Q x y),
      0 < residualCapacity lo hi f a → 0 ≤ (residualCost c).reducedCost π a := by
  refine ⟨?_, fun h ↦ ⟨fun _ _ e hlt ↦ ?_, fun _ _ e hlt ↦ ?_⟩⟩
  · rintro ⟨hhi, hlo⟩ _ _ (e | e) hpos
    · rw [residualCapacity_inl, sub_pos] at hpos
      rw [← residualCost_reducedCost, residualCost_inl]; exact hhi e hpos
    · rw [residualCapacity_inr, sub_pos] at hpos
      rw [← residualCost_reducedCost, residualCost_inr, neg_nonneg]; exact hlo e hpos
  · have hp : 0 < residualCapacity lo hi f (.inl e) := by
      rw [residualCapacity_inl]; exact sub_pos.mpr hlt
    simpa [← residualCost_reducedCost] using h (.inl e) hp
  · have hp : 0 < residualCapacity lo hi f (.inr e) := by
      rw [residualCapacity_inr]; exact sub_pos.mpr hlt
    simpa [← residualCost_reducedCost] using h (.inr e) hp

/-- Complementary slackness is equivalent to `π y - π x ≤ residualCost c a` on all positive-capacity
residual arrows `0 < residualCapacity lo hi f a`. -/
theorem isComplementarySlack_iff_residual
    [AddCommGroup K] [PartialOrder K] [IsOrderedAddMonoid K]
    [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L]
    {lo hi : Assignment Q K} {c : Assignment Q L} {f : Assignment Q K} {π : V → L} :
    IsComplementarySlack lo hi c f π ↔ ∀ ⦃x y : V⦄ (a : ResidualHom Q x y),
      0 < residualCapacity lo hi f a → π y - π x ≤ residualCost c a := by
  rw [isComplementarySlack_iff_residual_reducedCost_nonneg]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    imp_congr_right fun _ ↦ by rw [Assignment.reducedCost_apply, sub_nonneg, sub_le_iff_le_add]

/-- **Gallai potential--cycle bridge on explicit arrow families.** On a finite arrow family with
values in a linearly ordered abelian group `L`, a feasible potential `π y - π x ≤ c e` exists iff
every closed walk has nonnegative walk cost. -/
theorem exists_potential_iff_forall_closed_walkCost_nonneg [Finite V] [∀ u v, Finite (Q u v)]
    [AddCommGroup L] [LinearOrder L] [IsOrderedAddMonoid L] {c : Assignment Q L} :
    (∃ π : V → L, ∀ ⦃x y : V⦄ (e : Q x y), π y - π x ≤ c e) ↔
      ∀ (v : V) (p : ArrowWalk Q v v), 0 ≤ walkCost c p := by
  let qv : Quiver V := ⟨Q⟩
  have hcons : (∀ (v : V) (p : ArrowWalk Q v v), 0 ≤ walkCost c p) ↔
      @Quiver.IsConservativeWeight V qv L _ _ (@c) := by
    rw [@Quiver.isConservativeWeight_iff V qv L _ _ (@c)]
    exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ by rw [walkCost_eq_addWeight]
  exact (@Quiver.exists_isFeasiblePotential_iff_isConservativeWeight
    V qv _ _ L _ _ _ (@c)).trans hcons.symm

/-- The dual objective `$\mathcal{D}(\pi) = \sum_v b(v)\cdot \pi(v) + \sum_e (\ell(e)\cdot
\max(c^\pi(e), 0) - u(e)\cdot \max(-c^\pi(e), 0))$` for minimum-cost prescribed-excess flows. -/
def minCostDualObjective [Fintype V] [∀ u v, Fintype (Q u v)] [Semiring K]
    [AddCommGroup L] [LinearOrder L] [Module K L]
    (lo hi : Assignment Q K) (b : V → K) (c : Assignment Q L) (π : V → L) : L :=
  (∑ v : V, b v • π v) +
    ∑ x, ∑ y, ∑ e : Q x y, (lo e • max (c.reducedCost π e) 0 - hi e • max (-c.reducedCost π e) 0)

/-- Definitional unfolding of `TauCeti.minCostDualObjective`. -/
theorem minCostDualObjective_def [Fintype V] [∀ u v, Fintype (Q u v)] [Semiring K]
    [AddCommGroup L] [LinearOrder L] [Module K L]
    (lo hi : Assignment Q K) (b : V → K) (c : Assignment Q L) (π : V → L) :
    minCostDualObjective lo hi b c π = (∑ v : V, b v • π v) + ∑ x, ∑ y, ∑ e : Q x y,
      (lo e • max (c.reducedCost π e) 0 - hi e • max (-c.reducedCost π e) 0) := rfl

private lemma arrow_dual_gap_eq [Ring K] [AddCommGroup L] [LinearOrder L] [IsOrderedAddMonoid L]
    [Module K L] {lo hi f : Assignment Q K} (c : Assignment Q L) (π : V → L) {x y : V}
    (e : Q x y) : f e • c.reducedCost π e -
      (lo e • max (c.reducedCost π e) 0 - hi e • max (-c.reducedCost π e) 0) =
      (f e - lo e) • max (c.reducedCost π e) 0 + (hi e - f e) • max (-c.reducedCost π e) 0 := by
  have hz := (max_zero_sub_max_neg_zero_eq_self (c.reducedCost π e)).symm
  have hfe : f e • c.reducedCost π e =
      f e • max (c.reducedCost π e) 0 - f e • max (-c.reducedCost π e) 0 := by rw [← smul_sub, ← hz]
  rw [hfe, sub_smul, sub_smul]; abel

private lemma arrow_dual_gap_nonneg [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup L] [LinearOrder L] [IsOrderedAddMonoid L] [Module K L] [PosSMulStrictMono K L]
    {lo hi f : Assignment Q K} (hf : f ∈ Set.Icc lo hi) (c : Assignment Q L) (π : V → L)
    {x y : V} (e : Q x y) :
    0 ≤ (f e - lo e) • max (c.reducedCost π e) 0 + (hi e - f e) • max (-c.reducedCost π e) 0 :=
  add_nonneg (smul_nonneg (sub_nonneg.mpr (hf.1 x y e)) (le_max_right _ _))
    (smul_nonneg (sub_nonneg.mpr (hf.2 x y e)) (le_max_right _ _))

private lemma cost_sub_dualObjective_eq [Fintype V] [∀ u v, Fintype (Q u v)]
    [Ring K] [Preorder K] [AddCommGroup L] [LinearOrder L] [IsOrderedAddMonoid L] [Module K L]
    {lo hi : Assignment Q K} {b : V → K} (c : Assignment Q L) (f : ExcessFlow lo hi b)
    (π : V → L) : assignmentCost c f.val - minCostDualObjective lo hi b c π = ∑ x, ∑ y, ∑ e : Q x y,
      ((f.val e - lo e) • max (c.reducedCost π e) 0 +
        (hi e - f.val e) • max (-c.reducedCost π e) 0) := by
  have hrc := assignmentCost_reducedCost c π f.val; simp only [f.excessAt_eq] at hrc
  have hcost : assignmentCost c f.val =
      (∑ v : V, b v • π v) + assignmentCost (c.reducedCost π) f.val := by rw [hrc]; abel
  rw [hcost, minCostDualObjective_def, add_sub_add_left_eq_sub, assignmentCost_def]
  simp only [← sum_sub_distrib, arrow_dual_gap_eq]
section StrongDuality
variable [Fintype V] [∀ u v, Fintype (Q u v)] [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup L] [LinearOrder L] [IsOrderedAddMonoid L] [Module K L] [PosSMulStrictMono K L]
/-- **Complementary-slackness characterization of minimum-cost flows.** `f` has minimum cost iff
there exists a node potential `π` satisfying complementary slackness with `f`. -/
theorem ExcessFlow.exists_isComplementarySlack_iff_isMinCost {lo hi : Assignment Q K} {b : V → K}
    {c : Assignment Q L} (f : ExcessFlow lo hi b) :
    (∃ π : V → L, IsComplementarySlack lo hi c f.val π) ↔ ExcessFlow.IsMinCost c f := by
  classical
  have _ : ∀ u v : V, Finite (PositiveHom (residualCapacity lo hi f.val) u v) :=
    fun _ _ ↦ Subtype.finite
  rw [ExcessFlow.isMinCost_iff_forall_closed_positive_walkCost_nonneg]
  have hpot := exists_potential_iff_forall_closed_walkCost_nonneg
    (Q := PositiveHom (residualCapacity lo hi f.val)) (c := fun _ _ a ↦ residualCost c a.val)
  have hlhs : (∃ π : V → L, IsComplementarySlack lo hi c f.val π) ↔
      ∃ π : V → L, ∀ ⦃x y : V⦄ (a : PositiveHom (residualCapacity lo hi f.val) x y),
        π y - π x ≤ residualCost c a.val :=
    exists_congr fun _ ↦ isComplementarySlack_iff_residual.trans
      ⟨fun h _ _ a ↦ h a.val a.property, fun h _ _ a ha ↦ h ⟨a, ha⟩⟩
  exact hlhs.trans hpot

/-- **Four-way Minimum-Cost Flow Optimality Equivalence (`List.TFAE`).** -/
theorem ExcessFlow.tfae_isMinCost {lo hi : Assignment Q K} {b : V → K} (c : Assignment Q L)
    (f : ExcessFlow lo hi b) :
    [ExcessFlow.IsMinCost c f,
     ∀ v (γ : ArrowWalk (ResidualHom Q) v v), γ.IsCycle →
       (∀ a ∈ γ.arrows, 0 < residualCapacity lo hi f.val a.2.2) → 0 ≤ walkCost (residualCost c) γ,
     ∃ π : V → L, ∀ ⦃x y : V⦄ (a : ResidualHom Q x y),
       0 < residualCapacity lo hi f.val a → π y - π x ≤ residualCost c a,
     ∃ π : V → L, IsComplementarySlack lo hi c f.val π].TFAE := by
  tfae_have 1 ↔ 2 := ExcessFlow.isMinCost_iff_forall_isCycle_nonneg f
  tfae_have 4 ↔ 1 := ExcessFlow.exists_isComplementarySlack_iff_isMinCost f
  tfae_have 4 ↔ 3 := exists_congr fun _ ↦ isComplementarySlack_iff_residual; tfae_finish

/-- **Four-way Optimality Equivalence for Bounded Terminal Assignments (`List.TFAE`).** -/
theorem BoundedFlow.tfae_isMinCost {lo hi : Assignment Q K} {s t : V} (c : Assignment Q L)
    (f : BoundedFlow lo hi s t) :
    [f.IsMinCost c,
     ∀ v (γ : ArrowWalk (ResidualHom Q) v v), γ.IsCycle →
       (∀ a ∈ γ.arrows, 0 < residualCapacity lo hi f.toFun a.2.2) → 0 ≤ walkCost (residualCost c) γ,
     ∃ π : V → L, ∀ ⦃x y : V⦄ (a : ResidualHom Q x y),
       0 < residualCapacity lo hi f.toFun a → π y - π x ≤ residualCost c a,
     ∃ π : V → L, IsComplementarySlack lo hi c f.toFun π].TFAE := by
  rw [f.isMinCost_iff_excessFlow]; exact ExcessFlow.tfae_isMinCost c f.toExcessFlow

/-- **Four-way Optimality Equivalence for Ordinary Terminal Flows (`List.TFAE`).** -/
theorem Flow.tfae_isMinCost {cap : Assignment Q K} {s t : V} (c : Assignment Q L)
    (f : Flow cap s t) :
    [f.IsMinCost c,
     ∀ v (γ : ArrowWalk (ResidualHom Q) v v), γ.IsCycle →
       (∀ a ∈ γ.arrows, 0 < residualCapacity 0 cap f.toFun a.2.2) → 0 ≤ walkCost (residualCost c) γ,
     ∃ π : V → L, ∀ ⦃x y : V⦄ (a : ResidualHom Q x y),
       0 < residualCapacity 0 cap f.toFun a → π y - π x ≤ residualCost c a,
     ∃ π : V → L, IsComplementarySlack 0 cap c f.toFun π].TFAE := by
  rw [f.isMinCost_iff_toBoundedFlow]; exact f.toBoundedFlow.tfae_isMinCost c

/-- **Weak Duality.** `minCostDualObjective lo hi b c π ≤ assignmentCost c g.val` for all `π, g`. -/
theorem minCostDualObjective_le_assignmentCost {lo hi : Assignment Q K} {b : V → K}
    (c : Assignment Q L) (g : ExcessFlow lo hi b) (π : V → L) :
    minCostDualObjective lo hi b c π ≤ assignmentCost c g.val := by
  rw [← sub_nonneg, cost_sub_dualObjective_eq]
  exact sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ sum_nonneg fun e _ ↦
    arrow_dual_gap_nonneg g.mem_Icc c π e

/-- **Primal--Dual Saddle-Point Equality.** Dual equality holds iff `IsComplementarySlack`. -/
theorem minCostDualObjective_eq_assignmentCost_iff_isComplementarySlack
    {lo hi : Assignment Q K} {b : V → K} (c : Assignment Q L) (f : ExcessFlow lo hi b)
    (π : V → L) : minCostDualObjective lo hi b c π = assignmentCost c f.val ↔
      IsComplementarySlack lo hi c f.val π := by
  rw [eq_comm, ← sub_eq_zero, cost_sub_dualObjective_eq]
  have ht (x y : V) (e : Q x y) := arrow_dual_gap_nonneg f.mem_Icc c π e
  have hs₂ (x y : V) := sum_nonneg fun e (_ : e ∈ univ) ↦ ht x y e
  rw [sum_eq_zero_iff_of_nonneg fun x _ ↦ sum_nonneg fun y (_ : y ∈ univ) ↦ hs₂ x y]
  simp only [mem_univ, true_implies, sum_eq_zero_iff_of_nonneg fun y _ ↦ hs₂ _ y,
    sum_eq_zero_iff_of_nonneg fun e _ ↦ ht _ _ e]
  refine ⟨fun hall ↦ ⟨fun x y e hhi ↦ ?_, fun x y e hlo ↦ ?_⟩, fun ⟨hhi, hlo⟩ x y e ↦ ?_⟩
  · by_contra hneg
    exact (smul_pos (sub_pos.mpr hhi) (lt_max_of_lt_left (neg_pos.mpr (not_le.mp hneg)))).not_ge
      ((le_add_of_nonneg_left (smul_nonneg (sub_nonneg.mpr (f.mem_Icc.1 x y e))
        (le_max_right _ _))).trans_eq (hall x y e))
  · by_contra hpos
    exact (smul_pos (sub_pos.mpr hlo) (lt_max_of_lt_left (not_le.mp hpos))).not_ge
      ((le_add_of_nonneg_right (smul_nonneg (sub_nonneg.mpr (f.mem_Icc.2 x y e))
        (le_max_right _ _))).trans_eq (hall x y e))
  · have h1 : (f.val e - lo e) • max (c.reducedCost π e) 0 = 0 :=
      (f.mem_Icc.1 x y e).eq_or_lt.elim (fun h ↦ by rw [← h, sub_self, zero_smul])
        (fun h ↦ by rw [max_eq_right (hlo e h), smul_zero])
    have h2 : (hi e - f.val e) • max (-c.reducedCost π e) 0 = 0 :=
      (f.mem_Icc.2 x y e).eq_or_lt.elim (fun h ↦ by rw [h, sub_self, zero_smul])
        (fun h ↦ by rw [max_eq_right (neg_nonpos.mpr (hhi e h)), smul_zero])
    rw [h1, h2, add_zero]

/-- **Strong Duality.** `f` has minimum cost iff some `π` attains dual equality. -/
theorem ExcessFlow.exists_minCostDualObjective_eq_iff_isMinCost {lo hi : Assignment Q K}
    {b : V → K} (c : Assignment Q L) (f : ExcessFlow lo hi b) :
    (∃ π : V → L, minCostDualObjective lo hi b c π = assignmentCost c f.val) ↔
      ExcessFlow.IsMinCost c f :=
  (exists_congr fun π ↦ minCostDualObjective_eq_assignmentCost_iff_isComplementarySlack c f π).trans
    (ExcessFlow.exists_isComplementarySlack_iff_isMinCost f)

/-- **Dual Attainment.** Any minimum-cost `f` admits `π` maximizing `minCostDualObjective`. -/
theorem ExcessFlow.exists_isGreatest_minCostDualObjective {lo hi : Assignment Q K} {b : V → K}
    {c : Assignment Q L} {f : ExcessFlow lo hi b} (hf : ExcessFlow.IsMinCost c f) :
    ∃ π : V → L, IsComplementarySlack lo hi c f.val π ∧
      minCostDualObjective lo hi b c π = assignmentCost c f.val ∧
      IsGreatest (Set.range (minCostDualObjective lo hi b c)) (assignmentCost c f.val) := by
  obtain ⟨π, hπ⟩ := (ExcessFlow.exists_isComplementarySlack_iff_isMinCost f).mpr hf
  have heq := (minCostDualObjective_eq_assignmentCost_iff_isComplementarySlack c f π).mpr hπ
  exact ⟨π, hπ, heq, ⟨π, heq⟩,
    fun _ ⟨π', hπ'⟩ ↦ hπ' ▸ minCostDualObjective_le_assignmentCost c f π'⟩
end StrongDuality
end ComplementarySlackness

/-! ### Subgroup integrality, successive shortest augmentation, and slope convexity -/

section IntegralityAndAugmentation
variable {V : Type u} {Q : V → V → Type v} {K : Type w} {L : Type z}
private lemma finite_Icc_inter_zmultiples [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {d : K} (hd : 0 < d) {a b : K}
    (ha : a ∈ AddSubgroup.zmultiples d) (hb : b ∈ AddSubgroup.zmultiples d) :
    {x : K | (a ≤ x ∧ x ≤ b) ∧ x ∈ AddSubgroup.zmultiples d}.Finite := by
  obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
  refine ((Finset.range (n - m + 1).toNat).image (fun j : ℕ ↦ (m + j) • d)).finite_toSet.subset ?_
  rintro _ ⟨⟨h1, h2⟩, k, rfl⟩
  have hmk : m ≤ k := not_lt.mp fun hlt ↦ (smul_lt_smul_of_pos_right hlt hd).not_ge h1
  have hkn : k ≤ n := not_lt.mp fun hlt ↦ (smul_lt_smul_of_pos_right hlt hd).not_ge h2
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range]
  exact ⟨(k - m).toNat, by omega, by rw [show m + ↑(k - m).toNat = k by omega]⟩

private lemma finite_excessFlow_zmultiples [Fintype V] [∀ u v, Fintype (Q u v)]
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K] {lo hi : Assignment Q K} {b : V → K}
    {d : K} (hd : 0 < d) (hlo : ∀ ⦃x y⦄ (e : Q x y), lo e ∈ AddSubgroup.zmultiples d)
    (hhi : ∀ ⦃x y⦄ (e : Q x y), hi e ∈ AddSubgroup.zmultiples d) :
    {f : ExcessFlow lo hi b | ∀ ⦃x y⦄ (e : Q x y), f.val e ∈ AddSubgroup.zmultiples d}.Finite := by
  let S (x y : V) (e : Q x y) := {z : K | (lo e ≤ z ∧ z ≤ hi e) ∧ z ∈ AddSubgroup.zmultiples d}
  have _ (x y : V) (e : Q x y) : Finite (S x y e) :=
    (finite_Icc_inter_zmultiples hd (hlo e) (hhi e)).to_subtype
  have : Finite {f : ExcessFlow lo hi b |
      ∀ ⦃x y⦄ (e : Q x y), f.val e ∈ AddSubgroup.zmultiples d} :=
    Finite.of_injective (fun f x y e ↦
        (⟨f.val.val e, ⟨f.val.mem_Icc.1 x y e, f.val.mem_Icc.2 x y e⟩,
      f.property e⟩ : S x y e)) fun _ _ h ↦ Subtype.ext <| Subtype.ext <|
        funext fun x ↦ funext fun y ↦ funext fun e ↦
          congrArg Subtype.val (congrFun (congrFun (congrFun h x) y) e)
  exact Set.toFinite _

/-- **Cyclic-subgroup attainment and integrality of minimum-cost prescribed-excess flows.** If
`0 < d` and `lo, hi, b` take values in `AddSubgroup.zmultiples d`, any feasible problem admits a
`zmultiples d`-valued assignment achieving minimum cost over *all* `K`-valued assignments. -/
theorem ExcessFlow.exists_isMinCost_mem_zmultiples
    [Fintype V] [∀ u v, Fintype (Q u v)] [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup L] [LinearOrder L] [IsOrderedAddMonoid L] [Module K L] [PosSMulStrictMono K L]
    {lo hi : Assignment Q K} {b : V → K} (c : Assignment Q L) {d : K} (hd : 0 < d)
    (hlo : ∀ ⦃x y⦄ (e : Q x y), lo e ∈ AddSubgroup.zmultiples d)
    (hhi : ∀ ⦃x y⦄ (e : Q x y), hi e ∈ AddSubgroup.zmultiples d)
    (hb : ∀ v, b v ∈ AddSubgroup.zmultiples d) (hne : Nonempty (ExcessFlow lo hi b)) :
    ∃ f : ExcessFlow lo hi b,
      (∀ ⦃x y⦄ (e : Q x y), f.val e ∈ AddSubgroup.zmultiples d) ∧ ExcessFlow.IsMinCost c f := by
  classical
  obtain ⟨f_any⟩ := hne
  have hlo_le : lo ≤ hi := fun x y e ↦ (f_any.mem_Icc.1 x y e).trans (f_any.mem_Icc.2 x y e)
  obtain ⟨f₀, hf₀⟩ := (ExcessFlow.exists_mem_iff hlo_le (AddSubgroup.zmultiples d) hlo hhi hb).mpr
    ((ExcessFlow.nonempty_iff hlo_le).mp ⟨f_any⟩)
  let F_set : Set (ExcessFlow lo hi b) :=
    {f : ExcessFlow lo hi b | ∀ ⦃x y⦄ (e : Q x y), f.val e ∈ AddSubgroup.zmultiples d}
  obtain ⟨f_star, hf_mem, hf_min⟩ := (finite_excessFlow_zmultiples hd hlo hhi).exists_minimalFor
    (assignmentCost c ∘ Subtype.val) F_set ⟨f₀, hf₀⟩
  change ExcessFlow lo hi b at f_star
  refine ⟨f_star, hf_mem,
    (ExcessFlow.isMinCost_iff_forall_isCycle_nonneg f_star).mpr fun v γ hcyc hpos ↦ ?_⟩
  let β : K := γ.bottleneck (residualCapacity lo hi f_star.val) hcyc.arrows_ne_nil
  have hβ_pos : 0 < β := ArrowWalk.lt_bottleneck_iff.2 hpos
  have hβ_mem : β ∈ AddSubgroup.zmultiples d := ArrowWalk.bottleneck_mem fun a _ ↦
    residualCapacity_mem (AddSubgroup.zmultiples d) hlo hhi hf_mem a.2.2
  let g : ExcessFlow lo hi b := ⟨residualUpdate f_star.val (walkAssignment γ β),
    residualUpdate_walkAssignment_mem_Icc (ExcessFlow.mem_Icc f_star) hcyc.nodup_arrows hβ_pos.le
      (fun _ ha ↦ ArrowWalk.bottleneck_le ha),
    funext fun w ↦ by
      rw [excessAt_residualUpdate_walkAssignment_self, ExcessFlow.excessAt_eq f_star]⟩
  have hg_F : g ∈ F_set := fun _ _ e ↦ residualUpdate_mem (AddSubgroup.zmultiples d) hf_mem
    (fun _ _ a ↦ walkAssignment_mem γ hβ_mem a) e
  by_contra hneg; rw [not_le] at hneg
  have hlt : assignmentCost c g.val < assignmentCost c f_star.val := by
    rw [show g.val = residualUpdate f_star.val (walkAssignment γ β) from rfl,
      assignmentCost_residualUpdate, assignmentCost_walkAssignment]
    exact add_lt_of_neg_right _ (by simpa using smul_lt_smul_of_pos_left hneg hβ_pos)
  exact hlt.not_ge (hf_min hg_F hlt.le)

/-- **Integer minimum-cost prescribed-excess attainment (`K = ℤ`).** -/
theorem ExcessFlow.exists_int_isMinCost [Fintype V] [∀ u v, Fintype (Q u v)]
    [AddCommGroup L] [LinearOrder L] [IsOrderedAddMonoid L]
    {lo hi : Assignment Q ℤ} {b : V → ℤ} (c : Assignment Q L)
    (hne : Nonempty (ExcessFlow lo hi b)) : ∃ f : ExcessFlow lo hi b, ExcessFlow.IsMinCost c f := by
  have hz (z : ℤ) : z ∈ AddSubgroup.zmultiples (1 : ℤ) :=
    AddSubgroup.mem_zmultiples_iff.mpr ⟨z, by simp⟩
  obtain ⟨f, -, hf⟩ := ExcessFlow.exists_isMinCost_mem_zmultiples c zero_lt_one
    (fun _ _ e ↦ hz (lo e)) (fun _ _ e ↦ hz (hi e)) (fun v ↦ hz (b v)) hne
  exact ⟨f, hf⟩

/-- **Successive shortest-path complementary-slackness preservation (assignment form).** -/
theorem isComplementarySlack_residualUpdate_walkAssignment
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L]
    {lo hi f : Assignment Q K} {c : Assignment Q L} {π σ : V → L} {s t : V}
    {p : ArrowWalk (ResidualHom Q) s t} {q : K} (hq : 0 ≤ q)
    (hσ_feas : ∀ ⦃x y : V⦄ (a : ResidualHom Q x y),
      0 < residualCapacity lo hi f a → 0 ≤ (residualCost (c.reducedCost π)).reducedCost σ a)
    (hσ_tight : ∀ a ∈ p.arrows, (residualCost (c.reducedCost π)).reducedCost σ a.2.2 = 0) :
    IsComplementarySlack lo hi c (residualUpdate f (walkAssignment p q)) (π + σ) := by
  rw [isComplementarySlack_iff_residual_reducedCost_nonneg]; intro x y a hpos'
  rw [show (residualCost c).reducedCost (π + σ) = (residualCost (c.reducedCost π)).reducedCost σ by
    rw [← Assignment.reducedCost_add_right, residualCost_reducedCost]]
  by_cases hpos : 0 < residualCapacity lo hi f a
  · exact hσ_feas a hpos
  · rw [residualCapacity_residualUpdate] at hpos'
    have hswap_pos : 0 < walkAssignment p q (a.swap : ResidualHom Q y x) := by
      by_contra hle0
      have hsub := sub_le_sub (not_lt.mp hpos) (walkAssignment_nonneg p hq x y a)
      exact hpos'.not_ge ((add_le_add hsub (not_lt.mp hle0)).trans_eq (by simp))
    have hmem : (⟨y, x, a.swap⟩ : Σ u v, ResidualHom Q u v) ∈ p.arrows := by
      by_contra hnot
      rw [walkAssignment_eq_zero_of_notMem p q hnot] at hswap_pos; exact lt_irrefl 0 hswap_pos
    have hanti : (residualCost (c.reducedCost π)).reducedCost σ a =
        -(residualCost (c.reducedCost π)).reducedCost σ (a.swap : ResidualHom Q y x) := by
      rw [← residualCost_reducedCost, ← ResidualHom.symm_def, ← ResidualHom.symm_symm a,
        residualCost_symm (a := ResidualHom.symm a), ResidualHom.symm_symm]
    rw [hanti, hσ_tight ⟨y, x, a.swap⟩ hmem, neg_zero]

/-- **Existence of shortest augmenting path and Bellman--Ford dual potential update.** -/
theorem BoundedFlow.exists_shortest_augmenting_path_potential
    [Fintype V] [∀ u v, Fintype (Q u v)] [AddCommGroup K] [PartialOrder K] [IsOrderedAddMonoid K]
    [AddCommGroup L] [LinearOrder L] [IsOrderedAddMonoid L]
    {lo hi : Assignment Q K} {s t : V} {c : Assignment Q L} (f : BoundedFlow lo hi s t)
    {π : V → L} (hπ : IsComplementarySlack lo hi c f.toFun π)
    (hreach : PositiveReachable (residualCapacity lo hi f.toFun) s t) :
    ∃ (p : ArrowWalk (ResidualHom Q) s t) (σ : V → L),
      p.IsPath ∧ (∀ a ∈ p.arrows, 0 < residualCapacity lo hi f.toFun a.2.2) ∧
      (∀ ⦃x y : V⦄ (a : ResidualHom Q x y), 0 < residualCapacity lo hi f.toFun a →
        0 ≤ (residualCost (c.reducedCost π)).reducedCost σ a) ∧
      (∀ a ∈ p.arrows, (residualCost (c.reducedCost π)).reducedCost σ a.2.2 = 0) := by
  classical
  let cap := residualCapacity lo hi f.toFun; let w := residualCost (c.reducedCost π)
  have hw : ∀ ⦃x y : V⦄ (a : ResidualHom Q x y), 0 < cap a → 0 ≤ w a := fun _ _ a ha ↦ by
    rw [show w = (residualCost c).reducedCost π from residualCost_reducedCost c π]
    exact isComplementarySlack_iff_residual_reducedCost_nonneg.mp hπ a ha
  let qv : Quiver V := ⟨PositiveHom cap⟩
  let ft_hom : ∀ u v : V, Fintype (@Quiver.Hom V qv u v) := fun _ _ ↦ Subtype.fintype _
  let wt : ∀ {u v : V}, @Quiver.Hom V qv u v → L := fun e ↦ w e.val
  obtain ⟨p₀, σ, hp₀_nd, -, hσ_feas, hp₀_wt, -, -, -, -⟩ :=
    @Quiver.IsConservativeWeight.exists_path_isFeasiblePotential_eq V qv _ ft_hom L _ _ _ wt
      (@Quiver.isConservativeWeight_of_nonneg V qv L _ _ _ wt fun _ _ e ↦ hw e.val e.property) s t
      ((positiveReachable_iff_nonempty_arrowWalk (c := cap)).mp hreach)
  let p : ArrowWalk (ResidualHom Q) s t :=
    @Prefunctor.mapPath V ⟨PositiveHom cap⟩ V ⟨ResidualHom Q⟩ (PositiveHom.incl cap) s t p₀
  have hp_pos : ∀ a ∈ p.arrows, 0 < cap a.2.2 :=
    fun _ ha ↦ PositiveHom.pos_of_mem_arrows_mapPath_incl p₀ ha
  have hσ_nonneg : ∀ ⦃x y : V⦄ (a : ResidualHom Q x y), 0 < cap a → 0 ≤ w.reducedCost σ a :=
    fun _ _ a ha ↦
      (@Quiver.isFeasiblePotential_iff_reducedCost_nonneg V qv L _ _ _ wt σ).mp hσ_feas ⟨a, ha⟩
  have hwalk_zero : walkCost (w.reducedCost σ) p = 0 := by
    rw [walkCost_reducedCost, walkCost_mapPath_incl,
      walkCost_eq_addWeight (Q := PositiveHom cap) (fun _ _ e ↦ w e.val) p₀]
    change @Quiver.Path.addWeight V qv L _ wt s t p₀ + σ s - σ t = 0; rw [hp₀_wt]; abel
  have hp_path : p.IsPath := by
    rw [ArrowWalk.isPath_def, ArrowWalk.vertices_mapPath_of_obj_eq_id _ rfl]
    exact hp₀_nd
  exact ⟨p, σ, hp_path, hp_pos, hσ_nonneg, (walkCost_eq_zero_iff_forall_mem_arrows_of_nonneg
    (fun a ha ↦ hσ_nonneg a.2.2 (hp_pos a ha))).mp hwalk_zero⟩
section SuccessiveShortest
variable [Fintype V] [∀ u v, Fintype (Q u v)] [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup L] [LinearOrder L] [IsOrderedAddMonoid L] [Module K L] [PosSMulStrictMono K L]
/-- **Successive shortest augmenting path preservation (`BoundedFlow` form).** -/
theorem BoundedFlow.isComplementarySlack_update_walkAssignment {lo hi : Assignment Q K} {s t : V}
    {c : Assignment Q L} (f : BoundedFlow lo hi s t) {π σ : V → L}
    {p : ArrowWalk (ResidualHom Q) s t} (hp : p.arrows.Nodup) {q : K} (hq : 0 ≤ q)
    (hle : ∀ a ∈ p.arrows, q ≤ residualCapacity lo hi f.toFun a.2.2)
    (hσ_feas : ∀ ⦃x y : V⦄ (a : ResidualHom Q x y),
      0 < residualCapacity lo hi f.toFun a → 0 ≤ (residualCost (c.reducedCost π)).reducedCost σ a)
    (hσ_tight : ∀ a ∈ p.arrows, (residualCost (c.reducedCost π)).reducedCost σ a.2.2 = 0) :
    let r := (walkFlow p hp hq (residualCapacity_nonneg f.mem_Icc) hle).toBoundedFlow
    IsComplementarySlack lo hi c (f.update r).toFun (π + σ) ∧ (f.update r).IsMinCost c ∧
      assignmentCost c (f.update r).toFun =
        assignmentCost c f.toFun + q • walkCost (residualCost c) p := by
  intro r; have hfn : (f.update r).toFun = residualUpdate f.toFun (walkAssignment p q) := by
    simp [r]
  have hcs : IsComplementarySlack lo hi c (f.update r).toFun (π + σ) :=
    hfn ▸ isComplementarySlack_residualUpdate_walkAssignment hq hσ_feas hσ_tight
  exact ⟨hcs, ((f.update r).isMinCost_iff_excessFlow c).mpr
    ((ExcessFlow.exists_isComplementarySlack_iff_isMinCost _).mp ⟨_, hcs⟩),
    by rw [hfn, assignmentCost_residualUpdate, assignmentCost_walkAssignment]⟩

/-- Corollary extracting `IsMinCost` directly for successive shortest-path augmentation. -/
theorem BoundedFlow.isMinCost_update_walkAssignment {lo hi : Assignment Q K} {s t : V}
    {c : Assignment Q L} (f : BoundedFlow lo hi s t) {π σ : V → L}
    {p : ArrowWalk (ResidualHom Q) s t} (hp : p.arrows.Nodup) {q : K} (hq : 0 ≤ q)
    (hle : ∀ a ∈ p.arrows, q ≤ residualCapacity lo hi f.toFun a.2.2)
    (hσ_feas : ∀ ⦃x y : V⦄ (a : ResidualHom Q x y),
      0 < residualCapacity lo hi f.toFun a → 0 ≤ (residualCost (c.reducedCost π)).reducedCost σ a)
    (hσ_tight : ∀ a ∈ p.arrows, (residualCost (c.reducedCost π)).reducedCost σ a.2.2 = 0) :
    (f.update (walkFlow p hp hq (residualCapacity_nonneg f.mem_Icc) hle).toBoundedFlow).IsMinCost
      c := (f.isComplementarySlack_update_walkAssignment hp hq hle hσ_feas hσ_tight).2.1
end SuccessiveShortest
section SlopeConvexity
private lemma assignmentCost_nonneg_of_forall_pos_nonneg
    [Fintype V] [∀ u v, Fintype (Q u v)] [Ring K] [LinearOrder K]
    [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L] [Module K L] [PosSMulStrictMono K L]
    {w : Assignment Q L} {r : Assignment Q K} (hr : 0 ≤ r)
    (hw : ∀ ⦃x y : V⦄ (e : Q x y), 0 < r e → 0 ≤ w e) : 0 ≤ assignmentCost w r := by
  rw [assignmentCost_def]; refine sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ sum_nonneg fun e _ ↦ ?_
  have hre : 0 ≤ r e := hr u v e
  exact hre.eq_or_lt.elim (fun h0 ↦ by rw [← h0, zero_smul]) fun hp ↦ smul_nonneg hp.le (hw e hp)

private lemma sum_excessAt_boundedFlow_smul [Fintype V] [∀ u v, Fintype (Q u v)]
    [Ring K] [Preorder K] [AddCommGroup L] [Module K L] {lo hi : Assignment Q K} {s t : V}
    (f : BoundedFlow lo hi s t) (π : V → L) :
    ∑ v : V, excessAt f.toFun v • π v = f.val • (π t - π s) := by
  classical
  rw [f.excessAt_eq_single_sub_single]
  simp only [Pi.sub_apply, sub_smul, sum_sub_distrib, Pi.single_apply, ite_smul, zero_smul,
    sum_ite_eq', mem_univ, ↓reduceIte, smul_sub]
variable [Fintype V] [∀ u v, Fintype (Q u v)] [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup L] [LinearOrder L] [IsOrderedAddMonoid L] [Module K L] [PosSMulStrictMono K L]
/-- **Slope monotonicity (convexity) of minimum-cost bounded terminal flows.** -/
theorem BoundedFlow.slope_mono_of_isMinCost {lo hi : Assignment Q K} {s t : V}
    {c : Assignment Q L} {f₁ f₂ f₃ : BoundedFlow lo hi s t}
    (hf₂ : f₂.IsMinCost c) (h12 : f₁.val ≤ f₂.val) (h23 : f₂.val ≤ f₃.val) :
    (f₃.val - f₂.val) • (assignmentCost c f₂.toFun - assignmentCost c f₁.toFun) ≤
      (f₂.val - f₁.val) • (assignmentCost c f₃.toFun - assignmentCost c f₂.toFun) := by
  obtain ⟨π, hπ_cs⟩ := (ExcessFlow.exists_isComplementarySlack_iff_isMinCost f₂.toExcessFlow).mpr
    ((f₂.isMinCost_iff_excessFlow c).mp hf₂)
  have hπ := isComplementarySlack_iff_residual_reducedCost_nonneg.mp hπ_cs
  have hstep (g : BoundedFlow lo hi s t) :
      0 ≤ (assignmentCost c g.toFun - assignmentCost c f₂.toFun) -
        (g.val - f₂.val) • (π t - π s) := by
    have hr := residualDifference_mem_Icc f₂.mem_Icc g.mem_Icc
    have h0 := assignmentCost_nonneg_of_forall_pos_nonneg hr.1 fun x y a ha ↦
      hπ a (ha.trans_le (hr.2 x y a))
    rw [← residualCost_reducedCost, assignmentCost_residualNet, residualNet_residualDifference,
      assignmentCost_sub_right, assignmentCost_reducedCost, assignmentCost_reducedCost,
      sum_excessAt_boundedFlow_smul g π, sum_excessAt_boundedFlow_smul f₂ π] at h0
    convert h0 using 1; rw [sub_smul]; abel
  have hle₁₂ : assignmentCost c f₂.toFun - assignmentCost c f₁.toFun ≤
      (f₂.val - f₁.val) • (π t - π s) := sub_nonneg.mp <|
    (by have := hstep f₁; convert this using 1; rw [sub_smul, sub_smul]; abel)
  refine (smul_le_smul_of_nonneg_left hle₁₂ (sub_nonneg.mpr h23)).trans ?_
  rw [smul_smul, mul_comm, ← smul_smul]
  exact smul_le_smul_of_nonneg_left (sub_nonneg.mp (hstep f₃)) (sub_nonneg.mpr h12)

/-- **Slope monotonicity (convexity) of minimum-cost ordinary `s`--`t` flows.** -/
theorem Flow.slope_mono_of_isMinCost {cap : Assignment Q K} {s t : V} {c : Assignment Q L}
    {f₁ f₂ f₃ : Flow cap s t} (hf₂ : f₂.IsMinCost c) (h12 : f₁.val ≤ f₂.val)
    (h23 : f₂.val ≤ f₃.val) :
    (f₃.val - f₂.val) • (assignmentCost c f₂.toFun - assignmentCost c f₁.toFun) ≤
      (f₂.val - f₁.val) • (assignmentCost c f₃.toFun - assignmentCost c f₂.toFun) :=
  BoundedFlow.slope_mono_of_isMinCost (f₁ := f₁.toBoundedFlow) (f₂ := f₂.toBoundedFlow)
    (f₃ := f₃.toBoundedFlow) ((f₂.isMinCost_iff_toBoundedFlow c).mp hf₂) h12 h23
end SlopeConvexity
end IntegralityAndAugmentation

/-! ### Nontrivial `Fin 3` witnesses for minimum-cost flows, duality, and convexity -/

section Witnesses
/-- Capacities on `Fin 3`: `1` along `0 → 1 → 2` and `2` on `0 → 2`. -/
def finThreeRelayCap : Assignment (fun _ _ : Fin 3 ↦ Unit) ℤ :=
  fun u v _ ↦ if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) then 1 else if u = 0 ∧ v = 2 then 2 else 0

/-- Unit arrow costs on `Fin 3`: cost `1 + 1 = 2` along `0 → 1 → 2` and `5` on `0 → 2`. -/
def finThreeRelayCost : Assignment (fun _ _ : Fin 3 ↦ Unit) ℤ :=
  fun u v _ ↦ if u = 0 ∧ v = 2 then 5 else 1

/-- Zero `0`--`2` flow on `Fin 3` (value `0`, cost `0`). -/
def finThreeRelayFlowZero : Flow finThreeRelayCap 0 2 :=
  Flow.zero fun u v ⟨⟩ ↦ by fin_cases u <;> fin_cases v <;> decide

/-- Optimal value-`1` flow routing `1` unit along `0 → 1 → 2` (cost `2`). -/
noncomputable def finThreeRelayFlowOptOne : Flow finThreeRelayCap 0 2 :=
  ⟨⟨walkAssignment (((ArrowWalk.nil 0).cons (x := 1) ()).cons (x := 2) ()) 1,
    ⟨walkAssignment_nonneg _ zero_le_one, fun u v ⟨⟩ ↦ by
      fin_cases u <;> fin_cases v <;> simp [finThreeRelayCap, Assignment.single_apply]⟩,
    fun _ hv0 hv2 ↦ by simp [hv0, hv2]⟩, by simp⟩

/-- Suboptimal value-`1` flow routing `1` unit along `0 → 2` (cost `5`). -/
noncomputable def finThreeRelayFlowSuboptOne : Flow finThreeRelayCap 0 2 :=
  ⟨⟨walkAssignment ((ArrowWalk.nil 0).cons (x := 2) ()) 1,
    ⟨walkAssignment_nonneg _ zero_le_one, fun u v ⟨⟩ ↦ by
      fin_cases u <;> fin_cases v <;> simp [finThreeRelayCap, Assignment.single_apply]⟩,
    fun _ hv0 hv2 ↦ by simp [hv0, hv2]⟩, by simp⟩

/-- Optimal value-`2` flow saturating `0 → 1 → 2` and sending `1` unit on `0 → 2` (cost `7`). -/
noncomputable def finThreeRelayFlowOptTwo : Flow finThreeRelayCap 0 2 :=
  ⟨⟨finThreeRelayFlowOptOne.toFun + finThreeRelayFlowSuboptOne.toFun,
    ⟨fun u v e ↦ add_nonneg (finThreeRelayFlowOptOne.mem_Icc.1 u v e)
      (finThreeRelayFlowSuboptOne.mem_Icc.1 u v e), fun u v ⟨⟩ ↦ by fin_cases u <;> fin_cases v <;>
        simp [finThreeRelayFlowOptOne, finThreeRelayFlowSuboptOne, finThreeRelayCap,
          Assignment.single_apply]⟩,
    fun _ hv0 hv2 ↦ by
      simp [finThreeRelayFlowOptOne, finThreeRelayFlowSuboptOne, hv0, hv2]⟩,
    by simp [finThreeRelayFlowOptOne, finThreeRelayFlowSuboptOne]⟩

private lemma isMinCost_of_cs {f : Flow finThreeRelayCap 0 2} {π : Fin 3 → ℤ}
    (h : IsComplementarySlack 0 finThreeRelayCap finThreeRelayCost f.toFun π) :
    f.IsMinCost finThreeRelayCost :=
  (f.isMinCost_iff_toBoundedFlow _).mpr <| (f.toBoundedFlow.isMinCost_iff_excessFlow _).mpr <|
    (ExcessFlow.exists_isComplementarySlack_iff_isMinCost _).mp ⟨π, h⟩

private lemma cs_finThreeRelayFlowOptOne : IsComplementarySlack 0 finThreeRelayCap finThreeRelayCost
    finThreeRelayFlowOptOne.toFun (fun v : Fin 3 ↦ (v : ℤ)) :=
  ⟨fun x y ⟨⟩ h ↦ by fin_cases x <;> fin_cases y <;>
    simp [finThreeRelayFlowOptOne, finThreeRelayCap, finThreeRelayCost, Assignment.single_apply]
      at h ⊢,
   fun x y ⟨⟩ h ↦ by fin_cases x <;> fin_cases y <;>
    simp [finThreeRelayFlowOptOne, finThreeRelayCost, Assignment.single_apply] at h ⊢⟩

/-- `finThreeRelayFlowOptOne` has minimum cost (`2`) and attains dual objective `2` at `π = id`. -/
theorem isMinCost_finThreeRelayFlowOptOne :
    finThreeRelayFlowOptOne.IsMinCost finThreeRelayCost ∧
      minCostDualObjective 0 finThreeRelayCap (excessAt finThreeRelayFlowOptOne.toFun)
        finThreeRelayCost (fun v : Fin 3 ↦ (v : ℤ)) =
        assignmentCost finThreeRelayCost finThreeRelayFlowOptOne.toFun :=
  ⟨isMinCost_of_cs cs_finThreeRelayFlowOptOne,
   (minCostDualObjective_eq_assignmentCost_iff_isComplementarySlack finThreeRelayCost
     finThreeRelayFlowOptOne.toBoundedFlow.toExcessFlow _).mpr cs_finThreeRelayFlowOptOne⟩

/-- `finThreeRelayFlowSuboptOne` (`cost = 5 > 2`) is *not* a minimum-cost flow of value `1`. -/
theorem not_isMinCost_finThreeRelayFlowSuboptOne :
    ¬ finThreeRelayFlowSuboptOne.IsMinCost finThreeRelayCost := fun hmin ↦ by
  have hle := hmin finThreeRelayFlowOptOne
    (by simp [BoundedFlow.val_def, finThreeRelayFlowOptOne, finThreeRelayFlowSuboptOne])
  simp [finThreeRelayFlowOptOne, finThreeRelayFlowSuboptOne, finThreeRelayCost] at hle

/-- Non-vacuity witness on `Fin 3` separating `Flow.IsMinCost` from `¬ Flow.IsMinCost` at value `1`,
certifying strong LP duality, and exhibiting strict slope convexity (`2 < 5`) across `0, 1, 2`. -/
theorem exists_nontrivial_minCostFlow_witness :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (Q : V → V → Type)
      (_ : ∀ u v, Fintype (Q u v)) (cap c : Assignment Q ℤ) (s t : V)
      (f₀ f₁ f₁' f₂ : Flow cap s t) (π : V → ℤ),
      f₀.val = 0 ∧ f₁.val = 1 ∧ f₁'.val = 1 ∧ f₂.val = 2 ∧
      f₀.IsMinCost c ∧ f₁.IsMinCost c ∧ ¬ f₁'.IsMinCost c ∧ f₂.IsMinCost c ∧
      IsComplementarySlack 0 cap c f₁.toFun π ∧
      minCostDualObjective 0 cap (excessAt f₁.toFun) c π = assignmentCost c f₁.toFun ∧
      assignmentCost c f₁.toFun - assignmentCost c f₀.toFun <
        assignmentCost c f₂.toFun - assignmentCost c f₁.toFun := by
  let π₂ : Fin 3 → ℤ := fun v ↦ if v = 0 then 0 else if v = 1 then 4 else 5
  refine ⟨Fin 3, inferInstance, inferInstance, fun _ _ ↦ Unit, inferInstance, finThreeRelayCap,
    finThreeRelayCost, 0, 2, finThreeRelayFlowZero, finThreeRelayFlowOptOne,
    finThreeRelayFlowSuboptOne, finThreeRelayFlowOptTwo, fun v : Fin 3 ↦ (v : ℤ), Flow.val_zero _,
    by simp [BoundedFlow.val_def, finThreeRelayFlowOptOne],
    by simp [BoundedFlow.val_def, finThreeRelayFlowSuboptOne],
    by simp [BoundedFlow.val_def, finThreeRelayFlowOptTwo, finThreeRelayFlowOptOne,
      finThreeRelayFlowSuboptOne],
    isMinCost_of_cs (π := 0) ⟨fun x y ⟨⟩ h ↦ by fin_cases x <;> fin_cases y <;>
      simp [finThreeRelayFlowZero, Flow.zero_toFun, finThreeRelayCap, finThreeRelayCost] at h ⊢,
      fun _ _ ⟨⟩ h ↦ by simp [finThreeRelayFlowZero, Flow.zero_toFun] at h⟩,
    isMinCost_finThreeRelayFlowOptOne.1, not_isMinCost_finThreeRelayFlowSuboptOne,
    isMinCost_of_cs (π := π₂) ⟨fun x y ⟨⟩ h ↦ by fin_cases x <;> fin_cases y <;>
      simp [finThreeRelayFlowOptTwo, finThreeRelayFlowOptOne, finThreeRelayFlowSuboptOne,
        finThreeRelayCap, finThreeRelayCost, Assignment.single_apply, π₂] at h ⊢,
      fun x y ⟨⟩ h ↦ by fin_cases x <;> fin_cases y <;>
        simp [finThreeRelayFlowOptTwo, finThreeRelayFlowOptOne, finThreeRelayFlowSuboptOne,
          finThreeRelayCost, Assignment.single_apply, π₂] at h ⊢⟩,
    cs_finThreeRelayFlowOptOne, isMinCost_finThreeRelayFlowOptOne.2,
    by simp [finThreeRelayCost, finThreeRelayFlowZero, Flow.zero_toFun, finThreeRelayFlowOptOne,
      finThreeRelayFlowSuboptOne, finThreeRelayFlowOptTwo, assignmentCost_add_right]⟩

/-- Non-vacuity witness on `Fin 2` separating `IsMinCostCirculation` from
`¬ IsMinCostCirculation` among feasible circulations with a nonzero minimum-cost circulation. -/
theorem exists_nontrivial_isMinCostCirculation_and_not :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (Q : V → V → Type)
      (_ : ∀ u v, Fintype (Q u v)) (lo hi : Assignment Q ℤ) (c : Assignment Q ℤ)
      (f₁ f₂ : Assignment Q ℤ), f₁ ≠ 0 ∧ f₂ ∈ Set.Icc lo hi ∧ IsCirculation f₂ ∧
      IsMinCostCirculation lo hi c f₁ ∧ ¬ IsMinCostCirculation lo hi c f₂ := by
  let Q : Fin 2 → Fin 2 → Type := fun _ _ ↦ Unit
  let lo : Assignment Q ℤ := 0
  let hi : Assignment Q ℤ := fun u v _ ↦ if u ≠ v then 1 else 0
  let c : Assignment Q ℤ := fun u v _ ↦ if u = 0 ∧ v = 1 then -2 else 1
  let f₁ : Assignment Q ℤ := hi
  let π : Fin 2 → ℤ := fun v ↦ if v = 0 then 0 else -1
  have h0_mem : (0 : Assignment Q ℤ) ∈ Set.Icc lo hi :=
    ⟨le_rfl, fun u v ⟨⟩ ↦ by fin_cases u <;> fin_cases v <;> decide⟩
  have hf₁_mem : f₁ ∈ Set.Icc lo hi := ⟨h0_mem.2, le_rfl⟩
  have hf₁_ex : excessAt f₁ = 0 := by
    funext v; rw [excessAt_def]; fin_cases v <;> decide
  have hcs : IsComplementarySlack lo hi c f₁ π :=
    ⟨fun x y ⟨⟩ h ↦ absurd h (lt_irrefl _),
     fun x y ⟨⟩ h ↦ by fin_cases x <;> fin_cases y <;> simp [lo, f₁, hi, c, π] at h ⊢⟩
  let ef₁ : ExcessFlow lo hi 0 := ⟨f₁, hf₁_mem, hf₁_ex⟩
  have hmin₁ : IsMinCostCirculation lo hi c f₁ :=
    (ExcessFlow.isMinCost_zero_iff_isMinCostCirculation ef₁).mp
      ((ExcessFlow.exists_isComplementarySlack_iff_isMinCost ef₁).mp ⟨π, hcs⟩)
  refine ⟨Fin 2, inferInstance, inferInstance, Q, inferInstance, lo, hi, c, f₁, 0, ?_, h0_mem,
    isCirculation_zero, hmin₁, ?_⟩
  · intro h; have := congrFun (congrFun (congrFun h 0) 1) (); simp [f₁, hi] at this
  · intro hmin₂
    have hle := hmin₂.2.2 f₁ hf₁_mem ((isCirculation_iff _).mpr (congrFun hf₁_ex))
    simp only [assignmentCost_def, f₁, hi, c] at hle
    revert hle; decide

/-- Non-vacuity witness on `Fin 3` separating `IsComplementarySlack` from
`¬ IsComplementarySlack` on a minimum-cost flow across two node potentials. -/
theorem exists_nontrivial_isComplementarySlack_and_not :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (Q : V → V → Type)
      (_ : ∀ u v, Fintype (Q u v)) (lo hi : Assignment Q ℤ) (c : Assignment Q ℤ)
      (f : Assignment Q ℤ) (π₁ π₂ : V → ℤ),
      IsComplementarySlack lo hi c f π₁ ∧ ¬ IsComplementarySlack lo hi c f π₂ := by
  refine ⟨Fin 3, inferInstance, inferInstance, fun _ _ ↦ Unit, inferInstance, 0, finThreeRelayCap,
    finThreeRelayCost, finThreeRelayFlowOptOne.toFun, fun v : Fin 3 ↦ (v : ℤ), 0,
    cs_finThreeRelayFlowOptOne, ?_⟩
  intro hcs
  have h01 := hcs.2 (x := (0 : Fin 3)) (y := (1 : Fin 3)) ()
    (by simp [finThreeRelayFlowOptOne, Assignment.single_apply])
  simp [finThreeRelayCost] at h01
end Witnesses
end TauCeti
