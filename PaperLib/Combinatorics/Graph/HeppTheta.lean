/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.HeppBound
public import PaperLib.Combinatorics.Graph.HeppCycle
public import PaperLib.Combinatorics.Graph.Tree
public import TauCeti.Combinatorics.Graph.Union

import PaperLib.Combinatorics.Graph.HeppFactorization
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Theta Multigraphs and Two-Loop Hepp Bounds

This module defines the two-loop theta multigraph `Graph.thetaGraph a b c` (`a, b, c ≥ 1`) with
two poles joined by three internally disjoint paths of lengths `a`, `b`, `c`, establishes its
connectedness, cyclomatic number `2`, edge-deletion reduction to `cyclicMultigraph`, closed rational
polynomial ratio formula `Graph.heppBound_thetaGraph_poly`, the 3-edge banana evaluation
`Graph.heppBound_banana_three`, and the sharpness example
`Graph.heppBound_union_ne_mul_of_not_subsingleton` for vertex-subsingleton factorization.

## References

* Michael Borinsky, Jury Radkovski, Suriyah Rajalingam Kannagi, *Tropical QFT and the
  sine-Gordon model*, arXiv:2610.12653 (2026) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped Graph

universe u v

namespace Graph

section ThetaGraph

private def branchEndpoints {V : Type u} (lPole rPole : V) {m : ℕ}
    (wrap : Fin (m - 1) → V) (e : Fin m) : V × V :=
  (if _ : e.val = 0 then lPole else wrap ⟨e.val - 1, by omega⟩,
   if _ : e.val + 1 = m then rPole else wrap ⟨e.val, by omega⟩)

private def thetaEndpoints (a b c : ℕ) :
    Fin a ⊕ Fin b ⊕ Fin c →
      (Bool ⊕ (Fin (a - 1) ⊕ Fin (b - 1) ⊕ Fin (c - 1))) ×
      (Bool ⊕ (Fin (a - 1) ⊕ Fin (b - 1) ⊕ Fin (c - 1)))
  | .inl e => branchEndpoints (.inl false) (.inl true) (fun i ↦ .inr (.inl i)) e
  | .inr (.inl e) => branchEndpoints (.inl false) (.inl true) (fun i ↦ .inr (.inr (.inl i))) e
  | .inr (.inr e) => branchEndpoints (.inl false) (.inl true) (fun i ↦ .inr (.inr (.inr i))) e

/-- The canonical theta multigraph `thetaGraph a b c`, with two poles `false` and `true` joined
by three internally disjoint paths of lengths `a`, `b`, and `c` (used for `a, b, c ≥ 1`). -/
def thetaGraph (a b c : ℕ) :
    Graph (Bool ⊕ (Fin (a - 1) ⊕ Fin (b - 1) ⊕ Fin (c - 1))) (Fin a ⊕ Fin b ⊕ Fin c) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y :=
    let p := thetaEndpoints a b c e; (x = p.1 ∧ y = p.2) ∨ (y = p.1 ∧ x = p.2)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨(thetaEndpoints a b c e).1, (thetaEndpoints a b c e).2, Or.inl ⟨rfl, rfl⟩⟩,
      fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- Both the vertex set and the edge set of `Graph.thetaGraph` are `Set.univ`. -/
theorem thetaGraph_def (a b c : ℕ) :
    V(thetaGraph a b c) = Set.univ ∧ E(thetaGraph a b c) = Set.univ := by
  refine ⟨?_, ?_⟩ <;> rw [thetaGraph]

/-- The vertex set of `thetaGraph a b c` is `Set.univ`. -/
@[simp, grind =] theorem vertexSet_thetaGraph (a b c : ℕ) :
    V(thetaGraph a b c) = Set.univ := by rw [thetaGraph]

/-- The edge set of `thetaGraph a b c` is `Set.univ`. -/
@[simp, grind =] theorem edgeSet_thetaGraph (a b c : ℕ) :
    E(thetaGraph a b c) = Set.univ := by rw [thetaGraph]

/-- Link characterization on the first branch of `thetaGraph a b c`. -/
@[simp, grind =] theorem thetaGraph_isLink_inl (a b c : ℕ)
    (e : Fin a) (x y : Bool ⊕ (Fin (a - 1) ⊕ Fin (b - 1) ⊕ Fin (c - 1))) :
    (thetaGraph a b c).IsLink (.inl e) x y ↔
      (x = (if _ : e.val = 0 then .inl false else .inr (.inl ⟨e.val - 1, by omega⟩)) ∧
        y = (if _ : e.val + 1 = a then .inl true else .inr (.inl ⟨e.val, by omega⟩))) ∨
      (y = (if _ : e.val = 0 then .inl false else .inr (.inl ⟨e.val - 1, by omega⟩)) ∧
        x = (if _ : e.val + 1 = a then .inl true else .inr (.inl ⟨e.val, by omega⟩))) := by
  rw [thetaGraph]; rfl

/-- Link characterization on the second branch of `thetaGraph a b c`. -/
@[simp, grind =] theorem thetaGraph_isLink_inr_inl (a b c : ℕ)
    (e : Fin b) (x y : Bool ⊕ (Fin (a - 1) ⊕ Fin (b - 1) ⊕ Fin (c - 1))) :
    (thetaGraph a b c).IsLink (.inr (.inl e)) x y ↔
      (x = (if _ : e.val = 0 then .inl false else .inr (.inr (.inl ⟨e.val - 1, by omega⟩))) ∧
        y = (if _ : e.val + 1 = b then .inl true else
          .inr (.inr (.inl ⟨e.val, by omega⟩)))) ∨
      (y = (if _ : e.val = 0 then .inl false else .inr (.inr (.inl ⟨e.val - 1, by omega⟩))) ∧
        x = (if _ : e.val + 1 = b then .inl true else
          .inr (.inr (.inl ⟨e.val, by omega⟩)))) := by
  rw [thetaGraph]; rfl

/-- Link characterization on the third branch of `thetaGraph a b c`. -/
@[simp, grind =] theorem thetaGraph_isLink_inr_inr (a b c : ℕ)
    (e : Fin c) (x y : Bool ⊕ (Fin (a - 1) ⊕ Fin (b - 1) ⊕ Fin (c - 1))) :
    (thetaGraph a b c).IsLink (.inr (.inr e)) x y ↔
      (x = (if _ : e.val = 0 then .inl false else .inr (.inr (.inr ⟨e.val - 1, by omega⟩))) ∧
        y = (if _ : e.val + 1 = c then .inl true else
          .inr (.inr (.inr ⟨e.val, by omega⟩)))) ∨
      (y = (if _ : e.val = 0 then .inl false else .inr (.inr (.inr ⟨e.val - 1, by omega⟩))) ∧
        x = (if _ : e.val + 1 = c then .inl true else
          .inr (.inr (.inr ⟨e.val, by omega⟩)))) := by
  rw [thetaGraph]; rfl

private theorem thetaGraph_isLink_iff (a b c : ℕ) (e : Fin a ⊕ Fin b ⊕ Fin c) (x y) :
    (thetaGraph a b c).IsLink e x y ↔
      let p := thetaEndpoints a b c e; (x = p.1 ∧ y = p.2) ∨ (y = p.1 ∧ x = p.2) := by
  rw [thetaGraph]

private theorem thetaGraph_isLink_endpoints (a b c : ℕ) (e : Fin a ⊕ Fin b ⊕ Fin c) :
    (thetaGraph a b c).IsLink e (thetaEndpoints a b c e).1 (thetaEndpoints a b c e).2 := by
  rw [thetaGraph]; exact Or.inl ⟨rfl, rfl⟩

private theorem branch_reachable {V : Type u} {E : Type v} {G : Graph V E}
    (lPole rPole : V) {m : ℕ} [NeZero m] (wrap : Fin (m - 1) → V) (toEdge : Fin m → E)
    (hlink : ∀ e : Fin m, G.IsLink (toEdge e) (branchEndpoints lPole rPole wrap e).1
      (branchEndpoints lPole rPole wrap e).2) :
    (∀ k (hk : k < m - 1), G.Reachable lPole (wrap ⟨k, hk⟩)) ∧ G.Reachable lPole rPole := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hwrap : ∀ k (hk : k < m - 1), G.Reachable lPole (wrap ⟨k, hk⟩) := fun k ↦ by
    induction k with
    | zero =>
      intro hk
      have h0 : G.IsLink (toEdge ⟨0, by omega⟩) lPole (wrap ⟨0, hk⟩) := by
        simpa [branchEndpoints, show (0 : ℕ) + 1 ≠ m by omega] using hlink ⟨0, by omega⟩
      exact h0.reachable
    | succ k ih =>
      intro hk
      have hs : G.IsLink (toEdge ⟨k + 1, by omega⟩) (wrap ⟨k, by omega⟩) (wrap ⟨k + 1, hk⟩) := by
        simpa [branchEndpoints, show k + 1 ≠ 0 by omega, show (k + 1) + 1 ≠ m by omega] using
          hlink ⟨k + 1, by omega⟩
      exact (ih (by omega)).trans hs.reachable
  refine ⟨hwrap, ?_⟩
  by_cases hm1 : m = 1
  · subst hm1
    have h0 : G.IsLink (toEdge ⟨0, by omega⟩) lPole rPole := by
      simpa [branchEndpoints] using hlink ⟨0, by omega⟩
    exact h0.reachable
  · have hlast : G.IsLink (toEdge ⟨m - 1, by omega⟩) (wrap ⟨m - 2, by omega⟩) rPole := by
      simpa [branchEndpoints, show m - 1 ≠ 0 by omega, show (m - 1) + 1 = m by omega,
        show (m - 1) - 1 = m - 2 by omega] using hlink ⟨m - 1, by omega⟩
    exact (hwrap (m - 2) (by omega)).trans hlast.reachable

/-- Every `thetaGraph a b c` (`a, b, c ≥ 1`) is connected. -/
theorem thetaGraph_connected (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] :
    (thetaGraph a b c).Connected := by
  rw [connected_iff_forall_reachable]
  let V := Bool ⊕ (Fin (a - 1) ⊕ Fin (b - 1) ⊕ Fin (c - 1))
  have hA := branch_reachable (G := thetaGraph a b c) (.inl false) (.inl true)
    (fun i : Fin (a - 1) ↦ (.inr (.inl i) : V)) .inl
    (fun e ↦ thetaGraph_isLink_endpoints a b c (.inl e))
  have hB := branch_reachable (G := thetaGraph a b c) (.inl false) (.inl true)
    (fun i : Fin (b - 1) ↦ (.inr (.inr (.inl i)) : V)) (fun e ↦ .inr (.inl e))
    (fun e ↦ thetaGraph_isLink_endpoints a b c (.inr (.inl e)))
  have hC := branch_reachable (G := thetaGraph a b c) (.inl false) (.inl true)
    (fun i : Fin (c - 1) ↦ (.inr (.inr (.inr i)) : V)) (fun e ↦ .inr (.inr e))
    (fun e ↦ thetaGraph_isLink_endpoints a b c (.inr (.inr e)))
  have hfrom : ∀ x : V, (thetaGraph a b c).Reachable (.inl false) x := by
    rintro ((_ | _) | (i | j | k))
    exacts [Reachable.refl (Set.mem_univ _), hA.2, hA.1 i.val i.isLt, hB.1 j.val j.isLt,
      hC.1 k.val k.isLt]
  exact ⟨⟨.inl false, Set.mem_univ _⟩, fun x y _ _ ↦ (hfrom x).symm.trans (hfrom y)⟩

/-- `thetaGraph a b c` has `a + b + c` edges. -/
theorem thetaGraph_ncard_edgeSet (a b c : ℕ) :
    E(thetaGraph a b c).ncard = a + b + c := by
  rw [edgeSet_thetaGraph, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, add_assoc]

/-- `thetaGraph a b c` has `a + b + c - 1` vertices. -/
theorem thetaGraph_ncard_vertexSet (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] :
    V(thetaGraph a b c).ncard = a + b + c - 1 := by
  have := Nat.pos_of_ne_zero (NeZero.ne a); have := Nat.pos_of_ne_zero (NeZero.ne b)
  have := Nat.pos_of_ne_zero (NeZero.ne c)
  rw [vertexSet_thetaGraph, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_bool, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin]; omega

/-- Every `thetaGraph a b c` (`a, b, c ≥ 1`) has cyclomatic number `2`. -/
@[simp] theorem thetaGraph_cyclomaticNumber (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] :
    (thetaGraph a b c).cyclomaticNumber = 2 := by
  have := Nat.pos_of_ne_zero (NeZero.ne a); have := Nat.pos_of_ne_zero (NeZero.ne b)
  have := Nat.pos_of_ne_zero (NeZero.ne c)
  rw [cyclomaticNumber_def, componentCount_eq_one_iff.mpr (thetaGraph_connected a b c),
    thetaGraph_ncard_edgeSet, thetaGraph_ncard_vertexSet]; omega

private def thetaRotV (a b c : ℕ) :
    Bool ⊕ (Fin (a - 1) ⊕ Fin (b - 1) ⊕ Fin (c - 1)) →
      Bool ⊕ (Fin (b - 1) ⊕ Fin (c - 1) ⊕ Fin (a - 1))
  | .inl x => .inl x | .inr (.inl i) => .inr (.inr (.inr i))
  | .inr (.inr (.inl j)) => .inr (.inl j) | .inr (.inr (.inr k)) => .inr (.inr (.inl k))

private def thetaRotE (a b c : ℕ) : Fin a ⊕ Fin b ⊕ Fin c → Fin b ⊕ Fin c ⊕ Fin a
  | .inl e => .inr (.inr e) | .inr (.inl e) => .inl e | .inr (.inr e) => .inr (.inl e)

private def thetaRotateIso (a b c : ℕ) :
    Iso (thetaGraph a b c) (thetaGraph b c a) where
  vertexEquiv :=
    { toFun := fun ⟨x, _⟩ ↦ ⟨thetaRotV a b c x, by simp⟩
      invFun := fun ⟨y, _⟩ ↦ ⟨thetaRotV c a b (thetaRotV b c a y), by simp⟩
      left_inv := fun ⟨x, _⟩ ↦ by rcases x with x | (i | j | k) <;> rfl
      right_inv := fun ⟨y, _⟩ ↦ by rcases y with y | (i | j | k) <;> rfl }
  edgeEquiv :=
    { toFun := fun ⟨e, _⟩ ↦ ⟨thetaRotE a b c e, by simp⟩
      invFun := fun ⟨e, _⟩ ↦ ⟨thetaRotE c a b (thetaRotE b c a e), by simp⟩
      left_inv := fun ⟨e, _⟩ ↦ by rcases e with e | (e | e) <;> rfl
      right_inv := fun ⟨e, _⟩ ↦ by rcases e with e | (e | e) <;> rfl }
  map_isLink_iff := fun ⟨e, _⟩ ⟨x, _⟩ ⟨y, _⟩ ↦ by
    have hVinj : Function.Injective (thetaRotV a b c) := by
      rintro (b | (i | j | k)) (b' | (i' | j' | k')) huv <;>
        simp only [thetaRotV, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at huv <;> rw [huv]
    rcases e with e | (e | e) <;>
      simp only [Equiv.coe_fn_mk, thetaRotE, thetaGraph_isLink_inl, thetaGraph_isLink_inr_inl,
        thetaGraph_isLink_inr_inr] <;>
      refine or_congr ?_ ?_ <;> refine and_congr ?_ ?_ <;> (rw [← hVinj.eq_iff]; split_ifs <;> rfl)

private theorem thetaGraph_edgeCut_interval (a b c : ℕ)
    {p q : Fin a} (hpq : p.val < q.val) :
    (thetaGraph a b c).edgeCut
      {v | ∃ i : Fin (a - 1), v = .inr (.inl i) ∧ p.val ≤ i.val ∧ i.val < q.val} =
      {Sum.inl p, Sum.inl q} := by
  let S : Set (Bool ⊕ (Fin (a - 1) ⊕ Fin (b - 1) ⊕ Fin (c - 1))) :=
    {v | ∃ i : Fin (a - 1), v = .inr (.inl i) ∧ p.val ≤ i.val ∧ i.val < q.val}
  ext g
  rw [(thetaGraph_isLink_endpoints a b c g).mem_edgeCut_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  rcases g with k | (k | k)
  · have hp := p.isLt; have hq := q.isLt
    simp only [thetaEndpoints, branchEndpoints]
    have hu : (if _ : k.val = 0 then (Sum.inl false : Bool ⊕ _) else
        Sum.inr (.inl ⟨k.val - 1, by omega⟩)) ∈ S ↔ p.val < k.val ∧ k.val ≤ q.val := by
      split_ifs with hk0
      · exact ⟨fun ⟨_, hi, _⟩ ↦ by simp at hi, fun _ ↦ by omega⟩
      · refine ⟨fun ⟨_, hi, h1, h2⟩ ↦ ?_, fun _ ↦
          ⟨⟨k.val - 1, by omega⟩, rfl, by dsimp only; omega, by dsimp only; omega⟩⟩
        simp only [Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff] at hi
        omega
    have hv : (if _ : k.val + 1 = a then (Sum.inl true : Bool ⊕ _) else
        Sum.inr (.inl ⟨k.val, by omega⟩)) ∈ S ↔ p.val ≤ k.val ∧ k.val < q.val := by
      split_ifs with hka
      · exact ⟨fun ⟨_, hi, _⟩ ↦ by simp at hi, fun _ ↦ by omega⟩
      · refine ⟨fun ⟨_, hi, h1, h2⟩ ↦ ?_, fun _ ↦
          ⟨⟨k.val, by omega⟩, rfl, by dsimp only; omega, by dsimp only; omega⟩⟩
        simp only [Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff] at hi
        omega
    rw [hu, hv, Sum.inl.injEq, Sum.inl.injEq, Fin.ext_iff, Fin.ext_iff]; omega
  all_goals
    simp only [thetaEndpoints, branchEndpoints, reduceCtorEq, or_false]
    exact ⟨by rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> split_ifs at h1 <;> simp at h1, fun h ↦ h.elim⟩

private theorem thetaGraph_deleteEdges_inl_isBridge (a b c : ℕ) (e j : Fin a) (hje : j ≠ e) :
    ((thetaGraph a b c).deleteEdges {Sum.inl e}).IsBridge (Sum.inl j) := by
  rw [IsBridge, isEdgeCut_iff]
  rcases Nat.lt_or_gt_of_ne (fun h ↦ hje (Fin.ext h)) with hlt | hlt
  · refine ⟨{v | ∃ i : Fin (a - 1), v = .inr (.inl i) ∧ j.val ≤ i.val ∧ i.val < e.val}, ?_⟩
    rw [edgeCut_deleteEdges, thetaGraph_edgeCut_interval a b c hlt]
    ext g; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨rfl | rfl, hne⟩; exacts [rfl, (hne rfl).elim],
      by rintro rfl; exact ⟨Or.inl rfl, fun h ↦ hje (Sum.inl.inj h)⟩⟩
  · refine ⟨{v | ∃ i : Fin (a - 1), v = .inr (.inl i) ∧ e.val ≤ i.val ∧ i.val < j.val}, ?_⟩
    rw [edgeCut_deleteEdges, thetaGraph_edgeCut_interval a b c hlt]
    ext g; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨rfl | rfl, hne⟩; exacts [(hne rfl).elim, rfl],
      by rintro rfl; exact ⟨Or.inr rfl, fun h ↦ hje (Sum.inl.inj h)⟩⟩

private def thetaVbc (a b c : ℕ) : Set (Bool ⊕ (Fin (a - 1) ⊕ Fin (b - 1) ⊕ Fin (c - 1))) :=
  {v | match v with | .inr (.inl _) => False | _ => True}

private theorem edgeSet_thetaGraph_deleteEdges_inl_induce (a b c : ℕ) [NeZero a] :
    E(((thetaGraph a b c).deleteEdges (Set.range Sum.inl)).induce (thetaVbc a b c)) =
      Set.range (Sum.inr : Fin b ⊕ Fin c → Fin a ⊕ Fin b ⊕ Fin c) := by
  ext e; simp only [edgeSet_induce, deleteEdges_isLink, Set.mem_range]
  rcases e with e | (e | e)
  · exact ⟨fun ⟨_, _, ⟨_, hne⟩, _⟩ ↦ (hne ⟨e, rfl⟩).elim, fun ⟨_, h⟩ ↦ by simp at h⟩
  · refine ⟨fun _ ↦ ⟨.inl e, rfl⟩, fun _ ↦
      ⟨_, _, ⟨thetaGraph_isLink_endpoints a b c (.inr (.inl e)), by simp⟩, ?_, ?_⟩⟩ <;>
      (simp only [thetaEndpoints, branchEndpoints]; split_ifs <;> trivial)
  · refine ⟨fun _ ↦ ⟨.inr e, rfl⟩, fun _ ↦
      ⟨_, _, ⟨thetaGraph_isLink_endpoints a b c (.inr (.inr e)), by simp⟩, ?_, ?_⟩⟩ <;>
      (simp only [thetaEndpoints, branchEndpoints]; split_ifs <;> trivial)

private def thetaVbcToFin {a b c : ℕ} [NeZero c] : thetaVbc a b c → Fin (b + c)
  | ⟨.inl false, _⟩ => 0
  | ⟨.inl true, _⟩ => ⟨b, by have := Nat.pos_of_ne_zero (NeZero.ne c); omega⟩
  | ⟨.inr (.inl _), h⟩ => False.elim h
  | ⟨.inr (.inr (.inl i)), _⟩ => ⟨i.val + 1, by have := i.isLt; omega⟩
  | ⟨.inr (.inr (.inr j)), _⟩ => ⟨b + c - 1 - j.val, by have := j.isLt; omega⟩

private def finToThetaVbc (a b c : ℕ) (x : Fin (b + c)) : thetaVbc a b c :=
  if _ : x.val = 0 then ⟨.inl false, trivial⟩
  else if _ : x.val < b then ⟨.inr (.inr (.inl ⟨x.val - 1, by omega⟩)), trivial⟩
  else if _ : x.val = b then ⟨.inl true, trivial⟩
  else ⟨.inr (.inr (.inr ⟨b + c - 1 - x.val, by have := x.isLt; omega⟩)), trivial⟩

private theorem finToThetaVbc_thetaVbcToFin (a b c : ℕ) [NeZero b] [NeZero c]
    (x : thetaVbc a b c) : finToThetaVbc a b c (thetaVbcToFin x) = x := by
  have hb1 := Nat.pos_of_ne_zero (NeZero.ne b); have hc1 := Nat.pos_of_ne_zero (NeZero.ne c)
  rcases x with ⟨(_ | _) | (i | i | i), hx⟩
  · simp [thetaVbcToFin, finToThetaVbc]
  · simp [thetaVbcToFin, finToThetaVbc, show b ≠ 0 by omega]
  · exact False.elim hx
  · simp [thetaVbcToFin, finToThetaVbc, show i.val + 1 < b by have := i.isLt; omega]
  · have hi := i.isLt
    simp only [thetaVbcToFin, finToThetaVbc, show b + c - 1 - i.val ≠ 0 by omega, ↓reduceDIte,
      show ¬ (b + c - 1 - i.val < b) by omega, show b + c - 1 - i.val ≠ b by omega]
    exact Subtype.ext (congrArg Sum.inr (congrArg Sum.inr (congrArg Sum.inr
      (Fin.ext (by dsimp only; omega)))))

private def bcEdgeToFin {b c : ℕ} : Fin b ⊕ Fin c → Fin (b + c)
  | .inl eb => ⟨eb.val, by have := eb.isLt; omega⟩
  | .inr ec => ⟨b + c - 1 - ec.val, by have := ec.isLt; omega⟩

private def finToBcEdge (b c : ℕ) (f : Fin (b + c)) : Fin b ⊕ Fin c :=
  if hf : f.val < b then .inl ⟨f.val, hf⟩
  else .inr ⟨b + c - 1 - f.val, by have := f.isLt; omega⟩

private theorem finToBcEdge_bcEdgeToFin (b c : ℕ) (e : Fin b ⊕ Fin c) :
    finToBcEdge b c (bcEdgeToFin e) = e := by
  rcases e with eb | ec
  · simp [bcEdgeToFin, finToBcEdge, eb.isLt]
  · have hec := ec.isLt
    simp only [bcEdgeToFin, finToBcEdge, show ¬ (b + c - 1 - ec.val < b) by omega, ↓reduceDIte]
    exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))

private theorem bcEdgeToFin_finToBcEdge (b c : ℕ) (f : Fin (b + c)) :
    bcEdgeToFin (finToBcEdge b c f) = f := by
  apply Fin.ext; dsimp only [finToBcEdge]; split_ifs with hf
  · rfl
  · dsimp only [bcEdgeToFin]; have := f.isLt; omega

private def thetaDeleteAInducedIsoCycle (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] :
    Iso (((thetaGraph a b c).deleteEdges (Set.range Sum.inl)).induce (thetaVbc a b c))
      (cyclicMultigraph (b + c)) := by
  let K := ((thetaGraph a b c).deleteEdges (Set.range Sum.inl)).induce (thetaVbc a b c)
  have hxK : ∀ {z}, z ∈ V(K) ↔ z ∈ thetaVbc a b c := fun {z} ↦ by simp [K, vertexSet_induce]
  have heK : ∀ {e}, e ∈ E(K) ↔ e ∈ Set.range (Sum.inr : Fin b ⊕ Fin c → Fin a ⊕ Fin b ⊕ Fin c) :=
    fun {e} ↦ by rw [edgeSet_thetaGraph_deleteEdges_inl_induce]
  have hb1 := Nat.pos_of_ne_zero (NeZero.ne b); have hc1 := Nat.pos_of_ne_zero (NeZero.ne c)
  have hvTo_inj : Function.Injective (thetaVbcToFin (a := a) (b := b) (c := c)) :=
    Function.LeftInverse.injective (finToThetaVbc_thetaVbcToFin a b c)
  refine
    { vertexEquiv :=
        { toFun := fun x ↦ ⟨thetaVbcToFin ⟨x.val, hxK.mp x.property⟩, by simp⟩
          invFun := fun y ↦ ⟨(finToThetaVbc a b c y.val).val, hxK.mpr
              (finToThetaVbc a b c y.val).property⟩
          left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext
            (congrArg Subtype.val (finToThetaVbc_thetaVbcToFin a b c ⟨x, hxK.mp hx⟩))
          right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (Fin.ext (by
            simp only [finToThetaVbc]; split_ifs with h0 hb hbeq
            · simp [thetaVbcToFin, h0]
            · simp [thetaVbcToFin]; omega
            · simp [thetaVbcToFin, hbeq]
            · simp only [thetaVbcToFin]; have := y.isLt; omega)) }
      edgeEquiv :=
        { toFun := fun ⟨e, _⟩ ↦ ⟨match e with | .inl _ => 0 | .inr e' => bcEdgeToFin e', by simp⟩
          invFun := fun ⟨f, _⟩ ↦ ⟨.inr (finToBcEdge b c f), heK.mpr ⟨finToBcEdge b c f, rfl⟩⟩
          left_inv := fun ⟨e, he⟩ ↦ by
            rcases e with e | e'
            · exfalso; obtain ⟨_, h⟩ := heK.mp he; simp at h
            · exact Subtype.ext (congrArg Sum.inr (finToBcEdge_bcEdgeToFin b c e'))
          right_inv := fun ⟨f, _⟩ ↦ Subtype.ext (bcEdgeToFin_finToBcEdge b c f) }
      map_isLink_iff := fun ⟨e, he⟩ ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
        simp only [Equiv.coe_fn_mk, cyclicMultigraph_isLink, induce_isLink, deleteEdges_isLink,
          hxK.mp hx, hxK.mp hy, and_true]
        rcases e with e | (eb | ec)
        · exfalso; obtain ⟨_, h⟩ := heK.mp he; simp at h
        · simp only [show (Sum.inr (.inl eb) : Fin a ⊕ Fin b ⊕ Fin c) ∉ Set.range Sum.inl by simp,
            not_false_eq_true, and_true, thetaGraph_isLink_iff]
          let p := thetaEndpoints a b c (.inr (.inl eb))
          have hp1 : p.1 ∈ thetaVbc a b c := by
            simp only [p, thetaEndpoints, branchEndpoints]; split_ifs <;> trivial
          have hp2 : p.2 ∈ thetaVbc a b c := by
            simp only [p, thetaEndpoints, branchEndpoints]; split_ifs <;> trivial
          have hu : thetaVbcToFin ⟨p.1, hp1⟩ = bcEdgeToFin (.inl eb : Fin b ⊕ Fin c) := by
            apply Fin.ext; simp only [p, thetaEndpoints, branchEndpoints]
            split_ifs with h0 <;> simp [thetaVbcToFin, bcEdgeToFin, h0]; omega
          have hv : thetaVbcToFin ⟨p.2, hp2⟩ = bcEdgeToFin (.inl eb : Fin b ⊕ Fin c) + 1 := by
            rw [show bcEdgeToFin (.inl eb : Fin b ⊕ Fin c) + 1 =
                ⟨eb.val + 1, by have := eb.isLt; omega⟩ from Fin.ext (by
              simp [bcEdgeToFin, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < b + c),
                Nat.mod_eq_of_lt (by have := eb.isLt; omega : eb.val + 1 < b + c)])]
            apply Fin.ext; simp only [p, thetaEndpoints, branchEndpoints]
            split_ifs with hm <;> simp [thetaVbcToFin, hm]
          rw [← hv, ← hu]; simp only [hvTo_inj.eq_iff, Subtype.ext_iff]; rfl
        · simp only [show (Sum.inr (.inr ec) : Fin a ⊕ Fin b ⊕ Fin c) ∉ Set.range Sum.inl by simp,
            not_false_eq_true, and_true, thetaGraph_isLink_iff]
          let p := thetaEndpoints a b c (.inr (.inr ec))
          have hp1 : p.1 ∈ thetaVbc a b c := by
            simp only [p, thetaEndpoints, branchEndpoints]; split_ifs <;> trivial
          have hp2 : p.2 ∈ thetaVbc a b c := by
            simp only [p, thetaEndpoints, branchEndpoints]; split_ifs <;> trivial
          have hf1 : bcEdgeToFin (.inr ec : Fin b ⊕ Fin c) + 1 =
              ⟨if ec.val = 0 then 0 else b + c - ec.val, by
                split_ifs <;> [exact Nat.pos_of_ne_zero (NeZero.ne (b + c)); omega]⟩ := by
            apply Fin.ext
            simp only [bcEdgeToFin, Fin.val_add, Fin.val_one',
              Nat.mod_eq_of_lt (by omega : 1 < b + c)]
            split_ifs with h0
            · rw [h0, Nat.sub_zero, Nat.sub_add_cancel (by omega), Nat.mod_self]
            · rw [show b + c - 1 - ec.val + 1 = b + c - ec.val by have := ec.isLt; omega,
                Nat.mod_eq_of_lt (by have := ec.isLt; omega)]
          have hu : thetaVbcToFin ⟨p.1, hp1⟩ = bcEdgeToFin (.inr ec : Fin b ⊕ Fin c) + 1 := by
            rw [hf1]; apply Fin.ext; simp only [p, thetaEndpoints, branchEndpoints]
            split_ifs with h0 <;> simp [thetaVbcToFin]; have := ec.isLt; omega
          have hv : thetaVbcToFin ⟨p.2, hp2⟩ = bcEdgeToFin (.inr ec : Fin b ⊕ Fin c) := by
            apply Fin.ext; simp only [p, thetaEndpoints, branchEndpoints]
            split_ifs with hm <;> simp [thetaVbcToFin, bcEdgeToFin]; have := ec.isLt; omega
          rw [← hu, ← hv]; simp only [hvTo_inj.eq_iff, Subtype.ext_iff]; tauto }

/-- Deleting any edge from the first branch of `thetaGraph a b c` yields a multigraph with Hepp
bound equal to `(cyclicMultigraph (b + c)).heppBound`. -/
theorem heppBound_thetaGraph_deleteEdges_inl (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c]
    (e : Fin a) :
    ((thetaGraph a b c).deleteEdges {Sum.inl e}).heppBound =
      (cyclicMultigraph (b + c)).heppBound := by
  let G₀ := (thetaGraph a b c).deleteEdges {Sum.inl e}
  let F : Set (Fin a ⊕ Fin b ⊕ Fin c) := Set.range Sum.inl \ {Sum.inl e}
  have hF : F ⊆ G₀.bridgeSet := by
    rintro x ⟨⟨j, rfl⟩, hne⟩; rw [mem_bridgeSet]
    exact thetaGraph_deleteEdges_inl_isBridge a b c e j fun h ↦ hne (congrArg Sum.inl h)
  have hdel : G₀.deleteEdges F = (thetaGraph a b c).deleteEdges (Set.range Sum.inl) := by
    rw [deleteEdges_deleteEdges]; congr 1; ext x
    simp only [F, Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_range]
    exact ⟨by rintro (rfl | ⟨h, _⟩); exacts [⟨e, rfl⟩, h],
      fun hx ↦ by by_cases hxe : x = Sum.inl e; exacts [Or.inl hxe, Or.inr ⟨hx, hxe⟩]⟩
  have hpeel : ((thetaGraph a b c).deleteEdges (Set.range Sum.inl)).heppBound = G₀.heppBound := by
    rw [← hdel]; exact heppBound_deleteEdges_of_subset_bridgeSet hF
  let G₁ := (thetaGraph a b c).deleteEdges (Set.range Sum.inl)
  have hKE : E(G₁.induce (thetaVbc a b c)) = E(G₁) := by
    rw [edgeSet_thetaGraph_deleteEdges_inl_induce]
    ext x; rcases x with x | x <;> simp [G₁, edgeSet_deleteEdges]
  rw [← hpeel, ← heppBound_eq_of_le_of_edgeSet_eq (induce_le (by simp [G₁])) hKE]
  exact (thetaDeleteAInducedIsoCycle a b c).heppBound_eq

private theorem heppBound_thetaGraph_deleteEdges_inr_inl (a b c : ℕ) [NeZero a] [NeZero b]
    [NeZero c] (e : Fin b) :
    ((thetaGraph a b c).deleteEdges {Sum.inr (.inl e)}).heppBound =
      (cyclicMultigraph (a + c)).heppBound := by
  have hiso := (thetaRotateIso a b c).deleteEdgesSingleton ⟨.inr (.inl e), by simp⟩
  have heq : ((thetaRotateIso a b c).edgeEquiv ⟨.inr (.inl e), by simp⟩).val = Sum.inl e := rfl
  rw [heq] at hiso
  rw [hiso.heppBound_eq, heppBound_thetaGraph_deleteEdges_inl b c a e,
    heppBound_cyclicMultigraph (c + a), heppBound_cyclicMultigraph (a + c), Nat.add_comm c a]

private theorem heppBound_thetaGraph_deleteEdges_inr_inr (a b c : ℕ) [NeZero a] [NeZero b]
    [NeZero c] (e : Fin c) :
    ((thetaGraph a b c).deleteEdges {Sum.inr (.inr e)}).heppBound =
      (cyclicMultigraph (a + b)).heppBound := by
  have hiso := (thetaRotateIso a b c).deleteEdgesSingleton ⟨.inr (.inr e), by simp⟩
  have heq : ((thetaRotateIso a b c).edgeEquiv ⟨.inr (.inr e), by simp⟩).val =
      Sum.inr (.inl e) := rfl
  rw [heq] at hiso
  rw [hiso.heppBound_eq, heppBound_thetaGraph_deleteEdges_inr_inl b c a e,
    heppBound_cyclicMultigraph (b + a), heppBound_cyclicMultigraph (a + b), Nat.add_comm b a]

/-- Exact recursive Hepp bound formula for `thetaGraph a b c`. -/
theorem heppBound_thetaGraph (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] :
    (thetaGraph a b c).heppBound =
      (RatFunc.C (a : ℚ) * (cyclicMultigraph (b + c)).heppBound +
        RatFunc.C (b : ℚ) * (cyclicMultigraph (a + c)).heppBound +
        RatFunc.C (c : ℚ) * (cyclicMultigraph (a + b)).heppBound) /
      (RatFunc.C ((a + b + c : ℕ) : ℚ) - RatFunc.X) := by
  have hOm : (thetaGraph a b c).heppOmega = RatFunc.C ((a + b + c : ℕ) : ℚ) - RatFunc.X := by
    rw [heppOmega_eq, thetaGraph_ncard_edgeSet, thetaGraph_cyclomaticNumber]; simp
  have hsum_const : ∀ (m : ℕ) (x : RatFunc ℚ), ∑ _ : Fin m, x = RatFunc.C (m : ℚ) * x :=
    fun m x ↦ by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← map_natCast RatFunc.C]
  have hsum : ∑ e ∈ (Finset.univ : Finset (Fin a ⊕ Fin b ⊕ Fin c)),
      ((thetaGraph a b c).deleteEdges {e}).heppBound =
        RatFunc.C (a : ℚ) * (cyclicMultigraph (b + c)).heppBound +
          RatFunc.C (b : ℚ) * (cyclicMultigraph (a + c)).heppBound +
          RatFunc.C (c : ℚ) * (cyclicMultigraph (a + b)).heppBound := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp_rw [heppBound_thetaGraph_deleteEdges_inl, heppBound_thetaGraph_deleteEdges_inr_inl,
      heppBound_thetaGraph_deleteEdges_inr_inr, hsum_const, add_assoc]
  rw [heppBound_rec_finset (G := thetaGraph a b c) Finset.univ
    (by simp [edgeSet_thetaGraph]) Finset.univ_nonempty, hOm, hsum, inv_mul_eq_div]

private theorem ratFunc_C_sub_mul_X_ne_zero (c : ℚ) (hc : c ≠ 0) (k : ℚ) :
    RatFunc.C c - RatFunc.C k * RatFunc.X ≠ 0 := by
  have hpoly : Polynomial.C c - Polynomial.C k * Polynomial.X ≠ 0 := fun h0 ↦ by
    have := congrArg (Polynomial.eval 0) h0; simp [hc] at this
  simpa [RatFunc.algebraMap_C, RatFunc.algebraMap_X] using RatFunc.algebraMap_ne_zero hpoly

private theorem ratFunc_nat_sub_half_X_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    RatFunc.C (n : ℚ) - RatFunc.X / 2 ≠ 0 := by
  have hne := ratFunc_C_sub_mul_X_ne_zero (n : ℚ) (by positivity) (1 / 2)
  rwa [show RatFunc.C (1 / 2 : ℚ) * RatFunc.X = RatFunc.X / 2 by
    rw [map_div₀, map_one, map_ofNat]; ring] at hne

/-- Closed rational polynomial ratio formula for `heppBound (thetaGraph a b c)`. -/
theorem heppBound_thetaGraph_poly (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] :
    (thetaGraph a b c).heppBound =
      (RatFunc.C (((b + c) * (a + c) * (a + b) : ℕ) : ℚ) *
          (RatFunc.C ((a + b + c : ℕ) : ℚ) - RatFunc.C (3 / 2 : ℚ) * RatFunc.X) +
        RatFunc.C (((a * b + b * c + c * a : ℕ) : ℚ) / 2) * RatFunc.X ^ 2) /
      ((RatFunc.C ((a + b + c : ℕ) : ℚ) - RatFunc.X) *
        (RatFunc.C ((b + c : ℕ) : ℚ) - RatFunc.X / 2) *
        (RatFunc.C ((a + c : ℕ) : ℚ) - RatFunc.X / 2) *
        (RatFunc.C ((a + b : ℕ) : ℚ) - RatFunc.X / 2)) := by
  have ha := Nat.pos_of_ne_zero (NeZero.ne a); have hb := Nat.pos_of_ne_zero (NeZero.ne b)
  have hc := Nat.pos_of_ne_zero (NeZero.ne c)
  let d0 := RatFunc.C ((a + b + c : ℕ) : ℚ) - RatFunc.X
  let d1 := RatFunc.C ((b + c : ℕ) : ℚ) - RatFunc.X / 2
  let d2 := RatFunc.C ((a + c : ℕ) : ℚ) - RatFunc.X / 2
  let d3 := RatFunc.C ((a + b : ℕ) : ℚ) - RatFunc.X / 2
  have hd0 : d0 ≠ 0 := by
    simpa [d0] using ratFunc_C_sub_mul_X_ne_zero ((a + b + c : ℕ) : ℚ) (by positivity) 1
  have hd1 := ratFunc_nat_sub_half_X_ne_zero (n := b + c) (by omega)
  have hd2 := ratFunc_nat_sub_half_X_ne_zero (n := a + c) (by omega)
  have hd3 := ratFunc_nat_sub_half_X_ne_zero (n := a + b) (by omega)
  have hcancel : ∀ x : RatFunc ℚ, (x / d0) * (d0 * d1 * d2 * d3) = x * (d1 * (d2 * d3)) :=
    fun x ↦ by rw [show (x / d0) * (d0 * d1 * d2 * d3) = (x / d0) * d0 * (d1 * (d2 * d3)) by ring,
      div_mul_cancel₀ _ hd0]
  have hmul : ∀ u v d x y : RatFunc ℚ, d ≠ 0 → (u * (v / d)) * (d * (x * y)) = u * v * x * y :=
    fun u v d x y hd ↦ by
      rw [show u * (v / d) * (d * (x * y)) = u * ((v / d) * d) * x * y by ring,
        div_mul_cancel₀ _ hd]
  refine (eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hd0 hd1) hd2) hd3)).mpr ?_
  rw [heppBound_thetaGraph, heppBound_cyclicMultigraph (b + c), heppBound_cyclicMultigraph (a + c),
    heppBound_cyclicMultigraph (a + b)]
  change (_ / d0) * (d0 * d1 * d2 * d3) = _
  rw [hcancel, add_mul, add_mul, hmul _ _ d1 d2 d3 hd1,
    show d1 * (d2 * d3) = d2 * (d1 * d3) by ring, hmul _ _ d2 d1 d3 hd2,
    show d2 * (d1 * d3) = d3 * (d1 * d2) by ring, hmul _ _ d3 d1 d2 hd3]
  dsimp only [d1, d2, d3]; push_cast
  simp only [map_add, map_mul, map_div₀, map_natCast, map_ofNat]; ring

end ThetaGraph

section Examples

/-- Both `thetaGraph 1 1 1` and `Graph.banana false true Set.univ` on `Fin 3` have Hepp bound
`(3 / (3 - RatFunc.X)) * (2 / (2 - RatFunc.X / 2))`. -/
theorem heppBound_banana_three :
    (thetaGraph 1 1 1).heppBound = (3 / (3 - RatFunc.X)) * (2 / (2 - RatFunc.X / 2)) ∧
      (Graph.banana false true (Set.univ : Set (Fin 3))).heppBound =
        (3 / (3 - RatFunc.X)) * (2 / (2 - RatFunc.X / 2)) := by
  have h1 : (thetaGraph 1 1 1).heppBound = (3 / (3 - RatFunc.X)) * (2 / (2 - RatFunc.X / 2)) := by
    rw [heppBound_thetaGraph, heppBound_cyclicMultigraph 2]
    norm_num [show (RatFunc.C ((1 + 1 + 1 : ℕ) : ℚ)) = 3 by norm_num,
      show (RatFunc.C ((2 : ℕ) : ℚ)) = 2 by norm_num,
      show (RatFunc.C ((1 : ℕ) : ℚ)) = 1 by norm_num]
    have hd3 : (3 : RatFunc ℚ) - RatFunc.X ≠ 0 := by
      simpa using ratFunc_C_sub_mul_X_ne_zero 3 (by norm_num) 1
    have hd2 : (2 : RatFunc ℚ) - RatFunc.X / 2 ≠ 0 := by
      simpa using ratFunc_nat_sub_half_X_ne_zero (n := 2) (by omega)
    field_simp [hd3, hd2]; ring
  let f : Iso (thetaGraph 1 1 1) (Graph.banana false true (Set.univ : Set (Fin 3))) :=
    { vertexEquiv :=
        { toFun := fun ⟨v, _⟩ ↦ match v with
            | .inl b => ⟨b, by simp⟩
            | .inr (.inl i) | .inr (.inr (.inl i)) | .inr (.inr (.inr i)) => Fin.elim0 i
          invFun := fun ⟨b, _⟩ ↦ ⟨.inl b, by simp⟩
          left_inv := fun ⟨v, _⟩ ↦ by
            rcases v with b | (i | i | i) <;> first | rfl | exact Fin.elim0 i
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      edgeEquiv :=
        { toFun := fun ⟨e, _⟩ ↦ match e with
            | .inl _ => ⟨0, Set.mem_univ _⟩ | .inr (.inl _) => ⟨1, Set.mem_univ _⟩
            | .inr (.inr _) => ⟨2, Set.mem_univ _⟩
          invFun := fun ⟨k, _⟩ ↦ match k with
            | ⟨0, _⟩ => ⟨.inl 0, Set.mem_univ _⟩ | ⟨1, _⟩ => ⟨.inr (.inl 0), Set.mem_univ _⟩
            | ⟨2, _⟩ => ⟨.inr (.inr 0), Set.mem_univ _⟩
          left_inv := fun ⟨e, _⟩ ↦ by rcases e with e | (e | e) <;> fin_cases e <;> rfl
          right_inv := fun ⟨k, _⟩ ↦ by fin_cases k <;> rfl }
      map_isLink_iff := fun ⟨e, _⟩ ⟨x, _⟩ ⟨y, _⟩ ↦ by
        rcases x with bx | (i | i | i) <;> try exact Fin.elim0 i
        rcases y with by_ | (j | j | j) <;> try exact Fin.elim0 j
        rcases e with e | (e | e) <;> fin_cases e <;>
          simp [thetaGraph_isLink_inl, thetaGraph_isLink_inr_inl, thetaGraph_isLink_inr_inr,
            banana_isLink] <;> tauto }
  exact ⟨h1, f.heppBound_eq.symm.trans h1⟩

/-- Alias for `Graph.heppBound_banana_three`. -/
theorem heppBound_banana_three_witness :
    (thetaGraph 1 1 1).heppBound = (3 / (3 - RatFunc.X)) * (2 / (2 - RatFunc.X / 2)) ∧
      (Graph.banana false true (Set.univ : Set (Fin 3))).heppBound =
        (3 / (3 - RatFunc.X)) * (2 / (2 - RatFunc.X / 2)) :=
  heppBound_banana_three

/-- Gluing two single-edge graphs `Graph.banana false true {false}` and
`Graph.banana false true {true}` along both endpoints yields `Graph.banana false true Set.univ`,
whose Hepp bound `2 / (2 - RatFunc.X / 2)` differs from `1 * 1`, showing that the
vertex-intersection subsingleton hypothesis in Hepp-bound factorization is necessary. -/
theorem heppBound_union_ne_mul_of_not_subsingleton :
    let G₁ : Graph Bool Bool := Graph.banana false true {false}
    let G₂ : Graph Bool Bool := Graph.banana false true {true}
    let hdisj : Disjoint E(G₁) E(G₂) := by
      rw [edgeSet_banana, edgeSet_banana]; exact Set.disjoint_singleton.mpr Bool.false_ne_true
    ¬ (V(G₁) ∩ V(G₂)).Subsingleton ∧
      (Compatible.of_disjoint_edgeSet hdisj).union.heppBound = 2 / (2 - RatFunc.X / 2) ∧
      (Compatible.of_disjoint_edgeSet hdisj).union.heppBound ≠ G₁.heppBound * G₂.heppBound := by
  dsimp only
  let G₁ : Graph Bool Bool := Graph.banana false true {false}
  let G₂ : Graph Bool Bool := Graph.banana false true {true}
  have hdisj : Disjoint E(G₁) E(G₂) := by
    rw [edgeSet_banana, edgeSet_banana]; exact Set.disjoint_singleton.mpr Bool.false_ne_true
  have hnot_sub : ¬ (V(G₁) ∩ V(G₂)).Subsingleton := fun hsub ↦
    Bool.false_ne_true (hsub (by simp [G₁, G₂]) (by simp [G₁, G₂]))
  have hG₁ : G₁.heppBound = 1 :=
    heppBound_eq_one_of_isForest (isForest_banana_singleton Bool.false_ne_true false)
  have hG₂ : G₂.heppBound = 1 :=
    heppBound_eq_one_of_isForest (isForest_banana_singleton Bool.false_ne_true true)
  have hUeq : (Compatible.of_disjoint_edgeSet hdisj).union = Graph.banana false true Set.univ :=
    Graph.ext (by simp [Compatible.vertexSet_union, G₁, G₂]) fun e x y ↦ by
      simp only [Compatible.union_isLink, banana_isLink, Set.mem_singleton_iff, Set.mem_univ,
        true_and, G₁, G₂]; cases e <;> simp
  let veqv : V(Graph.banana false true (Set.univ : Set Bool)) ≃ V(cyclicMultigraph 2) :=
    { toFun := fun ⟨b, _⟩ ↦ ⟨if b then 1 else 0, by simp⟩
      invFun := fun ⟨k, _⟩ ↦ ⟨if k.val = 0 then false else true, by cases k.val <;> simp⟩
      left_inv := fun ⟨b, _⟩ ↦ by cases b <;> rfl
      right_inv := fun ⟨k, _⟩ ↦ by fin_cases k <;> rfl }
  let eeqv : E(Graph.banana false true (Set.univ : Set Bool)) ≃ E(cyclicMultigraph 2) :=
    { toFun := fun ⟨b, _⟩ ↦ ⟨if b then 1 else 0, by simp⟩
      invFun := fun ⟨k, _⟩ ↦ ⟨if k.val = 0 then false else true, by cases k.val <;> simp⟩
      left_inv := fun ⟨b, _⟩ ↦ by cases b <;> rfl
      right_inv := fun ⟨k, _⟩ ↦ by fin_cases k <;> rfl }
  let f : Iso (Graph.banana false true (Set.univ : Set Bool)) (cyclicMultigraph 2) :=
    { vertexEquiv := veqv
      edgeEquiv := eeqv
      map_isLink_iff := fun ⟨e, _⟩ ⟨x, _⟩ ⟨y, _⟩ ↦ by
        rw [banana_isLink, cyclicMultigraph_isLink]
        cases e <;> cases x <;> cases y <;> simp [veqv, eeqv] }
  have hUval :
      (Compatible.of_disjoint_edgeSet hdisj).union.heppBound = 2 / (2 - RatFunc.X / 2) := by
    rw [hUeq, f.heppBound_eq, heppBound_cyclicMultigraph 2]; norm_num
  have hne : (2 : RatFunc ℚ) / (2 - RatFunc.X / 2) ≠ 1 := fun heq ↦ by
    have hd2 : (2 : RatFunc ℚ) - RatFunc.X / 2 ≠ 0 := by
      simpa using ratFunc_nat_sub_half_X_ne_zero (n := 2) (by omega)
    exact RatFunc.X_ne_zero
      (by linear_combination (2 : RatFunc ℚ) * (div_eq_one_iff_eq hd2).mp heq)
  refine ⟨hnot_sub, hUval, ?_⟩
  rw [hUval, hG₁, hG₂, mul_one]; exact hne

/-- Alias for `Graph.heppBound_union_ne_mul_of_not_subsingleton`. -/
theorem heppBound_union_nonSubsingleton_witness :
    let G₁ : Graph Bool Bool := Graph.banana false true {false}
    let G₂ : Graph Bool Bool := Graph.banana false true {true}
    let hdisj : Disjoint E(G₁) E(G₂) := by
      rw [edgeSet_banana, edgeSet_banana]; exact Set.disjoint_singleton.mpr Bool.false_ne_true
    ¬ (V(G₁) ∩ V(G₂)).Subsingleton ∧
      (Compatible.of_disjoint_edgeSet hdisj).union.heppBound = 2 / (2 - RatFunc.X / 2) ∧
      (Compatible.of_disjoint_edgeSet hdisj).union.heppBound ≠ G₁.heppBound * G₂.heppBound :=
  heppBound_union_ne_mul_of_not_subsingleton

end Examples

end Graph
