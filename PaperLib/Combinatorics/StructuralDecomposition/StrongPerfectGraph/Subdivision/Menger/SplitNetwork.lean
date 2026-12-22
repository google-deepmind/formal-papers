/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import Mathlib.Tactic.TypeStar

/-!
# The vertex-splitting network

To prove the two-vertex form of Menger's theorem with flows, each vertex `x` is split into an
in-copy and an out-copy joined by an internal arc, and each edge `xy` gives an arc from the out-copy
of `x` to the in-copy of `y`. Internal arcs have capacity two at `u` and `v` and one elsewhere, and
edge arcs have capacity two. This file defines the network and shows that every cut separating the
out-copy of `u` from the in-copy of `v` has capacity at least two when the graph is 2-connected.

## Main definitions

* `SplitNode`: the nodes
* `SplitArc`: the arcs
* `splitTail`: the tail of an arc
* `splitHead`: the head of an arc
* `splitCapacity`: the capacities
* `splitCutCapacity`: the capacity of a cut

## Main results

* `two_le_splitCutCapacity`: cuts have capacity at least two

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- A node of the network: a vertex `x` with a flag, `false` for the in-copy and `true` for the
out-copy. -/
abbrev SplitNode (U : Type*) := U × Bool
/-- An arc of the network: `Sum.inl x` is the internal arc of `x`, and `Sum.inr (x, y)` is the arc
from the out-copy of `x` to the in-copy of `y`. -/
abbrev SplitArc (U : Type*) := U ⊕ (U × U)

/-- The node where an arc of the network starts. -/
@[expose] def splitTail {U : Type*} : SplitArc U → SplitNode U
  | .inl x => (x, false)
  | .inr xy => (xy.1, true)

/-- The node where an arc of the network ends. -/
@[expose] def splitHead {U : Type*} : SplitArc U → SplitNode U
  | .inl x => (x, true)
  | .inr xy => (xy.2, false)

/-- The capacity of an arc. Internal arcs have capacity two at `u` and `v` and one elsewhere, and
the arc for a pair `x, y` has capacity two if `x` and `y` are adjacent and zero otherwise. -/
@[expose] noncomputable def splitCapacity {U : Type*} (G : SimpleGraph U) (u v : U) : SplitArc U →
    Nat := by
  classical
  exact fun
    | .inl x => if x = u ∨ x = v then 2 else 1
    | .inr xy => if G.Adj xy.1 xy.2 then 2 else 0

/-- The set of vertices whose internal arc crosses out of the node set `X`. -/
private def separator {U : Type*} (X : Set (SplitNode U)) : Set U :=
  {x : U | (x, false) ∈ X ∧ (x, true) ∉ X}

/-- The total capacity of the arcs that start in `X` and end outside `X`. -/
@[expose] noncomputable def splitCutCapacity {U : Type*} [Fintype U]
    (G : SimpleGraph U) (u v : U) (X : Set (SplitNode U)) : Nat := by
  classical
  exact ∑ a : SplitArc U,
    if splitTail a ∈ X ∧ splitHead a ∉ X then splitCapacity G u v a else 0

/-- If the graph is 2-connected and `u ≠ v`, then every set of nodes containing the out-copy of `u`
but not the in-copy of `v` has cut capacity at least two. -/
theorem two_le_splitCutCapacity
    {U : Type*} [Fintype U] (G : SimpleGraph U) (u v : U)
    (huv : u ≠ v) (hG : IsKConnected G 2)
    (X : Set (SplitNode U)) (huX : (u, true) ∈ X) (hvX : (v, false) ∉ X) :
    2 ≤ splitCutCapacity G u v X := by
  classical
  by_contra hcut
  have hcutlt : splitCutCapacity G u v X < 2 := by omega
  let term : SplitArc U → Nat := fun a =>
    if splitTail a ∈ X ∧ splitHead a ∉ X then splitCapacity G u v a else 0
  have hterm_lt (a : SplitArc U) : term a < 2 := by
    have hle : term a ≤ ∑ b : SplitArc U, term b := by
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    have hsum : (∑ b : SplitArc U, term b) =
        splitCutCapacity G u v X := rfl
    omega
  let S : Set U := separator X
  have huS : u ∉ S := by
    intro hu
    exact hu.2 huX
  have hvS : v ∉ S := by
    intro hv
    exact hvX hv.1
  have hS : S.ncard < 2 := by
    by_contra hn
    have htwo : 1 < S.ncard := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := (Set.one_lt_ncard (s := S)).mp htwo
    have hxu : x ≠ u := by
      intro h
      subst x
      exact huS hx
    have hxv : x ≠ v := by
      intro h
      subst x
      exact hvS hx
    have hyu : y ≠ u := by
      intro h
      subst y
      exact huS hy
    have hyv : y ≠ v := by
      intro h
      subst y
      exact hvS hy
    have hx' : (x, false) ∈ X ∧ (x, true) ∉ X := by
      simpa [S, separator] using hx
    have hy' : (y, false) ∈ X ∧ (y, true) ∉ X := by
      simpa [S, separator] using hy
    have htx : term (Sum.inl x) = 1 := by
      simp [term, splitTail, splitHead, splitCapacity, hx', hxu, hxv]
    have hty : term (Sum.inl y) = 1 := by
      simp [term, splitTail, splitHead, splitCapacity, hy', hyu, hyv]
    have hpair : term (Sum.inl x) + term (Sum.inl y) ≤
        ∑ a : SplitArc U, term a := by
      have hinlne : (Sum.inl x : SplitArc U) ≠ Sum.inl y := by simpa using hxy
      rw [← Finset.sum_pair hinlne]
      exact Finset.sum_le_sum_of_subset (by simp)
    have hsum : (∑ a : SplitArc U, term a) =
        splitCutCapacity G u v X := rfl
    omega
  have hedge_cross {x y : U} (hxy : G.Adj x y) (hx : (x, true) ∈ X) :
      (y, false) ∈ X := by
    by_contra hy
    have ht : term (Sum.inr (x, y)) = 2 := by
      simp [term, splitTail, splitHead, splitCapacity, hx, hy, hxy]
    have := hterm_lt (Sum.inr (x, y))
    omega
  have hconn := hG.connected_induce_compl S hS
  let uS : ↑(Sᶜ) := ⟨u, huS⟩
  let vS : ↑(Sᶜ) := ⟨v, hvS⟩
  obtain ⟨p, hp⟩ := hconn.exists_isPath uS vS
  have huvS : uS ≠ vS := by
    intro h
    exact huv (congrArg Subtype.val h)
  have propagate : ∀ {a b : ↑(Sᶜ)} (q : (G.induce Sᶜ).Walk a b),
      (a.val, true) ∈ X →
      (b.val, true) ∈ X ∧ (q.length = 0 ∨ (b.val, false) ∈ X) := by
    intro a b q
    induction q with
    | nil =>
        intro ha
        exact ⟨ha, Or.inl rfl⟩
    | @cons a b c hab q ih =>
        intro ha
        have habG : G.Adj a.val b.val := hab
        have hbIn : (b.val, false) ∈ X := hedge_cross habG ha
        have hbOut : (b.val, true) ∈ X := by
          by_contra hbOut
          exact b.property ⟨hbIn, hbOut⟩
        obtain ⟨hcOut, hq⟩ := ih hbOut
        refine ⟨hcOut, Or.inr ?_⟩
        rcases hq with hzero | hcIn
        · have hbc : b = c := SimpleGraph.Walk.eq_of_length_eq_zero hzero
          subst c
          exact hbIn
        · exact hcIn
  obtain ⟨-, hpNil⟩ := propagate p huX
  have hpne : p.length ≠ 0 := by
    intro h
    exact huvS (SimpleGraph.Walk.eq_of_length_eq_zero h)
  exact hvX (hpNil.resolve_left hpne)

end PaperLib.PerfectGraph
