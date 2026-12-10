/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.SingleVertexBlock
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A disconnected graph has a balanced skew partition

This file shows that a Berge graph with at least eight vertices and at least one edge that is not
connected admits a balanced skew partition. The edge is needed: a graph with no edges has no skew
partition. The skew partition is built by hand and made balanced by the result on skew partitions
with a single vertex part. It is used in the proof that a graph with a degenerate appearance of `K₄`
has a decomposition.

## Main results

* `admitsBalancedSkewPartition_of_not_connected`: the balanced skew partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-! ### Bookkeeping helpers

These fill in a step that is usually left to the reader. -/

section Helpers

variable {W : Type*}

/-- The inclusion of an induced subgraph into the ambient graph, as a graph homomorphism.
Used to push reachability inside `G|X` up to reachability in `G`. -/
private def valHom (H : SimpleGraph W) (X : Set W) : H.induce X →g H where
  toFun := Subtype.val
  map_rel' := fun h => h

/-- The identification of `G` with `G|V(G)`, as a graph homomorphism.  Used to turn a
`G`-walk into a `G|V(G)`-walk, so that `¬ ConnectedSet G Set.univ` yields two vertices that
are not `G`-reachable. -/
private def univHom (H : SimpleGraph W) : H →g H.induce (Set.univ : Set W) where
  toFun v := ⟨v, trivial⟩
  map_rel' := fun h => h

private theorem eq_of_reachable_isolated {H : SimpleGraph W} {a b : W}
    (hiso : ∀ z, ¬ H.Adj a z) (h : H.Reachable a b) : a = b := by
  obtain ⟨wk⟩ := h
  cases wk with
  | nil => rfl
  | cons hadj _ => exact absurd hadj (hiso _)

/-- A set containing two distinct vertices one of which has no neighbour inside it is not
connected. -/
private theorem not_connectedSet_of_isolated {H : SimpleGraph W} {X : Set W} {a b : W}
    (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) (hiso : ∀ z ∈ X, ¬ H.Adj a z) :
    ¬ ConnectedSet H X := by
  intro h
  have h' : (⟨a, ha⟩ : ↥X) = ⟨b, hb⟩ :=
    eq_of_reachable_isolated (fun z hz => hiso z.1 z.2 hz) (h ⟨a, ha⟩ ⟨b, hb⟩)
  exact hab (congrArg Subtype.val h')

/-- A list shorter than the vertex set misses a vertex. -/
private theorem exists_avoiding {W : Type*} [Fintype W] (l : List W)
    (h : l.length < Fintype.card W) : ∃ q : W, q ∉ l := by
  classical
  by_contra hcon
  push Not at hcon
  have hsub : (Finset.univ : Finset W) ⊆ l.toFinset := fun a _ => List.mem_toFinset.mpr (hcon a)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_univ] at h1
  have h2 := l.toFinset_card_le
  omega

end Helpers

variable {V : Type*}
private theorem key [Finite V] {G : SimpleGraph V} (hB : IsBerge G)
    (x y : V) (hxy : G.Adj x y) (p q : V)
    (hpx : p ≠ x) (hpy : p ≠ y) (hqx : q ≠ x) (hqy : q ≠ y)
    (hnr : ¬ G.Reachable p q) : AdmitsBalancedSkewPartition G := by
  classical
  have := Fintype.ofFinite V
  -- the only `Gᶜ`-edge that could exist inside `{x,y}` is `xy`, and `xy ∈ E(G)`
  have hnoedge : ∀ D : Set V, D ⊆ ({x, y} : Set V) → ∀ z ∈ D, ¬ Gᶜ.Adj x z := by
    intro D hD z hz hadj
    rcases (show z = x ∨ z = y from hD hz) with h | h
    · rw [h] at hadj; exact hadj.ne rfl
    · rw [h] at hadj; exact ((SimpleGraph.compl_adj G x y).mp hadj).2 hxy
  -- `A = {x,y}ᶜ` is not connected: it contains the unreachable pair `p, q`
  have hnotconn : ¬ ConnectedSet G (({x, y} : Set V)ᶜ) := by
    intro h
    have hp : p ∈ (({x, y} : Set V)ᶜ) := by
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      push Not
      exact ⟨hpx, hpy⟩
    have hq : q ∈ (({x, y} : Set V)ᶜ) := by
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      push Not
      exact ⟨hqx, hqy⟩
    exact hnr (SimpleGraph.Reachable.map (valHom G _) (h ⟨p, hp⟩ ⟨q, hq⟩))
  -- `B = {x,y}` is not anticonnected: `x` has no `Gᶜ`-neighbour inside it
  have hnac : ¬ AnticonnectedSet G ({x, y} : Set V) :=
    not_connectedSet_of_isolated (H := Gᶜ) (show x ∈ ({x, y} : Set V) by simp)
      (show y ∈ ({x, y} : Set V) by simp) hxy.ne (hnoedge _ (subset_refl _))
  have hskew : IsSkewPartition G (({x, y} : Set V)ᶜ) ({x, y} : Set V) :=
    ⟨Set.compl_union_self _, disjoint_compl_left, hnotconn, hnac⟩
  -- `{x}` is an anticomponent of `{x,y}`
  have hcomp : IsAnticomponent G ({x, y} : Set V) ({x} : Set V) := by
    refine ⟨fun a ha => Or.inl ha, ?_, ?_⟩
    · intro a b
      have hab : a = b :=
        Subtype.ext ((show (a : V) = x from a.2).trans (show (b : V) = x from b.2).symm)
      rw [hab]
    · intro D hD1 hD2 hD3
      have hyD : y ∉ D := by
        intro hyD
        exact not_connectedSet_of_isolated (H := Gᶜ) (X := D) (hD1 rfl) hyD hxy.ne
          (hnoedge D hD2) hD3
      ext a
      constructor
      · intro haD
        rcases (show a = x ∨ a = y from hD2 haD) with h | h
        · exact h
        · rw [h] at haD; exact absurd haD hyD
      · intro ha
        exact hD1 ha
  exact balancedSkewPartition_of_singleton_part G hB _ _ hskew
    (Or.inr ⟨({x} : Set V), hcomp, x, rfl⟩)

/-- A Berge graph with at least eight vertices and at least one edge that is not connected admits a
balanced skew partition. -/
theorem admitsBalancedSkewPartition_of_not_connected [Finite V]
    (G : SimpleGraph V) (hB : IsBerge G)
    (hcard : 8 ≤ Nat.card V)
    (hedge : ∃ u v : V, G.Adj u v)
    (hdisc : ¬ ConnectedSet G (Set.univ : Set V)) :
    AdmitsBalancedSkewPartition G := by
  classical
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hcard
  obtain ⟨u, v, huv⟩ := hedge
  -- `G` is not connected: two vertices of `G` that are not joined by a walk
  obtain ⟨p₀, q₀, hpq⟩ : ∃ a b : V, ¬ G.Reachable a b := by
    rw [ConnectedSet, SimpleGraph.Preconnected] at hdisc
    push Not at hdisc
    obtain ⟨a, b, hab⟩ := hdisc
    exact ⟨a.1, b.1, fun h => hab (SimpleGraph.Reachable.map (univHom G) h)⟩
  -- some vertex is outside the component of `u`
  obtain ⟨z, hz⟩ : ∃ z : V, ¬ G.Reachable u z := by
    by_contra hcon
    push Not at hcon
    exact hpq ((hcon p₀).symm.trans (hcon q₀))
  have hzu : z ≠ u := by
    intro h; rw [h] at hz; exact hz (SimpleGraph.Reachable.refl u)
  have hzv : z ≠ v := by
    intro h; rw [h] at hz; exact hz huv.reachable
  by_cases hcase1 : ∃ w : V, G.Reachable u w ∧ w ≠ u ∧ w ≠ v
  · -- the component of `u` has a third vertex `w`: `({u,v}ᶜ, {u,v})` already works
    obtain ⟨w, hw, hwu, hwv⟩ := hcase1
    exact key hB u v huv w z hwu hwv hzu hzv (fun hr => hz (hw.trans hr))
  · -- the component of `u` is exactly `{u,v}`
    push Not at hcase1
    by_cases hcase2 : ∃ x y : V, G.Adj x y ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v
    · -- there is an edge `xy` away from `{u,v}`: use `({x,y}ᶜ, {x,y})` instead
      obtain ⟨x, y, hxy, hxu, hxv, hyu, hyv⟩ := hcase2
      obtain ⟨q, hq⟩ := exists_avoiding [u, v, x, y]
        (by simp only [List.length_cons, List.length_nil]; omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      obtain ⟨hqu, hqv, hqx, hqy⟩ := hq
      refine key hB x y hxy u q (Ne.symm hxu) (Ne.symm hyu) hqx hqy ?_
      intro hr
      exact hqv (hcase1 q hr hqu)
    · -- no edge avoids `{u,v}`, so every vertex outside `{u,v}` is isolated
      push Not at hcase2
      obtain ⟨p, hp⟩ := exists_avoiding [u, v]
        (by simp only [List.length_cons, List.length_nil]; omega)
      obtain ⟨q, hq⟩ := exists_avoiding [u, v, p]
        (by simp only [List.length_cons, List.length_nil]; omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hp hq
      obtain ⟨hpu, hpv⟩ := hp
      obtain ⟨hqu, hqv, hqp⟩ := hq
      have hiso : ∀ w : V, ¬ G.Adj p w := by
        intro w hadj
        have hwu : w ≠ u := by
          intro hwe
          rw [hwe] at hadj
          exact hpv (hcase1 p hadj.symm.reachable hpu)
        have hwv : w = v := hcase2 p w hadj hpu hpv hwu
        rw [hwv] at hadj
        exact hpv (hcase1 p (huv.reachable.trans hadj.symm.reachable) hpu)
      refine key hB u v huv p q hpu hpv hqu hqv ?_
      intro hr
      exact hqp (eq_of_reachable_isolated hiso hr).symm

end PaperLib.PerfectGraph
