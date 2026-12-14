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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.Flow.TwoPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Menger.SplitRoute
import Mathlib.Tactic.TypeStar

/-!
# Menger's theorem for two nonadjacent vertices

To prove the two-vertex form of Menger's theorem with flows, each vertex `x` is split into an
in-copy and an out-copy joined by an internal arc, and each edge `xy` gives an arc from the out-copy
of `x` to the in-copy of `y`. Every cut separating the out-copy of `u` from the in-copy of `v` has
capacity at least two when the graph is 2-connected. The max-flow min-cut theorem then gives a flow
of value two, which splits into two routes. This file reads the routes back as two paths from `u` to
`v` that share no other vertex.

## Main results

* `exists_two_paths_of_not_adj`: the two paths

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Bypassing two walks whose internal vertices use internal arcs of load at most `1` yields two
internally disjoint paths with distinct supports. -/
private theorem bypass_paths_disjoint_of_routes
    {U : Type*} [BEq (SplitArc U)] [LawfulBEq (SplitArc U)]
    {G : SimpleGraph U} {u v : U}
    (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    {ρ₁ ρ₂ : List (SplitArc U)} {w₁ w₂ : G.Walk u v}
    (hw₁internal : ∀ w ∈ w₁.support, w ≠ u → w ≠ v → Sum.inl w ∈ ρ₁)
    (hw₂internal : ∀ w ∈ w₂.support, w ≠ u → w ≠ v → Sum.inl w ∈ ρ₂)
    (hload_le : ∀ x : U, x ≠ u → x ≠ v → ρ₁.count (Sum.inl x) + ρ₂.count (Sum.inl x) ≤ 1) :
    ∃ p q : G.Walk u v,
      p.IsPath ∧
      q.IsPath ∧
      p.support ≠ q.support ∧
      ∀ w ∈ p.support, w ∈ q.support → w = u ∨ w = v := by
  classical
  let p : G.Walk u v := w₁.bypass
  let q : G.Walk u v := w₂.bypass
  have hp : p.IsPath := w₁.bypass_isPath
  have hq : q.IsPath := w₂.bypass_isPath
  have hinter : ∀ x ∈ p.support, x ∈ q.support → x = u ∨ x = v := by
    intro x hxp hxq
    by_contra hxends
    push Not at hxends
    have hc₁ : 0 < ρ₁.count (Sum.inl x) := List.count_pos_iff.mpr
      (hw₁internal x (w₁.support_bypass_subset_support hxp) hxends.1 hxends.2)
    have hc₂ : 0 < ρ₂.count (Sum.inl x) := List.count_pos_iff.mpr
      (hw₂internal x (w₂.support_bypass_subset_support hxq) hxends.1 hxends.2)
    have hl := hload_le x hxends.1 hxends.2
    omega
  have hpq : p.support ≠ q.support := by
    intro heq
    obtain ⟨x, hux, p', hpcons⟩ := p.exists_eq_cons_of_ne huv
    have hxp : x ∈ p.support := by
      rw [hpcons]
      exact SimpleGraph.Walk.support_subset_support_cons p' hux p'.start_mem_support
    have hxv : x ≠ v := fun hx => hnadj (hx ▸ hux)
    exact (hinter x hxp (heq ▸ hxp)).elim hux.ne.symm hxv
  exact ⟨p, q, hp, hq, hpq, hinter⟩

/-- If `u ≠ v` are nonadjacent vertices of a finite 2-connected graph, then there are two paths from
`u` to `v` with different vertex sets that share no vertex other than `u` and `v`. -/
theorem exists_two_paths_of_not_adj
    {U : Type*} [Finite U] (G : SimpleGraph U) (u v : U)
    (huv : u ≠ v) (hnadj : ¬ G.Adj u v) (hG : IsKConnected G 2) :
    ∃ p q : G.Walk u v,
      p.IsPath ∧
      q.IsPath ∧
      p.support ≠ q.support ∧
      ∀ w ∈ p.support, w ∈ q.support → w = u ∨ w = v := by
  have := Fintype.ofFinite U
  classical
  let : DecidableEq U := Classical.decEq U
  let arcDec : DecidableEq (SplitArc U) :=
    Classical.decEq _
  let : DecidableEq (SplitArc U) := arcDec
  let : BEq (SplitArc U) :=
    instBEqOfDecidableEq
  let : LawfulBEq (SplitArc U) :=
    inferInstance
  let source : SplitNode U := (u, true)
  let sink : SplitNode U := (v, false)
  have hst : source ≠ sink := by simp [source, sink]
  obtain ⟨k, f, R, hflow, hsR, htR, hcut, -, -⟩ :=
    exists_maxFlow_eq_minCut
      splitTail
      splitHead
      (splitCapacity G u v)
      source sink hst
  have hcutEq :
      splitCutCapacity G u v R =
        cutCapacity
          splitTail
          splitHead
          (splitCapacity G u v) R := rfl
  have hk : 2 ≤ k := by
    have htwo := two_le_splitCutCapacity
      G u v huv hG R (by simpa [source] using hsR) (by simpa [sink] using htR)
    rw [hcutEq, hcut] at htwo
    exact htwo
  obtain ⟨ρ₁, ρ₂, hρ₁ne, hρ₂ne, hroutes, hload⟩ :=
    exists_two_paths_of_flow
      splitTail
      splitHead
      (splitCapacity G u v) f
      source sink k hst hflow hk
  obtain ⟨hstart₁, hend₁, hlink₁, -⟩ := hroutes ρ₁ (by simp)
  obtain ⟨hstart₂, hend₂, hlink₂, -⟩ := hroutes ρ₂ (by simp)
  have hcap_of_mem : ∀ {ρ : List (SplitArc U)},
      (∀ a, ρ.count a ≤ f a) → ∀ a ∈ ρ, 0 < splitCapacity G u v a := by
    intro ρ hle a ha
    have hc : 0 < ρ.count a := List.count_pos_iff.mpr ha
    have hl := hle a
    have hf := hflow.1 a
    omega
  have hcap₁ : ∀ a ∈ ρ₁, 0 < splitCapacity G u v a :=
    hcap_of_mem (fun a => by have := hload a; omega)
  have hcap₂ : ∀ a ∈ ρ₂, 0 < splitCapacity G u v a :=
    hcap_of_mem (fun a => by have := hload a; omega)
  obtain ⟨w₁, hw₁support, hw₁internal⟩ :=
    exists_walk_of_route
      G u v ρ₁ hρ₁ne
      (by simpa [source] using hstart₁)
      (by simpa [sink] using hend₁)
      hlink₁ hcap₁
  obtain ⟨w₂, hw₂support, hw₂internal⟩ :=
    exists_walk_of_route
      G u v ρ₂ hρ₂ne
      (by simpa [source] using hstart₂)
      (by simpa [sink] using hend₂)
      hlink₂ hcap₂
  exact bypass_paths_disjoint_of_routes huv hnadj hw₁internal hw₂internal fun x hxu hxv => by
    have hl := hload (Sum.inl x)
    have hf := hflow.1 (Sum.inl x)
    have hcapx : splitCapacity G u v (Sum.inl x) = 1 := by simp [splitCapacity, hxu, hxv]
    omega

end PaperLib.PerfectGraph
