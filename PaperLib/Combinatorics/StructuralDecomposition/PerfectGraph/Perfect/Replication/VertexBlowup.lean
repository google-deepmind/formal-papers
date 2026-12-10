/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.Replication.Defs
import Mathlib.Basic.Finite.Sum
import Cslib.Tactic.Membership

/-!
# Blowing up a vertex into a clique

Replace a vertex `v` of `K` by a clique `Z` of `n ≥ 1` new vertices, each with the neighbourhood
that `v` had. By Lovász's replication lemma applied `n - 1` times, the new graph is perfect when `K`
is. This file proves this. The result is given through an injection of the old vertices and the set
`Z`, with the adjacencies spelled out, which is easier to use than an isomorphism of induced
subgraphs.

## Main results

* `exists_blowup`: the blown-up graph

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* L. Lovász, *Normal hypergraphs and the perfect graph conjecture*, Discrete Math. 2 (1972) 253–267,
  doi:10.1016/0012-365X(72)90006-4
-/

public section

universe u

namespace PaperLib.PerfectGraph

/-- Replacing the vertex `v` of `K` by a clique `Z` of `n ≥ 1` vertices, each with the neighbourhood
that `v` had, gives a graph that is perfect whenever `K` is. The map `ζ` from the other vertices is
injective, its range and `Z` partition the new vertex set, `ζ` keeps adjacency, and every vertex of
`Z` has the neighbours that `v` had. -/
theorem exists_blowup {W : Type u} [Finite W]
    (K : SimpleGraph W) (v : W) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (W' : Type u) (_ : Fintype W') (_ : DecidableEq W') (K' : SimpleGraph W')
      (Z : Set W') (ζ : {u : W // u ≠ v} → W'),
      Function.Injective ζ ∧
      Disjoint (Set.range ζ) Z ∧
      Set.range ζ ∪ Z = Set.univ ∧
      Z.ncard = n ∧
      K'.IsClique Z ∧
      (∀ a b : {u : W // u ≠ v}, K'.Adj (ζ a) (ζ b) ↔ K.Adj (a : W) (b : W)) ∧
      (∀ w ∈ Z, ∀ a : {u : W // u ≠ v}, K'.Adj w (ζ a) ↔ K.Adj v (a : W)) ∧
      (K.IsPerfect → K'.IsPerfect) := by
  classical
  have := Fintype.ofFinite W
  induction n, hn using Nat.le_induction with
  | base =>
      -- `n = 1`: nothing to replicate, so take `K⁺ := K`, `ζ` the inclusion, `Z := {v}`
      refine ⟨W, inferInstance, inferInstance, K, {v}, Subtype.val, Subtype.val_injective,
        ?_, ?_, Set.ncard_singleton v, SimpleGraph.isClique_singleton (G := K) v,
        fun a b => Iff.rfl, ?_, id⟩
      · rw [Set.disjoint_left]
        rintro x ⟨a, rfl⟩ hx
        exact a.2 hx
      · ext x
        simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Set.mem_univ, iff_true]
        rcases eq_or_ne x v with rfl | h
        · exact Or.inr rfl
        · exact Or.inl ⟨⟨x, h⟩, rfl⟩
      · intro w hw a
        rw [show w = v from hw]
  | succ n hn ih =>
      obtain ⟨W', hFin, hDec, K', Z, ζ, hinj, hdisj, hcover, hncard, hclique,
        hζadj, hZadj, hperf⟩ := ih
      let : Fintype W' := hFin
      let : DecidableEq W' := hDec
      -- replicate a member of `Z` (never a `ζ`-vertex), so `Z` stays a clique whose
      -- members all have the neighbourhood `v` had
      obtain ⟨z₀, hz₀⟩ : Z.Nonempty := (Set.ncard_pos (Set.toFinite Z)).mp (by omega)
      have hζnotZ : ∀ a : {u : W // u ≠ v}, ζ a ∉ Z :=
        fun a => Set.disjoint_left.mp hdisj ⟨a, rfl⟩
      refine ⟨W' ⊕ Unit, inferInstance, inferInstance, replicateVertex K' z₀,
        Sum.inl '' Z ∪ {Sum.inr ()}, fun a => Sum.inl (ζ a),
        fun a b h => hinj (Sum.inl_injective h), ?_, ?_, ?_, ?_,
        fun a b => hζadj a b, ?_, fun hp => ?_⟩
      · -- the `ζ`-image is still disjoint from the enlarged `Z`
        rw [Set.disjoint_left]
        rintro x ⟨a, rfl⟩ hx
        rcases hx with ⟨z, hzZ, hz⟩ | hx
        · exact hζnotZ a ((Sum.inl_injective hz) ▸ hzZ)
        · exact Sum.inl_ne_inr hx
      · -- and together they still cover
        ext x
        simp only [Set.mem_union, Set.mem_range, Set.mem_image, Set.mem_singleton_iff,
          Set.mem_univ, iff_true]
        rcases x with y | uu
        · rcases (hcover ▸ Set.mem_univ y : y ∈ Set.range ζ ∪ Z) with ⟨a, rfl⟩ | hy
          · exact Or.inl ⟨a, rfl⟩
          · exact Or.inr (Or.inl ⟨y, hy, rfl⟩)
        · exact Or.inr (Or.inr (by cases uu; rfl))
      · -- one more vertex
        rw [Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _),
          Set.ncard_image_of_injective Z Sum.inl_injective, hncard, Set.ncard_singleton]
        rw [Set.disjoint_left]
        rintro x ⟨z, -, rfl⟩ hx
        exact Sum.inl_ne_inr hx
      · -- still a clique: the new vertex is adjacent to `z₀` and to all of `Z \ {z₀}`
        rintro x hx y hy hxy
        rcases hx with ⟨a, haZ, rfl⟩ | hx <;> rcases hy with ⟨b, hbZ, rfl⟩ | hy
        · exact hclique haZ hbZ (fun h => hxy (by rw [h]))
        · rw [Set.mem_singleton_iff] at hy
          subst hy
          rcases eq_or_ne a z₀ with rfl | hne
          · exact Or.inl rfl
          · exact Or.inr (hclique haZ hz₀ hne)
        · rw [Set.mem_singleton_iff] at hx
          subst hx
          rcases eq_or_ne b z₀ with rfl | hne
          · exact Or.inl rfl
          · exact Or.inr (hclique hbZ hz₀ hne)
        · rw [Set.mem_singleton_iff] at hx hy
          exact absurd (hx.trans hy.symm) hxy
      · -- and every member of the enlarged `Z` still has the neighbourhood `v` had
        rintro w (⟨z, hzZ, rfl⟩ | hw) a
        · exact hZadj z hzZ a
        · rw [Set.mem_singleton_iff] at hw
          subst hw
          constructor
          · rintro (h | h)
            · exact absurd (h ▸ hz₀) (hζnotZ a)
            · exact (hZadj z₀ hz₀ a).mp h.symm
          · exact fun h => Or.inr ((hZadj z₀ hz₀ a).mpr h).symm
      · -- one application of Lovász's replication theorem per step
        exact isPerfect_replicateVertex (hperf hp) z₀

end PaperLib.PerfectGraph
