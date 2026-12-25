/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import Mathlib.Tactic.TypeStar

/-!
# Paths between two sets in a connected set

Let a connected set contain a vertex with a property `L` and a vertex with a property `R`. This file
finds an induced path in the set that meets `L` only in its first vertex and `R` only in its last
one. In particular, a vertex `v` with a neighbour in a connected set is joined by a path through the
set to a second set, and the path meets the second set only at its end. If a connected set is
minimal with a neighbour in `S` and a neighbour in `T`, then such a path is the whole set, so only
one of its vertices has a neighbour in `T`. In the other direction, the vertices of a path before
the first one with a given property form a connected set.

## Main results

* `ConnectedSet.exists_path_between`: a path between two vertices with given properties in a
  connected set
* `ConnectedSet.exists_path_to_first_target`: a path from a given vertex to a set
* `ConnectedSet.subsingleton_adj_of_minimal`: only one vertex of a minimal connected set between `S`
  and `T` has a neighbour in `T`
* `IsPathFrom.exists_connected_prefix`: the part of a path before the first vertex with a property

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Let a connected set contain a vertex with `L` and a vertex with `R`. Then it contains an induced
path that starts at its only vertex with `L` and ends at its only vertex with `R`. -/
theorem ConnectedSet.exists_path_between {S : Set V} (hS : ConnectedSet G S) {L R : V → Prop}
    (hL : ∃ x ∈ S, L x) (hR : ∃ y ∈ S, R y) :
    ∃ (q : List V) (x y : V), IsPathFrom G q x y ∧ (∀ z ∈ q, z ∈ S) ∧
      (∀ z ∈ q, (L z ↔ z = x)) ∧ ∀ z ∈ q, (R z ↔ z = y) := by
  obtain ⟨u, hu, hLu⟩ := hL
  obtain ⟨w, hw, hRw⟩ := hR
  obtain ⟨p, hp, hpS⟩ := hS.exists_isPathFrom hu hw
  obtain ⟨q, x, y, hq, hqp, h⟩ := hp.exists_subpath_between hLu hRw
  exact ⟨q, x, y, hq, fun z hz => hpS z (hqp z hz), h⟩

/-- Let `A` be connected with `A ∩ B` nonempty, and let `v ∉ B` have a neighbour in `A`. Then there
are `p ∈ A ∩ B` and a path `P` from `v` to `p` of positive length, whose vertices other than `v` lie
in `A`, and which meets `B` only at `p`. -/
theorem ConnectedSet.exists_path_to_first_target {A B : Set V} {v : V} (hA : ConnectedSet G A)
    (hvA : ∃ a ∈ A, G.Adj v a) (hAB : (A ∩ B).Nonempty) (hvB : v ∉ B) :
    ∃ p ∈ A ∩ B, ∃ P : List V, IsPathFrom G P v p ∧ 0 < pathLength P ∧
      (∀ w ∈ P, w ≠ v → w ∈ A) ∧ ∀ w ∈ P, (w ∈ B ↔ w = p) := by
  obtain ⟨b, hbA, hbB⟩ := hAB
  obtain ⟨P, x, p, hP, hPA, hx, hp⟩ := (hA.union_singleton hvA).exists_path_between
    (L := (· = v)) (R := (· ∈ B)) ⟨v, Or.inr rfl, rfl⟩ ⟨b, Or.inl hbA, hbB⟩
  obtain ⟨hxP, hpP⟩ := hP.ends_mem
  obtain rfl : x = v := (hx x hxP).mpr rfl
  have hpB : p ∈ B := (hp p hpP).mpr rfl
  have hne : x ≠ p := fun h => hvB (h ▸ hpB)
  exact ⟨p, ⟨(hPA p hpP).resolve_right hne.symm, hpB⟩, P, hP, hP.one_le_pathLength_of_ends_ne hne,
    fun w hw => (hPA w hw).resolve_right, hp⟩

/-- Let `F` be a connected set that has a neighbour in `S`, and suppose no proper connected subset
of `F` has neighbours in both `S` and `T`. Then at most one vertex of `F` has a neighbour in `T`. -/
theorem ConnectedSet.subsingleton_adj_of_minimal {S T F : Set V} (hF : ConnectedSet G F)
    (hS : ∃ s ∈ S, ∃ f ∈ F, G.Adj s f)
    (hmin : ∀ F' ⊆ F, ConnectedSet G F' → (∃ s ∈ S, ∃ f ∈ F', G.Adj s f) →
      (∃ t ∈ T, ∃ f ∈ F', G.Adj t f) → F' = F) :
    {f | f ∈ F ∧ ∃ t ∈ T, G.Adj t f}.Subsingleton := by
  rintro f₁ ⟨hf₁F, hf₁⟩ f₂ ⟨hf₂F, hf₂⟩
  obtain ⟨s, hs, a, haF, hsa⟩ := hS
  -- a path in `F` from a neighbour of `S` to its only neighbour of `T` is all of `F`
  obtain ⟨p, x, y, hp, hpF, hpS, hpT⟩ := hF.exists_path_between
    (L := fun f => ∃ s ∈ S, G.Adj s f) (R := fun f => ∃ t ∈ T, G.Adj t f) ⟨a, haF, s, hs, hsa⟩
    ⟨f₁, hf₁F, hf₁⟩
  obtain ⟨hx, hy⟩ := hp.ends_mem
  obtain ⟨s, hs, hsx⟩ := (hpS x hx).mpr rfl
  obtain ⟨t, ht, hty⟩ := (hpT y hy).mpr rfl
  have hpF := hmin {z | z ∈ p} hpF hp.isPathList.connectedSet_setOf_mem
    ⟨s, hs, x, hx, hsx⟩ ⟨t, ht, y, hy, hty⟩
  rw [← hpF] at hf₁F hf₂F
  exact ((hpT f₁ hf₁F).mp hf₁).trans ((hpT f₂ hf₂F).mp hf₂).symm

/-- Let the last vertex of an induced path satisfy `Q` and let the first vertex `u` not satisfy it.
The vertices before the first one with `Q` form a connected set that contains `u`, and that first
vertex with `Q` has a neighbour in the set. -/
theorem IsPathFrom.exists_connected_prefix {p : List V} {u w : V} (hp : IsPathFrom G p u w)
    {Q : V → Prop} (hu : ¬ Q u) (hw : Q w) :
    ∃ (S : Set V) (z : V), ConnectedSet G S ∧ u ∈ S ∧ (∀ x ∈ S, x ∈ p ∧ ¬ Q x) ∧ z ∈ p ∧ Q z ∧
      ∃ x ∈ S, G.Adj z x := by
  obtain ⟨q, z, hqp, hq, hQ⟩ := hp.exists_prefix_to_first ⟨w, hp.ends_mem.2, hw⟩
  obtain ⟨huq, hzq⟩ := hq.ends_mem
  have hQz : Q z := (hQ z hzq).mpr rfl
  have hne : u ≠ z := fun he => hu (he ▸ hQz)
  have hadj := hq.adj_penultimate (hq.two_le_length_of_ends_ne hne)
  exact ⟨{x | x ∈ q} \ {z}, z, hq.connectedSet_sdiff_last, ⟨huq, hne⟩,
    fun x hx => ⟨hqp.subset hx.1, fun h => hx.2 ((hQ x hx.1).mp h)⟩, hqp.subset hzq, hQz, _,
    ⟨List.getElem_mem _, hadj.ne'⟩, hadj⟩

end PaperLib.PerfectGraph
