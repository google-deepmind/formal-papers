/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Anticomponent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.BalancedFromSkew
import Mathlib.Tactic.TypeStar

/-!
# The vertices outside a complete pair

Let `G` be in `F₆` with no balanced skew partition, and let `X` and `Y` be nonempty sets that are
complete to each other. If `X ∪ Y` contains every vertex, this file shows that `G` is complete, or
the complement of `G` has exactly two components and each has at most two vertices. Otherwise the
vertices outside `X ∪ Y` form a connected set, and if `X` has more than one vertex, every vertex of
`X` has a neighbour outside `X ∪ Y`. By the result that skew partitions can be made balanced, `G`
has no skew partition at all. Each part is proved by finding a skew partition if it failed.

## Main results

* `connectedSet_compl_union_of_complete`, `exists_adj_compl_union_of_complete`: the vertices outside
  `X ∪ Y` in a graph with no skew partition
* `connectedSet_outside_complete_pair`: the two cases for a complete pair

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 15.2)
-/

public section

namespace PaperLib.PerfectGraph

/-! ### Helper lemmas -/

/-- In a graph with no skew partition, the complement of a nonadjacent pair is anticonnected. -/
private theorem anticonn_compl_pair {V : Type*} {G : SimpleGraph V}
    (hnoskew : ¬ AdmitsSkewPartition G) {x y : V}
    (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) : AnticonnectedSet G (({x, y} : Set V)ᶜ) := by
  by_contra hcon
  exact hnoskew ⟨{x, y}, {x, y}ᶜ, isCompl_compl, not_connectedSet_pair hxy hnadj, hcon⟩

/-- When `(S, T)` partitions the vertices with `S` complete to `T` and `G` has no skew partition,
any nonadjacent pair in `S` exhausts `S`. -/
private theorem side_eq_pair {V : Type*} {G : SimpleGraph V} {S T : Set V}
    (hcov : S ∪ T = Set.univ) (hT : T.Nonempty) (hc : G.IsCompleteBetween S T)
    (hnoskew : ¬ AdmitsSkewPartition G) {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) :
    S = ({x, y} : Set V) := by
  obtain ⟨t, ht⟩ := hT
  refine Set.Subset.antisymm (fun z hz => by_contra fun hzn => ?_) (Set.pair_subset hx hy)
  refine not_anticonnectedSet_of_meets (hcov ▸ Set.subset_univ _) hc hzn hz (fun h => ?_) ht
    (anticonn_compl_pair hnoskew hxy hnadj)
  rcases h with rfl | rfl
  exacts [Set.disjoint_left.mp hc.disjoint hx ht, Set.disjoint_left.mp hc.disjoint hy ht]

/-- When `(S, T)` partitions the vertices with `S` complete to `T` and `G` has no skew partition,
an anticonnected `S` has at most two vertices. -/
private theorem ncard_side_le_two {V : Type*} {G : SimpleGraph V} {S T : Set V}
    (hcov : S ∪ T = Set.univ) (hT : T.Nonempty) (hc : G.IsCompleteBetween S T)
    (hnoskew : ¬ AdmitsSkewPartition G) (hS : AnticonnectedSet G S) : S.ncard ≤ 2 := by
  by_cases hsub : S.Subsingleton
  · rcases hsub.eq_empty_or_singleton with h | ⟨t, h⟩ <;> rw [h] <;> simp
  · obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hsub
    obtain ⟨c, hcS, hca, hac⟩ := hS.exists_not_adj ha hb hab
    rw [side_eq_pair hcov hT hc hnoskew ha hcS hca.symm hac, Set.ncard_pair hca.symm]

/-- When `(S, T)` partitions the vertices with `S` complete to `T`, `G` has no skew partition and
`S` contains a nonadjacent pair, `G` has exactly two anticomponents, each of size at most two. -/
private theorem two_anticomponents_of_nonadjacent {V : Type*} {G : SimpleGraph V} {S T : Set V}
    (hcov : S ∪ T = Set.univ) (hT : T.Nonempty) (hc : G.IsCompleteBetween S T)
    (hnoskew : ¬ AdmitsSkewPartition G) {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) :
    (∃ B₁ B₂ : Set V, B₁ ≠ B₂ ∧
        IsAnticomponent G Set.univ B₁ ∧ IsAnticomponent G Set.univ B₂ ∧
        ∀ B : Set V, IsAnticomponent G Set.univ B → B = B₁ ∨ B = B₂) ∧
      (∀ B : Set V, IsAnticomponent G Set.univ B → B.ncard ≤ 2) := by
  have hcov' : T ∪ S = Set.univ := (Set.union_comm T S).trans hcov
  have hSeq : S = ({x, y} : Set V) := side_eq_pair hcov hT hc hnoskew hx hy hxy hnadj
  have hTeq : Sᶜ = T :=
    (⟨hc.disjoint, codisjoint_iff.mpr hcov⟩ : IsCompl S T).compl_eq
  have hSanti : AnticonnectedSet G S := hSeq ▸ anticonnectedSet_pair hnadj
  have hTanti : AnticonnectedSet G T := by
    rw [← hTeq, hSeq]
    exact anticonn_compl_pair hnoskew hxy hnadj
  have hSac : IsAnticomponent G Set.univ S :=
    hcov ▸ hSanti.isAnticomponent_union ⟨x, hx⟩ hc
  have hTac : IsAnticomponent G Set.univ T :=
    hcov' ▸ hTanti.isAnticomponent_union hT hc.symm
  -- an anticomponent meets `S` or `T`, so it is `S` or `T`
  have hall : ∀ B : Set V, IsAnticomponent G Set.univ B → B = S ∨ B = T := by
    intro B hB
    obtain ⟨b, hb⟩ := nonempty_of_isComponent ⟨x, Set.mem_univ x⟩ hB
    rcases hcov.symm.subset (Set.mem_univ b) with h | h
    · exact Or.inl (hSac.maximal B (hB.subset_of_connectedSet_of_mem hSanti (Set.subset_univ _) h
        hb) hB.subset hB.connectedSet)
    · exact Or.inr (hTac.maximal B (hB.subset_of_connectedSet_of_mem hTanti (Set.subset_univ _) h
        hb) hB.subset hB.connectedSet)
  refine ⟨⟨S, T, fun h => Set.disjoint_left.mp hc.disjoint hx (h ▸ hx), hSac, hTac, hall⟩, ?_⟩
  intro B hB
  rcases hall B hB with rfl | rfl
  · exact ncard_side_le_two hcov hT hc hnoskew hSanti
  · exact ncard_side_le_two hcov' ⟨x, hx⟩ hc.symm hnoskew hTanti

/-- In a graph with no skew partition, if `X` and `Y` are nonempty and complete to each other, then
the set of the remaining vertices is connected. -/
theorem connectedSet_compl_union_of_complete {V : Type*} {G : SimpleGraph V}
    (hnoskew : ¬ AdmitsSkewPartition G) {X Y : Set V} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hc : G.IsCompleteBetween X Y) : ConnectedSet G (X ∪ Y)ᶜ :=
  by_contra fun h => hnoskew ⟨_, _, isCompl_compl.symm, h,
    not_anticonnectedSet_union_of_complete hc hX hY⟩

/-- In a graph with no skew partition, let `X` and `Y` be complete to each other, with `X`
nontrivial and `Y` nonempty. If some vertex is not in `X ∪ Y`, then every vertex of `X` has a
neighbour outside `X ∪ Y`. -/
theorem exists_adj_compl_union_of_complete {V : Type*} {G : SimpleGraph V}
    (hnoskew : ¬ AdmitsSkewPartition G) {X Y : Set V} (hX : X.Nontrivial) (hY : Y.Nonempty)
    (hc : G.IsCompleteBetween X Y) (hne : ((X ∪ Y)ᶜ).Nonempty) {x : V} (hx : x ∈ X) :
    ∃ z ∈ (X ∪ Y)ᶜ, G.Adj x z := by
  by_contra! hcon
  obtain ⟨x', hx', hx'ne⟩ := hX.exists_ne x
  obtain ⟨w, hw⟩ := hne
  -- otherwise `x` is isolated outside `(X \ {x}) ∪ Y`
  refine hnoskew ⟨((X \ {x}) ∪ Y)ᶜ, (X \ {x}) ∪ Y, isCompl_compl.symm,
    not_connectedSet_of_isolated (a := x) (b := w) (fun h => ?_) (fun h => hw (h.imp And.left id))
      (fun h => hw (Or.inl (h ▸ hx))) fun z hz hxz => ?_,
    not_anticonnectedSet_union_of_complete (fun _ hs _ ht => hc hs.1 ht) ⟨x', hx', hx'ne⟩ hY⟩
  · exact h.elim (fun h => h.2 rfl) fun h => Set.disjoint_left.mp hc.disjoint hx h
  · exact hcon z (fun h => hz (h.imp (fun h => ⟨h, hxz.ne'⟩) id)) hxz

variable {V : Type*}

/-- Let `G` be in `F₆` with no balanced skew partition, and let `X, Y` be nonempty, disjoint and
complete to each other. If `X ∪ Y` contains every vertex, then `G` is complete, or the complement of
`G` has exactly two components and each has at most two vertices. Otherwise the set outside `X ∪ Y`
is connected, and if `X` has at least two vertices, every vertex of `X` has a neighbour outside `X ∪
Y`. This is statement 15.2 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem connectedSet_outside_complete_pair [Finite V] (G : SimpleGraph V) (hG : InF6 G)
    (hno : ¬ AdmitsBalancedSkewPartition G)
    (X Y : Set V) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hcomplete : G.IsCompleteBetween X Y) :
    (X ∪ Y = Set.univ →
      (G = ⊤ ∨
        ((∃ B₁ B₂ : Set V, B₁ ≠ B₂ ∧
            IsAnticomponent G Set.univ B₁ ∧ IsAnticomponent G Set.univ B₂ ∧
            ∀ B : Set V, IsAnticomponent G Set.univ B → B = B₁ ∨ B = B₂) ∧
          (∀ B : Set V, IsAnticomponent G Set.univ B → B.ncard ≤ 2)))) ∧
    (X ∪ Y ≠ Set.univ →
      (ConnectedSet G ((X ∪ Y)ᶜ) ∧
        (X.Nontrivial → ∀ x ∈ X, ∃ z ∈ (X ∪ Y)ᶜ, G.Adj x z))) := by
  have hnoskew : ¬ AdmitsSkewPartition G :=
    fun h => hno (admitsBalancedSkewPartition_of_admitsSkewPartition G hG h)
  constructor
  · intro hunion
    refine or_iff_not_imp_left.mpr fun htop => ?_
    obtain ⟨u, v, huv, hnadj⟩ := SimpleGraph.ne_top_iff_exists_not_adj.mp htop
    have hmem : ∀ w : V, w ∈ X ∨ w ∈ Y := fun w => hunion.symm.subset (Set.mem_univ w)
    rcases hmem u with huX | huY <;> rcases hmem v with hvX | hvY
    · exact two_anticomponents_of_nonadjacent hunion hY hcomplete hnoskew huX hvX huv hnadj
    · exact absurd (hcomplete huX hvY) hnadj
    · exact absurd (hcomplete hvX huY).symm hnadj
    · exact two_anticomponents_of_nonadjacent ((Set.union_comm Y X).trans hunion) hX hcomplete.symm
        hnoskew huY hvY huv hnadj
  · intro hne
    exact ⟨connectedSet_compl_union_of_complete hnoskew hX hY hcomplete, fun hX x hx =>
      exists_adj_compl_union_of_complete hnoskew hX hY hcomplete (Set.nonempty_compl.mpr hne) hx⟩

end PaperLib.PerfectGraph
