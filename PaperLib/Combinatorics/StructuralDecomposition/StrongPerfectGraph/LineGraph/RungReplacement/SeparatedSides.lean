/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.LinkedSides
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Anticomponent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Sets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.CompleteEndSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.EvenPrisms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.SeparationFromNoLink
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.FourSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.TwoCliques
import Mathlib.Tactic.TypeStar

/-!
# No connected set links the two sides of a dominated rung

Let `R c₁ c₂` be a dominated rung of a rung system of a 3-connected graph `J` in a Berge graph `G`,
with maximal dominant set `Y`. If no connected set links the two sides, then `Y` and the
`Y`-complete vertices outside the two sides form a cutset, and this file shows that `G` has a
balanced skew partition. If some other vertex is `Y`-complete, then the skew partition is loose.
Otherwise the vertices in the sets at `c₁` and `c₂` off the rung are `Y`-complete, and they form a
kernel that is the union of two cliques.

## Main results

* `IsDominatedRung.balancedSkewPartition_of_not_isLink`: a balanced skew partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 7.5)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U}
  {R : U → U → List V} {c₁ c₂ : U} {Y : Set V}

namespace IsDominatedRung

/-- Some vertex of the rung `R c₁ c₂` is neither in the set at `c₁` nor in the set at `c₂`. -/
private theorem exists_mem_rung (h : IsDominatedRung G J R c₁ c₂ Y) :
    ∃ s ∈ R c₁ c₂, s ∉ rungHeads J R c₁ ∧ s ∉ rungHeads J R c₂ := by
  obtain ⟨r₁, r₂, hr, h₁, h₂⟩ := h.exists_isPathFrom h.adj
  have hlen : 1 + 1 < (R c₁ c₂).length := by
    have := hr.isPathList.length_eq_pathLength_add_one
    have := h.one_le
    obtain ⟨k, hk⟩ := h.even
    omega
  obtain ⟨hs, hs₁, hs₂⟩ :=
    hr.mem_interior_iff.mp (getElem_mem_interior le_rfl hlen)
  exact ⟨_, hs, fun h => hs₁ ((h₁ _ hs).mp h), fun h => hs₂ ((h₂ _ hs).mp h)⟩

/-- Some vertex of another rung is neither in the set at `c₁` nor in the set at `c₂`. -/
private theorem exists_mem_other_rung [Finite U] (h : IsDominatedRung G J R c₁ c₂ Y)
    (hJ : J.IsVertexConnected 3) :
    ∃ t ∈ rungUnion J R, t ∉ R c₁ c₂ ∧ t ∉ rungHeads J R c₁ ∧ t ∉ rungHeads J R c₂ := by
  have hR := h.toIsRungSystem
  -- take the rung of an edge `ab` that does not meet `c₁c₂`
  obtain ⟨a, ha₁, ha₂, -⟩ := hJ.exists_adj_ne_ne c₁ c₂ c₂
  obtain ⟨b, hab, hb₁, hb₂⟩ := hJ.exists_adj_ne_ne a c₁ c₂
  obtain ⟨t, t', hp, -, -⟩ := hR.exists_isPathFrom hab
  have ht := hp.ends_mem.1
  have hc₁ : t ∉ rungHeads J R c₁ := fun ht' =>
    (hR.eq_or_eq_of_mem_rungHeads hab ht ht').elim ha₁.ne hb₁.symm
  exact ⟨t, mem_rungUnion.mpr ⟨a, b, hab, ht⟩, fun ht' =>
      (Sym2.mem_iff.mp (hR.edge_eq hab h.adj ht ht' ▸ Sym2.mem_mk_left a b)).elim ha₁.ne' ha₂,
    hc₁, fun ht' => (hR.eq_or_eq_of_mem_rungHeads hab ht ht').elim ha₂.symm hb₂.symm⟩

variable [Finite V] [Finite U]

/-- Let `(A, B)` be a skew partition where `B` consists of `Y` and all `Y`-complete vertices.
Suppose that the `Y`-complete vertices of the rung system are in the sets at `c₁` and `c₂`. Then `G`
has a balanced skew partition. The vertices in these two sets off the rung `R c₁ c₂` form two
cliques, and paths beside the rung join them through `A`. -/
private theorem balancedSkewPartition_of_complete_subset (h : IsDominatedRung G J R c₁ c₂ Y)
    (hG : IsBerge G) (hJ : J.IsVertexConnected 3)
    (hYsub : ∀ x ∈ rungUnion J R, VertexComplete G x Y →
      x ∈ rungHeads J R c₁ ∨ x ∈ rungHeads J R c₂) {A : Set V}
    (hskew : IsSkewPartition G A ({x | VertexComplete G x Y} ∪ Y)) :
    AdmitsBalancedSkewPartition G := by
  have hR := h.toIsRungSystem
  have h₁ := h.vertexComplete_of_complete_subset hG hJ h.maximal.prop.1 h.maximal.prop.2 hYsub
  have h₂ : ∀ n ∈ rungHeads J R c₂, n ∉ R c₁ c₂ → VertexComplete G n Y := fun n hn hnR =>
    h.symm.vertexComplete_of_complete_subset hG hJ h.symm.maximal.prop.1 h.symm.maximal.prop.2
      (fun x hx hxY => (hYsub x hx hxY).symm) n hn fun hn' => hnR ((hR.mem_symm h.adj).mp hn')
  -- a path beside the rung is even, so its ends are not adjacent, and its interior lies in `A`
  have hbeside : ∀ n₁ ∈ rungHeads J R c₁ \ {x | x ∈ R c₁ c₂},
      ∀ n₂ ∈ rungHeads J R c₂ \ {x | x ∈ R c₁ c₂}, ∃ p, IsPathFrom G p n₁ n₂ ∧
        (∀ x ∈ interior p, x ∈ A) ∧ Even (pathLength p) := by
    intro n₁ hn₁ n₂ hn₂
    obtain ⟨p, hp, heven, hpK, hp₁, hp₂, -⟩ := h.exists_isPathFrom_beside_rung hG hJ
      hn₁.1 hn₁.2 hn₂.1 hn₂.2
    refine ⟨p, hp, fun x hx => ?_, heven⟩
    obtain ⟨hx, hxn₁, hxn₂⟩ := hp.mem_interior_iff.mp hx
    rcases hskew.isCompl.sup_eq_top.superset (Set.mem_univ x) with hxA | hxY | hxY
    · exact hxA
    · exact ((hYsub x (hpK x hx) hxY).elim (fun h => hxn₁ ((hp₁ x hx).mp h))
        fun h => hxn₂ ((hp₂ x hx).mp h)).elim
    · exact absurd (hpK x hx)
        (hR.notMem_of_isDominantFor hG hJ h.adj h.one_le (h.maximal.prop.2 x hxY))
  obtain ⟨x₁, hx₁, hx₁R⟩ := hR.exists_mem_rungHeads_notMem hJ h.adj
  obtain ⟨x₂, hx₂, hx₂R⟩ := hR.exists_mem_rungHeads_notMem hJ h.adj.symm
  refine balancedSkewPartition_of_two_cliques hG hskew
    (C := rungHeads J R c₁ \ {x | x ∈ R c₁ c₂}) (D := rungHeads J R c₂ \ {x | x ∈ R c₁ c₂})
    (fun x hx => Or.inl (h₁ x hx.1 hx.2)) (fun x hx => Or.inl (h₂ x hx.1 hx.2)) ⟨x₁, hx₁, hx₁R⟩
    ⟨x₂, hx₂, fun hx => hx₂R ((hR.mem_symm h.adj).mpr hx)⟩
    (fun x hx y hy => hR.adj_of_mem_rungHeads hx.1 hy.1)
    (fun x hx y hy => hR.adj_of_mem_rungHeads hx.1 hy.1) (fun x hx y hy hxy => ?_)
    ((hR.disjoint_rungHeads h.adj h.one_le).mono Set.sdiff_subset Set.sdiff_subset)
    (fun a ha hacomp => ?_) hbeside
  · obtain ⟨p, hp, -, heven⟩ := hbeside x hx y hy
    rw [hp.adj_ends_iff.mp hxy] at heven
    exact Nat.not_even_one heven
  · -- a vertex of `A` that sees both cliques is dominant, so it is in `Y` or `Y`-complete
    have haB := Set.disjoint_left.mp hskew.isCompl.disjoint ha
    exact haB (Or.inr (mem_of_maximal_isDominantSet h.maximal
      (hR.isDominantFor_of_adj h.adj (fun x hx hxR => hacomp x (Or.inl ⟨hx, hxR⟩))
        fun x hx hxR => hacomp x (Or.inr ⟨hx, hxR⟩)) fun haY => haB (Or.inl haY)))

/-- Let `G` be Berge, let `J` be 3-connected, and let `R c₁ c₂` be a dominated rung with a nonempty
maximal dominant set `Y`. If no connected set links the two sides, then `G` has a balanced skew
partition. -/
theorem balancedSkewPartition_of_not_isLink (h : IsDominatedRung G J R c₁ c₂ Y) (hG : IsBerge G)
    (hJ : J.IsVertexConnected 3) (hYne : Y.Nonempty) (hno : ∀ F, ¬ IsLink G J R c₁ c₂ Y F) :
    AdmitsBalancedSkewPartition G := by
  have hR := h.toIsRungSystem
  -- the cutset consists of `Y` and a set `X` of `Y`-complete vertices
  let X : Set V := {x | VertexComplete G x Y} \ rungUnion J R ∪ completeEnds G J R c₁ c₂ Y
  have hXY : G.IsCompleteBetween X Y := fun x hx y hy => hx.elim (·.1 y hy) (·.1 y hy)
  have hK : ∀ x ∈ rungUnion J R, x ∉ completeEnds G J R c₁ c₂ Y → x ∉ X ∪ Y := by
    rintro x hxK hxC ((hx | hx) | hx)
    exacts [hx.2 hxK, hxC hx,
      hR.notMem_of_isDominantFor hG hJ h.adj h.one_le (h.maximal.prop.2 x hx) hxK]
  have hRK : ∀ x ∈ R c₁ c₂, x ∈ rungUnion J R := fun x hx => mem_rungUnion.mpr ⟨_, _, h.adj, hx⟩
  -- no connected set links the two sides, so the rest of the graph splits into `L` and `M` without
  -- edges between them
  obtain ⟨L, M, hLM, hdisj, hanti, hSL, hTM⟩ := exists_anticomplete_partition_of_no_link G (X ∪ Y)
    ({x | x ∈ R c₁ c₂} \ completeEnds G J R c₁ c₂ Y)
    ((rungUnion J R \ {x | x ∈ R c₁ c₂}) \ completeEnds G J R c₁ c₂ Y)
    (fun x hx => hK x (hRK x hx.1) hx.2) (fun x hx => hK x hx.1.1 hx.2)
    (Set.disjoint_left.mpr fun x hx hx' => hx'.1.2 hx.1) fun F hF hFZ hs ht =>
      hno F ⟨hF, fun f hf hfY => hFZ f hf (Or.inr hfY), fun f hf hfY =>
        ⟨by_contra fun hfK => hFZ f hf (Or.inl (Or.inl ⟨hfY, hfK⟩)),
          fun hfC => hFZ f hf (Or.inl (Or.inr hfC))⟩, hs, ht⟩
  -- the sets `L`, `M` and `X` are nonempty
  obtain ⟨s, hs, hs₁, hs₂⟩ := h.exists_mem_rung
  obtain ⟨t, htK, ht, ht₁, ht₂⟩ := h.exists_mem_other_rung hJ
  have hL : L.Nonempty := ⟨s, hSL ⟨hs, fun h => h.2.elim hs₁ hs₂⟩⟩
  have hM : M.Nonempty := ⟨t, hTM ⟨⟨htK, ht⟩, fun h => h.2.elim ht₁ ht₂⟩⟩
  obtain ⟨x, hx, hxY⟩ : (rungHeads J R c₁ ∩ {x | VertexComplete G x Y}).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by
      have := two_le_ncard_inter (hR.three_le_ncard_rungHeads hJ c₁) (h.subsingleton_diff hG hJ)
      omega)
  have hX : X.Nonempty := ⟨x, Or.inr ⟨hxY, Or.inl hx⟩⟩
  have hZ : Disjoint (L ∪ M) (X ∪ Y) := hLM ▸ disjoint_compl_left
  have hZ' : ∀ v, v ∉ X ∪ Y → v ∈ L ∪ M := fun v hv => hLM.superset hv
  by_cases hv : ∃ v ∉ X ∪ Y, VertexComplete G v Y
  · -- the skew partition is loose
    obtain ⟨v, hv, hvY⟩ := hv
    refine balancedSkewPartition_of_cutset hG hX hYne hL
      (hZ.symm.mono Set.subset_union_left Set.subset_union_left)
      (hZ.symm.mono Set.subset_union_right Set.subset_union_left) ?_ hXY (fun f hf w hfw => ?_)
      (Or.inr (Or.inl ⟨v, hv, Or.inr hvY⟩))
    · obtain ⟨m, hm⟩ := hM
      exact ⟨m, fun h => h.elim (Set.disjoint_left.mp hZ (Or.inr hm))
        fun hmL => Set.disjoint_left.mp hdisj hmL hm⟩
    · by_contra hw
      rcases hZ' w fun h => hw (Or.inl h) with hwL | hwM
      exacts [hw (Or.inr hwL), hanti hf hwM hfw]
  · -- all `Y`-complete vertices are in the cutset
    have hXeq : {x | VertexComplete G x Y} = X := by
      refine Set.Subset.antisymm (fun x hx => by_contra fun hxX => hv ⟨x, ?_, hx⟩)
        fun x hx y hy => hXY hx hy
      exact fun h => h.elim hxX fun hxY => (hx x hxY).ne rfl
    refine h.balancedSkewPartition_of_complete_subset hG hJ (A := L ∪ M) (fun x hxK hxY =>
      (hXeq.subset hxY).elim (fun h => absurd hxK h.2) And.right)
      (hXeq ▸ ⟨hLM ▸ isCompl_compl.symm, not_connectedSet_of_anticomplete_split rfl hL hM hdisj
        hanti, not_anticonnectedSet_union_of_complete hXY hX hYne⟩)

end IsDominatedRung

end PaperLib.PerfectGraph
