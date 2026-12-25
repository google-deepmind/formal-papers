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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.NoEvenTrackOutcomes
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchComplementConnected
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Branches
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.EdgesAtTwoVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.EndColours
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.PairComplementConnected
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackThroughEdgeParts
import Mathlib.Tactic.TypeStar

/-!
# Edge sets met by one branch

Let `X` be a set of edges of a cyclically 3-connected bipartite graph `H` such that no even track of
length at least four has its two end edges in `X` and no other edge in `X`. Suppose that `X` has two
disjoint edges and that a branch `q` from `b₁` to `b₂` meets every edge of `X`. This file shows that
`X` lies in `q`, or outside `q` it is the set of all edges at one end of `q`, or `q` is odd and
outside `q` the set `X` is the set of all edges at both ends of `q`.

Every edge of `X` outside `q` contains `b₁` or `b₂`. The main step is `false_of_reachableIn`. Let
`ww'` be the first edge of `X` on `q`, seen from `b₁`, and let `b₂a` be an edge of `X` outside `q`.
If there are tracks without edges of `X` that go from `w` along `q` to `b₁` and then outside `q` to
`a`, or outside `q` and `a` to `b₂`, then the colours of `w`, `a` and `b₂` are pairwise different.
But there are only two colours. This excludes all cases except the three above, and the case that
edges of `X` leave `q` at both ends and the ends have different colours. In that case, the argument
on edges at two vertices applies with `q` in place of the two vertices.

## Main results

* `edgesInBranch_or_of_branch_meets`: the three outcomes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} {H : SimpleGraph W} {X : Set (Sym2 W)}

/-- Let `Q` be a connected set that contains `b` and both ends of some edge of `X`. Then some edge
`ww'` of `X` inside `Q` is such that `b` reaches `w` by edges outside `X` inside a subset of `Q`
that does not contain `w'`. Here `w` is the first end of such an edge on a walk from `b`. -/
private theorem exists_first_edge (hXE : X ⊆ H.edgeSet) {Q : Set W} (hQ : ConnectedSet H Q)
    {b x y : W} (hb : b ∈ Q) (hx : x ∈ Q) (hy : y ∈ Q) (hxy : s(x, y) ∈ X) :
    ∃ w w' : W, s(w, w') ∈ X ∧ w' ∈ Q ∧ ∃ S ⊆ Q, w' ∉ S ∧
      ReachableIn (H.deleteEdges X) S b w := by
  obtain ⟨w, ⟨hwQ, w', hw', hww'⟩, h⟩ := (hQ.reachableIn subset_rfl hb hx).exists_first_mem
    (D := {x | ∃ y ∈ Q, s(x, y) ∈ X}) ⟨y, hy, hxy⟩
  have hsub : insert w (Q \ {x | ∃ y ∈ Q, s(x, y) ∈ X}) ⊆ Q :=
    Set.insert_subset hwQ Set.sdiff_subset
  refine ⟨w, w', hww', hw', _, hsub, ?_, h.deleteEdges fun u hu v hv huv => ?_⟩
  · rintro (h | h)
    · exact (H.mem_edgeSet.mp (hXE hww')).ne h.symm
    · exact h.2 ⟨w, hwQ, Sym2.eq_swap ▸ hww'⟩
  · obtain rfl : u = w := hu.resolve_right fun h => h.2 ⟨v, hsub hv, huv⟩
    obtain rfl : v = u := hv.resolve_right fun h => h.2 ⟨u, hwQ, Sym2.eq_swap ▸ huv⟩
    exact (H.mem_edgeSet.mp (hXE huv)).ne rfl

/-- The hypotheses that the cases below have in common. There is no even track between edges of `X`,
and `q` is a branch from `b₁` to `b₂` that meets every edge of `X`. -/
private structure Setup (H : SimpleGraph W) (X : Set (Sym2 W)) (q : List W) (b₁ b₂ : W) : Prop where
  noTrack : NoEvenTrackBetweenEdges H X
  subset : X ⊆ H.edgeSet
  connected : CyclicallyThreeConnected H
  branch : IsBranch H q
  track : IsTrackFrom H q b₁ b₂
  notMem : ∀ x ∉ q, ∀ y ∉ q, s(x, y) ∉ X

namespace Setup

variable {q : List W} {b₁ b₂ : W}

private theorem reverse (h : Setup H X q b₁ b₂) : Setup H X q.reverse b₂ b₁ where
  noTrack := h.noTrack
  subset := h.subset
  connected := h.connected
  branch := h.branch.reverse
  track := h.track.reverse
  notMem x hx y hy := h.notMem x (fun h => hx (List.mem_reverse.mpr h)) y
    fun h => hy (List.mem_reverse.mpr h)

private theorem mem₁ (h : Setup H X q b₁ b₂) : b₁ ∈ q := List.mem_of_head? h.track.head?_eq

private theorem mem₂ (h : Setup H X q b₁ b₂) : b₂ ∈ q := List.mem_of_getLast? h.track.getLast?_eq

private theorem ne (h : Setup H X q b₁ b₂) : b₁ ≠ b₂ :=
  h.track.two_le_length_iff.mp (h.connected.two_le_length_of_isBranch h.branch)

/-- An edge that leaves the branch leaves it at one of its ends. -/
private theorem eq_or_eq (h : Setup H X q b₁ b₂) : ∀ d ∈ {x | x ∈ q}, ∀ v ∉ {x | x ∈ q},
    H.Adj d v → d = b₁ ∨ d = b₂ := fun _ hd _ hv hdv =>
  h.track.eq_or_eq_of_notMem_interior hd (h.branch.notMem_interior hdv
    (fun he => hv (mem_of_mem_trackEdges he).2) (Sym2.mem_mk_left _ _))

/-- An edge of `X` that is not on the branch leaves it at `b₁` or `b₂`. -/
private theorem exists_of_notMem (h : Setup H X q b₁ b₂) {e : Sym2 W} (he : e ∈ X)
    (heq : e ∉ trackEdges q) : ∃ v ∉ q, e = s(b₁, v) ∨ e = s(b₂, v) := by
  induction e with | _ x y =>
  have hxy : H.Adj x y := h.subset he
  by_cases hx : x ∈ q
  · have hy : y ∉ q := fun hy => heq (h.connected.mem_trackEdges_of_adj h.branch hx hy hxy)
    exact ⟨y, hy, (h.eq_or_eq x hx y hy hxy).imp (by rintro rfl; rfl) (by rintro rfl; rfl)⟩
  · have hy : y ∈ q := by_contra fun hy => h.notMem x hx y hy he
    exact ⟨x, hx, (h.eq_or_eq y hy x hx hxy.symm).imp (by rintro rfl; exact Sym2.eq_swap)
      (by rintro rfl; exact Sym2.eq_swap)⟩

/-- Let `b₂a` be an edge of `X` that leaves the branch, and suppose that some edge of `X` on the
branch does not contain `b₂`. Then there are no neighbours `y ≠ a` of `b₁` and `z ≠ a` of `b₂` such
that `b₁y` and `b₂z` are not in `X` and `y` reaches `z` without passing through the branch or
`a`. -/
private theorem false_of_reachableIn (h : Setup H X q b₁ b₂) (col : H.Coloring Bool) {a : W}
    (ha : a ∉ q) (hab : s(b₂, a) ∈ X) {e : Sym2 W} (he : e ∈ X) (heq : ∀ x ∈ e, x ∈ q ∧ x ≠ b₂)
    {y z : W} (hy : H.Adj b₁ y) (hyX : s(b₁, y) ∉ X) (hz : H.Adj b₂ z) (hzX : s(b₂, z) ∉ X)
    (hyz : ReachableIn H ({x | x ∈ q}ᶜ \ {a}) y z) : False := by
  -- `Q` is the set of vertices of the branch without `b₂`
  obtain ⟨Q, hQ, hQq⟩ : ∃ Q, ConnectedSet H Q ∧ Q = {x | x ∈ q ∧ x ≠ b₂} := by
    obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.mp h.track.getLast?_eq
    refine ⟨_, connectedSet_setOf_mem_of_isChain
      (List.isChain_append.mp h.track.isTrackList.isChain).1, ?_⟩
    ext x
    have := h.track.nodup
    grind [List.nodup_append]
  subst hQq
  induction e with | _ x y' =>
  obtain ⟨w, w', hww', hw', S, hSQ, hw'S, hw⟩ := exists_first_edge h.subset hQ
    (b := b₁) ⟨h.mem₁, h.ne⟩ (heq x (by simp)) (heq y' (by simp)) he
  have hwQ := hSQ hw.mem_right
  have hKX := h.notMem
  have hb₂ := h.mem₂
  have hq2 := h.track.two_le_length_iff.mpr h.ne
  have hy' : (H.deleteEdges X).Adj b₁ y := SimpleGraph.deleteEdges_adj.mpr ⟨hy, hyX⟩
  have hz' : (H.deleteEdges X).Adj b₂ z := SimpleGraph.deleteEdges_adj.mpr ⟨hz, hzX⟩
  refine false_of_ne (h.noTrack.color_ne h.subset col hww' hab hwQ.2 (fun h => ha (h ▸ hw'.1))
      (S := insert b₂ (S ∪ {x | x ∈ q}ᶜ \ {a})) ?_ ?_ ?_)
    (h.noTrack.color_ne h.subset col hww' (v := a) (v' := b₂) (Sym2.eq_swap ▸ hab)
      (fun h => ha (h ▸ hwQ.1)) hw'.2
      (S := S ∪ {x | x ∈ q}ᶜ) ?_ ?_ ?_) (col.valid (h.subset hab))
  · have hS : S ⊆ insert b₂ (S ∪ {x | x ∈ q}ᶜ \ {a}) := fun x hx => Or.inr (Or.inl hx)
    have hK : {x | x ∈ q}ᶜ \ {a} ⊆ insert b₂ (S ∪ {x | x ∈ q}ᶜ \ {a}) :=
      fun x hx => Or.inr (Or.inr hx)
    have hyz' := (hyz.deleteEdges fun u hu v hv => hKX u hu.1 v hv.1).mono le_rfl hK
    exact ((hw.symm.mono le_rfl hS).trans (.of_adj (hS hw.mem_left) hyz'.mem_left hy')).trans
      (hyz'.trans (.of_adj hyz'.mem_right (Set.mem_insert _ _) hz'.symm))
  · rintro (h | h | h)
    exacts [hw'.2 h, hw'S h, h.1 hw'.1]
  · rintro (h | h | h)
    exacts [ha (h ▸ hb₂), ha (hSQ h).1, h.2 rfl]
  · have hS : S ⊆ S ∪ {x | x ∈ q}ᶜ := Set.subset_union_left
    have hya := ((h.connected.connectedSet_compl_of_isBranch h.branch).reachableIn subset_rfl
      hyz.mem_left.1 ha).deleteEdges hKX
    exact ((hw.symm.mono le_rfl hS).trans (.of_adj (hS hw.mem_left) (Or.inr hyz.mem_left.1)
      hy')).trans (hya.mono le_rfl Set.subset_union_right)
  · rintro (h | h)
    exacts [hw'S h, h hw'.1]
  · rintro (h | h)
    exacts [(hSQ h).2 rfl, h hb₂]

variable [Finite W]

/-- Suppose edges of `X` leave the branch at `b₂` but not at `b₁`, and some edge of `X` on the
branch does not contain `b₂`. Then outside the branch, `X` is the set of edges at `b₂`. -/
private theorem sdiff_eq (h : Setup H X q b₁ b₂) (col : H.Coloring Bool)
    (hb₁ : ∀ v ∉ q, s(b₁, v) ∉ X) {a : W} (ha : a ∉ q) (hab : s(b₂, a) ∈ X) {e : Sym2 W}
    (he : e ∈ X) (heb : b₂ ∉ e) : X \ trackEdges q = H.incidenceSet b₂ \ trackEdges q := by
  have heq : e ∈ trackEdges q := by
    by_contra heq
    obtain ⟨v, hv, rfl | rfl⟩ := h.exists_of_notMem he heq
    exacts [hb₁ v hv he, heb (Sym2.mem_mk_left _ _)]
  refine Set.Subset.antisymm (fun f hf => ?_) (fun f hf => ⟨by_contra fun hfX => ?_, hf.2⟩)
  · obtain ⟨v, hv, rfl | rfl⟩ := h.exists_of_notMem hf.1 hf.2
    exacts [absurd hf.1 (hb₁ v hv), ⟨⟨h.subset hf.1, Sym2.mem_mk_left _ _⟩, hf.2⟩]
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hf.1.2
  have hz : z ∉ q := fun hz =>
    hf.2 (h.connected.mem_trackEdges_of_adj h.branch h.mem₂ hz hf.1.1)
  have hza : z ≠ a := fun h => hfX (h ▸ hab)
  obtain ⟨y, hy, hzy⟩ := exists_adj_of_connectedSet_compl
    (fun d hd v hv hdv => (h.eq_or_eq d hd v hv hdv).symm) h.mem₂ h.mem₁ h.ne.symm
    (h.connected.connectedSet_compl_pair_of_adj (h.subset hab)) ha hz hza
  exact h.false_of_reachableIn col ha hab he
    (fun x hx => ⟨ends_mem_of_mem_trackEdges heq hx, fun h => heb (h ▸ hx)⟩) hy
    (hb₁ y hzy.mem_right.1) hf.1.1 hfX hzy.symm

/-- It is impossible that the edges of `X` leaving the branch are exactly `b₁a` and `b₂a`, and some
edge of `X` on the branch does not contain `b₂`. -/
private theorem false_of_common (h : Setup H X q b₁ b₂) (col : H.Coloring Bool) {a : W}
    (ha : a ∉ q) (hab₁ : s(b₁, a) ∈ X) (hab₂ : s(b₂, a) ∈ X)
    (huniq : ∀ v ∉ q, s(b₁, v) ∈ X ∨ s(b₂, v) ∈ X → v = a) {e : Sym2 W} (he : e ∈ X)
    (heq : e ∈ trackEdges q) (heb : b₂ ∉ e) : False := by
  obtain ⟨y, hyq, hya, hy⟩ := h.connected.exists_adj_notMem_of_isBranch h.branch h.track a
  obtain ⟨z, hz, hyz⟩ := exists_adj_of_connectedSet_compl h.eq_or_eq h.mem₁ h.mem₂ h.ne
    (h.connected.connectedSet_compl_pair_of_adj (h.subset hab₁)) ha hyq hya
  exact h.false_of_reachableIn col ha hab₂ he
    (fun x hx => ⟨ends_mem_of_mem_trackEdges heq hx, fun h => heb (h ▸ hx)⟩) hy
    (fun h => hya (huniq y hyq (Or.inl h))) hz
    (fun h => hyz.mem_right.2 (huniq z hyz.mem_right.1 (Or.inr h))) hyz

end Setup

/-- Let `H` be bipartite and cyclically 3-connected, and suppose there is no even track between
edges of `X`. If `X` has two disjoint edges and some branch of `H` meets every edge of `X`, then
every edge of `X` is in a branch, or outside a branch `X` is the set of edges at one end, or outside
an odd branch `X` is the set of edges at both ends. -/
theorem edgesInBranch_or_of_branch_meets [Finite W] (hbip : H.IsBipartite)
    (hc3 : CyclicallyThreeConnected H) (hXE : X ⊆ H.edgeSet) (hX : NoEvenTrackBetweenEdges H X)
    {e f : Sym2 W} (he : e ∈ X) (hf : f ∈ X) (hef : DisjointEdges e f) {q : List W}
    (hq : IsBranch H q) (hmeet : ∀ e ∈ X, ∃ v ∈ q, v ∈ e) :
    EdgesInBranch H X ∨ EdgesAtBranchEnd H X ∨ EdgesAtOddBranchEnds H X := by
  obtain ⟨col⟩ := exists_boolColoring_of_isBipartite hbip
  obtain ⟨v, hv, -⟩ := hmeet e he
  obtain ⟨b₁, b₂, h⟩ : ∃ b₁ b₂, Setup H X q b₁ b₂ :=
    ⟨_, _, hX, hXE, hc3, hq, hq.isTrackList.isTrackFrom (List.length_pos_of_mem hv),
      fun x hx y hy hxy => (hmeet _ hxy).elim fun v hv => (Sym2.mem_iff.mp hv.2).elim
        (fun h => hx (h ▸ hv.1)) fun h => hy (h ▸ hv.1)⟩
  -- some edge of `X` does not contain a given vertex
  have havoid : ∀ v, ∃ e ∈ X, v ∉ e := fun v => by
    by_cases hve : v ∈ e
    exacts [⟨f, hf, fun hvf => hef v ⟨hve, hvf⟩⟩, ⟨e, he, hve⟩]
  -- the cases differ in whether `X` has an edge that leaves the branch at `b₁`, and one at `b₂`
  by_cases h₁ : ∃ a ∉ q, s(b₁, a) ∈ X <;> by_cases h₂ : ∃ a ∉ q, s(b₂, a) ∈ X
  · obtain ⟨a₁, ha₁, hab₁⟩ := h₁
    obtain ⟨a₂, ha₂, hab₂⟩ := h₂
    have hconn := hc3.connectedSet_compl_of_isBranch hq
    by_cases hcol : col b₁ = col b₂
    · -- all edges of `X` leaving the branch have the same end outside the branch
      have hsame : ∀ v ∉ q, ∀ w ∉ q, s(b₁, v) ∈ X → s(b₂, w) ∈ X → v = w := by
        intro v hv w hw hvX hwX
        by_contra hvw
        exact false_of_ne (hX.color_ne hXE col (Sym2.eq_swap ▸ hvX) (Sym2.eq_swap ▸ hwX) hvw h.ne
          ((hconn.reachableIn subset_rfl hv hw).deleteEdges h.notMem) (fun h' => h' h.mem₁)
          fun h' => h' h.mem₂) (col.valid (hXE hvX)).symm (hcol ▸ (col.valid (hXE hwX)).symm)
      obtain rfl := hsame a₁ ha₁ a₂ ha₂ hab₁ hab₂
      have huniq : ∀ v ∉ q, s(b₁, v) ∈ X ∨ s(b₂, v) ∈ X → v = a₁ := fun v hv h =>
        h.elim (fun h => hsame v hv _ ha₁ h hab₂) fun h => (hsame _ ha₁ v hv hab₁ h).symm
      obtain ⟨g, hg, hga⟩ := havoid a₁
      have hgq : g ∈ trackEdges q := by
        by_contra hgq
        obtain ⟨v, hv, rfl | rfl⟩ := h.exists_of_notMem hg hgq
        exacts [hga (huniq v hv (Or.inl hg) ▸ Sym2.mem_mk_right _ _),
          hga (huniq v hv (Or.inr hg) ▸ Sym2.mem_mk_right _ _)]
      by_cases hgb : b₂ ∈ g
      · refine (h.reverse.false_of_common col (by simpa using ha₁) hab₂ hab₁
          (fun v hv h => huniq v (by simpa using hv) h.symm) hg (by rwa [trackEdges_reverse])
          fun hgb' => ?_).elim
        rw [(Sym2.mem_and_mem_iff h.ne).mp ⟨hgb', hgb⟩] at hg
        exact col.valid (hXE hg) hcol
      · exact (h.false_of_common col ha₁ hab₁ hab₂ huniq hg hgq hgb).elim
    · -- the ends have different colours, so the branch is odd, and `X` consists of the edges at
      -- both ends
      refine Or.inr (Or.inr ⟨q, b₁, b₂, hq, h.track, Nat.not_even_iff_odd.mp fun h' =>
        hcol ((h.track.even_pathLength_iff col).mp h'), ?_⟩)
      have hmem := fun {y} (hy : y ∉ q) => hX.mem_of_color_ne hc3 hXE col (D := {x | x ∈ q})
        h.eq_or_eq hconn h.notMem hcol ha₁ hab₁ ha₂ hab₂ hy
      refine Set.Subset.antisymm (fun g hg => ?_) fun g hg => ⟨?_, hg.2⟩
      · obtain ⟨v, hv, rfl | rfl⟩ := h.exists_of_notMem hg.1 hg.2
        exacts [⟨Or.inl ⟨hXE hg.1, Sym2.mem_mk_left _ _⟩, hg.2⟩,
          ⟨Or.inr ⟨hXE hg.1, Sym2.mem_mk_left _ _⟩, hg.2⟩]
      · obtain ⟨⟨hgH, hgb⟩ | ⟨hgH, hgb⟩, hgq⟩ := hg <;>
          obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hgb
        · exact (hmem fun hy => hgq (hc3.mem_trackEdges_of_adj hq h.mem₁ hy hgH)).1 hgH
        · exact (hmem fun hy => hgq (hc3.mem_trackEdges_of_adj hq h.mem₂ hy hgH)).2 hgH
  · -- only `b₁` has such an edge
    obtain ⟨a, ha, hab⟩ := h₁
    obtain ⟨g, hg, hgb⟩ := havoid b₁
    have := h.reverse.sdiff_eq col (fun v hv h => h₂ ⟨v, by simpa using hv, h⟩) (by simpa using ha)
      hab hg hgb
    exact Or.inr (Or.inl ⟨q, b₁, b₂, hq, h.track, by simpa only [trackEdges_reverse] using this⟩)
  · -- only `b₂` has such an edge
    obtain ⟨a, ha, hab⟩ := h₂
    obtain ⟨g, hg, hgb⟩ := havoid b₂
    refine Or.inr (Or.inl ⟨q.reverse, b₂, b₁, hq.reverse, h.track.reverse, ?_⟩)
    rw [trackEdges_reverse]
    exact h.sdiff_eq col (fun v hv h => h₁ ⟨v, hv, h⟩) ha hab hg hgb
  · -- no edge of `X` leaves the branch
    refine Or.inl ⟨q, hq, fun g hg => by_contra fun hgq => ?_⟩
    obtain ⟨v, hv, rfl | rfl⟩ := h.exists_of_notMem hg hgq
    exacts [h₁ ⟨v, hv, hg⟩, h₂ ⟨v, hv, hg⟩]

end PaperLib.PerfectGraph
