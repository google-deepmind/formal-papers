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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Generalized.EndSetChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.BalancedOfVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.BalancedTransfer
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.FourSets
import Mathlib.Tactic.TypeStar

/-!
# Attachments inside one end set give a balanced skew partition

Let `(S, N)` be a `J`-strip system in a Berge graph, where `J` is 3-connected, and let `F` be a
component outside the strip system whose attachments all lie in one set `N v`. This file shows that
the graph admits a balanced skew partition. The set `N v` is a cutset. Let `u` be a neighbour of `v`
in `J`, and let `Y` be the part of `N v` in the strip `S v u`. This part is complete to the rest of
`N v`. The vertices of `S v u` outside `N v` and one vertex of `N u` in another strip form a
connected set `K`, and every vertex of `Y` has a neighbour in `K`. Some vertex of `N v` in another
strip is complete to `Y` and has no neighbour in `K`, so the pair `(K, Y)` is balanced. Since `F`
has no neighbour in `K`, the pair `(F, Y)` is balanced too.

## Main results

* `balancedSkewPartition_of_attachments_subset_N`: the balanced skew partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 8.6)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V}

/-- Let `n` be a vertex of `N u` in the strip `S u w`, where `w ≠ v`. A rung of `vu` followed by `n`
is a path. So a vertex of the strip `S v u` outside `N v` reaches `n` through such vertices, and a
vertex of the strip in `N v` has a neighbour among these vertices and `n`. -/
private theorem reachableIn_and_exists_adj (h : IsJStripSystem G J S N) {u v w : U}
    (hvu : J.Adj v u) (huw : J.Adj u w) (hwv : w ≠ v) {n x : V} (hn : n ∈ stripSystemNuv S N u w)
    (hx : x ∈ S v u) :
    (x ∉ N v → ReachableIn G (insert n (S v u \ N v)) x n) ∧
      (x ∈ N v → ∃ z ∈ insert n (S v u \ N v), G.Adj x z) := by
  obtain ⟨R, hR, hxR⟩ := h.exists_rung v u hvu x hx
  obtain ⟨-, hsub, s, t, hp, hs, ht⟩ := hR
  have hsym := h.symm v u hvu
  have hnS : n ∉ S v u := fun hnS =>
    hwv (h.eq_of_mem_stripSystemNuv huw hvu.symm hn ⟨hn.1, hsym ▸ hnS⟩)
  have htR := hp.ends_mem.2
  have hP : IsPathFrom G (R ++ [n]) s n := hp.concat
    (h.stripSystemNuv_complete huw hvu.symm hwv hn ⟨(ht t htR).mpr rfl, hsym ▸ hsub t htR⟩)
    (fun hnR => hnS (hsub n hnR)) fun z hz hzt hadj =>
      hzt ((ht z hz).mp (h.mem_N_of_adj huw hvu.symm hwv hn.2 (hsym ▸ hsub z hz) hadj).2)
  have hlen : 2 ≤ (R ++ [n]).length := by
    have := hp.isPathList.length_pos
    simp only [List.length_append, List.length_singleton]
    omega
  have htail := (hP.tail hlen).isPathList
  have hK : {z | z ∈ (R ++ [n]).tail} ⊆ insert n (S v u \ N v) := by
    intro z hz
    obtain ⟨hz, hzs⟩ := hP.mem_tail_iff.mp hz
    rcases List.mem_append.mp hz with hz | hz
    · exact Or.inr ⟨hsub z hz, fun hzN => hzs ((hs z hz).mp hzN)⟩
    · exact Or.inl (List.mem_singleton.mp hz)
  refine ⟨fun hxN => ?_, fun hxN => ?_⟩
  · refine htail.connectedSet_setOf_mem.reachableIn hK
      (hP.mem_tail_iff.mpr ⟨List.mem_append_left _ hxR, ?_⟩)
      (hP.mem_tail_iff.mpr ⟨by simp, ?_⟩)
    · rintro rfl
      exact hxN ((hs x hxR).mpr rfl)
    · rintro rfl
      exact hnS (hsub n hp.ends_mem.1)
  · obtain rfl := (hs x hxR).mp hxN
    refine ⟨_, hK (hP.tail hlen).ends_mem.1, ?_⟩
    simpa only [getElem_zero_of_head? hP.head?_eq (by omega)] using
      hP.isPathList.adj_succ (i := 0) hlen

/-- Let `G` be Berge with a `J`-strip system `(S, N)`, where `J` is 3-connected. If the attachments
of a nonempty component outside the strip system all lie in one set `N v`, then `G` admits a
balanced skew partition. -/
theorem balancedSkewPartition_of_attachments_subset_N [Finite U] [Finite V] (hG : IsBerge G)
    (hJ : J.IsVertexConnected 3) (h : IsJStripSystem G J S N) {F : Set V}
    (hF : IsComponent G (stripSystemVertices J S)ᶜ F) (hFne : F.Nonempty) {v : U}
    (hFv : attachments G F (stripSystemVertices J S) ⊆ N v) : AdmitsBalancedSkewPartition G := by
  -- choose a vertex `n` of `N u` and a vertex `n'` of `N v` in the strips of two disjoint edges
  obtain ⟨u, hvu⟩ := hJ.exists_adj v
  obtain ⟨u', hvu', huu', -⟩ := hJ.exists_adj_ne_ne v u u
  obtain ⟨w, huw, hwv, hwu'⟩ := hJ.exists_adj_ne_ne u v u'
  obtain ⟨n, hn⟩ := h.stripSystemNuv_nonempty huw
  obtain ⟨n', hn'⟩ := h.stripSystemNuv_nonempty hvu'
  have hnn' : ¬ G.Adj n n' := h.not_adj_of_disjoint_edges huw hvu'
    (by simp [huw.ne, hvu.ne', huu'.symm, hwv, hwu', hvu'.ne]) hn.2 hn'.2
  -- the vertices of `S v u` outside `N v` form a connected set together with `n`
  set K : Set V := insert n (S v u \ N v) with hK
  have hnN : n ∉ N v := h.notMem_N_of_mem_strip huw hvu.ne hwv.symm hn.2
  have hKN : ∀ x ∈ K, x ∉ N v := by
    rintro x (rfl | hx)
    exacts [hnN, hx.2]
  have hKV : K ⊆ stripSystemVertices J S := Set.insert_subset (strip_subset_vertices huw hn.2)
    (Set.sdiff_subset.trans (strip_subset_vertices hvu))
  have hreach := fun x (hx : x ∈ S v u) => reachableIn_and_exists_adj h hvu huw hwv hn hx
  have hKconn : ConnectedSet G K := connectedSet_of_reachableIn (b := n) fun x hx =>
    hx.elim (fun hxn => hxn ▸ ReachableIn.refl hx) fun hx => (hreach x hx.1).1 hx.2
  -- so its vertices in `N v` form a balanced pair with `F`
  have hbal : IsBalanced G K (stripSystemNuv S N v u) := by
    refine balanced_of_complete_anticomplete_vertex G hG _ _ n'
      (fun y hy => h.stripSystemNuv_complete hvu' hvu huu' hn' hy) ?_
    rintro x (rfl | hx) hadj
    exacts [hnn' hadj.symm, hx.2 (h.mem_N_of_adj hvu' hvu huu' hn'.2 hx.1 hadj).2]
  have hFV : ∀ {x}, x ∈ F → x ∉ stripSystemVertices J S := fun hx => hF.subset hx
  have hbalF : IsBalanced G F (stripSystemNuv S N v u) :=
    (balanced_transfer G hG _ _ hbal F fun f hf hf' => hf'.elim (fun hfK => hFV hf (hKV hfK))
      fun hfN => hFV hf (h.N_subset_vertices v hfN.1)).1 hKconn (fun y hy => (hreach y hy.2).2 hy.1)
      fun x hx f hf hadj => hKN x hx (hFv ⟨hKV hx, f, hf, hadj⟩)
  have hunion : N v \ S v u ∪ stripSystemNuv S N v u = N v := Set.sdiff_union_inter _ _
  have hNF : ∀ {A}, A ⊆ N v → Disjoint A F := fun hA => Set.disjoint_left.mpr fun x hx hxF =>
    hFV hxF (h.N_subset_vertices v (hA hx))
  obtain ⟨z, hzV, hzN⟩ := exists_mem_not_mem_N hJ h v
  refine balancedSkewPartition_of_cutset hG (X := N v \ S v u) (Y := stripSystemNuv S N v u)
    (nonempty_N_diff_strip hJ h hvu)
    (h.stripSystemNuv_nonempty hvu) hFne (hNF Set.sdiff_subset) (hNF Set.inter_subset_left)
    ⟨z, ?_⟩ (fun x hx y hy => ?_) ?_ (Or.inr (Or.inr hbalF)) <;> try rw [hunion]
  · exact fun hz => hz.elim hzN fun hzF => hFV hzF hzV
  · obtain ⟨w', hvw', hxw'⟩ := h.mem_Nuv_of_mem_N hx.1
    exact h.stripSystemNuv_complete hvw' hvu (fun he => hx.2 (he ▸ hxw'.2)) hxw' hy
  · intro f hf x hadj
    by_cases hxV : x ∈ stripSystemVertices J S
    exacts [Or.inl (hFv ⟨hxV, f, hf, hadj.symm⟩), Or.inr (hF.mem_of_adj hf hxV hadj)]

end PaperLib.PerfectGraph
