/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Berge
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.AttachedPath.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAppend
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.VertexOntoTriangle
import Mathlib.Tactic.TypeStar

/-!
# Paths attached to two paths of a prism

Let `f` be a path from `s` to `t` outside a prism of a Berge graph. Suppose every edge between them
joins `s` to the path `R i` or `t` to another path `R j`, and some neighbour of `s` on `R i` is not
adjacent to some neighbour of `t` on `R j`. If neither `s` nor `t` is major, then each of them has
exactly two neighbours in the prism, and these are adjacent.

If `s` had only one neighbour `d` on `R i`, then `d` could be linked onto one of the two triangles.
If `s` had two neighbours that are not adjacent, then `s` could be linked onto both triangles, and
`s` would be major.

## Main results

* `joinsTwoEdges_of_two_rungs`: the neighbours of `s` and of `t` are two adjacent vertices each

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {a b : Fin 3 → V} {R : Fin 3 → List V} {f : List V}
  {s t : V} {i j : Fin 3}

/-- The path `f` from `s` to `t` lies outside the prism with paths `R 0, R 1, R 2`. Every edge
between them joins `s` to the path `R i` or `t` to another path `R j`. -/
private structure AttachedToTwoRungs (G : SimpleGraph V) (a b : Fin 3 → V) (R : Fin 3 → List V)
    (f : List V) (s t : V) (i j : Fin 3) : Prop extends IsPathOutsidePrism G a b R f s t where
  /-- The two paths of the prism are different. -/
  ne : i ≠ j
  /-- Every edge joins `s` to `R i` or `t` to `R j`. -/
  edge {z : V} (hz : z ∈ f) {l : Fin 3} {y : V} (hy : y ∈ R l) (hzy : G.Adj z y) :
    (z = s ∧ l = i) ∨ (z = t ∧ l = j)

namespace AttachedToTwoRungs

/-- The conditions do not change when the two triangles are exchanged. -/
private theorem swap (h : AttachedToTwoRungs G a b R f s t i j) :
    AttachedToTwoRungs G b a (fun l => (R l).reverse) f s t i j where
  toIsPathOutsidePrism := h.toIsPathOutsidePrism.swap
  ne := h.ne
  edge hz _ _ hy := h.edge hz (List.mem_reverse.mp hy)

/-- The conditions do not change when the path is reversed and `i` and `j` are exchanged. -/
private theorem reverse (h : AttachedToTwoRungs G a b R f s t i j) :
    AttachedToTwoRungs G a b R f.reverse t s j i where
  toIsPathOutsidePrism := h.toIsPathOutsidePrism.reverse
  ne := h.ne.symm
  edge hz _ _ hy hzy := (h.edge (List.mem_reverse.mp hz) hy hzy).symm

/-- Cut the path `R i` into parts `L, N, M`, where `L` and `N` are not empty. Let `D` be a set of
vertices of `f` without edges to `L` and `M` such that `D` together with the vertices of `R j` other
than `b j` is connected. If `x` has a neighbour in this connected set, a neighbour in `L`, and a
neighbour in `M` or on the third path, then `x` is adjacent to at least two vertices of the triangle
`a`. -/
private theorem nontrivial_of_append (hG : IsBerge G) (h : AttachedToTwoRungs G a b R f s t i j)
    {m : Fin 3} (hmi : m ≠ i) (hmj : m ≠ j) {L N M : List V} (hR : R i = L ++ N ++ M) (hN : N ≠ [])
    {D : Set V} (hD : ∀ z ∈ D, z ∈ f ∧ ∀ y ∈ L ++ M, ¬ G.Adj z y)
    (hconn : ConnectedSet G (({z | z ∈ R j} \ {b j}) ∪ D)) {x : V} (hxL : ∃ y ∈ L, G.Adj x y)
    (hxD : ∃ y ∈ ({z | z ∈ R j} \ {b j}) ∪ D, G.Adj x y)
    (hxM : ∃ y, (y ∈ M ∨ y ∈ R m) ∧ G.Adj x y) : {l | G.Adj x (a l)}.Nontrivial := by
  have hL : L ≠ [] := hxL.elim fun _ hy => List.ne_nil_of_mem hy.1
  have hp := h.prism.isPathFrom i
  have hpath : IsPathList G (L ++ N ++ M) := hR ▸ hp.isPathList
  have hLi : ∀ z ∈ L, z ∈ R i := fun z hz => by simp [hR, hz]
  have hMi : ∀ z ∈ M, z ∈ R i := fun z hz => by simp [hR, hz]
  have haL : a i ∈ L := by
    have := hp.head?_eq
    rw [hR, List.append_assoc, List.head?_append_of_ne_nil _ hL] at this
    exact List.mem_of_mem_head? this
  have hbNM : b i ∈ N ++ M := by
    have := hp.getLast?_eq
    rw [hR, List.append_assoc, List.getLast?_append_of_ne_nil _ (by simp [hN])] at this
    exact List.mem_of_mem_getLast? this
  have hnd := List.nodup_append.mp (List.append_assoc L N M ▸ hpath.nodup)
  have hbL : b i ∉ L := fun hb => hnd.2.2 _ hb _ hbNM rfl
  have haM : a i ∉ M := fun ha => hnd.2.2 _ haL _ (List.mem_append_right N ha) rfl
  -- the last part of `R i` together with the third path of the prism is connected
  have hS₃ : ConnectedSet G ({z | z ∈ R m} ∪ {z | z ∈ M}) := by
    refine ConnectedSet.union_of_adj
      (h.prism.isPathFrom m).isPathList.connectedSet_setOf_mem ?_ fun ⟨z, hz⟩ => ?_
    · rcases eq_or_ne M [] with rfl | hM
      · exact fun x => absurd x.property (by simp)
      · exact IsPathList.connectedSet_setOf_mem (hpath.of_infix ⟨L ++ N, [], by simp⟩ hM)
    · refine ⟨b m, h.prism.b_mem m, b i, ?_, h.prism.adj_b hmi⟩
      have := hp.getLast?_eq
      rw [hR, List.getLast?_append_of_ne_nil _ (List.ne_nil_of_mem hz)] at this
      exact List.mem_of_mem_getLast? this
  have key := adj_two_of_connectedSets hG (v := x) (S₁ := {z | z ∈ L}) (a₁ := a i) (a₂ := a j)
    (a₃ := a m) (IsPathList.connectedSet_setOf_mem
      (hpath.of_infix ⟨[], N ++ M, by simp⟩ hL)) hconn hS₃ haL
    (Or.inl ⟨h.prism.a_mem j, h.prism.a_ne_b j j⟩) (Or.inl (h.prism.a_mem m)) (h.prism.adj_a h.ne)
    (h.prism.adj_a hmi.symm) (h.prism.adj_a hmj.symm) ?_ ?_ ?_ ?_ ?_ ?_ hxL hxD
    (by simpa only [Set.mem_union, Set.mem_ofPred_eq, or_comm] using hxM)
  · rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [⟨i, h1, j, h2, h.ne⟩, ⟨i, h1, m, h2, hmi.symm⟩, ⟨j, h1, m, h2, hmj.symm⟩]
  · refine Set.disjoint_left.mpr fun z hz hz' => ?_
    rcases hz' with hz' | hz'
    exacts [h.prism.disjoint h.ne (hLi z hz) hz'.1, h.notMem (hD z hz').1 i (hLi z hz)]
  · refine Set.disjoint_left.mpr fun z hz hz' => ?_
    rcases hz' with hz' | hz'
    exacts [h.prism.disjoint hmi.symm (hLi z hz) hz',
      hnd.2.2 _ hz _ (List.mem_append_right N hz') rfl]
  · refine Set.disjoint_left.mpr fun z hz hz' => ?_
    rcases hz with hz | hz <;> rcases hz' with hz' | hz'
    exacts [h.prism.disjoint hmj.symm hz.1 hz', h.prism.disjoint h.ne (hMi z hz') hz.1,
      h.notMem (hD z hz).1 m hz', h.notMem (hD z hz).1 i (hMi z hz')]
  · rintro y hy z (hz | hz) hyz
    · exact ((h.prism.adj_iff h.ne (hLi y hy) hz.1).mp hyz).resolve_right fun hb => hz.2 hb.2
    · exact absurd hyz.symm ((hD z hz).2 y (List.mem_append_left M hy))
  · rintro y hy z (hz | hz) hyz
    · exact ((h.prism.adj_iff hmi.symm (hLi y hy) hz).mp hyz).resolve_right
        fun hb => hbL (hb.1 ▸ hy)
    · exact absurd hyz (hpath.not_adj_of_append hN hy hz)
  · rintro y (hy | hy) z (hz | hz) hyz
    · exact ((h.prism.adj_iff hmj.symm hy.1 hz).mp hyz).resolve_right fun hb => hy.2 hb.1
    · exact absurd ((h.prism.adj_iff h.ne (hMi z hz) hy.1).mp hyz.symm) (by
        rintro (hb | hb)
        exacts [haM (hb.1 ▸ hz), hy.2 hb.2])
    · rcases h.edge (hD y hy).1 hz hyz with hb | hb
      exacts [absurd hb.2 hmi, absurd hb.2 hmj]
    · exact absurd hyz ((hD y hy).2 z (List.mem_append_right L hz))

/-- If `d ≠ a i` is the only neighbour of `s` on `R i`, then `t` has no neighbour on `R j` other
than `b j`. Otherwise `d` can be linked onto the triangle `a`, but it sees at most one of its
vertices. -/
private theorem eq_b_of_unique (hG : IsBerge G) (h : AttachedToTwoRungs G a b R f s t i j) {d : V}
    (hd : d ∈ R i) (hda : d ≠ a i) (hsd : G.Adj s d) (huniq : ∀ y ∈ R i, G.Adj s y → y = d) {y : V}
    (hy : y ∈ R j) (hty : G.Adj t y) : y = b j := by
  by_contra hyb
  obtain ⟨m, hmi, hmj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by decide)
  obtain ⟨hs, ht⟩ := h.isPathFrom.ends_mem
  have hp := h.prism.isPathFrom i
  obtain ⟨L, M, hR⟩ := List.append_of_mem hd
  have hpath : IsPathList G (L ++ d :: M) := hR ▸ hp.isPathList
  have hL : L ≠ [] := by
    rintro rfl
    have := hp.head?_eq
    rw [hR] at this
    exact hda (Option.some_injective _ this)
  have hdLM : d ∉ L ++ M := (List.nodup_middle.mp hpath.nodup).notMem
  have hnext : ∃ z, (z ∈ M ∨ z ∈ R m) ∧ G.Adj d z := by
    rcases M with _ | ⟨z, M⟩
    · have := hp.getLast?_eq
      rw [hR, List.getLast?_concat] at this
      rw [Option.some_injective _ this]
      exact ⟨b m, Or.inr (h.prism.b_mem m), h.prism.adj_b hmi.symm⟩
    · obtain ⟨y, hy, hzy⟩ := (hpath.of_infix (l := [d] ++ z :: M) ⟨L, [], by simp⟩
        (by simp)).exists_adj_of_append (by simp)
      exact ⟨z, Or.inl (by simp), List.mem_singleton.mp hy ▸ hzy.symm⟩
  have hD : ∀ z ∈ f, ∀ w ∈ L ++ M, ¬ G.Adj z w := by
    intro z hz w hw hzw
    have hwi : w ∈ R i := by
      rw [hR]
      simp only [List.mem_append, List.mem_cons] at hw ⊢
      tauto
    rcases h.edge hz hwi hzw with ⟨rfl, -⟩ | ⟨-, hij⟩
    exacts [hdLM (huniq w hwi hzw ▸ hw), h.ne hij]
  obtain ⟨k, hk, l, hl, hkl⟩ := h.nontrivial_of_append hG hmi hmj (N := [d]) (by simpa using hR)
    (by simp) (D := {z | z ∈ f}) (fun z hz => ⟨hz, hD z hz⟩)
    (ConnectedSet.union (h.prism.isPathFrom j).connectedSet_sdiff_last
      h.isPathFrom.isPathList.connectedSet_setOf_mem
      (Or.inr ⟨y, ⟨hy, hyb⟩, t, ht, hty.symm⟩))
    (hpath.exists_adj_of_append hL) ⟨s, Or.inr hs, hsd.symm⟩ hnext
  have hi : ∀ l, G.Adj d (a l) → l = i := fun l hl => by_contra fun hli =>
    hda (h.prism.eq_a_of_adj (Ne.symm hli) hd hl)
  exact hkl ((hi k hk).trans (hi l hl).symm)

/-- If `x` is a neighbour of `s` on `R i` and `y` is a neighbour of `t` on `R j` that is not
adjacent to `x`, then `s` has another neighbour on `R i`. -/
private theorem exists_adj_ne (hG : IsBerge G) (h : AttachedToTwoRungs G a b R f s t i j) {x y : V}
    (hx : x ∈ R i) (hsx : G.Adj s x) (hy : y ∈ R j) (hty : G.Adj t y) (hxy : ¬ G.Adj x y) :
    ∃ x' ∈ R i, x' ≠ x ∧ G.Adj s x' := by
  by_contra! hno
  wlog hxa : x ≠ a i generalizing a b R
  · refine this h.swap (List.mem_reverse.mpr hx) (List.mem_reverse.mpr hy)
      (fun x' hx' => hno x' (List.mem_reverse.mp hx')) ?_
    rw [not_not.mp hxa]
    exact h.prism.ne i
  have huniq : ∀ x' ∈ R i, G.Adj s x' → x' = x := fun x' hx' hs => by_contra fun hne =>
    hno x' hx' hne hs
  have hyb : ∀ y' ∈ R j, G.Adj t y' → y' = b j := fun y' => h.eq_b_of_unique hG hx hxa hsx huniq
  obtain rfl := hyb y hy hty
  obtain rfl := h.reverse.eq_b_of_unique hG hy (h.prism.ne j).symm hty hyb hx hsx
  exact hxy (h.prism.adj_b h.ne)

/-- If `s` has two neighbours on `R i` that are not adjacent and `t` has a neighbour on `R j` other
than `b j`, then `s` can be linked onto the triangle `a`, so it is adjacent to two of its vertices.
-/
private theorem nontrivial_of_not_adj (hG : IsBerge G) (h : AttachedToTwoRungs G a b R f s t i j)
    {y y' w : V} (hy : y ∈ R i) (hy' : y' ∈ R i) (hne : y ≠ y') (hadj : ¬ G.Adj y y')
    (hsy : G.Adj s y) (hsy' : G.Adj s y') (hw : w ∈ R j) (hwb : w ≠ b j) (htw : G.Adj t w) :
    {l | G.Adj s (a l)}.Nontrivial := by
  obtain ⟨m, hmi, hmj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by decide)
  have hf := h.isPathFrom
  obtain ⟨hs, ht⟩ := hf.ends_mem
  obtain ⟨L, N, M, hR, hN, hLM⟩ :=
    (h.prism.isPathFrom i).isPathList.exists_append_of_not_adj hy hy' hne hadj
  obtain ⟨z, hz, z', hz', hsz, hsz'⟩ : ∃ z ∈ L, ∃ z' ∈ M, G.Adj s z ∧ G.Adj s z' := by
    rcases hLM with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [⟨y, h1, y', h2, hsy, hsy'⟩, ⟨y', h1, y, h2, hsy', hsy⟩]
  refine h.nontrivial_of_append hG hmi hmj hR hN (D := {z | z ∈ f} \ {s})
    (fun z hz => ⟨hz.1, fun w hw hzw => ?_⟩)
    (ConnectedSet.union_of_adj (h.prism.isPathFrom j).connectedSet_sdiff_last
      hf.connectedSet_sdiff_first fun ⟨x, hx, hxs⟩ => ⟨w, ⟨hw, hwb⟩, t, ⟨ht, fun hts => ?_⟩,
        htw.symm⟩) ⟨z, hz, hsz⟩ ?_ ⟨z', Or.inl hz', hsz'⟩
  · rcases h.edge hz.1 (l := i) (y := w) (by
      rw [hR]; simp only [List.mem_append] at hw ⊢; tauto) hzw with ⟨hzs, -⟩ | ⟨-, hij⟩
    exacts [hz.2 hzs, h.ne hij]
  · rw [Set.mem_singleton_iff.mp hts] at hf
    exact hxs (List.mem_singleton.mp (hf.eq_singleton_of_self ▸ hx))
  · by_cases hst : s = t
    · exact ⟨w, Or.inl ⟨hw, hwb⟩, hst ▸ htw⟩
    · obtain ⟨x, hx, hsx⟩ := hf.isPathList.connectedSet_setOf_mem.exists_adj hs ht hst
      exact ⟨x, Or.inr ⟨hx, hsx.ne'⟩, hsx⟩

/-- If `s` is not major, then under the conditions of `exists_adj_ne` the neighbours of `s` on `R i`
are two adjacent vertices. -/
private theorem exists_edge (hG : IsBerge G) (h : AttachedToTwoRungs G a b R f s t i j)
    (hmaj : ¬ MajorForPrism G a b s) {x y : V} (hx : x ∈ R i) (hsx : G.Adj s x) (hy : y ∈ R j)
    (hty : G.Adj t y) (hxy : ¬ G.Adj x y) :
    ∃ u ∈ R i, ∃ u' ∈ R i, G.Adj u u' ∧ ∀ y ∈ R i, G.Adj s y ↔ y = u ∨ y = u' := by
  obtain ⟨x', hx', hne, hsx'⟩ := h.exists_adj_ne hG hx hsx hy hty hxy
  obtain ⟨y', hy', hne', hty'⟩ :=
    h.reverse.exists_adj_ne hG hy hty hx hsx fun hyx => hxy hyx.symm
  -- `t` has a neighbour on `R j` that differs from a given vertex
  have ht : ∀ c, ∃ w ∈ R j, w ≠ c ∧ G.Adj t w := fun c => by
    by_cases hc : y = c
    exacts [⟨y', hy', hc ▸ hne', hty'⟩, ⟨y, hy, hc, hty⟩]
  -- two neighbours of `s` that are not adjacent would make `s` major
  have hadj : ∀ z ∈ R i, ∀ z' ∈ R i, G.Adj s z → G.Adj s z' → z ≠ z' → G.Adj z z' := by
    intro z hz z' hz' hsz hsz' hzz'
    by_contra hno
    obtain ⟨w, hw, hwb, htw⟩ := ht (b j)
    obtain ⟨w', hw', hwa, htw'⟩ := ht (a j)
    exact hmaj ⟨h.nontrivial_of_not_adj hG hz hz' hzz' hno hsz hsz' hw hwb htw,
      h.swap.nontrivial_of_not_adj hG (List.mem_reverse.mpr hz) (List.mem_reverse.mpr hz') hzz' hno
        hsz hsz' (List.mem_reverse.mpr hw') hwa htw'⟩
  refine ⟨x, hx, x', hx', hadj x hx x' hx' hsx hsx' hne.symm, fun z hz => ⟨fun hsz => ?_, ?_⟩⟩
  · by_contra! hno
    exact (h.prism.isPathFrom i).isPathList.no_triangle hx hx' hz
      (hadj x hx x' hx' hsx hsx' hne.symm) (hadj x' hx' z hz hsx' hsz hno.2.symm)
      (hadj z hz x hx hsz hsx hno.1)
  · rintro (rfl | rfl)
    exacts [hsx, hsx']

end AttachedToTwoRungs

/-- Let `f` be a path from `s` to `t` outside a prism of a Berge graph. Suppose every edge between
them joins `s` to the path `R i` or `t` to another path `R j`, some neighbour of `s` on `R i` is not
adjacent to some neighbour of `t` on `R j`, and `s` and `t` are not major. Then `s` and `t` have two
neighbours in the prism each, and these are adjacent. -/
theorem joinsTwoEdges_of_two_rungs (hG : IsBerge G) (h : IsPathOutsidePrism G a b R f s t)
    (hij : i ≠ j) (hedge : ∀ z ∈ f, ∀ l, ∀ y ∈ R l, G.Adj z y → (z = s ∧ l = i) ∨ (z = t ∧ l = j))
    (hs : ¬ MajorForPrism G a b s) (ht : ¬ MajorForPrism G a b t) {x y : V} (hx : x ∈ R i)
    (hsx : G.Adj s x) (hy : y ∈ R j) (hty : G.Adj t y) (hxy : ¬ G.Adj x y) :
    JoinsTwoEdges G R f s t := by
  have h' : AttachedToTwoRungs G a b R f s t i j :=
    ⟨h, hij, fun hz _ _ hy => hedge _ hz _ _ hy⟩
  obtain ⟨u, hu, u', hu', huu', hsu⟩ := h'.exists_edge hG hs hx hsx hy hty hxy
  obtain ⟨w, hw, w', hw', hww', htw⟩ :=
    h'.reverse.exists_edge hG ht hy hty hx hsx fun hyx => hxy hyx.symm
  refine ⟨i, j, hij, u, hu, u', hu', w, hw, w', hw', huu', hww', fun z hz l v hv =>
    ⟨fun hzv => ?_, ?_⟩⟩
  · rcases hedge z hz l v hv hzv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl ⟨rfl, (hsu v hv).mp hzv⟩, Or.inr ⟨rfl, (htw v hv).mp hzv⟩]
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
    exacts [(hsu _ hu).mpr (Or.inl rfl), (hsu _ hu').mpr (Or.inr rfl), (htw _ hw).mpr (Or.inl rfl),
      (htw _ hw').mpr (Or.inr rfl)]

end PaperLib.PerfectGraph
