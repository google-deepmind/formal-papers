/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import Mathlib.Tactic.TypeStar

/-!
# Consequences of the strip system axioms

A `J`-strip system `(S, N)` in `G` gives a strip `S_{uv}` for each edge `uv` of `J` and a set `N_u`
for each vertex `u` of `J`. A `uv`-rung is a path in `S_{uv}` whose first vertex is its only vertex
in `N_u` and whose last vertex is its only vertex in `N_v`. This file gives one lemma for each axiom
of a strip system, and derives the first consequences. Distinct `N_u` and `N_v` are disjoint when
`u` and `v` are nonadjacent and meet only inside `S_{uv}` otherwise. A strip `S_{uv}` misses `N_w`
for `w ≠ u, v`. Each vertex of `N_u` lies in `N_{uv} = N_u ∩ S_{uv}` for exactly one `v`. Strips are
nonempty, and each strip has a rung.

## Main results

* `IsJStripSystem.N_inter_N_subset_strip`: how the sets `N_u` meet
* `IsJStripSystem.notMem_N_of_mem_strip`: a strip `S_{uv}` misses `N_w` for `w ≠ u, v`
* `IsJStripSystem.mem_Nuv_of_mem_N`: each vertex of `N_u` is in some `N_{uv}`
* `rungUnion_subset_stripSystemVertices`: the vertices of a choice of rungs lie in the system
* `IsJStripSystem.not_local_pair_at_vertex`: two vertices of different strips at `v`, one outside
  `N_v`
* `IsJStripSystem.not_local_pair_of_disjoint_edges`: two vertices in the strips of disjoint edges

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U}
  {S : U → U → Set V} {N : U → Set V} {u v : U} {R : List V}

/-! ## Named accessors for the seven axioms -/

/-- For distinct neighbours `v` and `w` of `u`, the set `N_u ∩ S_{uv}` is complete to `N_u ∩
S_{uw}`. -/
theorem IsJStripSystem.stripSystemNuv_complete (h : IsJStripSystem G J S N) {u v w : U}
    (huv : J.Adj u v) (huw : J.Adj u w) (hvw : v ≠ w) :
    G.IsCompleteBetween (N u ∩ S u v) (N u ∩ S u w) := (h.common_end u v w huv huw hvw).1

/-- For distinct neighbours `v` and `w` of `u`, every edge between `S_{uv}` and `S_{uw}` joins two
vertices of `N_u`. -/
theorem IsJStripSystem.mem_N_of_adj (h : IsJStripSystem G J S N) {u v w : U}
    (huv : J.Adj u v) (huw : J.Adj u w) (hvw : v ≠ w) {a b : V}
    (ha : a ∈ S u v) (hb : b ∈ S u w) (hab : G.Adj a b) : a ∈ N u ∧ b ∈ N u :=
  (h.common_end u v w huv huw hvw).2 a ha b hb hab

/-- For distinct neighbours `v` and `w` of `u`, a vertex of `S_{uv}` and a vertex of `S_{uw}` are
adjacent exactly when both lie in `N_u`. -/
theorem IsJStripSystem.adj_iff_mem_N (h : IsJStripSystem G J S N) {u v w : U}
    (huv : J.Adj u v) (huw : J.Adj u w) (hvw : v ≠ w) {a b : V}
    (ha : a ∈ S u v) (hb : b ∈ S u w) : G.Adj a b ↔ a ∈ N u ∧ b ∈ N u :=
  ⟨h.mem_N_of_adj huv huw hvw ha hb,
    fun hN => h.stripSystemNuv_complete huv huw hvw ⟨hN.1, ha⟩ ⟨hN.2, hb⟩⟩

/-! ## `V(S,N)` -/

/-- A vertex lies in the strip system exactly when it lies in some strip. -/
theorem mem_stripSystemVertices_iff {x : V} :
    x ∈ stripSystemVertices J S ↔ ∃ u v : U, J.Adj u v ∧ x ∈ S u v := by
  simp only [stripSystemVertices, Set.mem_iUnion, exists_prop]

/-- Every strip is contained in the vertex set of the strip system. -/
theorem strip_subset_vertices {u v : U} (huv : J.Adj u v) :
    S u v ⊆ stripSystemVertices J S := fun _ hx =>
  mem_stripSystemVertices_iff.mpr ⟨u, v, huv, hx⟩

/-- Every vertex of `N_u` lies in `N_{uv}` for some neighbour `v` of `u`. -/
theorem IsJStripSystem.mem_Nuv_of_mem_N (h : IsJStripSystem G J S N) {u : U} {x : V}
    (hx : x ∈ N u) : ∃ v : U, J.Adj u v ∧ x ∈ stripSystemNuv S N u v := by
  have hcov := h.subset_iUnion u hx
  simp only [Set.mem_iUnion, exists_prop] at hcov
  obtain ⟨v, huv, hxv⟩ := hcov
  exact ⟨v, huv, hx, hxv⟩

/-- Every `N_u` is contained in the vertex set of the strip system. -/
theorem IsJStripSystem.N_subset_vertices (h : IsJStripSystem G J S N) (u : U) :
    N u ⊆ stripSystemVertices J S := by
  intro x hx
  obtain ⟨v, huv, hxv⟩ := h.mem_Nuv_of_mem_N hx
  exact strip_subset_vertices huv hxv.2

/-- The set `N_{uv}` is contained in `S_{uv}`. -/
theorem stripSystemNuv_subset_strip {u v : U} : stripSystemNuv S N u v ⊆ S u v := fun _ hx => hx.2

/-! ## A vertex lies in only one strip -/

/-- A vertex of `G` lies in the strip of at most one edge of `J`. -/
theorem IsJStripSystem.edge_eq_of_mem_strips (h : IsJStripSystem G J S N) {u v w x : U} {z : V}
    (huv : J.Adj u v) (hwx : J.Adj w x) (hzuv : z ∈ S u v) (hzwx : z ∈ S w x) :
    s(u, v) = s(w, x) := by
  by_contra hne
  exact (Set.disjoint_left.mp (IsJStripSystem.disjoint h _ _ _ _ huv hwx hne) hzuv) hzwx

/-- The strip of an edge of `J` depends only on the edge. -/
theorem IsJStripSystem.strip_congr (h : IsJStripSystem G J S N) {u v w x : U} (huv : J.Adj u v)
    (he : s(u, v) = s(w, x)) : S u v = S w x := by
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [rfl, h.symm _ _ huv]

/-- Two strips that share a vertex are the same set. -/
theorem IsJStripSystem.strip_eq_of_mem_strips (h : IsJStripSystem G J S N) {u v w x : U} {z : V}
    (huv : J.Adj u v) (hwx : J.Adj w x) (hzuv : z ∈ S u v) (hzwx : z ∈ S w x) :
    S u v = S w x :=
  h.strip_congr huv (h.edge_eq_of_mem_strips huv hwx hzuv hzwx)

/-- A vertex of `N_u` lies in `N_{uv}` for only one neighbour `v` of `u`. -/
theorem IsJStripSystem.eq_of_mem_stripSystemNuv (h : IsJStripSystem G J S N) {u v w : U} {x : V}
    (huv : J.Adj u v) (huw : J.Adj u w) (hv : x ∈ stripSystemNuv S N u v)
    (hw : x ∈ stripSystemNuv S N u w) : v = w :=
  Sym2.congr_right.mp (h.edge_eq_of_mem_strips huv huw hv.2 hw.2)

/-! ## `N_u ∩ N_v` -/

/-- For adjacent `u` and `v`, the intersection of `N_u` and `N_v` is contained in `S_{uv}`. -/
theorem IsJStripSystem.N_inter_N_subset_strip (h : IsJStripSystem G J S N) {u v : U}
    (huv : J.Adj u v) : N u ∩ N v ⊆ S u v := by
  rintro z ⟨hzu, hzv⟩
  obtain ⟨a, hua, -, hza⟩ := h.mem_Nuv_of_mem_N hzu
  obtain ⟨b, hvb, -, hzb⟩ := h.mem_Nuv_of_mem_N hzv
  have := h.edge_eq_of_mem_strips hua hvb hza hzb
  rcases Sym2.eq_iff.mp this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd rfl huv.ne
  · exact hza

/-- If a vertex of the strip `S_{uv}` lies in `N_w`, then `w` is `u` or `v`. -/
theorem IsJStripSystem.eq_or_eq_of_mem_strip_of_mem_N (h : IsJStripSystem G J S N) {u v w : U}
    (huv : J.Adj u v) {x : V} (hxS : x ∈ S u v) (hxN : x ∈ N w) : w = u ∨ w = v := by
  obtain ⟨a, hwa, -, hxa⟩ := h.mem_Nuv_of_mem_N hxN
  exact (Sym2.eq_iff.mp (h.edge_eq_of_mem_strips hwa huv hxa hxS)).imp And.left And.left

/-- If the strips of `uv` and `wx` share a vertex, then `w` is `u` or `v`. -/
theorem IsJStripSystem.eq_or_eq_of_mem_strips (h : IsJStripSystem G J S N) {u v w x : U}
    (huv : J.Adj u v) (hwx : J.Adj w x) {z : V} (hz : z ∈ S u v) (hz' : z ∈ S w x) :
    w = u ∨ w = v := by
  rw [← Sym2.mem_iff, h.edge_eq_of_mem_strips huv hwx hz hz']
  exact Sym2.mem_mk_left w x

/-- For an edge `uv` of `J` and a vertex `w ≠ u, v`, the strip `S_{uv}` does not meet `N_w`. -/
theorem IsJStripSystem.notMem_N_of_mem_strip (h : IsJStripSystem G J S N) {u v w : U}
    (huv : J.Adj u v) (hwu : w ≠ u) (hwv : w ≠ v) {x : V} (hxS : x ∈ S u v) : x ∉ N w := fun hxN =>
  (h.eq_or_eq_of_mem_strip_of_mem_N huv hxS hxN).elim hwu hwv

/-! ## Local sets -/

/-- A subset of a local set is local. -/
theorem LocalForStripSystem.mono {X Y : Set V} (hY : LocalForStripSystem J S N Y) (hXY : X ⊆ Y) :
    LocalForStripSystem J S N X := by
  rcases hY with ⟨v, hv⟩ | ⟨u, v, huv, hs⟩
  · exact Or.inl ⟨v, hXY.trans hv⟩
  · exact Or.inr ⟨u, v, huv, hXY.trans hs⟩

/-- Let `va` and `vb` be different edges of `J` at `v`. If `x ∈ S_{va}` does not lie in `N_v` and
`y ∈ S_{vb}`, then `{x, y}` is not local. -/
theorem IsJStripSystem.not_local_pair_at_vertex (h : IsJStripSystem G J S N) {v a b : U}
    (hva : J.Adj v a) (hvb : J.Adj v b) (hab : a ≠ b) {x y : V} (hxS : x ∈ S v a) (hxN : x ∉ N v)
    (hyS : y ∈ S v b) : ¬ LocalForStripSystem J S N ({x, y} : Set V) := by
  rintro (⟨w, hw⟩ | ⟨c, d, hcd, hsub⟩)
  · have hxw : x ∈ N w := hw (by simp)
    have hyw : y ∈ N w := hw (by simp)
    rcases h.eq_or_eq_of_mem_strip_of_mem_N hva hxS hxw with rfl | rfl
    · exact hxN hxw
    · exact (h.eq_or_eq_of_mem_strip_of_mem_N hvb hyS hyw).elim hva.ne' hab
  · have h₁ : s(c, d) = s(v, a) := h.edge_eq_of_mem_strips hcd hva (hsub (by simp)) hxS
    have h₂ : s(c, d) = s(v, b) := h.edge_eq_of_mem_strips hcd hvb (hsub (by simp)) hyS
    exact hab (Sym2.congr_right.mp (h₁.symm.trans h₂))

/-- Two vertices in the strips of two edges of `J` with no common end are not local. -/
theorem IsJStripSystem.not_local_pair_of_disjoint_edges (h : IsJStripSystem G J S N) {a b c d : U}
    (hab : J.Adj a b) (hcd : J.Adj c d) (hnd : [a, b, c, d].Nodup) {x y : V} (hxS : x ∈ S a b)
    (hyS : y ∈ S c d) : ¬ LocalForStripSystem J S N ({x, y} : Set V) := by
  rintro (⟨w, hw⟩ | ⟨u, v, huv, hsub⟩)
  · have hxw : x ∈ N w := hw (by simp)
    have hyw : y ∈ N w := hw (by simp)
    rcases h.eq_or_eq_of_mem_strip_of_mem_N hab hxS hxw with rfl | rfl <;>
      rcases h.eq_or_eq_of_mem_strip_of_mem_N hcd hyS hyw with h' | h' <;> subst h' <;>
      simp at hnd
  · have h₁ : s(u, v) = s(a, b) := h.edge_eq_of_mem_strips huv hab (hsub (by simp)) hxS
    have h₂ : s(u, v) = s(c, d) := h.edge_eq_of_mem_strips huv hcd (hsub (by simp)) hyS
    rcases Sym2.eq_iff.mp (h₁.symm.trans h₂) with ⟨h', -⟩ | ⟨h', -⟩ <;> subst h' <;> simp at hnd

/-! ## Rungs -/

/-- A rung has at least one vertex. -/
theorem IsUVRung.ne_nil (hR : IsUVRung G J S N u v R) : R ≠ [] :=
  have ⟨_, _, h, _⟩ := hR.exists_isPathFrom
  h.isPathList.ne_nil

/-- The vertices of a choice of rungs lie in the strip system. -/
theorem rungUnion_subset_stripSystemVertices {R : U → U → List V}
    (hR : ∀ u v : U, J.Adj u v → IsUVRung G J S N u v (R u v)) :
    rungUnion J R ⊆ stripSystemVertices J S := by
  intro x hx
  obtain ⟨u, v, huv, hxR⟩ := mem_rungUnion.mp hx
  exact strip_subset_vertices huv ((hR u v huv).mem_strip x hxR)

/-! ## Non-adjacency across disjoint edges of `J` -/

/-- Vertices of strips on disjoint edges of `J` are nonadjacent. -/
theorem IsJStripSystem.not_adj_of_disjoint_edges (h : IsJStripSystem G J S N) {u v w x : U}
    {a b : V} (huv : J.Adj u v) (hwx : J.Adj w x) (hnd : [u, v, w, x].Nodup)
    (ha : a ∈ S u v) (hb : b ∈ S w x) : ¬ G.Adj a b :=
  IsJStripSystem.anticomplete h _ _ _ _ huv hwx hnd ha hb

/-! ## Every strip is nonempty

The last axiom of a `J`-strip system gives a special `uv`-rung for every edge `uv` of `J`, and a
rung is a path, so a nonempty list of vertices of `S_{uv}`. So no strip is empty, and no
`N_{uv}` is empty either. This is used whenever a vertex of some `N_{uv}` is chosen. -/

/-- A `uv`-rung has exactly one vertex in `N_u`, its first vertex, and this vertex lies in
`S_{uv}`. -/
theorem IsUVRung.exists_head (hR : IsUVRung G J S N u v R) :
    ∃ s : V, s ∈ R ∧ s ∈ S u v ∧ s ∈ N u ∧ ∀ x ∈ R, x ∈ N u → x = s := by
  obtain ⟨-, hsub, s, t, hp, hs, -⟩ := hR
  have hsR : s ∈ R := List.mem_of_mem_head? hp.head?_eq
  exact ⟨s, hsR, hsub s hsR, (hs s hsR).mpr rfl, fun x hx hxN => (hs x hx).mp hxN⟩

/-- A `uv`-rung has exactly one vertex in `N_v`, its last vertex, and this vertex lies in
`S_{uv}`. -/
theorem IsUVRung.exists_last (hR : IsUVRung G J S N u v R) :
    ∃ t : V, t ∈ R ∧ t ∈ S u v ∧ t ∈ N v ∧ ∀ x ∈ R, x ∈ N v → x = t := by
  obtain ⟨-, hsub, s, t, hp, -, ht⟩ := hR
  have htR : t ∈ R := List.mem_of_getLast? hp.getLast?_eq
  exact ⟨t, htR, hsub t htR, (ht t htR).mpr rfl, fun x hx hxN => (ht x hx).mp hxN⟩

/-- A `uv`-rung with a vertex in `N_u ∩ N_v` has length zero, since this vertex is both of its ends.
-/
theorem IsUVRung.pathLength_eq_zero_of_common_end (hR : IsUVRung G J S N u v R) {x : V} (hx : x ∈ R)
    (hxu : x ∈ N u) (hxv : x ∈ N v) : pathLength R = 0 := by
  obtain ⟨s, t, hpath, hsN, htN⟩ := hR.exists_isPathFrom
  have hst : s = t := ((hsN x hx).mp hxu).symm.trans ((htN x hx).mp hxv)
  have hpos : 0 < R.length := hpath.isPathList.length_pos
  have hfirst := getElem_zero_of_head? hpath.head?_eq hpos
  have hlast := getElem_last_of_getLast? hpath.getLast?_eq hpos
  have hind : 0 = R.length - 1 :=
    hpath.nodup.getElem_inj_iff.mp (hfirst.trans (hst.trans hlast.symm))
  simp only [pathLength]
  omega

/-- In a `J`-strip system, every edge `uv` of `J` has a `uv`-rung. -/
theorem IsJStripSystem.exists_uvRung (h : IsJStripSystem G J S N) {u v : U} (huv : J.Adj u v) :
    ∃ R : List V, IsUVRung G J S N u v R := by
  obtain ⟨R, hR, -⟩ := IsJStripSystem.exists_special_rungs h
  exact ⟨R u v, hR u v huv⟩

/-- Every strip of a `J`-strip system is nonempty. -/
theorem IsJStripSystem.strip_nonempty (h : IsJStripSystem G J S N) {u v : U} (huv : J.Adj u v) :
    (S u v).Nonempty := by
  obtain ⟨R, hR⟩ := h.exists_uvRung huv
  obtain ⟨s, -, hsS, -, -⟩ := hR.exists_head
  exact ⟨s, hsS⟩

/-- Every set `N_{uv}` of a strip system is nonempty, since it contains the first vertex of a
`uv`-rung. -/
theorem IsJStripSystem.stripSystemNuv_nonempty (h : IsJStripSystem G J S N) {u v : U}
    (huv : J.Adj u v) : (stripSystemNuv S N u v).Nonempty := by
  obtain ⟨R, hR⟩ := h.exists_uvRung huv
  obtain ⟨s, -, hsS, hsN, -⟩ := hR.exists_head
  exact ⟨s, hsN, hsS⟩

/-- If `J` is 3-connected, then for every vertex `v` of `J` some vertex of the strip system lies
outside `N_v`. A strip on an edge of `J` that avoids `v` gives one. -/
theorem exists_mem_not_mem_N [Finite U] (hJ : J.IsVertexConnected 3) (h : IsJStripSystem G J S N)
    (v : U) : ∃ x : V, x ∈ stripSystemVertices J S ∧ x ∉ N v := by
  obtain ⟨c, hvc⟩ := hJ.exists_adj v
  obtain ⟨d, hcd, hdv, -⟩ := hJ.exists_adj_ne_ne c v v
  obtain ⟨x, hx⟩ := h.strip_nonempty hcd
  exact ⟨x, strip_subset_vertices hcd hx, h.notMem_N_of_mem_strip hcd hvc.ne (Ne.symm hdv) hx⟩

end PaperLib.PerfectGraph
