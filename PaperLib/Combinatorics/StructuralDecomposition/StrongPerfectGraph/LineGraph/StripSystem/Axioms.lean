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

* `N_inter_N_subset_strip`: how the sets `N_u` meet
* `strip_inter_N_eq_empty`: strips and other sets `N_w`
* `mem_Nuv_of_mem_N`: each vertex of `N_u` is in some `N_{uv}`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U}
  {S : U → U → Set V} {N : U → Set V} {u v : U} {R : List V}

/-! ## Named accessors for the seven axioms -/

/-- Axiom 1: `S_{uv} = S_{vu}` for every edge `uv` of `J`. -/
theorem strip_symm (h : IsJStripSystem G J S N) {u v : U} (huv : J.Adj u v) :
    S u v = S v u := h.symm u v huv

/-- Axiom 2: the strips are pairwise disjoint. -/
theorem strip_disjoint (h : IsJStripSystem G J S N) {u v w x : U}
    (huv : J.Adj u v) (hwx : J.Adj w x) (hne : s(u, v) ≠ s(w, x)) :
    Disjoint (S u v) (S w x) := h.disjoint u v w x huv hwx hne

/-- Axiom 3: `N_u` is covered by the strips at `u`. -/
theorem N_subset_iUnion (h : IsJStripSystem G J S N) (u : U) :
    N u ⊆ ⋃ (v : U) (_ : J.Adj u v), S u v := h.subset_iUnion u

/-- Every vertex of a strip `S_{uv}` lies on some `uv`-rung. -/
theorem exists_uvRung_of_mem_strip (h : IsJStripSystem G J S N) {u v : U} (huv : J.Adj u v) {x : V}
    (hx : x ∈ S u v) : ∃ R : List V, IsUVRung G J S N u v R ∧ x ∈ R :=
  h.exists_rung u v huv x hx

/-- Axiom 5: strips on disjoint edges of `J` are anticomplete. -/
theorem strip_anticomplete (h : IsJStripSystem G J S N) {u v w x : U}
    (huv : J.Adj u v) (hwx : J.Adj w x) (hnd : [u, v, w, x].Nodup) :
    G.IsAntiCompleteBetween (S u v) (S w x) := h.anticomplete u v w x huv hwx hnd

/-- For distinct neighbours `v` and `w` of `u`, the set `N_u ∩ S_{uv}` is complete to `N_u ∩
S_{uw}`. -/
theorem stripSystemNuv_complete (h : IsJStripSystem G J S N) {u v w : U}
    (huv : J.Adj u v) (huw : J.Adj u w) (hvw : v ≠ w) :
    G.IsCompleteBetween (N u ∩ S u v) (N u ∩ S u w) := (h.common_end u v w huv huw hvw).1

/-- Axiom 6, second half: there are no other edges between `S_{uv}` and `S_{uw}`. -/
theorem mem_N_of_adj (h : IsJStripSystem G J S N) {u v w : U}
    (huv : J.Adj u v) (huw : J.Adj u w) (hvw : v ≠ w) {a b : V}
    (ha : a ∈ S u v) (hb : b ∈ S u w) (hab : G.Adj a b) : a ∈ N u ∧ b ∈ N u :=
  (h.common_end u v w huv huw hvw).2 a ha b hb hab

/-- Axiom 7: the family of special rungs. -/
theorem exists_special_rungs (h : IsJStripSystem G J S N) :
    ∃ R : U → U → List V,
      (∀ u v : U, J.Adj u v → IsUVRung G J S N u v (R u v)) ∧
      ∀ c : List U, 3 ≤ c.length → c.Nodup →
        (∀ p ∈ c.zip (c.rotate 1), J.Adj p.1 p.2) →
        ((c.zip (c.rotate 1)).map (fun p => pathLength (R p.1 p.2))).sum
          ≡ c.length [MOD 2] := h.exists_special_rungs

/-! ## `V(S,N)` -/

/-- A vertex lies in the strip system exactly when it lies in some strip. -/
theorem mem_stripSystemVertices_iff {x : V} :
    x ∈ stripSystemVertices J S ↔ ∃ u v : U, J.Adj u v ∧ x ∈ S u v := by
  simp only [stripSystemVertices, Set.mem_iUnion, exists_prop]

/-- Every strip is contained in the vertex set of the strip system. -/
theorem strip_subset_vertices {u v : U} (huv : J.Adj u v) :
    S u v ⊆ stripSystemVertices J S := fun _ hx =>
  mem_stripSystemVertices_iff.mpr ⟨u, v, huv, hx⟩

/-- Every `N_u` is contained in the vertex set of the strip system. -/
theorem N_subset_vertices (h : IsJStripSystem G J S N) (u : U) :
    N u ⊆ stripSystemVertices J S := by
  intro x hx
  have := N_subset_iUnion h u hx
  simp only [Set.mem_iUnion] at this
  obtain ⟨v, huv, hxv⟩ := this
  exact strip_subset_vertices huv hxv

/-- The set `N_{uv}` is contained in `S_{uv}`. -/
theorem stripSystemNuv_subset_strip {u v : U} : stripSystemNuv S N u v ⊆ S u v := fun _ hx => hx.2

private theorem Nuv_subset_N {u v : U} : stripSystemNuv S N u v ⊆ N u := fun _ hx => hx.1

/-! ## A vertex lies in only one strip -/

/-- The strips are indexed by the *edges* of `J`: a vertex of `G` lies in at most one of
them. -/
theorem edge_eq_of_mem_strips (h : IsJStripSystem G J S N) {u v w x : U} {z : V}
    (huv : J.Adj u v) (hwx : J.Adj w x) (hzuv : z ∈ S u v) (hzwx : z ∈ S w x) :
    s(u, v) = s(w, x) := by
  by_contra hne
  exact (Set.disjoint_left.mp (strip_disjoint h huv hwx hne) hzuv) hzwx

/-- The version of `edge_eq_of_mem_strips` that is convenient at the call sites: two strips
sharing a vertex are the *same set*. -/
theorem strip_eq_of_mem_strips (h : IsJStripSystem G J S N) {u v w x : U} {z : V}
    (huv : J.Adj u v) (hwx : J.Adj w x) (hzuv : z ∈ S u v) (hzwx : z ∈ S w x) :
    S u v = S w x := by
  have := edge_eq_of_mem_strips h huv hwx hzuv hzwx
  rcases Sym2.eq_iff.mp this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact strip_symm h huv

private theorem existsUnique_Nuv (h : IsJStripSystem G J S N) {u : U} {x : V} (hx : x ∈ N u) :
    ∃! v : U, J.Adj u v ∧ x ∈ stripSystemNuv S N u v := by
  have hcov := N_subset_iUnion h u hx
  simp only [Set.mem_iUnion] at hcov
  obtain ⟨v, huv, hxv⟩ := hcov
  refine ⟨v, ⟨huv, hx, hxv⟩, ?_⟩
  rintro w ⟨huw, -, hxw⟩
  have := edge_eq_of_mem_strips h huw huv hxw hxv
  rcases Sym2.eq_iff.mp this with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd rfl huv.ne'

/-! ## `N_u ∩ N_v` -/

/-- For adjacent `u ≠ v`, the intersection of `N_u` and `N_v` is contained in `S_{uv}`. -/
theorem N_inter_N_subset_strip (h : IsJStripSystem G J S N) {u v : U} (hne : u ≠ v)
    (huv : J.Adj u v) : N u ∩ N v ⊆ S u v := by
  rintro z ⟨hzu, hzv⟩
  have h1 := N_subset_iUnion h u hzu
  have h2 := N_subset_iUnion h v hzv
  simp only [Set.mem_iUnion] at h1 h2
  obtain ⟨a, hua, hza⟩ := h1
  obtain ⟨b, hvb, hzb⟩ := h2
  have := edge_eq_of_mem_strips h hua hvb hza hzb
  rcases Sym2.eq_iff.mp this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd rfl hne
  · exact hza

private theorem N_inter_N_eq_empty (h : IsJStripSystem G J S N) {u v : U} (hne : u ≠ v)
    (huv : ¬ J.Adj u v) : N u ∩ N v = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro z ⟨hzu, hzv⟩
  have h1 := N_subset_iUnion h u hzu
  have h2 := N_subset_iUnion h v hzv
  simp only [Set.mem_iUnion] at h1 h2
  obtain ⟨a, hua, hza⟩ := h1
  obtain ⟨b, hvb, hzb⟩ := h2
  have := edge_eq_of_mem_strips h hua hvb hza hzb
  rcases Sym2.eq_iff.mp this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hne rfl
  · exact huv hua

/-- For an edge `uv` of `J` and a vertex `w ≠ u, v`, the strip `S_{uv}` does not meet `N_w`. -/
theorem strip_inter_N_eq_empty (h : IsJStripSystem G J S N) {u v w : U} (huv : J.Adj u v)
    (hwu : w ≠ u) (hwv : w ≠ v) : S u v ∩ N w = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro z ⟨hzs, hzw⟩
  have h1 := N_subset_iUnion h w hzw
  simp only [Set.mem_iUnion] at h1
  obtain ⟨a, hwa, hza⟩ := h1
  have := edge_eq_of_mem_strips h huv hwa hzs hza
  rcases Sym2.eq_iff.mp this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hwu rfl
  · exact hwv rfl

/-! ## Rungs -/

/-- A `uv`-rung exists only for an edge `uv` of `J`. -/
theorem rung_adj (hR : IsUVRung G J S N u v R) : J.Adj u v := hR.1

/-- Every vertex of a `uv`-rung lies in `S_{uv}`. -/
theorem rung_subset_strip (hR : IsUVRung G J S N u v R) : ∀ x ∈ R, x ∈ S u v := by
  obtain ⟨-, s, t, -, hsub, -, -⟩ := hR; exact hsub

/-- A `uv`-rung is a path from a vertex `s` to a vertex `t`, where `s` is its only vertex in `N_u`
and `t` is its only vertex in `N_v`. -/
theorem rung_isPath (hR : IsUVRung G J S N u v R) :
    ∃ s t : V, IsPathFrom G R s t ∧ (∀ x ∈ R, (x ∈ N u ↔ x = s)) ∧
      (∀ x ∈ R, (x ∈ N v ↔ x = t)) := by
  obtain ⟨-, s, t, hp, -, hs, ht⟩ := hR; exact ⟨s, t, hp, hs, ht⟩

/-- A rung meets `N_u` in exactly one vertex, namely its first end. -/
private theorem rung_head_mem_N (hR : IsUVRung G J S N u v R) :
    ∃ s : V, s ∈ R ∧ s ∈ N u ∧ ∀ x ∈ R, x ∈ N u → x = s := by
  obtain ⟨-, s, t, hp, -, hs, -⟩ := hR
  have hsR : s ∈ R := by
    have := hp.2.1
    exact List.mem_of_mem_head? this
  exact ⟨s, hsR, (hs s hsR).mpr rfl, fun x hx hxN => (hs x hx).mp hxN⟩

/-! ## Non-adjacency across disjoint edges of `J` -/

/-- Vertices of strips on disjoint edges of `J` are nonadjacent. -/
theorem not_adj_of_disjoint_edges (h : IsJStripSystem G J S N) {u v w x : U} {a b : V}
    (huv : J.Adj u v) (hwx : J.Adj w x) (hnd : [u, v, w, x].Nodup)
    (ha : a ∈ S u v) (hb : b ∈ S w x) : ¬ G.Adj a b :=
  strip_anticomplete h huv hwx hnd ha hb

/-! ## Every strip is nonempty

The last axiom of a `J`-strip system gives a special `uv`-rung for every edge `uv` of `J`, and a
rung is a path, so a nonempty list of vertices of `S_{uv}`. So no strip is empty, and no
`N_{uv}` is empty either. This is used whenever a vertex of some `N_{uv}` is chosen. -/

/-- The head of a rung, packaged: a `uv`-rung has a first vertex, it lies in `N_{uv}`, and it is
the only vertex of the rung in `N_u`. -/
theorem exists_rung_head (hR : IsUVRung G J S N u v R) :
    ∃ s : V, s ∈ R ∧ s ∈ S u v ∧ s ∈ N u ∧ ∀ x ∈ R, x ∈ N u → x = s := by
  obtain ⟨-, s, t, hp, hsub, hs, -⟩ := hR
  have hsR : s ∈ R := List.mem_of_mem_head? hp.2.1
  exact ⟨s, hsR, hsub s hsR, (hs s hsR).mpr rfl, fun x hx hxN => (hs x hx).mp hxN⟩

/-- Dually, the last vertex of a `uv`-rung is its unique vertex in `N_v`. -/
theorem exists_rung_last (hR : IsUVRung G J S N u v R) :
    ∃ t : V, t ∈ R ∧ t ∈ S u v ∧ t ∈ N v ∧ ∀ x ∈ R, x ∈ N v → x = t := by
  obtain ⟨-, s, t, hp, hsub, -, ht⟩ := hR
  have htR : t ∈ R := List.mem_of_getLast? hp.2.2
  exact ⟨t, htR, hsub t htR, (ht t htR).mpr rfl, fun x hx hxN => (ht x hx).mp hxN⟩

/-- The *special* `uv`-rung supplied by the last axiom, for a single edge. -/
theorem exists_uvRung (h : IsJStripSystem G J S N) {u v : U} (huv : J.Adj u v) :
    ∃ R : List V, IsUVRung G J S N u v R := by
  obtain ⟨R, hR, -⟩ := exists_special_rungs h
  exact ⟨R u v, hR u v huv⟩

/-- Every strip of a `J`-strip system is nonempty. -/
theorem strip_nonempty (h : IsJStripSystem G J S N) {u v : U} (huv : J.Adj u v) :
    (S u v).Nonempty := by
  obtain ⟨R, hR⟩ := exists_uvRung h huv
  obtain ⟨s, -, hsS, -, -⟩ := exists_rung_head hR
  exact ⟨s, hsS⟩

/-- Every set `N_{uv}` of a strip system is nonempty, since it contains the first vertex of a
`uv`-rung. -/
theorem stripSystemNuv_nonempty (h : IsJStripSystem G J S N) {u v : U} (huv : J.Adj u v) :
    (stripSystemNuv S N u v).Nonempty := by
  obtain ⟨R, hR⟩ := exists_uvRung h huv
  obtain ⟨s, -, hsS, hsN, -⟩ := exists_rung_head hR
  exact ⟨s, hsN, hsS⟩

/-- Every `N_u` is nonempty, provided `u` has a neighbour in `J`. -/
private theorem N_nonempty (h : IsJStripSystem G J S N) {u v : U} (huv : J.Adj u v) :
    (N u).Nonempty := by
  obtain ⟨s, hs⟩ := stripSystemNuv_nonempty h huv
  exact ⟨s, hs.1⟩

/-! ## `N_u` is the union of the `N_{uv}` -/

/-- Every vertex of `N_u` lies in `N_{uv}` for some neighbour `v` of `u`. -/
theorem mem_Nuv_of_mem_N (h : IsJStripSystem G J S N) {u : U} {x : V} (hx : x ∈ N u) :
    ∃ v : U, J.Adj u v ∧ x ∈ stripSystemNuv S N u v := by
  obtain ⟨v, hv, -⟩ := existsUnique_Nuv h hx
  exact ⟨v, hv.1, hv.2⟩

/-- A vertex of `N_u` lies in `N_{uv}` for only one neighbour `v` of `u`. -/
theorem eq_of_mem_stripSystemNuv (h : IsJStripSystem G J S N) {u v w : U} {x : V}
    (huv : J.Adj u v) (huw : J.Adj u w) (hv : x ∈ stripSystemNuv S N u v)
    (hw : x ∈ stripSystemNuv S N u w) : v = w := by
  obtain ⟨v₀, -, huniq⟩ := existsUnique_Nuv h hv.1
  rw [huniq v ⟨huv, hv⟩, huniq w ⟨huw, hw⟩]

end PaperLib.PerfectGraph
