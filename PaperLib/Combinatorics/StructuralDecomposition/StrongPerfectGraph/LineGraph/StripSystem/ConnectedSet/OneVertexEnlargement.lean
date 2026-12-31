/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.MinimalSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.EnlargeStrip
import Mathlib.Tactic.TypeStar

/-!
# Adding the set to one strip

Let `F` be a minimal connected set with nonlocal attachments to a maximal `J`-strip system `(S, N)`,
and let `uv` be an edge of `J`. Suppose some vertex `x` of the strip `S u v` outside `N v` has a
neighbour in `F`, and suppose that in the strips of the other edges, the vertices with a neighbour
in `F` are exactly the vertices of `N v`. This file shows that this contradicts the maximality of
the system.

Take a path in `F` from a neighbour `f` of `x` to a neighbour `g` of a vertex in `N v`. By
minimality, `F` is the vertex set of this path. By minimality again, the vertices of `S u v` outside
`N v` can only be adjacent to `f`, and the vertices of `N v` in the other strips are adjacent to `g`
and to no other vertex of `F`. Follow a rung through `x` from its end in `N u` up to its first
neighbour of `f`, and then follow the path to `g`. This is a rung for the larger strip `S u v ∪ F`,
in which `g` is added to `N v`. So the system is not maximal.

## Main results

* `MinimalNonlocalSet.false_of_adj_iff`: the enlargement contradicts maximality

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V}
  {N : U → Set V} {F : Set V}

/-- Let `x` be a vertex of `S u v` outside `N v`, and let `f` be adjacent to `x`. Then there is a
path `T` in `S u v` without a vertex of `N v` such that its first vertex is its only vertex in `N u`
and its last vertex is its only neighbour of `f`. Take a `uv`-rung through `x`, and stop at its
first neighbour of `f`. -/
private theorem exists_path_to_neighbour (hSN : IsJStripSystem G J S N) {u v : U} (huv : J.Adj u v)
    {x f : V} (hfx : G.Adj f x) (hxS : x ∈ S u v) (hxN : x ∉ N v) :
    ∃ (T : List V) (s y : V), IsPathFrom G T s y ∧ (∀ z ∈ T, z ∈ S u v) ∧ (∀ z ∈ T, z ∉ N v) ∧
      (∀ z ∈ T, (z ∈ N u ↔ z = s)) ∧ ∀ z ∈ T, (G.Adj f z ↔ z = y) := by
  obtain ⟨L, ⟨-, hLS, s, t, hL, hLu, hLv⟩, hxL⟩ := hSN.exists_rung u v huv x hxS
  obtain ⟨T, y, hTL, htT, hT, hadj⟩ := hL.exists_prefix_to_first_of_ne (Q := G.Adj f)
    ⟨x, hxL, fun h => hxN ((hLv x hxL).mpr h), hfx⟩
  exact ⟨T, s, y, hT, fun z hz => hLS z (hTL.subset hz),
    fun z hz hzN => htT ((hLv z (hTL.subset hz)).mp hzN ▸ hz), fun z hz => hLu z (hTL.subset hz),
    hadj⟩

/-- Let `F` be a minimal connected set with nonlocal attachments to `(S, N)`, as in
`MinimalNonlocalSet`, and let `uv` be an edge of `J`. Suppose a vertex `x` of `S u v` outside `N v`
has a neighbour in `F`. Then the vertices with a neighbour in `F` in the strips of the other edges
cannot be exactly the vertices of `N v` in these strips. -/
theorem MinimalNonlocalSet.false_of_adj_iff [Finite U] (h : MinimalNonlocalSet G J S N F) {u v : U}
    (huv : J.Adj u v) {x f : V} (hf : f ∈ F) (hxf : G.Adj x f) (hxS : x ∈ S u v) (hxN : x ∉ N v)
    (hN : ∀ a b : U, J.Adj a b → s(a, b) ≠ s(u, v) → ∀ y ∈ S a b,
      ((∃ p ∈ F, G.Adj y p) ↔ y ∈ N v)) : False := by
  have hSN := h.isJStripSystem
  obtain ⟨w, hvw, hwu, -⟩ := h.isVertexConnected.exists_adj_ne_ne v u u
  obtain ⟨y, hyN, hyS⟩ := hSN.stripSystemNuv_nonempty hvw
  obtain ⟨g, hg, hyg⟩ := (hN v w hvw
    (fun e => hwu (Sym2.congr_right.mp (e.trans Sym2.eq_swap))) y hyS).mpr hyN
  have hxV := strip_subset_vertices huv hxS
  have hyV := strip_subset_vertices hvw hyS
  -- a vertex of `S u v` outside `N v` and a vertex of another strip at `v` are not local
  have hpair : ∀ {a b : V} {c : U}, a ∈ S u v → a ∉ N v → J.Adj v c → u ≠ c → b ∈ S v c →
      ¬ LocalForStripSystem J S N ({a, b} : Set V) := fun ha haN hvc huc hb =>
    hSN.not_local_pair_at_vertex huv.symm hvc huc ((hSN.symm u v huv).subset ha) haN hb
  -- the set `F` is the vertex set of a path from `f` to `g`
  obtain ⟨P, hP, hPF⟩ := h.connectedSet.exists_isPathFrom hf hg
  obtain ⟨hfP, hgP⟩ := hP.ends_mem
  have hPF' : {z : V | z ∈ P} = F :=
    h.eq_of_not_local_pair hPF hP.isPathList.connectedSet_setOf_mem
      ⟨hxV, f, hfP, hxf⟩ ⟨hyV, g, hgP, hyg⟩ (hpair hxS hxN hvw hwu.symm hyS)
  have hfirst : ∀ a ∈ S u v, a ∉ N v → ∀ p ∈ F, G.Adj a p → p = f := fun a ha haN p hp hap =>
    h.eq_first_of_adj hP hPF' (strip_subset_vertices huv ha) hyV (hpair ha haN hvw hwu.symm hyS)
      hyg hp hap
  have hlast : ∀ a b : U, J.Adj a b → s(a, b) ≠ s(u, v) → ∀ z ∈ S a b, z ∈ N v →
      ∀ p ∈ F, G.Adj z p → p = g := by
    intro a b hab hne z hzS hzN p hp hzp
    obtain ⟨c, hvc, -, hzc⟩ := hSN.mem_Nuv_of_mem_N hzN
    have huc : u ≠ c := by
      rintro rfl
      exact hne ((hSN.edge_eq_of_mem_strips hab hvc hzS hzc).trans Sym2.eq_swap)
    refine h.eq_first_of_adj hP.reverse
      (by simpa only [List.mem_reverse] using hPF') (strip_subset_vertices hab hzS) hxV ?_ hxf hp
      hzp
    rw [Set.pair_comm]
    exact hpair hxS hxN hvc huc hzc
  have hFV : ∀ {p : V}, p ∈ F → p ∉ stripSystemVertices J S := fun hp => h.subset_compl hp
  -- add `F` to the strip of `uv` and add `g` to `N v`
  refine hSN.false_of_enlarge_strip (A := fun w => {p : V | w = v ∧ p = g}) h.maximal huv
    h.nonempty h.subset_compl ?_ ?_ fun p hp => ?_
  · rintro w p ⟨hw, rfl⟩
    exact ⟨hg, Or.inr hw⟩
  · intro p hp a b hab hne z hz
    constructor
    · intro hpz
      have hzN := (hN a b hab hne z hz).mp ⟨p, hp, hpz.symm⟩
      exact ⟨v, ⟨rfl, hlast a b hab hne z hz hzN p hp hpz.symm⟩, hzN⟩
    · rintro ⟨w, ⟨rfl, rfl⟩, hzN⟩
      obtain ⟨q, hq, hzq⟩ := (hN a b hab hne z hz).mpr hzN
      exact (hlast a b hab hne z hz hzN q hq hzq ▸ hzq).symm
  · obtain ⟨T, s, y, hT, hTS, hTv, hTu, hTf⟩ :=
      exists_path_to_neighbour hSN huv hxf.symm hxS hxN
    obtain ⟨hsT, hyT⟩ := hT.ends_mem
    refine ⟨T ++ P, s, g, hT.append hP (fun z hz hzP => ?_) fun z hz q hq => ⟨fun hzq => ?_, ?_⟩,
      fun z hz => (List.mem_append.mp hz).imp (hTS z) (hPF z), fun z hz => ⟨?_, fun hzs => ?_⟩,
      fun z hz => ⟨?_, fun e => Or.inr ⟨rfl, e⟩⟩, List.mem_append_right _ (hPF'.superset hp)⟩
    · exact hFV (hPF z hzP) (strip_subset_vertices huv (hTS z hz))
    · have hqf := hfirst z (hTS z hz) (hTv z hz) q (hPF q hq) hzq
      exact ⟨(hTf z hz).mp (hqf ▸ hzq.symm), hqf⟩
    · rintro ⟨rfl, rfl⟩
      exact ((hTf _ hyT).mpr rfl).symm
    · rintro (hzN | ⟨e, -⟩)
      · exact (List.mem_append.mp hz).elim (fun hz => (hTu z hz).mp hzN)
          fun hz => absurd (hSN.N_subset_vertices u hzN) (hFV (hPF z hz))
      · exact absurd e huv.ne
    · exact Or.inl (hzs ▸ (hTu s hsT).mpr rfl)
    · rintro (hzN | ⟨-, e⟩)
      · exact (List.mem_append.mp hz).elim (fun hz => absurd hzN (hTv z hz))
          fun hz => absurd (hSN.N_subset_vertices v hzN) (hFV (hPF z hz))
      · exact e

end PaperLib.PerfectGraph
