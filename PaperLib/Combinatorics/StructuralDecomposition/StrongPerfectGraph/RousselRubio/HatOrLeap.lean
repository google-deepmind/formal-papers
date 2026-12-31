/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.HoleMinusVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.InducedMap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.RestrictTo
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Subpaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddPathLeap
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.TypeStar

/-!
# A hat or a leap for a hole

Let `C` be a hole of length more than four in a Berge graph, let `X` be an anticonnected set that
does not meet `C`, and let `uv` be an edge of `C` whose ends are the only `X`-complete vertices of
`C`. Then `X` contains a hat or a leap for `C` at `uv`.

Let `G₂` be the graph where the vertices outside `V(C) ∪ X` are isolated and the edge `uv` is
deleted. In `G₂` the hole `C` becomes an odd path from `v` to `u`. If `G₂` is Berge, then the
Roussel–Rubio lemma gives a leap for this path in `X`. An odd antihole of `G₂` would lead to a cycle
of length four in `C`. An odd hole of `G₂` contains a single vertex of `X`, which is a hat.

## Main results

* `hat_or_leap_of_complete_edge`: a hat or a leap

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 2.10)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {X : Set V} {c : List V} {u v : V}

/-! ### The graph `G₂` -/

/-- The graph `G₂`: the vertices outside `V(C) ∪ X` are isolated and the edge `uv` is deleted. -/
private def cutGraph (G : SimpleGraph V) (c : List V) (X : Set V) (u v : V) : SimpleGraph V :=
  (G.induce ({w | w ∈ c} ∪ X)).spanningCoe.deleteEdges {s(u, v)}

private theorem cutGraph_adj {x y : V} : (cutGraph G c X u v).Adj x y ↔
    (G.Adj x y ∧ (x ∈ c ∨ x ∈ X) ∧ (y ∈ c ∨ y ∈ X)) ∧ s(x, y) ≠ s(u, v) := by
  rw [cutGraph, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
  exact and_congr_left' spanningCoe_induce_adj

/-- A vertex with a neighbour in `G₂` lies in `V(C) ∪ X`. -/
private theorem mem_of_cutGraph_adj {x y : V} (h : (cutGraph G c X u v).Adj x y) :
    x ∈ c ∨ x ∈ X :=
  have ⟨⟨_, hx, _⟩, _⟩ := cutGraph_adj.mp h
  hx

/-- On `V(C) ∪ X`, the edges of `G₂` are those of `G` with `uv` deleted. -/
private theorem cutGraph_adj_iff_deleteEdges {x y : V} (hx : x ∈ c ∨ x ∈ X) (hy : y ∈ c ∨ y ∈ X) :
    (cutGraph G c X u v).Adj x y ↔ (G.deleteEdges {s(u, v)}).Adj x y := by
  rw [cutGraph_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
  exact and_congr_left' (and_iff_left ⟨hx, hy⟩)

/-- On `V(C) ∪ X`, the graphs `G₂` and `G` differ only in the edge `uv`. -/
private theorem cutGraph_adj_iff {x y : V} (hx : x ∈ c ∨ x ∈ X) (hy : y ∈ c ∨ y ∈ X)
    (hne : s(x, y) ≠ s(u, v)) : (cutGraph G c X u v).Adj x y ↔ G.Adj x y :=
  ⟨fun h => (cutGraph_adj.mp h).1.1, fun h => cutGraph_adj.mpr ⟨⟨h, hx, hy⟩, hne⟩⟩

/-- A vertex of `X` has the same neighbours in `V(C) ∪ X` in both graphs. -/
private theorem cutGraph_adj_iff_of_mem (hcX : ∀ w ∈ c, w ∉ X) (hu : u ∈ c) (hv : v ∈ c) {w x : V}
    (hw : w ∈ c ∨ w ∈ X) (hx : x ∈ X) : (cutGraph G c X u v).Adj w x ↔ G.Adj w x := by
  refine cutGraph_adj_iff hw (Or.inr hx) fun hs => ?_
  rcases Sym2.eq_iff.mp hs with ⟨-, h⟩ | ⟨-, h⟩
  · exact hcX v hv (h ▸ hx)
  · exact hcX u hu (h ▸ hx)

/-- If a list in `V(C) ∪ X` does not contain both `u` and `v`, then `G₂` and `G` have the same edges
between its vertices. -/
private theorem cutGraph_adj_iff_of_not_both {D : List V} (hDW : ∀ z ∈ D, z ∈ c ∨ z ∈ X)
    (h : ¬ (u ∈ D ∧ v ∈ D)) {x y : V} (hx : x ∈ D) (hy : y ∈ D) :
    (cutGraph G c X u v).Adj x y ↔ G.Adj x y := by
  refine cutGraph_adj_iff (hDW x hx) (hDW y hy) fun hs => h ?_
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hx, hy⟩
  · exact ⟨hy, hx⟩

/-- Rotating `L` to the cyclic successor `b` of `a` puts `L[b]` at the head and `L[a]` at the
end. -/
private theorem head?_getLast?_rotate_succ (L : List V) {a b : ℕ} (ha : a < L.length)
    (hb : b < L.length) (h : b = (a + 1) % L.length) :
    (L.rotate b).head? = some L[b] ∧ (L.rotate b).getLast? = some L[a] := by
  have hab : (L.length - 1 + b) % L.length = a := by
    rw [h, Nat.add_mod_mod, show L.length - 1 + (a + 1) = L.length + a by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt ha]
  rw [List.head?_rotate hb, List.getElem?_eq_getElem hb, List.getLast?_eq_getElem?,
    List.length_rotate, List.getElem?_rotate (by omega), hab, List.getElem?_eq_getElem ha]
  exact ⟨rfl, rfl⟩

/-- A hole minus one of its edges is a path. If the rotation `c.rotate l` of a hole runs from `v` to
`u`, then it is a path from `v` to `u` in `G` with the edge `uv` deleted. -/
private theorem isPathFrom_hole_deleteEdges {l : ℕ} (hc : IsHoleList G c)
    (hhead : (c.rotate l).head? = some v) (hlast : (c.rotate l).getLast? = some u) :
    IsPathFrom (G.deleteEdges {s(u, v)}) (c.rotate l) v u := by
  have hD := hc.rotate l
  have h4 := hD.four_le_length
  have h0 := getElem_zero_of_head? hhead (by omega)
  have hn := getElem_last_of_getLast? hlast (by omega)
  refine ⟨isPathList_of_lt (List.ne_nil_of_length_pos (by omega)) hD.nodup fun i j hj hij => ?_,
    hhead, hlast⟩
  rw [SimpleGraph.deleteEdges_adj, hD.adj_getElem_iff, Set.mem_singleton_iff, Sym2.eq_iff,
    ← h0, ← hn]
  simp only [hD.nodup.getElem_inj_iff]
  omega

/-- In `G₂`, the hole `C` becomes a path from `v` to `u`. -/
private theorem isPathFrom_cutGraph (hc : IsHoleList G c) {l : ℕ}
    (hhead : (c.rotate l).head? = some v) (hlast : (c.rotate l).getLast? = some u) :
    IsPathFrom (cutGraph G c X u v) (c.rotate l) v u :=
  ⟨(isPathList_congr fun _ hx _ hy => cutGraph_adj_iff_deleteEdges
      (Or.inl (List.mem_rotate.mp hx)) (Or.inl (List.mem_rotate.mp hy))).mpr
    (isPathFrom_hole_deleteEdges hc hhead hlast).isPathList, hhead, hlast⟩

/-! ### The three cases -/

/-- If `G₂` is Berge, then the Roussel–Rubio lemma for the path `C \ uv` gives a leap in `X`. -/
private theorem exists_leap_of_isBerge [Finite V] (hG : IsBerge G) (hX : AnticonnectedSet G X)
    (hc : IsHoleList G c) (hcX : ∀ w ∈ c, w ∉ X) (hn6 : 6 ≤ c.length) (hu : u ∈ c) (hv : v ∈ c)
    (hcu : VertexComplete G u X) (hcv : VertexComplete G v X)
    (honly : ∀ w ∈ c, VertexComplete G w X → w = u ∨ w = v)
    {l : ℕ} (hhead : (c.rotate l).head? = some v) (hlast : (c.rotate l).getLast? = some u)
    (hBerge : IsBerge (cutGraph G c X u v)) :
    ∃ a ∈ X, ∃ b ∈ X, IsLeapForPath (G.deleteEdges {s(u, v)}) (c.rotate l) a b := by
  have hodd : Odd (pathLength (c.rotate l)) := by
    have := hG.even_of_isHoleList hc
    rw [Nat.even_iff] at this
    rw [Nat.odd_iff, pathLength.eq_1, List.length_rotate]
    omega
  have hXanti : AnticonnectedSet (cutGraph G c X u v) X := by
    refine (connectedSet_congr fun x hx y hy => ?_).mp hX
    rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj,
      cutGraph_adj_iff_of_mem hcX hu hv (Or.inr hx) hy]
  have hcomplete : ∀ z ∈ c, VertexComplete G z X → VertexComplete (cutGraph G c X u v) z X :=
    fun z hz hzX x hx => (cutGraph_adj_iff_of_mem hcX hu hv (Or.inl hz) hx).mpr (hzX x hx)
  have hP : IsPathFrom (cutGraph G c X u v) (c.rotate l) v u := isPathFrom_cutGraph hc hhead hlast
  obtain ⟨a, ha, b, hb, -, hlen2, hab, hnab, hAd, hBd⟩ := exists_leap_of_long_odd_path hBerge hP
    hodd (by rw [pathLength.eq_1, List.length_rotate]; omega) hXanti
    (hP.not_vertexComplete_interior_of_only_ends fun z hz hzX =>
      have hzc := List.mem_rotate.mp hz
      (honly z hzc fun x hx =>
        (cutGraph_adj_iff_of_mem hcX hu hv (Or.inl hzc) hx).mp (hzX x hx)).symm)
    (hcomplete v hv hcv) (hcomplete u hu hcu)
  have hiff : ∀ x ∈ X, ∀ (i : ℕ) (hi : i < (c.rotate l).length),
      (cutGraph G c X u v).Adj x ((c.rotate l)[i]'hi) ↔
        (G.deleteEdges {s(u, v)}).Adj x ((c.rotate l)[i]'hi) := fun x hx i hi =>
    cutGraph_adj_iff_deleteEdges (Or.inr hx) (Or.inl (List.mem_rotate.mp (List.getElem_mem hi)))
  exact ⟨a, ha, b, hb, (isPathFrom_hole_deleteEdges hc hhead hlast).isPathList, hlen2, hab,
    fun h => hnab ((cutGraph_adj_iff_deleteEdges (Or.inr ha) (Or.inr hb)).mpr h),
    fun i hi => (hiff a ha i hi).symm.trans (hAd i hi),
    fun i hi => (hiff b hb i hi).symm.trans (hBd i hi)⟩

/-- The graph `G₂` has no odd antihole. -/
private theorem even_length_of_antihole (hG : IsBerge G) (hc : IsHoleList G c)
    (hcX : ∀ w ∈ c, w ∉ X) (hn6 : 6 ≤ c.length) (hu : u ∈ c) (hv : v ∈ c) (huv : G.Adj u v)
    (hcu : VertexComplete G u X) (hcv : VertexComplete G v X) {D : List V}
    (hD : IsHoleList (cutGraph G c X u v)ᶜ D) : Even D.length := by
  by_contra hne
  have h5 : 5 ≤ D.length := by
    have := hD.four_le_length
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hne
    omega
  have hDW : ∀ z ∈ D, z ∈ c ∨ z ∈ X := fun z hz => by_contra fun h =>
    hD.notMem_of_isolated_compl (fun _ hadj => h (mem_of_cutGraph_adj hadj)) hz
  -- `D` contains `u` and `v`, since otherwise it is an antihole of `G`
  obtain ⟨huD, hvD⟩ : u ∈ D ∧ v ∈ D := by
    by_contra h
    refine hne (hG.even_of_isHoleList_compl ((isHoleList_congr fun x hx y hy => ?_).mp hD))
    rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj, cutGraph_adj_iff_of_not_both hDW h hx hy]
  -- without `u` it is an antipath of `G₂` from some `a` to `v`, and `w` comes just before `v`
  have huvc : (cutGraph G c X u v)ᶜ.Adj u v := ⟨huv.ne, fun h => (cutGraph_adj.mp h).2 rfl⟩
  obtain ⟨q, a, hq, hlen, hmem, hadj⟩ := hD.exists_path_minus_vertex_to huD hvD huvc
  obtain ⟨w, hw, hvw⟩ := hq.exists_interior_adj_last (by omega)
  obtain ⟨hwq, hwa, hwv⟩ := hq.mem_interior_iff.mp hw
  have haq : a ∈ q := hq.ends_mem.1
  -- `a` misses `u` and `w` misses `v`, so both are on `C`
  have hmemc : ∀ s ∈ c, VertexComplete G s X → ∀ z ∈ q, (cutGraph G c X u v)ᶜ.Adj s z → z ∈ c :=
    fun s hs hsX z hz h => (hDW z ((hmem z).mp hz).1).resolve_right fun hzX =>
      h.2 ((cutGraph_adj_iff_of_mem hcX hu hv (Or.inl hs) hzX).mpr (hsX z hzX))
  have hac : a ∈ c := hmemc u hu hcu a haq ((hadj a haq).mpr (Or.inl rfl))
  have hwc : w ∈ c := hmemc v hv hcv w hwq hvw
  -- so `u-v-a-w-u` is a cycle of length four in `C`
  have hadjG : ∀ {x y : V}, x ≠ y → ¬ (cutGraph G c X u v)ᶜ.Adj x y → G.Adj x y := fun hxy hn =>
    by_contra fun h => hn ⟨hxy, fun h' => h (cutGraph_adj.mp h').1.1⟩
  have hq2 : 2 ≤ pathLength q := by
    rw [pathLength.eq_1]
    omega
  exact hc.no_four_cycle (by omega) hu hv hac hwc ((hmem a).mp haq).2.symm hwv.symm huv
    (hadjG (hq.ends_ne (by omega)) (hq.not_adj_of_two_le_pathLength hq2)).symm
    (hadjG hwa.symm fun h => hq.not_adj_both_ends (by omega) hwq ⟨h, hvw⟩)
    (hadjG ((hmem w).mp hwq).2.symm fun h => ((hadj w hwq).mp h).elim hwa hwv).symm

/-- If `G₂` has an odd hole, then `X` contains a hat for `C` at `uv`. -/
private theorem exists_hat_of_odd_hole (hG : IsBerge G) (hc : IsHoleList G c)
    (hcX : ∀ w ∈ c, w ∉ X) (hu : u ∈ c) (hv : v ∈ c) (huv : G.Adj u v)
    (hcu : VertexComplete G u X) (hcv : VertexComplete G v X)
    {l : ℕ} (hhead : (c.rotate l).head? = some v) (hlast : (c.rotate l).getLast? = some u)
    {D : List V} (hD : IsHoleList (cutGraph G c X u v) D) (hodd : Odd D.length) :
    ∃ h ∈ X, IsHatForHole G c u v h := by
  have h5 : 5 ≤ D.length := by
    have := hD.four_le_length
    obtain ⟨k, hk⟩ := hodd
    omega
  have hP : IsPathFrom (cutGraph G c X u v) (c.rotate l) v u := isPathFrom_cutGraph hc hhead hlast
  have hDW : ∀ z ∈ D, z ∈ c ∨ z ∈ X := fun z hz => by_contra fun h =>
    hD.notMem_of_isolated (fun _ hadj => h (mem_of_cutGraph_adj hadj)) hz
  -- `D` contains `u` and `v`, since otherwise it is a hole of `G`
  obtain ⟨huD, hvD⟩ : u ∈ D ∧ v ∈ D := by_contra fun h => Nat.not_even_iff_odd.mpr hodd
    (hG.even_of_isHoleList ((isHoleList_congr fun _ hx _ hy =>
      cutGraph_adj_iff_of_not_both hDW h hx hy).mp hD))
  -- `D` meets `X`, since the path `C \ uv` contains no hole
  obtain ⟨x, hxX, hxD⟩ : ∃ x ∈ X, x ∈ D := by
    by_contra h
    push Not at h
    exact hD.false_of_subset_path hP.isPathList fun z hz =>
      List.mem_rotate.mpr ((hDW z hz).resolve_right fun hzX => h z hzX hz)
  have hadjX : ∀ w ∈ c, ∀ y ∈ X, G.Adj w y → (cutGraph G c X u v).Adj w y :=
    fun w hw y hy => (cutGraph_adj_iff_of_mem hcX hu hv (Or.inl hw) hy).mpr
  -- `x` is the only such vertex, since `D` contains no cycle of length four
  have hXuniq : ∀ y ∈ X, y ∈ D → y = x := fun y hy hyD => by_contra fun hne =>
    hD.no_four_cycle h5 huD hxD hvD hyD huv.ne (Ne.symm hne)
      (hadjX u hu x hxX (hcu x hxX)) (hadjX v hv x hxX (hcv x hxX)).symm
      (hadjX v hv y hy (hcv y hy)) (hadjX u hu y hy (hcu y hy)).symm
  -- without `x` it is a path that contains both ends of `C \ uv`, so it contains all of `C`
  obtain ⟨Q, hQ, -, hQmem, hQadj⟩ := hD.exists_path_minus_vertex_of_ne hxD huD hvD huv.ne
    (hadjX u hu x hxX (hcu x hxX)).symm (hadjX v hv x hxX (hcv x hxX)).symm
  obtain ⟨r, -, hr, -⟩ := hP.isPathList.exists_index_of_subpath hQ.isPathList fun z hz =>
    List.mem_rotate.mpr ((hDW z ((hQmem z).mp hz).1).resolve_right fun hzX =>
      ((hQmem z).mp hz).2 (hXuniq z hzX ((hQmem z).mp hz).1))
  have hpos : 0 < (c.rotate l).length := hP.isPathList.length_pos
  have h0 := (hr 0 hpos).mp (by
    rw [getElem_zero_of_head? hhead hpos]
    exact hQ.ends_mem.2)
  have h1 := (hr ((c.rotate l).length - 1) (by omega)).mp (by
    rw [getElem_last_of_getLast? hlast hpos]
    exact hQ.ends_mem.1)
  refine ⟨x, hxX, hc, hu, hv, huv, (hcu x hxX).symm, (hcv x hxX).symm, fun z hz hzu hzv hxz => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((List.mem_rotate (n := l)).mpr hz)
  exact ((hQadj _ ((hr k hk).mpr ⟨by omega, by omega⟩)).mp
    (hadjX _ hz x hxX hxz.symm).symm).elim hzu hzv

/-! ### The main result -/

/-- The result for an edge `uv` such that `v` comes after `u` on `C`. -/
private theorem hat_or_leap_of_rotate [Finite V] (hG : IsBerge G) (hX : AnticonnectedSet G X)
    (hc : IsHoleList G c) (hcX : ∀ w ∈ c, w ∉ X) (hn6 : 6 ≤ c.length) (hu : u ∈ c) (hv : v ∈ c)
    (huv : G.Adj u v) (hcu : VertexComplete G u X) (hcv : VertexComplete G v X)
    (honly : ∀ w ∈ c, VertexComplete G w X → w = u ∨ w = v)
    {l : ℕ} (hhead : (c.rotate l).head? = some v) (hlast : (c.rotate l).getLast? = some u) :
    (∃ h ∈ X, IsHatForHole G c u v h) ∨ (∃ a ∈ X, ∃ b ∈ X, IsLeapForHole G c u v a b) := by
  by_cases hhole : ∀ D, IsHoleList (cutGraph G c X u v) D → Even D.length
  · obtain ⟨a, ha, b, hb, hleap⟩ := exists_leap_of_isBerge hG hX hc hcX hn6 hu hv hcu hcv honly
      hhead hlast (.of_forall_isHoleList hhole fun _ hD =>
        even_length_of_antihole hG hc hcX hn6 hu hv huv hcu hcv hD)
    exact Or.inr ⟨a, ha, b, hb, hc, l, hhead, hlast, hleap⟩
  · push Not at hhole
    obtain ⟨D, hD, hodd⟩ := hhole
    exact Or.inl (exists_hat_of_odd_hole hG hc hcX hu hv huv hcu hcv hhead hlast hD hodd)

/-- Let `G` be Berge, let `X` be anticonnected, and let `C` be a hole off `X` with length more than
four. Let `uv` be an edge of `C` such that `u` and `v` are the only `X`-complete vertices of `C`.
Then `X` contains a hat for `C` at `uv`, or `X` contains a leap for `C` at `uv`. This is statement
2.10 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem hat_or_leap_of_complete_edge [Finite V] (G : SimpleGraph V) (hG : IsBerge G) (X : Set V)
    (hX : AnticonnectedSet G X) (c : List V) (hc : IsHoleList G c)
    (hcX : ∀ w ∈ c, w ∉ X) (hlen : 4 < c.length)
    (u v : V) (hu : u ∈ c) (hv : v ∈ c) (huv : G.Adj u v)
    (hcu : VertexComplete G u X) (hcv : VertexComplete G v X)
    (honly : ∀ w ∈ c, VertexComplete G w X → w = u ∨ w = v) :
    (∃ h ∈ X, IsHatForHole G c u v h) ∨
    (∃ a ∈ X, ∃ b ∈ X, IsLeapForHole G c u v a b ∨ IsLeapForHole G c v u a b) := by
  have hn6 : 6 ≤ c.length := by
    obtain ⟨k, hk⟩ := hG.even_of_isHoleList hc
    omega
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hv
  rcases (hc.adj_iff ha hb).mp huv with h | h
  · obtain ⟨hhead, hlast⟩ := head?_getLast?_rotate_succ c ha hb h
    exact (hat_or_leap_of_rotate hG hX hc hcX hn6 hu hv huv hcu hcv honly hhead hlast).imp_right
      fun ⟨p, hp, q, hq, hleap⟩ => ⟨p, hp, q, hq, Or.inl hleap⟩
  · obtain ⟨hhead, hlast⟩ := head?_getLast?_rotate_succ c hb ha h
    refine (hat_or_leap_of_rotate hG hX hc hcX hn6 hv hu huv.symm hcv hcu
      (fun w hw hwX => (honly w hw hwX).symm) hhead hlast).imp ?_ ?_
    · rintro ⟨x, hxX, -, -, -, -, hxv, hxu, hother⟩
      exact ⟨x, hxX, hc, hu, hv, huv, hxu, hxv, fun z hz hzu hzv => hother z hz hzv hzu⟩
    · rintro ⟨p, hp, q, hq, hleap⟩
      exact ⟨p, hp, q, hq, Or.inr hleap⟩

end PaperLib.PerfectGraph
