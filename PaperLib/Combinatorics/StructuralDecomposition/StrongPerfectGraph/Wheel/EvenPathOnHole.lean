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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Subpaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.TwoPathsHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.K33MinusEdge
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import Mathlib.Tactic.TypeStar

/-!
# Paths of a hole between complete vertices are even

Let `G` be in `F₆`, let `C` be a hole, and let `X` be an anticonnected set. This file shows that a
path `P` of `C` of length more than one, whose ends are `X`-complete and whose internal vertices are
not, has even length.

The first part of the file is about a hole `u-c-d-v-e-f-u` of length six and a set `X` such that `u`
and `v` are `X`-complete. It shows that no antipath from `c` to `d` has all its internal vertices in
`X`. Suppose that there is one, and let `q` be its interior. The antihole `c-q-d-u-v-c` shows that
`q` has odd length. So `e` and `f` have nonneighbours in `q`, since otherwise they would close
`c-q-d` to an odd antihole. We may take `q` as short as possible, also with the edge `ef` in place
of `cd`. Then `e` and `f` each have exactly one nonneighbour in `q`, at the two ends of `q`. If `q`
has more than two vertices, then three antipaths form a long prism in the complement. Otherwise the
eight vertices induce the line graph of `K₃,₃` minus an edge or a double diamond. None of these
occurs in `F₆`.

Now suppose that `P` has odd length. The result on odd paths with complete ends says that `P` has
length three and that some antipath with interior in `X` joins its two internal vertices. The other
path `R` of `C` between the ends of `P` has odd length too, since holes are even. It has no internal
`X`-complete vertex, because such a vertex would have a neighbour in the interior of `P`. So `R`
also has length three, and `C` has length six. This contradicts the first part.

## Main results

* `even_pathLength_of_complete_ends_on_hole`: the path has even length

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 15.5)
-/

public section

namespace PaperLib.PerfectGraph

/-! ### Holes of length six -/

section SixVertexHole

variable {V : Type*} {G : SimpleGraph V} {u c d v e f r s : V} {q : List V}

/-- The list `u-c-d-v-e-f-u` is a hole of length six, and `c-q-d` is an antipath, where `q` goes
from `r` to `s`. The two vertices `u` and `v` are complete to `q`. -/
private structure SixHoleAntipath (G : SimpleGraph V) (u c d v e f : V) (q : List V) (r s : V) :
    Prop where
  /-- The six vertices form a hole. -/
  isHoleList : IsHoleList G [u, c, d, v, e, f]
  /-- The vertex `u` is complete to `q`. -/
  complete_left : VertexComplete G u {z | z ∈ q}
  /-- The vertex `v` is complete to `q`. -/
  complete_right : VertexComplete G v {z | z ∈ q}
  /-- The list `q` is an antipath from `r` to `s`. -/
  isAntipathFrom : IsAntipathFrom G q r s
  /-- The only nonneighbour of `c` in `q` is `r`. -/
  compl_adj_first : ∀ z ∈ q, (Gᶜ.Adj c z ↔ z = r)
  /-- The only nonneighbour of `d` in `q` is `s`. -/
  compl_adj_last : ∀ z ∈ q, (Gᶜ.Adj d z ↔ z = s)

namespace SixHoleAntipath

/-- The vertex `c` is complete to `q` without `r`. -/
private theorem complete_first (h : SixHoleAntipath G u c d v e f q r s) (hcq : c ∉ q) :
    VertexComplete G c ({z | z ∈ q} \ {r}) :=
  fun z hz => by_contra fun hn => hz.2 ((h.compl_adj_first z hz.1).mp
    ⟨fun he => hcq (he ▸ hz.1), hn⟩)

/-- The vertex `d` is complete to `q` without `s`. -/
private theorem complete_last (h : SixHoleAntipath G u c d v e f q r s) (hdq : d ∉ q) :
    VertexComplete G d ({z | z ∈ q} \ {s}) :=
  fun z hz => by_contra fun hn => hz.2 ((h.compl_adj_last z hz.1).mp
    ⟨fun he => hdq (he ▸ hz.1), hn⟩)

/-- No vertex of the hole lies on `q`, since no vertex of the hole is adjacent to both `u` and
`v`. -/
private theorem notMem (h : SixHoleAntipath G u c d v e f q r s) :
    ∀ x ∈ [u, c, d, v, e, f], x ∉ q := by
  obtain ⟨-, hud, huv, hue, hcv, -, -, -, -, hvf⟩ := h.isHoleList.adj_of_six
  intro x hx hxq
  have hxu := h.complete_left x hxq
  have hxv := h.complete_right x hxq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [G.irrefl hxu, hcv.2 hxv.symm, hud.2 hxu, G.irrefl hxv, hue.2 hxu, hvf.2 hxv]

/-- The antipath `q` has odd length, since `c-q-d-u-v-c` is an antihole. -/
private theorem odd_pathLength (h : SixHoleAntipath G u c d v e f q r s) (hG : InF6 G) :
    Odd (pathLength q) := by
  obtain ⟨-, hud, huv, -, hcv, -⟩ := h.isHoleList.adj_of_six
  have hr := (h.compl_adj_first r h.isAntipathFrom.ends_mem.1).mpr rfl
  have hs := (h.compl_adj_last s h.isAntipathFrom.ends_mem.2).mpr rfl
  obtain ⟨⟨huc, hcd, hdv, -⟩, -⟩ := h.isHoleList.adj_of_six
  have hR : IsAntipathFrom G [d, u, v, c] d c :=
    ⟨isPathList_four_iff.mpr ⟨hud.symm, huv, hcv.symm, fun h => h.2 hdv, fun h => h.2 hcd.symm,
    fun h => h.2 huc⟩, rfl, rfl⟩
  have heven := even_add_pathLength_of_antipaths_missing_ends hG.isBerge h.isAntipathFrom
    (fun _ hz => hz) hR
    (by simp only [interior, List.tail_cons, List.dropLast_cons_cons, List.dropLast_singleton,
          List.mem_pair, forall_eq_or_imp, forall_eq]
        exact ⟨h.complete_left, h.complete_right⟩)
    (h.complete_first (h.notMem c (by simp))) (h.complete_last (h.notMem d (by simp)))
    hr.2 hs.2 (by simp)
  rw [show pathLength [d, u, v, c] = 3 from rfl] at heven
  exact Nat.not_even_iff_odd.mp fun h => by rw [Nat.even_iff] at h heven; omega

/-- A vertex `w` other than `c` and `d` that is adjacent to neither of them has a nonneighbour in
`q`. Otherwise `w-c-q-d-w` is an odd antihole. -/
private theorem not_complete (h : SixHoleAntipath G u c d v e f q r s) (hG : InF6 G) {w : V}
    (hwc : Gᶜ.Adj c w) (hwd : Gᶜ.Adj d w) : ¬ VertexComplete G w {z | z ∈ q} := by
  obtain ⟨⟨-, hcd, -⟩, -⟩ := h.isHoleList.adj_of_six
  have hr := (h.compl_adj_first r h.isAntipathFrom.ends_mem.1).mpr rfl
  have hs := (h.compl_adj_last s h.isAntipathFrom.ends_mem.2).mpr rfl
  exact fun hw => Nat.not_even_iff_odd.mpr (h.odd_pathLength hG)
    (even_pathLength_of_adjacent_missing_ends hG.isBerge h.isAntipathFrom (fun _ hz => hz)
      (h.complete_first (h.notMem c (by simp))) (h.complete_last (h.notMem d (by simp)))
      hr.2 hs.2 hcd hw (fun ha => hwc.2 ha.symm) (fun ha => hwd.2 ha.symm))

/-- Suppose that `x` and `y` are adjacent, are nonadjacent to `c` and `d`, and that their only
nonneighbours in `q` are `r` and `s`. If `q` has at least three vertices, then the antipaths `q`,
`c-y` and `x-d` form a long prism in the complement. -/
private theorem length_le_two (h : SixHoleAntipath G u c d v e f q r s) (hG : InF6 G) {x y : V}
    (hxy : G.Adj x y) (hcx : Gᶜ.Adj c x) (hcy : Gᶜ.Adj c y) (hdx : Gᶜ.Adj d x) (hdy : Gᶜ.Adj d y)
    (hx : ∀ z ∈ q, (Gᶜ.Adj x z ↔ z = r)) (hy : ∀ z ∈ q, (Gᶜ.Adj y z ↔ z = s)) :
    q.length ≤ 2 := by
  obtain ⟨⟨-, hcd, -⟩, -⟩ := h.isHoleList.adj_of_six
  by_contra! h3
  have hrs : r ≠ s := h.isAntipathFrom.ends_ne (by rw [pathLength]; omega)
  have hpair : ∀ {a b : V}, a ≠ b → (∀ z ∈ q, (Gᶜ.Adj a z ↔ z = r)) →
      (∀ z ∈ q, (Gᶜ.Adj b z ↔ z = s)) → ∀ z ∈ q, ∀ w ∈ [a, b],
        (Gᶜ.Adj z w ↔ (z = r ∧ w = a) ∨ (z = s ∧ w = b)) := by
    intro a b hab ha hb z hz w hw
    rw [Gᶜ.adj_comm]
    rcases List.mem_pair.mp hw with rfl | rfl
    · simp [ha z hz, hab]
    · simp [hb z hz, hab.symm]
  refine hG.not_isLongPrism_compl ⟨_, _, _, isPrism_of_paths hrs hcy.ne hdx.ne'
    h.isAntipathFrom (isPathFrom_pair hcy) (isPathFrom_pair hdx.symm)
    (hpair hcy.ne h.compl_adj_first hy) (hpair hdx.ne' hx h.compl_adj_last) ?_, 0,
    show 1 < pathLength q by rw [pathLength]; omega⟩
  intro z hz w hw
  rcases List.mem_pair.mp hz with rfl | rfl <;> rcases List.mem_pair.mp hw with rfl | rfl
  · simp [hcx]
  · simp [hcd, hdx.ne, hcy.ne]
  · simp [hxy.symm, hdx.ne', hcy.ne', hxy.ne']
  · simp [hdy.symm]

/-- The last case, in which `q` is an edge `r-s` of the complement. The eight vertices induce the
line graph of `K₃,₃` minus an edge if `e` is nonadjacent to `r`, and a double diamond if `e` is
nonadjacent to `s`. -/
private theorem false_of_length_two (h : SixHoleAntipath G u c d v e f q r s) (hG : InF6 G)
    (hq : q.length = 2) (hef : (Gᶜ.Adj e r ∧ G.Adj e s ∧ Gᶜ.Adj f s ∧ G.Adj f r) ∨
      (Gᶜ.Adj e s ∧ G.Adj e r ∧ Gᶜ.Adj f r ∧ G.Adj f s)) : False := by
  have hends := h.isAntipathFrom.ends_mem
  have hrs : Gᶜ.Adj r s :=
    h.isAntipathFrom.adj_ends_iff.mpr (by rw [pathLength, hq])
  have hcs := h.complete_first (h.notMem c (by simp)) s ⟨hends.2, hrs.ne'⟩
  have hdr := h.complete_last (h.notMem d (by simp)) r ⟨hends.1, hrs.ne⟩
  have hcr := (h.compl_adj_first r hends.1).mpr rfl
  have hds := (h.compl_adj_last s hends.2).mpr rfl
  have hur := h.complete_left r hends.1
  have hus := h.complete_left s hends.2
  have hvr := h.complete_right r hends.1
  have hvs := h.complete_right s hends.2
  rcases hef with ⟨her, hes, hfs, hfr⟩ | ⟨hes, her, hfr, hfs⟩
  · exact hG.false_of_isHoleList_six h.isHoleList hur hus hvr hvs hrs.2 ⟨hcs, hcr.2⟩ ⟨hdr, hds.2⟩
      (Or.inl ⟨hes, her.2, hfr, hfs.2⟩)
  · exact hG.false_of_isHoleList_six h.isHoleList hur hus hvr hvs hrs.2 ⟨hcs, hcr.2⟩ ⟨hdr, hds.2⟩
      (Or.inr ⟨her, hes.2, hfs, hfr.2⟩)

end SixHoleAntipath

/-- A hole of length six with such an antipath does not occur in `F₆`. Take a shortest antipath
`S` inside `q` between nonneighbours of `e` and `f`. If `S` is shorter than `q`, we exchange the
edges `cd` and `ef`. Otherwise `S` is `q` in one of the two directions. -/
private theorem SixHoleAntipath.false (hG : InF6 G)
    (h : SixHoleAntipath G u c d v e f q r s) : False := by
  induction hn : q.length using Nat.strong_induction_on generalizing u c d v e f q r s with
  | _ n ih =>
  obtain ⟨⟨huc, hcd, hdv, hve, hef, hfu⟩, hud, huv, hue, hcv, hce, hcf, hde, hdf, hvf⟩ :=
    h.isHoleList.adj_of_six
  obtain ⟨T, hT,
    hTq⟩ := h.isAntipathFrom.isAntipathList.anticonnectedSet_setOf_mem.exists_antipath_interior_in
    (h.not_complete hG hce hde) (h.not_complete hG hcf hdf)
  obtain ⟨x, y, hS, hx, hy⟩ := hT.exists_interior_ends (hT.three_le_length_of_adj hef)
  obtain ⟨k, hk, -, hSq⟩ := h.isAntipathFrom.isPathList.exists_index_of_subpath hS.isPathList hTq
  rcases Nat.lt_or_ge (interior T).length n with hlt | hge
  · exact ih _ hlt ⟨h.isHoleList.rotate 3, fun z hz => h.complete_right z (hTq z hz),
      fun z hz => h.complete_left z (hTq z hz), hS, hx, hy⟩ rfl
  · have hSn : (interior T).length = q.length := by omega
    have hk0 : k = 0 := by omega
    rw [hSn, hk0, List.drop_zero, List.take_length] at hSq
    have hset : ∀ z, z ∈ interior T ↔ z ∈ q := fun z => by
      rcases hSq with hSq | hSq
      exacts [by rw [hSq], by rw [← hSq, List.mem_reverse]]
    have hodd := h.odd_pathLength hG
    rw [pathLength, Nat.odd_iff] at hodd
    have hrs : r ≠ s := h.isAntipathFrom.ends_ne (by rw [pathLength]; omega)
    have hends := h.isAntipathFrom.ends_mem
    have hadj : ∀ w ∈ [u, c, d, v, e, f], ∀ z ∈ q, ¬ Gᶜ.Adj w z → G.Adj w z := fun w hw z hz hn =>
      by_contra fun hwz => hn ⟨fun he => h.notMem w hw (he ▸ hz), hwz⟩
    simp only [hset] at hx hy
    obtain ⟨hr, hs⟩ := hends
    rcases hS.ends_eq_of_vertex_set_eq h.isAntipathFrom hset with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hle := h.length_le_two hG hef hce hcf hde hdf hx hy
      refine h.false_of_length_two hG (by omega)
        (Or.inl ⟨(hx _ hr).mpr rfl, ?_, (hy _ hs).mpr rfl, ?_⟩)
      · exact hadj e (by simp) _ hs fun ha => hrs ((hx _ hs).mp ha).symm
      · exact hadj f (by simp) _ hr fun ha => hrs ((hy _ hr).mp ha)
    · have hle := h.length_le_two hG hef.symm hcf hce hdf hde hy hx
      refine h.false_of_length_two hG (by omega)
        (Or.inr ⟨(hx _ hs).mpr rfl, ?_, (hy _ hr).mpr rfl, ?_⟩)
      · exact hadj e (by simp) _ hr fun ha => hrs ((hx _ hr).mp ha)
      · exact hadj f (by simp) _ hs fun ha => hrs ((hy _ hs).mp ha).symm

/-- Let `G` be in `F₆`, let `u-c-d-v-e-f-u` be a hole of length six, and let `u` and `v` be
`X`-complete. Then no antipath from `c` to `d` has its interior in `X`. -/
private theorem false_of_six_hole_antipath (hG : InF6 G)
    (hC : IsHoleList G [u, c, d, v, e, f]) {X : Set V} (hu : VertexComplete G u X)
    (hv : VertexComplete G v X) {Q : List V} (hQ : IsAntipathFrom G Q c d)
    (hQX : ∀ z ∈ interior Q, z ∈ X) : False := by
  obtain ⟨⟨-, hcd, -⟩, -⟩ := hC.adj_of_six
  obtain ⟨r, s, hq, hr, hs⟩ := hQ.exists_interior_ends (hQ.three_le_length_of_adj hcd)
  exact SixHoleAntipath.false hG
    ⟨hC, fun z hz => hu z (hQX z hz), fun z hz => hv z (hQX z hz), hq, hr, hs⟩

end SixVertexHole

/-! ### Holes of any length -/

/-- Let `G` be in `F₆`, let `C` be a hole, and let `X` be anticonnected. Let `P` be a path from `u`
to `v` of length more than one with all its vertices on `C`. If `u` and `v` are `X`-complete and no
internal vertex of `P` is, then `P` has even length. This is statement 15.5 of Chudnovsky,
Robertson, Seymour and Thomas (2006). -/
theorem even_pathLength_of_complete_ends_on_hole {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : InF6 G) {C : List V} (hC : IsHoleList G C) {X : Set V} (hX : AnticonnectedSet G X)
    {P : List V} {u v : V} (hP : IsPathFrom G P u v) (hPC : ∀ x ∈ P, x ∈ C) (h2 : 2 ≤ pathLength P)
    (hu : VertexComplete G u X) (hv : VertexComplete G v X)
    (hPX : ∀ w ∈ interior P, ¬ VertexComplete G w X) : Even (pathLength P) := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  have huv := hP.ends_ne (by omega)
  have hnadj := hP.not_adj_of_two_le_pathLength h2
  obtain ⟨R, hR, hCR, hPR, hlen⟩ := hC.exists_complementary_path hP hPC huv hnadj
  have h3 := hR.three_le_length_of_not_adj huv hnadj
  have hRP : ∀ w ∈ interior R, w ∉ P := fun w hw hwP => by
    obtain ⟨hwR, hwu, hwv⟩ := hR.mem_interior_iff.mp hw
    exact (hPR w hwP hwR).elim hwu hwv
  have hanti : ∀ w ∈ interior R, ∀ z ∈ interior P, ¬ G.Adj w z := fun w hw z hz =>
    not_adj_interior_of_mem (Or.inr hC) hP.isPathList hPC
      ((hCR w).mpr (Or.inr (interior_subset hw))) (hRP w hw) hz
  have hRX : ∀ w ∈ interior R, ¬ VertexComplete G w X := fun w hw hwX => by
    obtain ⟨z, hz, hwz⟩ := exists_interior_adj_of_odd_path hG.isBerge hP hodd h2 hX hPX hu hv hwX
    exact hanti w hw z hz hwz
  have hRodd : Odd (pathLength R) := by
    have := hG.isBerge.even_of_isHoleList hC
    rw [Nat.odd_iff] at hodd ⊢
    rw [Nat.even_iff] at this
    omega
  have hhole := (hP.isHoleList_append_interior_reverse hR (hP.three_le_length_of_not_adj huv hnadj)
    (fun x hx hxR => hRP x hxR (interior_subset hx)) fun x hx y hy h => hanti y hy x hx h.symm).1
  obtain ⟨c, d, rfl, Q, hQ, -, hQX⟩ :=
    exists_odd_antipath_of_odd_path hG.toInF5 hP hodd h2 hX hPX hu hv
  obtain ⟨f, e, rfl, -⟩ :=
    exists_odd_antipath_of_odd_path hG.toInF5 hR hRodd (by rw [pathLength]; omega) hX hRX hu hv
  exact false_of_six_hole_antipath hG hhole hu hv hQ hQX

end PaperLib.PerfectGraph
