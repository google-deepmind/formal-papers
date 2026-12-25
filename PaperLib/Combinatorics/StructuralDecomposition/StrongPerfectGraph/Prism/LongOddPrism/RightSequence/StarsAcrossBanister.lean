/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Adjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Subpaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.ComplementEnlargement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.StarAntipath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.OddRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.LeapPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddPathLeap

/-!
# An antipath between stars that both ends of the banister see

Let `a₀-R₀-b₀` be the banister of a strongly maximal staircase, and let `T` be an antipath from a
left-star `r` to a right-star `s` whose interior is complete to `A ∪ B`. Suppose that `a₀` and `b₀`
are complete to `T`. The path `R₀` has odd length and no interior vertex complete to `T`, so the
theorem of Roussel and Rubio gives a leap in `T` or an antipath across `R₀`. In both cases `r` and
`s` are nonadjacent, and vertices in the interior of `R₀` join them by an odd path.

## Main results

* `StronglyMaximalStaircase.exists_odd_path_of_star_antipath`: the path from `r` to `s`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ r s : V} {R₀ T : List V}

/-- Let `T` be an antipath from a left-star `r` to a right-star `s`, and let the ends `a₀` and `b₀`
of the banister be complete to `T`. Then no interior vertex of the banister is complete to `T`.
Otherwise this vertex has a neighbour on the odd path that goes from `a₀` through a rung to `b₀`. -/
private theorem not_vertexComplete_of_mem_interior [Finite V] (hG : IsBerge G)
    (heven : ¬ ∃ s t R, IsEvenPrism G s t R)
    (hK : IsStaircase G A C B a₀ R₀ b₀) (hr : IsLeftStar G A C B r) (hs : IsRightStar G A C B s)
    (hT : IsAntipathFrom G T r s) (ha₀ : VertexComplete G a₀ {z | z ∈ T})
    (hb₀ : VertexComplete G b₀ {z | z ∈ T}) {v : V} (hv : v ∈ interior R₀) :
    ¬ VertexComplete G v {z | z ∈ T} := by
  intro hvT
  have hban := hK.isBanister
  have hR₀ := hK.three_le_length
  obtain ⟨a, ha⟩ := hK.stepConnected.left_nonempty
  obtain ⟨a₁, R, b, hR, -⟩ := hK.stepConnected.exists_rung a (Or.inl (Or.inl ha))
  have hodd := odd_pathLength_cons_append_singleton a₀ b₀
    ((odd_rungs_and_odd_banister G hG heven A C B hK.stepConnected a₀ b₀ R₀ hban).1 a₁ R b hR)
  obtain ⟨hrT, hsT⟩ := hT.ends_mem
  have hnadj := hban.isPathFrom.not_adj_of_two_le_pathLength (by omega)
  have hP := hban.isPathFrom_across_rung hR hnadj
  have hRT : ∀ w ∈ interior (a₀ :: (R ++ [b₀])), ¬ VertexComplete G w {z | z ∈ T} := by
    intro w hw hwT
    rw [interior_cons_append_singleton] at hw
    rcases hR.mem_strip w hw with (hwA | hwB) | hwC
    · exact hs.anticomplete w (Or.inl hwA) (hwT s hsT).symm
    · exact hr.anticomplete w (Or.inl hwB) (hwT r hrT).symm
    · exact hs.anticomplete w (Or.inr hwC) (hwT s hsT).symm
  obtain ⟨w, hw, hvw⟩ := exists_interior_adj_of_odd_path hG hP hodd
    (hP.two_le_pathLength_of_odd_of_not_adj hodd hnadj)
    hT.isAntipathList.anticonnectedSet_setOf_mem hRT ha₀ hb₀ hvT
  rw [interior_cons_append_singleton] at hw
  exact hban.interior_anticomplete hv (hR.mem_strip w hw) hvw

/-- Suppose that two adjacent interior vertices `x` and `y` of the banister of a strongly maximal
staircase miss exactly the ends `r` and `s` of `T`, in this order. If `r` and `s` are nonadjacent,
then `r-y-x-s` is a path. Otherwise `C` is empty, and `x` and `y` enlarge the staircase in the
complement. -/
private theorem exists_odd_path_of_adj_pair [Finite V] (hG : IsBerge G)
    (heven : ¬ ∃ s t R, IsEvenPrism G s t R)
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀) (hr : IsLeftStar G A C B r)
    (hs : IsRightStar G A C B s) (hT : IsAntipathFrom G T r s)
    (hint : ∀ z ∈ interior T, VertexComplete G z (A ∪ B)) (hrs : r ≠ s) {x y : V}
    (hx : x ∈ interior R₀) (hy : y ∈ interior R₀) (hxy : G.Adj x y) (hxT : SeesOnly Gᶜ T r x)
    (hyT : SeesOnly Gᶜ T s y) :
    ¬ G.Adj r s ∧
      ∃ P, IsPathFrom G P r s ∧ Odd (pathLength P) ∧ ∀ z ∈ interior P, z ∈ interior R₀ := by
  have hban := hK.isBanister
  obtain ⟨hrT, hsT⟩ := hT.ends_mem
  have hodd := odd_pathLength_of_star_antipath hG hK.stepConnected hr hs hT hint
  by_cases hrs' : ¬ G.Adj r s
  · have hxr := ((hxT.adj_iff r hrT).mpr rfl).2
    have hys := ((hyT.adj_iff s hsT).mpr rfl).2
    have hxs := adj_of_not_compl_adj (ne_of_mem_of_not_mem hsT hxT.notMem).symm fun h' =>
      hrs ((hxT.adj_iff s hsT).mp h').symm
    have hyr := adj_of_not_compl_adj (ne_of_mem_of_not_mem hrT hyT.notMem).symm fun h' =>
      hrs ((hyT.adj_iff r hrT).mp h')
    refine ⟨hrs', [r, y, x, s], ⟨isPathList_four_iff.mpr
      ⟨hyr.symm, hxy.symm, hxs, fun h => hxr h.symm, hrs', hys⟩, rfl, rfl⟩, (by decide : Odd 3),
      fun z hz => ?_⟩
    rcases List.mem_pair.mp hz with rfl | rfl
    exacts [hy, hx]
  · exfalso
    have hT3 : 3 ≤ pathLength T := by
      have h2 := hT.three_le_length_of_adj (not_not.mp hrs')
      rw [pathLength] at hodd ⊢
      obtain ⟨k, hk⟩ := hodd
      omega
    obtain rfl := middle_empty_of_star_antipath hG heven hK.stepConnected hban hr hs hT
      (by omega) hint
    exact hK.false_of_banister_pair hr hs hT hT3 hint hban hx hy hxy hxT.adj_iff hyT.adj_iff

/-- Let `(A, C, B)` with the banister `a₀-R₀-b₀` be a strongly maximal staircase in a Berge graph
with no even prism. Let `T` be an antipath from a left-star `r` to a right-star `s` whose interior
is complete to `A ∪ B`, and suppose that `a₀` and `b₀` are complete to `T`. Then `r` and `s` are
nonadjacent, and some odd path from `r` to `s` has its interior in the interior of `R₀`. -/
theorem StronglyMaximalStaircase.exists_odd_path_of_star_antipath [Finite V] (hG : IsBerge G)
    (heven : ¬ ∃ s t R, IsEvenPrism G s t R)
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀) (hr : IsLeftStar G A C B r)
    (hs : IsRightStar G A C B s) (hT : IsAntipathFrom G T r s)
    (hint : ∀ z ∈ interior T, VertexComplete G z (A ∪ B))
    (ha₀ : VertexComplete G a₀ {z | z ∈ T}) (hb₀ : VertexComplete G b₀ {z | z ∈ T}) :
    ¬ G.Adj r s ∧
      ∃ P, IsPathFrom G P r s ∧ Odd (pathLength P) ∧ ∀ z ∈ interior P, z ∈ interior R₀ := by
  have hban := hK.isBanister
  have hS := hK.stepConnected
  have hR₀ := hK.three_le_length
  have hodd := (odd_rungs_and_odd_banister G hG heven A C B hS a₀ b₀ R₀ hban).2
  obtain ⟨a, ha⟩ := hS.left_nonempty
  obtain ⟨b, hb⟩ := hS.right_nonempty
  -- the vertices of `T` other than `s` see `a`, and the vertices of `T` other than `r` see `b`
  have hTa : ∀ z ∈ T, z ≠ s → G.Adj a z := fun z hz hzs => by
    by_cases hzr : z = r
    · exact hzr ▸ (hr.complete a ha).symm
    · exact (hint z (hT.mem_interior_iff.mpr ⟨hz, hzr, hzs⟩) a (Or.inl ha)).symm
  have hTb : ∀ z ∈ T, z ≠ r → G.Adj b z := fun z hz hzr => by
    by_cases hzs : z = s
    · exact hzs ▸ (hs.complete b hb).symm
    · exact (hint z (hT.mem_interior_iff.mpr ⟨hz, hzr, hzs⟩) b (Or.inr hb)).symm
  have hrs : r ≠ s := fun h => hr.anticomplete b (Or.inl hb) (h ▸ hs.complete b hb)
  have hna : ∀ w ∈ interior R₀, ¬ G.Adj w a := fun w hw =>
    hban.interior_anticomplete hw (Or.inl (Or.inl ha))
  have hnb : ∀ w ∈ interior R₀, ¬ G.Adj w b := fun w hw =>
    hban.interior_anticomplete hw (Or.inl (Or.inr hb))
  rcases leap_or_short_antipath_of_odd_path hG hban.isPathFrom hodd (by omega)
    hT.isAntipathList.anticonnectedSet_setOf_mem
    (fun v hv => not_vertexComplete_of_mem_interior hG heven hK.toIsStaircase hr hs hT ha₀ hb₀ hv)
    ha₀ hb₀ with ⟨h5, u, hu, v, hv, hleap⟩ | ⟨-, c, d, hcd, q, hq, hqodd, hqT⟩
  · have hleapLen := hleap.pathLength_eq
    have hP := hleap.isPathFrom
    have hPodd := hleapLen ▸ hodd
    have hnadj := hP.not_adj_of_two_le_pathLength (hleapLen ▸ by omega)
    have hcommon : ∀ y ∈ A ∪ B, G.Adj y u → ¬ G.Adj y v := fun y hy hyu hyv =>
      Nat.not_even_iff_odd.mpr hPodd (even_pathLength_of_common_neighbour hG hP hnadj hyu hyv
        fun w hw h => by
          rw [interior_cons_append_singleton] at hw
          exact hban.interior_anticomplete hw (Or.inl hy) h.symm)
    have hs' : u = s ∨ v = s := by
      by_contra! h
      exact hcommon a (Or.inl ha) (hTa u hu h.1) (hTa v hv h.2)
    have hr' : u = r ∨ v = r := by
      by_contra! h
      exact hcommon b (Or.inr hb) (hTb u hu h.1) (hTb v hv h.2)
    rcases hr' with rfl | rfl
    · obtain rfl := hs'.resolve_left hrs
      exact ⟨hnadj, _, hP, hPodd, fun z hz => by rwa [interior_cons_append_singleton] at hz⟩
    · obtain rfl := hs'.resolve_right hrs
      exact ⟨fun h => hnadj h.symm, _, hP.reverse, by rwa [pathLength_reverse],
        fun z hz => by rwa [mem_interior_reverse, interior_cons_append_singleton] at hz⟩
  · have hc : c ∈ interior R₀ := by simp [hcd]
    have hd : d ∈ interior R₀ := by simp [hcd]
    have hadj := hban.isPathFrom.isPathList.adj_of_interior_eq_pair hcd
    -- `T` contains no interior vertex of `R₀`, because each of its vertices sees `a` or `b`
    have hTR : ∀ w ∈ interior R₀, w ∉ T := fun w hw hwT => by
      by_cases hwr : w = r
      · exact hna w hw (hTa w hwT (hwr ▸ hrs)).symm
      · exact hnb w hw (hTb w hwT hwr).symm
    -- a vertex of the strip that sees the interior of `q` closes `q` to an antihole of odd length
    have hclose : ∀ y ∈ A ∪ B ∪ C, ¬ ∀ z ∈ interior q, G.Adj y z := fun y hy hyq =>
      Nat.not_even_iff_odd.mpr hqodd (even_pathLength_of_common_neighbour hG.compl hq
        (fun h => h.2 hadj)
        ⟨fun h => hban.notMem c (interior_subset hc) (h ▸ hy),
          fun h => hban.interior_anticomplete hc hy h.symm⟩
        ⟨fun h => hban.notMem d (interior_subset hd) (h ▸ hy),
          fun h => hban.interior_anticomplete hd hy h.symm⟩ fun z hz h => h.2 (hyq z hz))
    have hrq : r ∈ interior q := by_contra fun h => hclose b (Or.inl (Or.inr hb)) fun z hz =>
      hTb z (hqT z hz) fun he => h (he ▸ hz)
    have hsq : s ∈ interior q := by_contra fun h => hclose a (Or.inl (Or.inl ha)) fun z hz =>
      hTa z (hqT z hz) fun he => h (he ▸ hz)
    rcases hT.adj_ends_of_interior_subset hq hqT hrq hsq with h | h
    · exact exists_odd_path_of_adj_pair hG heven hK hr hs hT hint hrs hc hd hadj
        ⟨hTR c hc, fun z hz => (h z hz).1⟩ ⟨hTR d hd, fun z hz => (h z hz).2⟩
    · exact exists_odd_path_of_adj_pair hG heven hK hr hs hT hint hrs hd hc hadj.symm
        ⟨hTR d hd, fun z hz => (h z hz).2⟩ ⟨hTR c hc, fun z hz => (h z hz).1⟩

end PaperLib.PerfectGraph
