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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.ComplementEnlargement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.OddRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.AntipathAcrossPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import Mathlib.Tactic.TypeStar

/-!
# An odd antipath from a left-star to a right-star

Let `T` be an antipath from a left-star `r` to a right-star `s` of a step-connected strip
`(A, C, B)`, and let the interior vertices of `T` be complete to `A ∪ B`. In a Berge graph the
length of `T` is odd. Now suppose the length is at least two and there is no even prism. If the
strip has a banister, then `C` is empty. If the strip belongs to a strongly maximal staircase, then
no vertex of a banister that starts at `r` is complete to the other vertices of `T`, except possibly
its last vertex. Otherwise the start of the banister gives two vertices that enlarge the staircase
in the complement.

## Main results

* `IsLeftStar.odd_pathLength_of_antipath`: an antipath from a left-star to a vertex `v` has odd
  length, if its interior is complete to two nonadjacent vertices of `A` and `B`, and `v` sees only
  the second one
* `odd_pathLength_of_star_antipath`: an antipath from a left-star to a right-star as above has odd
  length
* `middle_empty_of_star_antipath`: the set `C` is empty
* `StronglyMaximalStaircase.not_complete_of_star_antipath`: no vertex of the banister but its last
  one is complete to the antipath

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

/-- Let `T` be an antipath in a Berge graph from a left-star `r` to `v`, and let `x ∈ A` and `y ∈ B`
be nonadjacent and complete to the interior of `T`. If `v` sees `y` and misses `x`, then `T` has odd
length, because `x`, `y` and `T` form an antihole. -/
theorem IsLeftStar.odd_pathLength_of_antipath (hG : IsBerge G) (hr : IsLeftStar G A C B r)
    {v x y : V} (hT : IsAntipathFrom G T r v) (hx : x ∈ A) (hy : y ∈ B) (hxy : ¬ G.Adj x y)
    (hxv : ¬ G.Adj x v) (hyv : G.Adj y v) (hxT : ∀ z ∈ interior T, G.Adj x z)
    (hyT : ∀ z ∈ interior T, G.Adj y z) : Odd (pathLength T) := by
  have hry : ¬ G.Adj r y := hr.anticomplete y (Or.inl hy)
  have hrx := hr.complete x hx
  exact odd_pathLength_of_two_witnesses hG (X := {z | z ∈ interior T}) hT (fun _ hz => hz)
    hyT hxT (fun h => hxy h.symm) (fun h => hry h.symm) hyv hxv hrx.symm

/-- In a Berge graph, an antipath from a left-star to a right-star has odd length if its interior is
complete to `A ∪ B`. -/
theorem odd_pathLength_of_star_antipath (hG : IsBerge G) (hS : StepConnected G A C B)
    (hr : IsLeftStar G A C B r) (hs : IsRightStar G A C B s) (hT : IsAntipathFrom G T r s)
    (hint : ∀ z ∈ interior T, VertexComplete G z (A ∪ B)) : Odd (pathLength T) := by
  obtain ⟨x, hx⟩ := hS.left_nonempty
  obtain ⟨y, hy, hxy⟩ := hS.exists_not_adj_right hx
  exact hr.odd_pathLength_of_antipath hG hT hx hy hxy
    (fun h => hs.anticomplete x (Or.inl hx) h.symm) (hs.complete y hy).symm
    (fun z hz => (hint z hz x (Or.inl hx)).symm) fun z hz => (hint z hz y (Or.inr hy)).symm

/-- Let `(A, C, B)` be a step-connected strip with a banister in a Berge graph with no even prism.
If some antipath of length at least two goes from a left-star `r` to a right-star `s` and its
interior is complete to `A ∪ B`, then `C` is empty. Otherwise take a rung through a vertex of `C`.
It has odd length, so by the theorem of Roussel and Rubio some interior vertex of it is complete to
the interior of the antipath. This vertex misses `r` and `s`, so the antipath has even length. -/
theorem middle_empty_of_star_antipath [Finite V] (hG : IsBerge G)
    (hprism : ¬ ∃ a b R, IsEvenPrism G a b R)
    (hS : StepConnected G A C B) (hban : IsBanister G A C B a₀ R₀ b₀) (hr : IsLeftStar G A C B r)
    (hs : IsRightStar G A C B s) (hT : IsAntipathFrom G T r s) (hT2 : 2 ≤ pathLength T)
    (hint : ∀ z ∈ interior T, VertexComplete G z (A ∪ B)) : C = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun c hc => ?_
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hcR₁⟩ := hS.exists_step_first (Or.inr hc)
  have h₁ := hstep.rung₁
  have hab : ¬ G.Adj a₁ b₁ := fun h => by
    have hR₁ := h₁.isPathFrom.eq_pair_of_length_one (h₁.isPathFrom.adj_ends_iff.mp h)
    rw [hR₁, List.mem_pair] at hcR₁
    exact hcR₁.elim (hS.disjoint_left_middle.symm.ne_of_mem hc h₁.left_mem)
      (hS.disjoint_right_middle.symm.ne_of_mem hc h₁.right_mem)
  have hR₁odd := (odd_rungs_and_odd_banister G hG hprism A C B hS a₀ b₀ R₀ hban).1 a₁ R₁ b₁ h₁
  have hcomp : ∀ x ∈ A ∪ B, VertexComplete G x {z | z ∈ interior T} := fun x hx z hz =>
    (hint z hz x hx).symm
  have hanti : AnticonnectedSet G {z | z ∈ interior T} := (hT.isPathList.isPathFrom_interior
    (by rw [pathLength] at hT2; omega)).isPathList.connectedSet_setOf_mem
  obtain ⟨v, hv, hvT⟩ := exists_vertexComplete_interior_of_no_interior_adj hG h₁.isPathFrom hR₁odd
    (h₁.isPathFrom.two_le_pathLength_of_odd_of_not_adj hR₁odd hab) hanti
    (hcomp a₁ (Or.inl h₁.left_mem)) (hcomp b₁ (Or.inr h₁.right_mem))
    (hcomp b₂ (Or.inr hstep.rung₂.right_mem)) fun w hw hb₂w => by
      obtain ⟨-, hwa, hwb⟩ := h₁.isPathFrom.mem_interior_iff.mp hw
      exact ((hstep.adj_iff w (interior_subset hw) b₂ hstep.rung₂.last_mem).mp hb₂w.symm).elim
        (fun h => hwa h.1) fun h => hwb h.1
  have hvC := h₁.interior_mem v hv
  have hrs : G.Adj r s := by_contra fun h => hT.not_adj_of_two_le_pathLength hT2
    ⟨hT.ends_ne (by omega), h⟩
  exact Nat.not_even_iff_odd.mpr (odd_pathLength_of_star_antipath hG hS hr hs hT hint)
    (even_pathLength_of_witness hG hrs hvT
    (fun h => hr.anticomplete v (Or.inr hvC) h.symm)
    (fun h => hs.anticomplete v (Or.inr hvC) h.symm) hT fun _ hw => hw)

/-- Let `(A, C, B)` be a strip with an edge `a₁b₁` between `A` and `B`. Let `r :: w` be an antipath
from the left-star `r` to a right-star `s` whose interior is complete to `A ∪ B`, where `w` has odd
length at least three. Let `R` be a banister from `r` to `b`, and let some vertex `t ≠ b` of `R` be
complete to `w`. Apply the theorem on an antipath across a path to `w` and to the path from `b₁`
through `a₁` along `R` to `t`. So the second and the third vertex `y` and `x` of `R` lie in its
interior, `x` is complete to `w`, and `y` misses only `s` on `w`. -/
private theorem exists_second_and_third_vertex [Finite V] (hG : IsBerge G) {a₁ b₁ : V}
    (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ B) (hab : G.Adj a₁ b₁) {b : V} {R w : List V}
    (hR : IsBanister G A C B r R b) (hs : IsRightStar G A C B s)
    (hT : IsAntipathFrom G (r :: w) r s) (hodd : Odd w.length) (hw3 : 3 ≤ w.length)
    (hint : ∀ z ∈ interior (r :: w), VertexComplete G z (A ∪ B)) {t : V} (ht : t ∈ R) (htb : t ≠ b)
    (htw : ∀ z ∈ w, G.Adj t z) :
    ∃ y ∈ interior R, ∃ x ∈ interior R, G.Adj r y ∧ G.Adj y x ∧ ¬ G.Adj r x ∧
      ∀ z ∈ w, G.Adj x z ∧ (¬ G.Adj y z ↔ z = s) := by
  have hr := hR.isLeftStar
  have hrw : r ∉ w := (List.nodup_cons.mp hT.nodup).1
  have hw : IsAntipathFrom G w w[0] s :=
    hT.tail (p := r :: w) (by rw [List.length_cons]; omega)
  have hrw₀ : ∀ z ∈ w, (¬ G.Adj r z ↔ z = w[0]) := fun z hz => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    have hne : r ≠ w[j] := fun h => hrw (h ▸ hz)
    rw [hw.nodup.getElem_inj_iff, ← hT.isPathList.adj_getElem_iff_of_cons hj,
      SimpleGraph.compl_adj, and_iff_right hne]
  have hwA : ∀ z ∈ w, z ≠ s → VertexComplete G z (A ∪ B) := fun z hz hzs =>
    hint z (hT.mem_interior_iff.mpr ⟨List.mem_cons_of_mem r hz, fun h => hrw (h ▸ hz), hzs⟩)
  have hwB : ∀ z ∈ w, G.Adj z b₁ := fun z hz => by
    by_cases hzs : z = s
    · exact hzs ▸ hs.complete b₁ hb₁
    · exact hwA z hz hzs b₁ (Or.inr hb₁)
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
  have hL := hR.isPathFrom.take_succ hk
  have hbL := hR.isPathFrom.notMem_take_last (hR.isPathFrom.succ_lt_of_getElem_ne hk htb)
  have hLR : ∀ x ∈ R.take (k + 1), x ∈ R := fun x hx => List.mem_of_mem_take hx
  obtain ⟨S, hS'⟩ : ∃ S, R.take (k + 1) = r :: S :=
    ⟨(R.take (k + 1)).tail, (List.cons_head?_tail hL.head?_eq).symm⟩
  rw [hS'] at hL hbL hLR
  have htS : R[k] ∈ S := (List.mem_cons.mp hL.ends_mem.2).resolve_left fun h =>
    (hrw₀ _ (List.getElem_mem _)).mpr rfl (h ▸ htw _ (List.getElem_mem (by omega)))
  have ha₁L := hL.cons (hr.complete a₁ ha₁).symm
    (fun h => hR.notMem a₁ (hLR a₁ h) (Or.inl (Or.inl ha₁)))
    fun x hx hxr h => hxr ((hR.adj_left_iff ha₁ (hLR x hx)).mp h)
  have hP : IsPathList G ([b₁] ++ a₁ :: r :: S) := (ha₁L.cons hab.symm
    (fun h => (List.mem_cons.mp h).elim (fun h => hab.ne h.symm)
      fun h => hR.notMem b₁ (hLR b₁ h) (Or.inl (Or.inr hb₁)))
    fun x hx hxa h => by
      have hxL := (List.mem_cons.mp hx).resolve_left hxa
      exact hbL ((hR.adj_right_iff hb₁ (hLR x hxL)).mp h ▸ hxL)).isPathList
  -- On the path `b₁-a₁-r-S`, `a₁` misses only `s` in `w`, and `r` misses only the start of `w`.
  rcases antipath_across_path_split hG hP hw.reverse
    (hw.ends_ne (by rw [pathLength]; omega)).symm (by rwa [List.length_reverse])
    (fun h => hs.notMem (h ▸ Or.inl (Or.inl ha₁))) (fun h => hrw (h ▸ List.getElem_mem _))
    (fun z hz => ⟨fun h => by_contra fun hzs => h (hwA z (List.mem_reverse.mp hz) hzs a₁
      (Or.inl ha₁)).symm, fun h => h ▸ fun h => hs.anticomplete a₁ (Or.inl ha₁) h.symm⟩)
    (fun z hz => hrw₀ z (List.mem_reverse.mp hz))
    (fun z hz => ⟨b₁, List.mem_singleton_self _, hwB z (List.mem_reverse.mp hz)⟩)
    (fun z hz => ⟨R[k], htS, (htw z (List.mem_reverse.mp hz)).symm⟩)
    with ⟨P', p₂, p₁, r₂, R', h, -⟩ | ⟨P', p, y, x, R', -, rfl, hrel⟩
  · simpa using congrArg List.length h
  have hnd := hL.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hry, hrx, -⟩, -⟩ := hnd
  have hin : ∀ v ∈ r :: y :: x :: R', v ≠ r → v ∈ interior R := fun v hv hvr =>
    hR.isPathFrom.mem_interior_iff.mpr ⟨hLR v hv, hvr, fun h => hbL (h ▸ hv)⟩
  exact ⟨y, hin y (by simp) (Ne.symm hry), x, hin x (by simp) (Ne.symm hrx),
    hL.isPathList.adj_succ (i := 0) (by simp), hL.isPathList.adj_succ (i := 1) (by simp),
    hL.isPathList.not_adj_of_gap (i := 0) (j := 2) (by simp) (by simp) (by simp) (by simp),
    fun z hz => (hrel z (List.mem_reverse.mpr hz)).2⟩

/-- Let `(A, C, B)` be the strip of a strongly maximal staircase in a Berge graph with no even
prism. Let `T` be an antipath of length at least two from a left-star `r` to a right-star `s`
whose interior is complete to `A ∪ B`, and let `R` be a banister of the strip from `r` to `b`. Then
no vertex of `R` other than `b` is complete to `T \ {r}`. Suppose some vertex is. The set `C` is
empty, so some vertex of `A` sees some vertex of `B`. The third vertex of `R` is complete to
`T \ {r}`, and the second one misses only `s` on `T \ {r}`. These two vertices enlarge the
staircase in the complement. -/
theorem StronglyMaximalStaircase.not_complete_of_star_antipath [Finite V] (hG : IsBerge G)
    (hprism : ¬ ∃ a b R, IsEvenPrism G a b R)
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀) {b : V} {R : List V}
    (hR : IsBanister G A C B r R b) (hs : IsRightStar G A C B s) (hT : IsAntipathFrom G T r s)
    (hT2 : 2 ≤ pathLength T) (hint : ∀ z ∈ interior T, VertexComplete G z (A ∪ B)) {t : V}
    (ht : t ∈ R) (htb : t ≠ b) : ¬ ∀ z ∈ T, z ≠ r → G.Adj t z := by
  intro htT
  have hS := hK.stepConnected
  have hr := hR.isLeftStar
  have hodd := odd_pathLength_of_star_antipath hG hS hr hs hT hint
  obtain rfl := middle_empty_of_star_antipath hG hprism hS hR hr hs hT hT2 hint
  obtain ⟨a₁, ha₁⟩ := hS.left_nonempty
  obtain ⟨b₁, hb₁, hab⟩ := hS.exists_adj_right_of_empty_middle ha₁
  obtain ⟨w, rfl⟩ : ∃ w, T = r :: w := ⟨T.tail, (List.cons_head?_tail hT.head?_eq).symm⟩
  have hw3 : 3 ≤ w.length := by rw [pathLength_cons] at hodd hT2; obtain ⟨k, hk⟩ := hodd; omega
  have hrw : r ∉ w := (List.nodup_cons.mp hT.nodup).1
  obtain ⟨y, hy, x, hx, hry, hyx, hrx, hrel⟩ := exists_second_and_third_vertex hG ha₁ hb₁ hab hR hs
    hT (by rwa [pathLength_cons] at hodd) hw3 hint ht htb fun z hz =>
      htT z (List.mem_cons_of_mem r hz) fun h => hrw (h ▸ hz)
  refine hK.false_of_banister_pair hr hs hT (by rwa [pathLength_cons]) hint hR hx hy hyx.symm
    (List.forall_mem_cons.mpr ⟨iff_of_true ⟨fun h => ?_, fun h => hrx h.symm⟩ rfl, fun z hz =>
      iff_of_false (fun h => h.2 (hrel z hz).1) fun h => hrw (h ▸ hz)⟩)
    (List.forall_mem_cons.mpr ⟨iff_of_false (fun h => h.2 hry.symm)
      (hT.ends_ne (by omega)), fun z hz => ?_⟩)
  · exact (hR.isPathFrom.mem_interior_iff.mp hx).2.1 h
  · rw [SimpleGraph.compl_adj, ← (hrel z hz).2, and_iff_right_of_imp]
    rintro h rfl
    exact hR.interior_anticomplete hy (Or.inl (Or.inr hb₁))
      ((hrel y hz).2.mp h ▸ hs.complete b₁ hb₁)

end PaperLib.PerfectGraph
