/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.TwoBreaker.MaximalSet
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.TwoBreaker.AdjacentStars
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.TwoBreaker.CompleteVertices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.OddPathLeap
import Mathlib.Tactic.TypeStar

/-!
# A leap from two adjacent stars

Let `u` be a left star and `v` a right star, adjacent and both not complete to `Q`. Choose an
antipath `u-⋯-v` through `Q` and a rung `a₁b₁` of length one. The antipath `b₁-u-⋯-v-a₁` is odd, its
internal vertices have neighbours in the connected interior of the banister, and its ends do not.
The Roussel–Rubio lemma in the complement then gives a leap.

## Main results

* `exists_leap_of_adj_stars`: the leap exists

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
/-! ## The interior of the banister is a connected set -/

/-- The interior of a path is a connected set: it is a stretch of consecutive vertices of the path,
so consecutive entries are adjacent. -/
private theorem connectedSet_interior' {G : SimpleGraph V} {R₀ : List V} (h : IsPathList G R₀) :
    ConnectedSet G {z : V | z ∈ interior R₀} := by
  have hc : List.IsChain G.Adj R₀ := isChain_of_isPathList h
  have hc' : List.IsChain G.Adj (interior R₀) := by
    rw [interior_eq_drop_take]
    exact (hc.drop 1).take (R₀.length - 2)
  exact connectedSet_setOf_mem_of_isChain hc'

/-- The interior of a path in `G` is anticonnected in `Gᶜ`. -/
private theorem anticonnectedSet_compl_interior [Finite V] {G : SimpleGraph V} {R₀ : List V}
    (h : IsPathList G R₀) :
    AnticonnectedSet Gᶜ {z : V | z ∈ interior R₀} := by
  classical
  have := Fintype.ofFinite V
  unfold AnticonnectedSet
  rw [compl_compl]
  exact connectedSet_interior' h

/-- Extending an odd antipath `u-⋯-v` through `Q` by an adjacent rung pair `b₁, a₁` gives an odd
antipath `b₁-u-⋯-v-a₁`. -/
private theorem isAntipathFrom_extend_rung_ends [Finite V] {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ : V} {R₀ : List V} {Q : Set V} (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q)
    {u v a₁ b₁ : V} {q : List V}
    (hu : IsLeftStar G A C B u) (hv : IsRightStar G A C B v)
    (ha₁A : a₁ ∈ A) (hb₁B : b₁ ∈ B) (ha₁b₁ : G.Adj a₁ b₁)
    (hq : IsAntipathFrom G q u v) (hqint : ∀ z ∈ interior q, z ∈ Q) (hqodd : Odd (pathLength q)) :
    IsAntipathFrom G (b₁ :: (q ++ [a₁])) b₁ a₁ ∧ Odd (pathLength (b₁ :: (q ++ [a₁]))) := by
  have := Fintype.ofFinite V
  classical
  have ha₁Q := vertexComplete_of_mem_end_classes h a₁ (Or.inl ha₁A)
  have hb₁Q := vertexComplete_of_mem_end_classes h b₁ (Or.inr hb₁B)
  have ha₁u : a₁ ≠ u := fun he => hu.notMem (he ▸ Or.inl (Or.inl ha₁A))
  have ha₁v : a₁ ≠ v := fun he => hv.notMem (he ▸ Or.inl (Or.inl ha₁A))
  have hb₁u : b₁ ≠ u := fun he => hu.notMem (he ▸ Or.inl (Or.inr hb₁B))
  have hb₁v : b₁ ≠ v := fun he => hv.notMem (he ▸ Or.inl (Or.inr hb₁B))
  have ha₁q : a₁ ∉ q := fun hm => h.not_mem_Q_of_mem_strip a₁ (Or.inl (Or.inl ha₁A))
    (hqint a₁ ((mem_interior_iff_of_pathFrom hq).mpr ⟨hm, ha₁u, ha₁v⟩))
  have hb₁q : b₁ ∉ q := fun hm => h.not_mem_Q_of_mem_strip b₁ (Or.inl (Or.inr hb₁B))
    (hqint b₁ ((mem_interior_iff_of_pathFrom hq).mpr ⟨hm, hb₁u, hb₁v⟩))
  have hpath : IsAntipathFrom G (b₁ :: (q ++ [a₁])) b₁ a₁ := by
    refine isPathFrom_cons_concat (G := Gᶜ) hq
      ⟨hb₁u, fun hadj => hu.anticomplete b₁ (Or.inl hb₁B) hadj.symm⟩
      ⟨ha₁v, fun hadj => hv.anticomplete a₁ (Or.inl ha₁A) hadj.symm⟩
      (fun hcadj => hcadj.2 ha₁b₁.symm) ha₁b₁.ne.symm hb₁q ha₁q ?_ ?_
    · intro x hx hxu hcadj
      by_cases hxv : x = v
      · exact hcadj.2 (hxv ▸ (hv.complete b₁ hb₁B).symm)
      · exact hcadj.2 (hb₁Q x (hqint x ((mem_interior_iff_of_pathFrom hq).mpr ⟨hx, hxu, hxv⟩)))
    · intro x hx hxv hcadj
      by_cases hxu : x = u
      · exact hcadj.2 (hxu ▸ (hu.complete a₁ ha₁A).symm)
      · exact hcadj.2 (ha₁Q x (hqint x ((mem_interior_iff_of_pathFrom hq).mpr ⟨hx, hxu, hxv⟩)))
  have hodd : Odd (pathLength (b₁ :: (q ++ [a₁]))) := by
    have := pathLength.eq_1 (b₁ :: (q ++ [a₁]))
    have := pathLength.eq_1 q
    have : (b₁ :: (q ++ [a₁])).length = q.length + 2 := by
      simp only [List.length_cons, List.length_append, List.length_nil]
    obtain ⟨m, hm⟩ := hqodd
    exact ⟨m + 1, by omega⟩
  exact ⟨hpath, hodd⟩

/-! ## The odd antipath `b₁-u-Q-v-a₁`, with the antipath `u-Q-v` exposed -/

/-- Builds the odd antipath `b₁-u-⋯-v-a₁` together with interior banister attachments and end
nonadjacencies needed for the Roussel-Rubio leap theorem. -/
private theorem odd_antipath_for_leap_explicit [Finite V] {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ : V} {R₀ : List V} {Q : Set V} (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) {u v : V}
    (huv : G.Adj u v) (hu : IsLeftStar G A C B u) (hv : IsRightStar G A C B v)
    (hunc : ¬ VertexComplete G u Q) (hvnc : ¬ VertexComplete G v Q) :
    ∃ (a₁ b₁ : V) (q : List V), a₁ ∈ A ∧ b₁ ∈ B ∧ G.Adj a₁ b₁ ∧
      IsAntipathFrom G q u v ∧ (∀ z ∈ interior q, z ∈ Q) ∧
      Odd (pathLength q) ∧ 3 ≤ pathLength q ∧
      IsAntipathFrom G (b₁ :: (q ++ [a₁])) b₁ a₁ ∧
      Odd (pathLength (b₁ :: (q ++ [a₁]))) ∧
      (∀ w ∈ interior (b₁ :: (q ++ [a₁])), ∃ z ∈ interior R₀, G.Adj w z) ∧
      (∀ z ∈ interior R₀, ¬ G.Adj b₁ z ∧ ¬ G.Adj a₁ z) := by
  have := Fintype.ofFinite V
  classical
  have hCempty : C = ∅ := C_eq_empty_of_adj_stars h huv hu hv hunc hvnc
  have hunQ : ∃ x ∈ Q, ¬ G.Adj u x := by by_contra hno; push Not at hno; exact hunc hno
  have hvnQ : ∃ x ∈ Q, ¬ G.Adj v x := by by_contra hno; push Not at hno; exact hvnc hno
  obtain ⟨q, hq, hqint⟩ := exists_antipath_through h.anticonnectedSet_Q hunQ hvnQ
  have hqodd : Odd (pathLength q) := odd_antipath_of_adj_stars h huv hu hv hq hqint
  have hq3 : 3 ≤ pathLength q := by
    have := three_le_length_of_antipath hq huv
    have := pathLength.eq_1 q
    obtain ⟨m, hm⟩ := hqodd
    omega
  obtain ⟨aA, haA⟩ := h.strip_stepConnected.nonempty.1
  obtain ⟨a₁, R₁, b₁, hrung, -⟩ := h.strip_stepConnected.exists_rung aA (Or.inl (Or.inl haA))
  have ha₁A : a₁ ∈ A := hrung.left_mem
  have hb₁B : b₁ ∈ B := hrung.right_mem
  have ha₁b₁ : G.Adj a₁ b₁ := (rung_is_edge hrung hCempty
    (fun he => Set.disjoint_left.mp h.strip_stepConnected.disjoint.1 ha₁A (he ▸ hb₁B))).1
  obtain ⟨hpath, hodd⟩ := isAntipathFrom_extend_rung_ends h hu hv ha₁A hb₁B ha₁b₁ hq hqint hqodd
  obtain ⟨iS, iT, hiS, hiT, hiS0, hiTlast, hlt, hsQ, _, _, _, _, _⟩ :=
    exists_first_last_complete_of_twoBreakerSetup h
  have hsint := getElem_mem_interior h.isPathList_banister hiS (by omega) (by omega)
  obtain ⟨zu, hzu, hzuadj⟩ := exists_interior_neighbour_of_leftStar h huv hu hv hunc hvnc
  obtain ⟨zv, hzv, hzvadj⟩ := exists_interior_neighbour_of_rightStar h huv hu hv hunc hvnc
  refine ⟨a₁, b₁, q, ha₁A, hb₁B, ha₁b₁, hq, hqint, hqodd, hq3, hpath, hodd, ?_, fun z hz =>
    ⟨fun hadj => h.interior_anticomplete_strip hz (Or.inl (Or.inr hb₁B)) hadj.symm,
     fun hadj => h.interior_anticomplete_strip hz (Or.inl (Or.inl ha₁A)) hadj.symm⟩⟩
  intro w hw
  obtain ⟨hwmem, hwb₁, hwa₁⟩ := (mem_interior_iff_of_pathFrom hpath).mp hw
  have hwq : w ∈ q := by
    rcases List.mem_cons.mp hwmem with he | hw'
    · exact absurd he hwb₁
    · exact (List.mem_append.mp hw').elim id fun h1 => absurd (List.mem_singleton.mp h1) hwa₁
  by_cases hwu : w = u
  · exact ⟨zu, hzu, hwu ▸ hzuadj⟩
  by_cases hwv : w = v
  · exact ⟨zv, hzv, hwv ▸ hzvadj⟩
  · exact ⟨R₀[iS]'hiS, hsint,
      (hsQ w (hqint w ((mem_interior_iff_of_pathFrom hq).mpr ⟨hwq, hwu, hwv⟩))).symm⟩

/-! ## A leap from an odd antipath, by the result on paths and antipaths applied in `Gᶜ` -/

/-- No edge of `Gᶜ` on `p` has both ends `Gᶜ`-complete to `interior R₀` when `a₁` and `b₁` are
adjacent in `G` and every interior vertex of `p` has a `G`-neighbour in `interior R₀`. -/
private theorem not_exists_edgeComplete_compl {G : SimpleGraph V} {R₀ p : List V} {a₁ b₁ : V}
    (ha₁b₁ : G.Adj a₁ b₁) (hpath : IsPathFrom Gᶜ p b₁ a₁)
    (hint : ∀ w ∈ interior p, ∃ z ∈ interior R₀, G.Adj w z) :
    ¬ ∃ w₁ ∈ p, ∃ w₂ ∈ p, EdgeComplete Gᶜ {z : V | z ∈ interior R₀} w₁ w₂ := by
  rintro ⟨w₁, hw₁, w₂, hw₂, hadj, hc₁, hc₂⟩
  have key : ∀ w ∈ p, VertexComplete Gᶜ w {z : V | z ∈ interior R₀} → w = b₁ ∨ w = a₁ := by
    intro w hw hwc
    by_cases hwb : w = b₁
    · exact Or.inl hwb
    by_cases hwa : w = a₁
    · exact Or.inr hwa
    obtain ⟨z, hz, hzadj⟩ := hint w ((mem_interior_iff_of_pathFrom hpath).mpr ⟨hw, hwb, hwa⟩)
    exact absurd hzadj ((SimpleGraph.compl_adj G w z).mp (hwc z hz)).2
  rcases key w₁ hw₁ hc₁ with h1 | h1 <;> rcases key w₂ hw₂ hc₂ with h2 | h2 <;>
    rw [h1, h2] at hadj
  · exact hadj.ne rfl
  · exact ((SimpleGraph.compl_adj G b₁ a₁).mp hadj).2 ha₁b₁.symm
  · exact ((SimpleGraph.compl_adj G a₁ b₁).mp hadj).2 ha₁b₁
  · exact hadj.ne rfl

/-- Applying the Roussel-Rubio odd-path lemma in `Gᶜ` to `b₁ :: (q ++ [a₁])` yields an adjacent pair
in `interior R₀` forming a leap in `Gᶜ`. -/
private theorem leap_of_odd_antipath [Finite V] {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V}
    {R₀ : List V} {Q : Set V} (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) {a₁ b₁ : V} {q : List V}
    (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ B) (ha₁b₁ : G.Adj a₁ b₁)
    (hqlen : 3 ≤ pathLength q)
    (hpath : IsAntipathFrom G (b₁ :: (q ++ [a₁])) b₁ a₁)
    (hodd : Odd (pathLength (b₁ :: (q ++ [a₁]))))
    (hint : ∀ w ∈ interior (b₁ :: (q ++ [a₁])), ∃ z ∈ interior R₀, G.Adj w z)
    (hends : ∀ z ∈ interior R₀, ¬ G.Adj b₁ z ∧ ¬ G.Adj a₁ z) :
    ∃ a b : V, a ∈ interior R₀ ∧ b ∈ interior R₀ ∧ G.Adj a b ∧
      IsLeapForPath Gᶜ (b₁ :: (q ++ [a₁])) b a := by
  have := Fintype.ofFinite V
  classical
  let X : Set V := {z : V | z ∈ interior R₀}
  set p : List V := b₁ :: (q ++ [a₁]) with hpdef
  have hqlen' : 4 ≤ q.length := by have := pathLength.eq_1 q; omega
  have hplen : p.length = q.length + 2 := by
    rw [hpdef]; simp only [List.length_cons, List.length_append, List.length_nil]
  have hpL : pathLength p = q.length + 1 := hpdef ▸ pathLength_cons_append_singleton b₁ a₁ q
  have hpos : 0 < p.length := by omega
  have hp0 : p[0]'hpos = b₁ := getElem_zero_of_head? hpath.head?_eq hpos
  have hplast : p[p.length - 1]'(by omega) = a₁ := getElem_last_of_getLast? hpath.getLast?_eq hpos
  have hb₁R : b₁ ∉ R₀ := h.not_mem_banister_of_mem_strip b₁ (Or.inl (Or.inr hb₁))
  have ha₁R : a₁ ∉ R₀ := h.not_mem_banister_of_mem_strip a₁ (Or.inl (Or.inl ha₁))
  have hp₁ : VertexComplete Gᶜ b₁ X := fun z hz =>
    (SimpleGraph.compl_adj G b₁ z).mpr ⟨fun he => hb₁R (he ▸ interior_subset hz), (hends z hz).1⟩
  have hpn : VertexComplete Gᶜ a₁ X := fun z hz =>
    (SimpleGraph.compl_adj G a₁ z).mpr ⟨fun he => ha₁R (he ▸ interior_subset hz), (hends z hz).2⟩
  have hpX : ∀ w ∈ p, w ∉ X := by
    intro w hw hwX
    by_cases hwb : w = b₁
    · exact hb₁R (interior_subset (hwb ▸ hwX))
    by_cases hwa : w = a₁
    · exact ha₁R (interior_subset (hwa ▸ hwX))
    obtain ⟨k, hk, hk1, hk2, hkw⟩ := exists_getElem_of_mem_interior hpath.isPathList
      ((mem_interior_iff_of_pathFrom hpath).mpr ⟨hw, hwb, hwa⟩)
    have e1 := (path_adj_iff hpath.isPathList hpos hk).mp (by rw [hp0, hkw]; exact hp₁ w hwX)
    have e2 := (path_adj_iff hpath.isPathList (by omega : p.length - 1 < p.length) hk).mp
      (by rw [hplast, hkw]; exact hpn w hwX)
    omega
  rcases completeEdge_or_leap_or_short_antipath Gᶜ h.berge.compl X
      (anticonnectedSet_compl_interior h.isPathList_banister) p b₁ a₁ hpath hpX hodd hp₁ hpn with
    hd1 | hd2 | hd3
  · exact absurd hd1 (not_exists_edgeComplete_compl ha₁b₁ hpath hint)
  · obtain ⟨_, α, hαX, β, hβX, hlp⟩ := hd2
    obtain ⟨_, _, hne, hnadj, _, _⟩ := id hlp
    rw [SimpleGraph.compl_adj] at hnadj
    push Not at hnadj
    exact ⟨β, α, hβX, hαX, (hnadj hne).symm, hlp⟩
  · obtain ⟨h3, -⟩ := hd3
    omega

/-! ## The main result -/

/-- In the setting for a 2-breaker, let `u` be a left star and `v` a right star, adjacent and both
not complete to `Q`. Then there are `a₁ ∈ A`, `b₁ ∈ B` adjacent, an antipath `q` from `u` to `v` of
length at least three with interior in `Q`, and adjacent vertices `a, b` in the interior of the
banister that form a leap in the complement for `b₁ :: (q ++ [a₁])`. -/
theorem exists_leap_of_adj_stars [Finite V] {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ :
    List V}
    {Q : Set V}
    (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) {u v : V} (huv : G.Adj u v)
    (hu : IsLeftStar G A C B u) (hv : IsRightStar G A C B v)
    (hunc : ¬ VertexComplete G u Q) (hvnc : ¬ VertexComplete G v Q) :
    ∃ (a b a₁ b₁ : V) (q : List V), a₁ ∈ A ∧ b₁ ∈ B ∧ G.Adj a₁ b₁ ∧
      IsAntipathFrom G q u v ∧ (∀ z ∈ interior q, z ∈ Q) ∧ 3 ≤ pathLength q ∧
      a ∈ interior R₀ ∧ b ∈ interior R₀ ∧ G.Adj a b ∧
      IsLeapForPath Gᶜ (b₁ :: (q ++ [a₁])) b a := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨a₁, b₁, q, ha₁A, hb₁B, ha₁b₁, hq, hqint, hqodd, hq3, hpath, hodd, hintw, hendsw⟩ :=
    odd_antipath_for_leap_explicit h huv hu hv hunc hvnc
  obtain ⟨a, b, haint, hbint, hab, hlp⟩ :=
    leap_of_odd_antipath h ha₁A hb₁B ha₁b₁ hq3 hpath hodd hintw hendsw
  exact ⟨a, b, a₁, b₁, q, ha₁A, hb₁B, ha₁b₁, hq, hqint, hq3, haint, hbint, hab, hlp⟩

end PaperLib.PerfectGraph
