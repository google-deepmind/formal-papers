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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.RightSequenceFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.CrossedPairExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.LeftStarBanister.MajorOrBanister
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.OddBanisterPrism
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.TwoBreaker.AdjacentStars
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.TwoBreaker.CompleteVertices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.TwoBreaker.NoStarEdge
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.VertexClassification.ExactlyOneCase
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.OddPathLeap
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Paths from `A`-complete vertices

In the setting for a 2-breaker, every path from an `A`-complete vertex to a vertex with a neighbour
in `B ∪ C` contains a vertex of `Q` or a vertex complete to `Q`. A shortest counterexample starts at
a left star and avoids the strip. It then contains a banister, and the Roussel–Rubio lemma gives a
pair of vertices that enlarges the strip, against maximality.

## Main definitions

* `UnguardedPath`: a path that avoids `Q` and the `Q`-complete vertices

## Main results

* `exists_mem_or_vertexComplete_of_path`: every such path meets `Q` or a `Q`-complete vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A path from an `A`-complete vertex to a vertex with a neighbour in `B ∪ C` that contains no
vertex of `Q` and no vertex complete to `Q`. -/
structure UnguardedPath (G : SimpleGraph V) (A C B Q : Set V) (p : List V)
    (start finish : V) : Prop where
  path : IsPathFrom G p start finish
  startComplete : VertexComplete G start A
  finishAttached : ∃ z ∈ B ∪ C, G.Adj finish z
  avoids : ∀ w ∈ p, w ∉ Q ∧ ¬ VertexComplete G w Q

/-- Equal list indices give equal elements. -/
private theorem getElem_idx_eq {W : Type*} {l : List W} {i j : ℕ} (hij : i = j)
    (hi : i < l.length) (hj : j < l.length) : l[i]'hi = l[j]'hj := by
  subst hij
  rfl

omit [Fintype V] [DecidableEq V] in
/-- A path between distinct endpoints has length at least two. -/
private theorem two_le_length_of_ne_ends {G : SimpleGraph V} {p : List V} {u v : V}
    (hp : IsPathFrom G p u v) (huv : u ≠ v) : 2 ≤ p.length := by
  have hpos : 0 < p.length := path_length_pos hp.isPathList
  by_contra hcon
  have hlen : p.length = 1 := by omega
  have h0 : p[0]'hpos = u := getElem_zero_of_head? hp.head?_eq hpos
  have hn : p[p.length - 1]'(by omega) = v := getElem_last_of_getLast? hp.getLast?_eq hpos
  apply huv
  rw [← h0, ← hn]
  exact hp.nodup.getElem_inj_iff.mpr (by omega)

omit [DecidableEq V] [Fintype V] in
/-- A banister and a rung have only the two expected crossing edges. -/
private theorem banister_rung_edges [Finite V] {G : SimpleGraph V} {A C B : Set V}
    {u v a b : V} {p R : List V} (hp : IsBanister G A C B u p v)
    (hR : IsRungOfStrip G A C B a R b) :
    ∀ x ∈ p, ∀ y ∈ R,
      (G.Adj x y ↔ (x = u ∧ y = a) ∨ (x = v ∧ y = b)) := by
  classical
  have := Fintype.ofFinite V
  intro x hx y hy
  have hyS := rung_vertex_mem_strip hR y hy
  constructor
  · intro hxy
    by_cases hxu : x = u
    · subst x
      refine Or.inl ⟨rfl, ?_⟩
      rcases hyS with (hyA | hyB) | hyC
      · exact hR.eq_left y hy hyA
      · exact absurd hxy (hp.isLeftStar.anticomplete y (Or.inl hyB))
      · exact absurd hxy (hp.isLeftStar.anticomplete y (Or.inr hyC))
    by_cases hxv : x = v
    · subst x
      refine Or.inr ⟨rfl, ?_⟩
      rcases hyS with (hyA | hyB) | hyC
      · exact absurd hxy (hp.isRightStar.anticomplete y (Or.inl hyA))
      · exact hR.eq_right y hy hyB
      · exact absurd hxy (hp.isRightStar.anticomplete y (Or.inr hyC))
    exact absurd hxy
      (hp.interior_anticomplete ((mem_interior_iff_of_pathFrom hp.isPathFrom).mpr ⟨hx, hxu,
          hxv⟩) hyS)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hp.isLeftStar.complete _ hR.left_mem
    · exact hp.isRightStar.complete _ hR.right_mem

omit [DecidableEq V] [Fintype V] in
/-- Closing a banister through an odd rung gives an even hole, so the
banister itself has odd length. -/
private theorem banister_odd [Finite V] {G : SimpleGraph V} (hG : IsBerge G) {A C B : Set V}
    {u v a b : V} {p R : List V} (hp : IsBanister G A C B u p v)
    (hS : StepConnected G A C B) (hR : IsRungOfStrip G A C B a R b)
    (hRodd : Odd (pathLength R)) :
    Odd (pathLength p) := by
  classical
  have := Fintype.ofFinite V
  have hAB : Disjoint A B := hS.disjoint.1
  have huv : u ≠ v := by
    obtain ⟨aA, haA⟩ : A.Nonempty := ⟨a, hR.left_mem⟩
    intro he
    exact hp.isRightStar.anticomplete aA (Or.inl haA) (he ▸ hp.isLeftStar.complete aA haA)
  have hab : a ≠ b := by
    intro he
    exact Set.disjoint_left.mp hAB hR.left_mem (he ▸ hR.right_mem)
  have hp2 : 2 ≤ p.length := two_le_length_of_ne_ends hp.isPathFrom huv
  have hR2 : 2 ≤ R.length := two_le_length_of_ne_ends hR.isPathFrom hab
  have hdisj : ∀ x ∈ p, x ∉ R := by
    intro x hxp hxR
    exact hp.notMem x hxp (rung_vertex_mem_strip hR x hxR)
  have hcross : ∀ x ∈ p, ∀ y ∈ R.reverse,
      (G.Adj x y ↔ (x = v ∧ y = b) ∨ (x = u ∧ y = a)) := by
    intro x hx y hy
    rw [banister_rung_edges hp hR x hx y (List.mem_reverse.mp hy)]
    tauto
  have hhole : IsHoleList G (p ++ R.reverse) :=
    glue_hole hp.isPathFrom (isPathFrom_reverse hR.isPathFrom)
      (fun x hx hxR => hdisj x hx (List.mem_reverse.mp hxR)) hcross
      (by simp only [List.length_reverse]; omega)
  have heven := hG.even_of_isHoleList hhole
  have hpEq := pathLength.eq_1 p
  have hREq := pathLength.eq_1 R
  have hlen : holeLength (p ++ R.reverse) = p.length + R.length := by
    simp [holeLength]
  rw [hlen] at heven
  rw [Nat.even_iff] at heven
  rw [Nat.odd_iff] at hRodd ⊢
  omega

omit [DecidableEq V] [Fintype V] in
/-- An `A`-complete vertex outside `Q` and not complete to `Q` is a left star. -/
private theorem start_is_leftStar [Finite V] {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V}
    {R₀ : List V} {Q : Set V} (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q)
    {x : V} (hxA : VertexComplete G x A) (hxQ : x ∉ Q)
    (hxnc : ¬ VertexComplete G x Q) : IsLeftStar G A C B x := by
  classical
  have := Fintype.ofFinite V
  have hxswap : x ∉ B ∪ A ∪ C :=
    bComplete_not_mem_strip
      (TwoBreakerSetup.swap h).strip_stepConnected hxA
  have hxS : x ∉ A ∪ B ∪ C := by
    simpa [Set.union_comm A B] using hxswap
  by_cases hxa₀ : x = a₀
  · simpa [hxa₀] using h.isLeftStar_a₀
  have hxR : x ∉ R₀ := by
    intro hxR
    by_cases hxb₀ : x = b₀
    · obtain ⟨a, ha⟩ := h.strip_stepConnected.nonempty.1
      exact h.isRightStar_b₀.anticomplete a (Or.inl ha) (hxb₀ ▸ hxA a ha)
    · have hxint : x ∈ interior R₀ :=
        (mem_interior_iff_of_pathFrom h.isPathFrom_banister).mpr ⟨hxR, hxa₀, hxb₀⟩
      obtain ⟨a, ha⟩ := h.strip_stepConnected.nonempty.1
      exact h.interior_anticomplete_strip hxint (Or.inl (Or.inl ha)) (hxA a ha)
  have hxK : x ∉ staircaseVertices A C B R₀ := fun hx => hx.elim hxR hxS
  have hnmaj : ¬ MajorForStaircase G A C B R₀ x := by
    intro hmaj
    exact (mem_or_vertexComplete_of_major h x hmaj).elim hxQ hxnc
  obtain ⟨i, hi, -⟩ := existsUnique_staircase_vertex_case
    G h.berge h.noK4 h.noPrism h.noBreaker A C B a₀ b₀ R₀ h.staircase_maximal x hxK
  fin_cases i
  · exact hi.2.1.resolve_right (not_not_intro hxA)
  · exact (hnmaj hi.1).elim
  · rcases hi with hl | hr
    · exact hl.1
    · obtain ⟨a, ha⟩ := h.strip_stepConnected.nonempty.1
      exact (hr.1.anticomplete a (Or.inl ha) (hxA a ha)).elim

omit [DecidableEq V] [Fintype V] in
/-- A shortest unguarded path avoids the middle class `C`. -/
private theorem minimal_unguardedPath_avoids_C [Finite V] {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ : V} {R₀ : List V} {Q : Set V} (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q)
    {p : List V} {u v : V} (hp : UnguardedPath G A C B Q p u v)
    (hmin : ∀ (p' : List V) (u' v' : V), UnguardedPath G A C B Q p' u' v' → p.length ≤ p'.length) :
    ∀ w ∈ p, w ∉ C := by
  have := Fintype.ofFinite V
  classical
  have hpPos : 0 < p.length := path_length_pos hp.path.isPathList
  have hp0 : p[0]'hpPos = u := getElem_zero_of_head? hp.path.head?_eq hpPos
  intro w hw hwC
  obtain ⟨i, hi, hiw⟩ := List.mem_iff_getElem.mp hw
  have hi0 : 0 < i := by
    by_contra hzero
    have hwstart : w = u := by rw [← hiw, getElem_idx_eq (by omega) hi hpPos, hp0]
    exact bComplete_not_mem_strip (TwoBreakerSetup.swap h).strip_stepConnected hp.startComplete
      (hwstart ▸ Or.inr hwC)
  let j : ℕ := i - 1
  have hj : j < p.length := by omega
  set r : List V := (p.drop 0).take (j - 0 + 1) with hrdef
  have hrlen : r.length = j + 1 := by rw [hrdef, length_slice p (by omega) hj]; omega
  have hrfrom : IsPathFrom G r u (p[j]'hj) := by
    by_cases hj0 : j = 0
    · have hrone : r = [p[0]'hpPos] := by
        rw [hrdef, hj0, Nat.sub_zero, List.drop_zero, List.take_one, hp.path.head?_eq]
        simp [← hp0]
      rw [hrone, hp0]
      refine ⟨isPathList_singleton G u, rfl, ?_⟩
      simp only [List.getLast?_singleton, Option.some.injEq]
      rw [getElem_idx_eq hj0 hj hpPos, hp0]
    · have hs := isPathFrom_slice hp.path.isPathList (by omega : 0 < j) hj
      rw [getElem_idx_eq rfl (by omega) hpPos, hp0] at hs
      simpa [hrdef] using hs
  have hadj' : G.Adj (p[j]'hj) w := by
    have hs := path_adj_succ hp.path.isPathList (i := j) (by omega)
    rw [getElem_idx_eq (by omega : j + 1 = i) (by omega) hi] at hs
    rwa [hiw] at hs
  have hrsub : ∀ z ∈ r, z ∈ p := fun z hz => by
    obtain ⟨k, hk, -, -, rfl⟩ := (mem_slice_iff p (by omega) hj).mp hz
    exact List.getElem_mem hk
  have := hmin r u (p[j]'hj)
    ⟨hrfrom, hp.startComplete, ⟨w, Or.inr hwC, hadj'⟩, fun z hz => hp.avoids z (hrsub z hz)⟩
  omega

omit [DecidableEq V] [Fintype V] in
/-- A leap `(aa, bb)` in `Q` on `a₁ :: (R ++ [b₂])` yields a larger staircase, contradicting
maximality. -/
private theorem false_of_leap_on_banister_ext [Finite V] {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ : V} {R₀ : List V} {Q : Set V} (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q)
    {u v a₁ b₂ : V} {R : List V} (hban : IsBanister G A C B u R v) (hRlen3 : 3 ≤ pathLength R)
    (hRavoid : ∀ w ∈ R, w ∉ Q ∧ ¬ VertexComplete G w Q)
    {aa bb : V} (haaQ : aa ∈ Q) (hbbQ : bb ∈ Q)
    (hleap : IsLeapForPath G (a₁ :: (R ++ [b₂])) aa bb) : False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨_, _, hne, hnadj, hadja, hadjb⟩ := hleap
  have hRlen : 4 ≤ R.length := by have := pathLength.eq_1 R; omega
  have hlongLen : (a₁ :: (R ++ [b₂])).length = R.length + 2 := by simp
  have hP1lt : (1 : ℕ) < (a₁ :: (R ++ [b₂])).length := by omega
  have hPRlt : R.length < (a₁ :: (R ++ [b₂])).length := by omega
  have hRpos : 0 < R.length := by omega
  have hP1 : (a₁ :: (R ++ [b₂]))[1]'hP1lt = u := by
    rw [getElem_idx_eq (by omega : 1 = 0 + 1) hP1lt (by omega),
      List.getElem_cons_succ, List.getElem_append_left hRpos,
      getElem_zero_of_head? hban.isPathFrom.head?_eq hRpos]
  have hPv : (a₁ :: (R ++ [b₂]))[R.length]'hPRlt = v := by
    rw [getElem_idx_eq (by omega : R.length = (R.length - 1) + 1) hPRlt (by omega),
      List.getElem_cons_succ, List.getElem_append_left (by omega : R.length - 1 < R.length),
      getElem_last_of_getLast? hban.isPathFrom.getLast?_eq hRpos]
  have haau : G.Adj aa u := by
    have := (hadja 1 hP1lt).mpr (Or.inr (Or.inl rfl)); rwa [hP1] at this
  have haav : ¬ G.Adj aa v := fun hadj => by
    rw [← hPv] at hadj
    rcases (hadja R.length hPRlt).mp hadj with hc | hc | hc <;> omega
  have hbbu : ¬ G.Adj bb u := fun hadj => by
    rw [← hP1] at hadj
    rcases (hadjb 1 hP1lt).mp hadj with hc | hc | hc <;> omega
  have hbbv : G.Adj bb v := by
    have := (hadjb R.length hPRlt).mpr (Or.inr (Or.inl (by omega))); rwa [hPv] at this
  have haaInt : ∀ z ∈ interior R, ¬ G.Adj aa z := fun z hz hadj => by
    obtain ⟨k, hk, hk1, hk2, hkz⟩ := exists_getElem_of_mem_interior hban.isPathFrom.isPathList hz
    have hPk : k + 1 < (a₁ :: (R ++ [b₂])).length := by omega
    have hEq : (a₁ :: (R ++ [b₂]))[k + 1]'hPk = z := by
      rw [List.getElem_cons_succ, List.getElem_append_left hk, hkz]
    rw [← hEq] at hadj
    rcases (hadja (k + 1) hPk).mp hadj with hc | hc | hc <;> omega
  have hbbInt : ∀ z ∈ interior R, ¬ G.Adj bb z := fun z hz hadj => by
    obtain ⟨k, hk, hk1, hk2, hkz⟩ := exists_getElem_of_mem_interior hban.isPathFrom.isPathList hz
    have hPk : k + 1 < (a₁ :: (R ++ [b₂])).length := by omega
    have hEq : (a₁ :: (R ++ [b₂]))[k + 1]'hPk = z := by
      rw [List.getElem_cons_succ, List.getElem_append_left hk, hkz]
    rw [← hEq] at hadj
    rcases (hadjb (k + 1) hPk).mp hadj with hc | hc | hc <;> omega
  have haaComp : VertexComplete G aa (A ∪ B) := fun z hz =>
    (vertexComplete_of_mem_end_classes h z hz aa haaQ).symm
  have hbbComp : VertexComplete G bb (A ∪ B) := fun z hz =>
    (vertexComplete_of_mem_end_classes h z hz bb hbbQ).symm
  have haaK : aa ∉ staircaseVertices A C B R := fun h1 => h1.elim
    (fun haaR => (hRavoid aa haaR).1 haaQ) (fun haaS => h.Q_not_mem_staircase aa haaQ (Or.inr haaS))
  have hbbK : bb ∉ staircaseVertices A C B R := fun h1 => h1.elim
    (fun hbbR => (hRavoid bb hbbR).1 hbbQ) (fun hbbS => h.Q_not_mem_staircase bb hbbQ (Or.inr hbbS))
  have hnew := staircase_adjoin_cross_pair G A C B u v R aa bb
    ⟨h.strip_stepConnected, hban, hRlen3⟩ haaK hbbK hne hnadj
    haaComp hbbComp haau haav hbbu hbbv haaInt hbbInt
  apply h.staircase_maximal.2
  refine ⟨A ∪ {aa}, C, B ∪ {bb}, u, R, v, hnew,
    Set.subset_union_left, Set.subset_union_left, Set.Subset.rfl, (Set.ssubset_iff_of_subset ?_).2
      ⟨aa, Or.inl (Or.inl (Or.inr rfl)), fun haaS => h.Q_not_mem_staircase aa haaQ (Or.inr haaS)⟩⟩
  rintro z ((hzA | hzB) | hzC)
  · exact Or.inl (Or.inl (Or.inl hzA))
  · exact Or.inl (Or.inr (Or.inl hzB))
  · exact Or.inr hzC

omit [DecidableEq V] [Fintype V] in
/-- A banister `u-R-v` avoiding `Q` and `Q`-complete vertices leads to a contradiction via the
Roussel-Rubio odd-path lemma applied to `a₁ :: (R ++ [b₂])`. -/
private theorem false_of_unguarded_banister [Finite V] {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ : V} {R₀ : List V} {Q : Set V} (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q)
    {u v : V} {R : List V} (hban : IsBanister G A C B u R v)
    (hRavoid : ∀ w ∈ R, w ∉ Q ∧ ¬ VertexComplete G w Q) : False := by
  have := Fintype.ofFinite V
  classical
  have huvne : u ≠ v := fun he => by
    obtain ⟨a, ha⟩ := h.strip_stepConnected.nonempty.1
    exact hban.isRightStar.anticomplete a (Or.inl ha) (he ▸ hban.isLeftStar.complete a ha)
  have hRlen2 : 2 ≤ R.length := two_le_length_of_ne_ends hban.isPathFrom huvne
  have hRnotone : pathLength R ≠ 1 := fun hlen =>
    (vertexComplete_or_of_adj_stars h (isPathFrom_ends_adj_of_length_one hban.isPathFrom hlen)
      hban.isLeftStar hban.isRightStar).elim
      (hRavoid u (mem_of_head?_eq_some hban.isPathFrom.head?_eq)).2
      (hRavoid v (mem_of_getLast?_eq_some hban.isPathFrom.getLast?_eq)).2
  have hRlen : 2 ≤ pathLength R := by rw [pathLength.eq_1] at hRnotone ⊢; omega
  obtain ⟨a, haA⟩ := h.strip_stepConnected.nonempty.1
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, -⟩ :=
    h.strip_stepConnected.exists_step a (Or.inl (Or.inl haA))
  obtain ⟨-, -, hR₁odd, -⟩ := formPrism_odd_of_step_banister G A C B a₀ b₀ a₁ b₁ a₂ b₂
    R₀ R₁ R₂ h.staircase hstep h.berge h.noPrism
  have hRodd := banister_odd h.berge hban h.strip_stepConnected hstep.rung₁ hR₁odd
  have hRlen3 : 3 ≤ pathLength R := by obtain ⟨k, hk⟩ := hRodd; omega
  have ha₁A := hstep.rung₁.left_mem
  have hb₂B := hstep.rung₂.right_mem
  have ha₁R₁ := mem_of_head?_eq_some hstep.rung₁.isPathFrom.head?_eq
  have hb₂R₂ := mem_of_getLast?_eq_some hstep.rung₂.isPathFrom.getLast?_eq
  have ha₁b₂ : ¬ G.Adj a₁ b₂ := fun hadj => by
    rcases (hstep.adj_iff a₁ ha₁R₁ b₂ hb₂R₂).mp hadj with hc | hc
    · exact Set.disjoint_left.mp h.strip_stepConnected.disjoint.1 hstep.rung₂.left_mem (hc.2 ▸ hb₂B)
    · exact Set.disjoint_left.mp h.strip_stepConnected.disjoint.1 (hc.1 ▸ ha₁A)
        hstep.rung₁.right_mem
  have ha₁b₂ne : a₁ ≠ b₂ := fun he =>
    Set.disjoint_left.mp h.strip_stepConnected.disjoint.1 ha₁A (he ▸ hb₂B)
  have hlong : IsPathFrom G (a₁ :: (R ++ [b₂])) a₁ b₂ :=
    isPathFrom_cons_concat hban.isPathFrom
      (hban.isLeftStar.complete a₁ ha₁A).symm (hban.isRightStar.complete b₂ hb₂B).symm
      ha₁b₂ ha₁b₂ne (fun hm => hban.notMem a₁ hm (Or.inl (Or.inl ha₁A)))
      (fun hm => hban.notMem b₂ hm (Or.inl (Or.inr hb₂B)))
      (fun z hz hzu hadj => by
        by_cases hzv : z = v
        · exact hban.isRightStar.anticomplete a₁ (Or.inl ha₁A) (hzv ▸ hadj.symm)
        · exact hban.interior_anticomplete
            ((mem_interior_iff_of_pathFrom hban.isPathFrom).mpr ⟨hz, hzu, hzv⟩)
            (Or.inl (Or.inl ha₁A)) hadj.symm)
      (fun z hz hzv hadj => by
        by_cases hzu : z = u
        · exact hban.isLeftStar.anticomplete b₂ (Or.inl hb₂B) (hzu ▸ hadj.symm)
        · exact hban.interior_anticomplete
            ((mem_interior_iff_of_pathFrom hban.isPathFrom).mpr ⟨hz, hzu, hzv⟩)
            (Or.inl (Or.inr hb₂B)) hadj.symm)
  have hlongPL : pathLength (a₁ :: (R ++ [b₂])) = pathLength R + 2 := by
    rw [pathLength_cons_append_singleton, pathLength.eq_1]; omega
  have hlongOdd : Odd (pathLength (a₁ :: (R ++ [b₂]))) := hlongPL ▸ hRodd.add_even (by simp)
  have hlongQ : ∀ w ∈ a₁ :: (R ++ [b₂]), w ∉ Q := fun w hw => by
    rw [mem_cons_append_singleton] at hw
    rcases hw with hwa | hw | hwb
    · exact h.not_mem_Q_of_mem_strip w (Or.inl (Or.inl (hwa ▸ ha₁A)))
    · exact (hRavoid w hw).1
    · exact h.not_mem_Q_of_mem_strip w (Or.inl (Or.inr (hwb ▸ hb₂B)))
  have hnoedge : ¬ ∃ x ∈ a₁ :: (R ++ [b₂]), ∃ y ∈ a₁ :: (R ++ [b₂]), EdgeComplete G Q x y := by
    rintro ⟨x, hx, y, hy, hxy, hxQ, hyQ⟩
    rw [mem_cons_append_singleton] at hx hy
    have hx' : x = a₁ ∨ x = b₂ :=
      hx.elim Or.inl fun h1 => h1.elim (fun h2 => absurd hxQ (hRavoid x h2).2) Or.inr
    have hy' : y = a₁ ∨ y = b₂ :=
      hy.elim Or.inl fun h1 => h1.elim (fun h2 => absurd hyQ (hRavoid y h2).2) Or.inr
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact G.irrefl hxy
    · exact ha₁b₂ hxy
    · exact ha₁b₂ hxy.symm
    · exact G.irrefl hxy
  rcases completeEdge_or_leap_or_short_antipath G h.berge Q h.anticonnectedSet_Q
      (a₁ :: (R ++ [b₂])) a₁ b₂ hlong hlongQ hlongOdd
      (vertexComplete_of_mem_end_classes h a₁ (Or.inl ha₁A))
      (vertexComplete_of_mem_end_classes h b₂ (Or.inr hb₂B)) with
    hedge | ⟨-, aa, haaQ, bb, hbbQ, hleap⟩ | ⟨h3, -⟩
  · exact hnoedge hedge
  · exact false_of_leap_on_banister_ext h hban hRlen3 hRavoid haaQ hbbQ hleap
  · omega

omit [DecidableEq V] [Fintype V] in
/-- In the setting for a 2-breaker, every path from an `A`-complete vertex to a vertex with a
neighbour in `B ∪ C` contains a vertex that lies in `Q` or is complete to `Q`. -/
theorem exists_mem_or_vertexComplete_of_path [Finite V] {G : SimpleGraph V} {A C B : Set V} {a₀ b₀
    : V} {R₀ : List V} {Q : Set V}
    (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) :
    ∀ (p : List V) (u v : V), IsPathFrom G p u v → VertexComplete G u A →
      (∃ z ∈ B ∪ C, G.Adj v z) →
      ∃ w ∈ p, w ∈ Q ∨ VertexComplete G w Q := by
  have := Fintype.ofFinite V
  classical
  intro p₀ u₀ v₀ hp₀ hu₀ hv₀
  by_contra hgoal
  have hav₀ : ∀ w ∈ p₀, w ∉ Q ∧ ¬ VertexComplete G w Q := fun w hw =>
    ⟨fun hwQ => hgoal ⟨w, hw, Or.inl hwQ⟩, fun hwQ => hgoal ⟨w, hw, Or.inr hwQ⟩⟩
  have hex : ∃ n : ℕ, ∃ (p : List V) (u v : V),
      p.length = n ∧ UnguardedPath G A C B Q p u v :=
    ⟨p₀.length, p₀, u₀, v₀, rfl, ⟨hp₀, hu₀, hv₀, hav₀⟩⟩
  obtain ⟨p, u, v, hplen, hp⟩ := Nat.find_spec hex
  have hmin : ∀ (p' : List V) (u' v' : V), UnguardedPath G A C B Q p' u' v' →
      p.length ≤ p'.length := fun p' u' v' hp' => by_contra fun hlt =>
    Nat.find_min hex (m := p'.length) (by omega) ⟨p', u', v', rfl, hp'⟩
  have hpNoC := minimal_unguardedPath_avoids_C h hp hmin
  have hpOutside : ∀ w ∈ p, w ∉ A ∪ B ∪ C := fun w hw hwS => hwS.elim
    (fun hwAB => (hp.avoids w hw).2 (vertexComplete_of_mem_end_classes h w hwAB)) (hpNoC w hw)
  have hu_mem := mem_of_head?_eq_some hp.path.head?_eq
  have hstartStar := start_is_leftStar h hp.startComplete (hp.avoids u hu_mem).1
    (hp.avoids u hu_mem).2
  obtain ⟨z, hz, hvz⟩ := hp.finishAttached
  rcases major_or_banister_of_leftStar_attachment G h.berge h.noK4 h.noPrism h.noBreaker
      A C B a₀ b₀ R₀ h.staircase_maximal {w : V | w ∈ p} hpOutside
      (connectedSet_setOf_mem_of_isPathList hp.path.isPathList)
      ⟨u, hu_mem, hstartStar⟩ ⟨z, hz, v, mem_of_getLast?_eq_some hp.path.getLast?_eq, hvz.symm⟩ with
    ⟨w, hwF, hwmaj⟩ | ⟨u', v', R, hRF, hban⟩
  · exact (mem_or_vertexComplete_of_major h w hwmaj).elim (hp.avoids w hwF).1 (hp.avoids w hwF).2
  · exact false_of_unguarded_banister h hban fun w hw => hp.avoids w (hRF w hw)

end PaperLib.PerfectGraph
