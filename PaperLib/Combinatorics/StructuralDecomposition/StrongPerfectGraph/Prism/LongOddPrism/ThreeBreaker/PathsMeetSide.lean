/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.ThreeBreaker.BreakerContext
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.RightSequence.RightSequenceFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.DiagonalAntipath.StarEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.LeftStarBanister.MajorOrBanister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import Mathlib.Tactic.TypeStar

/-!
# Paths to the right end meet one side

Every path from `A ∪ C` to `b₀` has an interior vertex in the set `X ∪ Y ∪ B` of the skew partition.

## Main results

* `ThreeBreakerContext.exists_interior_mem_breakerSide`: such a path meets the side

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Equal indices give equal list elements. -/
private theorem getElem_eq_of_eq {l : List V} {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h
  rfl

/-- A major vertex outside the strip and outside `breakerSide` leads to a contradiction by
extending `x`, forming a 2-breaker, or applying the diagonal-antipath theorem. -/
private theorem false_of_major_outside_breakerSide [Finite V] {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ v : V} {R₀ x : List V} (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x)
    (hvOut : v ∉ A ∪ B ∪ C) (hvW : v ∉ breakerSide G A C B x)
    (hvmaj : MajorForStaircase G A C B R₀ v) : False := by
  classical
  have hvx : v ∉ x := fun hvx => hvW (Or.inl (Or.inl hvx))
  have hvAX : ¬ VertexComplete G v (A ∪ breakerTerms x) := fun hvcomp =>
    hvW (Or.inl (Or.inr ⟨hvOut, hvcomp⟩))
  by_cases hvB : VertexComplete G v B
  · have hseq : IsRightSequence G A C B (x ++ [v]) := by
      apply rightSequence_snoc c.isRightSequence hvx hvB
      · intro hvA
        rw [VertexComplete] at hvAX
        push Not at hvAX
        obtain ⟨y, hy, hny⟩ := hvAX
        rcases hy with hyA | hyx
        · exact False.elim (hny (hvA y hyA))
        · exact ⟨y, hyx, fun h => hny h.symm⟩
      · intro hvanti
        obtain ⟨a, ha, hva⟩ := hvmaj.exists_adj_left
        exact False.elim (hvanti a ha hva)
    have hmax := c.maximal (x ++ [v]) hseq
    rw [List.length_append, List.length_singleton] at hmax
    omega
  · have hdiag := major_diagonal_or_central c.isBerge c.not_appears_K4 c.not_exists_isEvenPrism
      c.not_exists_isOneBreaker c.staircase_maximal hvmaj.notMem hvmaj
    have hnright : ¬ RightDiagonal G A C B a₀ R₀ v := fun hr =>
      hvB (fun b hb => hr.2 b (Or.inl hb))
    have hncentral : ¬ CentralForStaircase G A C B a₀ R₀ b₀ v := by
      intro hc
      apply c.not_exists_isTwoBreaker
      refine ⟨A, C, B, a₀, R₀, b₀, ({v} : Set V), c.stronglyMaximalStaircase, ⟨?_, ?_⟩,
        ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · intro q hq
        exact (Set.mem_singleton_iff.mp hq).symm ▸ hvmaj.notMem
      · intro q₁ q₂
        have heq : q₁ = q₂ := Subtype.ext (q₁.property.trans q₂.property.symm)
        rw [heq]
      · obtain ⟨a, ha⟩ := c.A_nonempty
        exact ⟨a, ha, fun q hq =>
          (Set.mem_singleton_iff.mp hq).symm ▸ (hc.complete a (Or.inl ha)).symm⟩
      · obtain ⟨b, hb⟩ := c.B_nonempty
        exact ⟨b, hb, fun q hq =>
          (Set.mem_singleton_iff.mp hq).symm ▸ (hc.complete b (Or.inr hb)).symm⟩
      · exact fun ha₀ => hc.not_adj_left (ha₀ v rfl).symm
      · exact fun hb₀ => hc.not_adj_right (hb₀ v rfl).symm
      · obtain ⟨z, hzR, hvz⟩ := hvmaj.exists_adj_banister
        exact ⟨z, hzR, fun q hq => (Set.mem_singleton_iff.mp hq).symm ▸ hvz.symm⟩
    have hvleft : LeftDiagonal G A C B R₀ b₀ v :=
      hdiag.resolve_right (fun h => h.elim hnright hncentral)
    have hvX : ¬ VertexComplete G v (breakerTerms x) := by
      intro hvcomp
      apply hvAX
      rintro y (hyA | hyX)
      · exact hvleft.2 y (Or.inl hyA)
      · exact hvcomp y hyX
    let LD : V → Prop := fun w => LeftDiagonal G A C B R₀ b₀ w
    have hLD : ∀ w, LD w → VertexComplete G w A := fun _ hw a ha => hw.2 a (Or.inl ha)
    obtain ⟨T, z, hT, hzx, hTint, hznotleft⟩ :=
      exists_chain_from_vertex c.isRightSequence LD hLD hvx hvX
    have hright_of_x : ∀ w ∈ x, RightDiagonal G A C B a₀ R₀ w := by
      intro w hw
      refine ⟨c.x_not_mem_staircase w hw, ?_⟩
      rintro y (hyB | rfl)
      · exact c.vertexComplete_B w hw y hyB
      · exact c.adj_a₀ w hw
    have hTdiag : ∀ w ∈ interior T,
        LeftDiagonal G A C B R₀ b₀ w ∧ RightDiagonal G A C B a₀ R₀ w := by
      intro w hw
      obtain ⟨hwx, hwleft⟩ := hTint w hw
      exact ⟨hwleft, hright_of_x w hwx⟩
    have hstars := stars_of_diagonal_antipath G c.isBerge c.not_appears_K4 c.not_exists_isEvenPrism
      c.not_exists_isOneBreaker c.not_exists_isTwoBreaker A C B a₀ b₀ R₀ c.stronglyMaximalStaircase
      T v z hT hTdiag ⟨hvleft, hnright⟩
      ⟨hright_of_x z hzx, hznotleft⟩
    obtain ⟨b, hb, hvb⟩ := hvmaj.exists_adj_right
    exact hstars.1.anticomplete b (Or.inl hb) hvb

/-- A reversed banister on the suffix avoiding `breakerSide` extends the maximum right-sequence. -/
private theorem false_of_banister_on_suffix {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ r s : V} {R₀ x Q : List V} (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x)
    (hbanSwap : IsBanister G B C A r Q s)
    (hrW : r ∉ breakerSide G A C B x) (hsW : s ∉ breakerSide G A C B x) : False := by
  classical
  have hban : IsBanister G A C B s Q.reverse r := by
    refine ⟨isPathFrom_reverse hbanSwap.isPathFrom, ?_,
      isLeftStar_swap.mpr hbanSwap.isRightStar, isRightStar_swap.mpr hbanSwap.isLeftStar, ?_⟩
    · intro w hw
      have hout := hbanSwap.notMem w (List.mem_reverse.mp hw)
      rintro ((hwA | hwB) | hwC)
      · exact hout (Or.inl (Or.inr hwA))
      · exact hout (Or.inl (Or.inl hwB))
      · exact hout (Or.inr hwC)
    · intro _ hw _ hy
      apply hbanSwap.interior_anticomplete (mem_interior_reverse.mp hw)
      rcases hy with (hyA | hyB) | hyC
      · exact Or.inl (Or.inr hyA)
      · exact Or.inl (Or.inl hyB)
      · exact Or.inr hyC
  have hrx : r ∉ x := fun hrx => hrW (Or.inl (Or.inl hrx))
  have hsX : ¬ VertexComplete G s (breakerTerms x) := by
    intro hscomp
    apply hsW
    refine Or.inl (Or.inr ⟨hban.isLeftStar.notMem, ?_⟩)
    rintro y (hyA | hyX)
    · exact hban.isLeftStar.complete y hyA
    · exact hscomp y hyX
  rw [VertexComplete] at hsX
  push Not at hsX
  obtain ⟨y, hyx, hsy⟩ := hsX
  have hseq : IsRightSequence G A C B (x ++ [r]) := by
    apply rightSequence_snoc c.isRightSequence hrx hban.isRightStar.complete
    · intro hrA
      obtain ⟨a, ha⟩ := c.A_nonempty
      exact False.elim (hban.isRightStar.anticomplete a (Or.inl ha) (hrA a ha))
    · intro _
      exact ⟨s, Q.reverse, hban, y, hyx, hsy⟩
  have hmax := c.maximal (x ++ [r]) hseq
  rw [List.length_append, List.length_singleton] at hmax
  omega

/-- Every path from a vertex of `A ∪ C` to `b₀` has an interior vertex in `breakerSide`. -/
theorem ThreeBreakerContext.exists_interior_mem_breakerSide [Finite V] {G : SimpleGraph V} {A C B :
    Set V} {a₀ b₀ : V} {R₀ : List V}
    {x : List V} (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x)
    {u : V} {P : List V} (hu : u ∈ A ∪ C) (hP : IsPathFrom G P u b₀) :
    ∃ w ∈ interior P, w ∈ breakerSide G A C B x := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨-, hPnd, -⟩, -, -⟩ := id hP
  obtain ⟨hAB, -, hBC⟩ := c.strip_stepConnected.disjoint
  have hpos : 0 < P.length := path_length_pos hP.1
  have hlast : P.length - 1 < P.length := by omega
  have hPzero : P[0]'hpos = u := getElem_zero_of_head? hP.2.1 hpos
  have hPlast : P[P.length - 1]'hlast = b₀ := getElem_last_of_getLast? hP.2.2 hpos
  let InStrip : ℕ → Prop := fun i => ∃ hi : i < P.length, P[i]'hi ∈ A ∪ B ∪ C
  have hzero : InStrip 0 :=
    ⟨hpos, by rw [hPzero]; exact hu.elim (fun h => Or.inl (Or.inl h)) Or.inr⟩
  let i := Nat.findGreatest InStrip (P.length - 1)
  obtain ⟨hiP, hiS⟩ : InStrip i := Nat.findGreatest_spec (m := 0) (Nat.zero_le _) hzero
  have hiLe : i ≤ P.length - 1 := Nat.findGreatest_le _
  have hiLt : i < P.length - 1 := by
    rcases lt_or_eq_of_le hiLe with h | h
    · exact h
    · exfalso
      apply c.rightStar_b₀.notMem
      rw [← hPlast, ← getElem_eq_of_eq hiP hlast h]
      exact hiS
  have hiNext : i + 1 < P.length := by omega
  let R : List V := P.drop (i + 1)
  have hR : IsPathFrom G R (P[i + 1]'hiNext) b₀ := by
    refine ⟨isPathList_drop hP.1 hiNext, ?_, ?_⟩
    · rw [List.head?_drop, List.getElem?_eq_getElem hiNext]
    · rw [List.getLast?_drop, ite_eq_right (by omega)]
      exact hP.2.2
  have hRpos : ∀ w ∈ R, ∃ (k : ℕ) (hk : k < P.length),
      i + 1 ≤ k ∧ k ≤ P.length - 1 ∧ P[k]'hk = w := by
    intro w hw
    obtain ⟨j, hj, hjw⟩ := List.mem_iff_getElem.mp hw
    have hj' : j < P.length - (i + 1) := by rw [List.length_drop] at hj; exact hj
    refine ⟨i + 1 + j, by omega, by omega, by omega, ?_⟩
    exact (List.getElem_drop).symm.trans hjw
  have hRoutside : ∀ w ∈ R, w ∉ A ∪ B ∪ C := by
    intro w hwR hwS
    obtain ⟨k, hk, hik, hklast, hkw⟩ := hRpos w hwR
    exact Nat.findGreatest_is_greatest (P := InStrip) (n := P.length - 1)
      (by omega) hklast ⟨hk, hkw.symm ▸ hwS⟩
  have hRoutsideW : ∀ w ∈ R, w ∉ breakerSide G A C B x := by
    intro w hwR
    obtain ⟨k, hk, hik, hklast, hkw⟩ := hRpos w hwR
    by_cases hkend : k = P.length - 1
    · have hwb : w = b₀ := hkw.symm.trans ((getElem_eq_of_eq hk hlast hkend).trans hPlast)
      rw [hwb]
      exact c.b₀_not_mem_W
    · apply hcon w
      rw [mem_interior_iff_of_pathFrom hP]
      refine ⟨hkw ▸ List.getElem_mem hk, ?_, ?_⟩
      · intro hwu
        have := hPnd.getElem_inj_iff.mp (hkw.trans (hwu.trans hPzero.symm))
        omega
      · intro hwb
        have := hPnd.getElem_inj_iff.mp (hkw.trans (hwb.trans hPlast.symm))
        omega
  have hiAC : P[i]'hiP ∈ A ∪ C := by
    rcases hiS with (hiA | hiB) | hiC
    · exact Or.inl hiA
    · exfalso
      have hinu : P[i]'hiP ≠ u := by
        intro heu
        rw [heu] at hiB
        rcases hu with huA | huC
        · exact (Set.disjoint_left.mp hAB huA) hiB
        · exact (Set.disjoint_left.mp hBC hiB) huC
      have hinb : P[i]'hiP ≠ b₀ := fun heb =>
        c.rightStar_b₀.notMem (heb ▸ Or.inl (Or.inr hiB))
      exact hcon (P[i]'hiP)
        ((mem_interior_iff_of_pathFrom hP).mpr ⟨List.getElem_mem hiP, hinu, hinb⟩) (Or.inr hiB)
    · exact Or.inr hiC
  let F : Set V := {w : V | w ∈ R}
  have hFsub : F ⊆ (B ∪ A ∪ C)ᶜ := by
    intro w hwF
    have hout := hRoutside w hwF
    rintro ((hwB | hwA) | hwC)
    · exact hout (Or.inl (Or.inr hwB))
    · exact hout (Or.inl (Or.inl hwA))
    · exact hout (Or.inr hwC)
  have hFconn : ConnectedSet G F := connectedSet_setOf_mem_of_isPathList hR.1
  have hbF : b₀ ∈ F := List.mem_of_mem_getLast? hR.2.2
  have hqF : P[i + 1]'hiNext ∈ F := List.mem_of_mem_head? hR.2.1
  have hatt : (attachments G F (A ∪ C)).Nonempty :=
    ⟨P[i]'hiP, hiAC, P[i + 1]'hiNext, hqF, path_adj_succ hP.1 hiNext⟩
  have hmaxswap : MaximalStaircase G B C A b₀ R₀.reverse a₀ :=
    maximalStaircase_swap.mp c.staircase_maximal
  have hleftb : IsLeftStar G B C A b₀ := isRightStar_swap.mp c.rightStar_b₀
  rcases major_or_banister_of_leftStar_attachment G c.isBerge c.not_appears_K4
      c.not_exists_isEvenPrism c.not_exists_isOneBreaker B C A b₀ a₀ R₀.reverse hmaxswap F hFsub
      hFconn ⟨b₀, hbF, hleftb⟩ hatt with
    ⟨v, hvF, hvmajSwap⟩ | ⟨r, s, Q, hQF, hbanSwap⟩
  · exact false_of_major_outside_breakerSide c (hRoutside v hvF) (hRoutsideW v hvF)
      (majorForStaircase_swap.mpr hvmajSwap)
  · exact false_of_banister_on_suffix c hbanSwap
      (hRoutsideW r (hQF r (List.mem_of_mem_head? hbanSwap.isPathFrom.2.1)))
      (hRoutsideW s (hQF s (List.mem_of_mem_getLast? hbanSwap.isPathFrom.2.2)))

end PaperLib.PerfectGraph
