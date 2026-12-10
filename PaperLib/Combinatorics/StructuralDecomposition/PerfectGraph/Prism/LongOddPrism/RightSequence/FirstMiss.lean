/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.RightSequenceFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.DiagonalAntipath.StarEnds
import Mathlib.Tactic.TypeStar

/-!
# The first term that misses the left end

The first term of a right-sequence that is not adjacent to `a₀` is a right star. A central term
would form a 2-breaker by itself. A left-diagonal term can be followed through its predecessors
until a term with the forbidden pattern appears.

## Main results

* `isRightStar_of_first_nonadj_left_end`: the first such term is a right star

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem anticonnected_singleton {G : SimpleGraph V} (v : V) :
    AnticonnectedSet G ({v} : Set V) := by
  intro a b
  have hab : a = b := Subtype.ext (a.2.trans b.2.symm)
  subst b
  exact SimpleGraph.Reachable.refl a

omit [DecidableEq V] [Fintype V] in
/-- The first term of a right-sequence not adjacent to `a₀` cannot be left-diagonal. -/
private theorem not_leftDiagonal_of_first_nonadj [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G s t R₁ R₂ R₃)
    (h1br : ¬ ∃ A' C' B' F Q : Set V, IsOneBreaker G A' C' B' F Q)
    (h2br : ¬ ∃ (A' C' B' : Set V) (a' : V) (R' : List V) (b' : V) (Q : Set V),
      IsTwoBreaker G A' C' B' a' R' b' Q)
    {A C B : Set V} {a₀ b₀ : V} {R₀ x : List V}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (hx : IsRightSequence G A C B x)
    {i : ℕ} (hi : i < x.length)
    (hprev : ∀ (j : ℕ) (hj : j < i), G.Adj x[j] a₀)
    (hbad : ¬ G.Adj x[i] a₀)
    (hvleft : LeftDiagonal G A C B R₀ b₀ x[i]) : False := by
  classical
  have := Fintype.ofFinite V
  have hStair := hK.1.1
  let v : V := x[i]
  have hvB : VertexComplete G v B := hx.1.2 v (List.getElem_mem hi)
  obtain ⟨L, j, hj, hL, hidx, hleftInt, hnleft⟩ :=
    exists_predecessor_chain hx (LeftDiagonal G A C B R₀ b₀)
      (fun w hw a ha => hw.2 a (Or.inl ha)) i hi
  have hz_ne_v : x[j] ≠ v := fun heq => hnleft (by simpa [v, heq] using hvleft)
  have hjle : j ≤ i := by
    obtain ⟨k, _, hki, hkz⟩ := hidx x[j] (mem_of_getLast?_eq_some hL.2.2)
    have hkj : k = j := (List.Nodup.getElem_inj_iff hx.1.1).mp hkz
    simpa [hkj] using hki
  have hjlt : j < i := lt_of_le_of_ne hjle (fun h => hz_ne_v (by subst h; rfl))
  have hza : G.Adj x[j] a₀ := hprev j hjlt
  have hzB : VertexComplete G x[j] B := hx.1.2 _ (List.getElem_mem hj)
  have hzright : RightDiagonal G A C B a₀ R₀ x[j] := by
    refine ⟨bComplete_adj_left_not_mem_staircase hStair hzB hza, ?_⟩
    intro y hy
    rcases hy with hyB | hya
    · exact hzB y hyB
    · simpa [Set.mem_singleton_iff.mp hya] using hza
  have hInt : ∀ w ∈ interior L,
      LeftDiagonal G A C B R₀ b₀ w ∧ RightDiagonal G A C B a₀ R₀ w := by
    intro w hw
    obtain ⟨hwL, hw_ne_v, hw_ne_z⟩ := (mem_interior_iff_of_pathFrom hL).mp hw
    have hwleft := hleftInt w hwL hw_ne_z
    obtain ⟨k, hk, hki, hkw⟩ := hidx w hwL
    have hki' : k < i := lt_of_le_of_ne hki (fun h => hw_ne_v (by subst h; exact hkw.symm))
    have hwa : G.Adj w a₀ := by rw [← hkw]; exact hprev k hki'
    have hwB : VertexComplete G w B := by rw [← hkw]; exact hx.1.2 _ (List.getElem_mem hk)
    refine ⟨hwleft, bComplete_adj_left_not_mem_staircase hStair hwB hwa, ?_⟩
    intro y hy
    rcases hy with hyB | hya
    · exact hwB y hyB
    · simpa [Set.mem_singleton_iff.mp hya] using hwa
  have hv_not_right : ¬ RightDiagonal G A C B a₀ R₀ v := fun hr =>
    hbad (by simpa [v] using hr.2 a₀ (Or.inr rfl))
  obtain ⟨hvLeftStar, -⟩ := stars_of_diagonal_antipath G hG hK4 heven h1br h2br
    A C B a₀ b₀ R₀ hK L v x[j] hL hInt ⟨hvleft, hv_not_right⟩ ⟨hzright, hnleft⟩
  obtain ⟨b, hb⟩ := hStair.stepConnected.nonempty.2
  exact absurd (hvB b hb) (hvLeftStar.anticomplete b (Or.inl hb))

omit [DecidableEq V] [Fintype V] in
/-- A central major vertex missing `a₀` forms a singleton 2-breaker, contradicting `h2br`. -/
private theorem not_central_of_nonadj
    {G : SimpleGraph V}
    (h2br : ¬ ∃ (A' C' B' : Set V) (a' : V) (R' : List V) (b' : V) (Q : Set V),
      IsTwoBreaker G A' C' B' a' R' b' Q)
    {A C B : Set V} {a₀ b₀ v : V} {R₀ : List V}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (hvout : v ∉ staircaseVertices A C B R₀)
    (hvmajor : MajorForStaircase G A C B R₀ v)
    (hvcentral : CentralForStaircase G A C B a₀ R₀ b₀ v)
    (hbad : ¬ G.Adj v a₀) : False := by
  have hStair := hK.1.1
  obtain ⟨r, hr, hvr⟩ := hvmajor.exists_adj_banister
  apply h2br
  refine ⟨A, C, B, a₀, R₀, b₀, ({v} : Set V),
    ⟨hK, ⟨?_, anticonnected_singleton v⟩, ?_, ?_, ?_⟩⟩
  · intro q hq
    simpa [Set.mem_singleton_iff.mp hq] using hvout
  · obtain ⟨a, ha⟩ := hStair.stepConnected.nonempty.1
    obtain ⟨b, hb⟩ := hStair.stepConnected.nonempty.2
    refine ⟨⟨a, ha, fun q hq => ?_⟩, ⟨b, hb, fun q hq => ?_⟩⟩
    · rw [Set.mem_singleton_iff.mp hq]; exact (hvcentral.complete a (Or.inl ha)).symm
    · rw [Set.mem_singleton_iff.mp hq]; exact (hvcentral.complete b (Or.inr hb)).symm
  · exact ⟨fun hc => hbad (hc v rfl).symm, fun hc => hvcentral.not_adj_right (hc v rfl).symm⟩
  · exact ⟨r, hr, fun q hq => by rw [Set.mem_singleton_iff.mp hq]; exact hvr.symm⟩

omit [DecidableEq V] [Fintype V] in
/-- Suppose `G` is Berge with no appearance of `K₄`, no even prism, no 1-breaker and no 2-breaker,
and the staircase is strongly maximal. If `x[i]` is the first term of a right-sequence not adjacent
to `a₀`, then `x[i]` is a right star. -/
theorem isRightStar_of_first_nonadj_left_end [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G s t R₁ R₂ R₃)
    (h1br : ¬ ∃ A' C' B' F Q : Set V, IsOneBreaker G A' C' B' F Q)
    (h2br : ¬ ∃ (A' C' B' : Set V) (a' : V) (R' : List V) (b' : V) (Q : Set V),
      IsTwoBreaker G A' C' B' a' R' b' Q)
    {A C B : Set V} {a₀ b₀ : V} {R₀ x : List V}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (hx : IsRightSequence G A C B x)
    (i : ℕ) (hi : i < x.length)
    (hprev : ∀ (j : ℕ) (hj : j < i), G.Adj x[j] a₀)
    (hbad : ¬ G.Adj x[i] a₀) :
    IsRightStar G A C B x[i] := by
  classical
  have := Fintype.ofFinite V
  have hStair := hK.1.1
  let v : V := x[i]
  have hvB : VertexComplete G v B := hx.1.2 v (List.getElem_mem hi)
  by_cases hvb : v = b₀
  · simpa [v, hvb] using hStair.isBanister.isRightStar
  have hvout : v ∉ staircaseVertices A C B R₀ := bComplete_not_mem_staircase hStair hvB hvb
  rcases bComplete_rightStar_or_major hG hK4 heven h1br hK.1 hvout hvB with hvstar | hvmajor
  · exact hvstar
  rcases major_diagonal_or_central hG hK4 heven h1br hK.1 hvout hvmajor with
    hvleft | hvright | hvcentral
  · exact False.elim (not_leftDiagonal_of_first_nonadj hG hK4 heven h1br h2br hK hx hi hprev hbad
      hvleft)
  · exact absurd (hvright.2 a₀ (Or.inr rfl)) hbad
  · exact False.elim (not_central_of_nonadj h2br hK hvout hvmajor hvcentral hbad)

end PaperLib.PerfectGraph
