/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.TwoPathsHole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.Rungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Banister.OptimalSeparation
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.SelectedRungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.StepConnectedStrip.OddRungs
import Mathlib.Tactic.TypeStar

/-!
# How the left end sees a second banister

Take two separated banisters `a-P-b` and `r-Q-v`, where `v` sees exactly `b` on `P` and `a` misses
`v`. Comparing two holes shows that `a` sees exactly `r` on `Q`.

## Main results

* `left_end_sees_exactly_left_end`: `a` sees exactly `r` on `Q`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem path_length_two_of_ne {G : SimpleGraph V} {P : List V} {a b : V}
    (hP : IsPathFrom G P a b) (hab : a ≠ b) : 2 ≤ P.length := by
  have hpos : 0 < P.length := path_length_pos hP.1
  by_contra h
  have hone : P.length = 1 := by omega
  obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp hone
  have hza : z = a := Option.some.inj hP.2.1
  have hzb : z = b := Option.some.inj hP.2.2
  exact hab (hza.symm.trans hzb)

omit [DecidableEq V] [Fintype V] in
/-- Appending `v` to `P` gives an induced path from `a` to `v` whose interior lies in `P.tail`. -/
private theorem extended_banister_path
    {G : SimpleGraph V} {A C B : Set V} {a b r v : V} {P Q : List V}
    (hP : IsBanister G A C B a P b) (hQ : IsBanister G A C B r Q v)
    (hvonly : ∀ z ∈ P, (G.Adj z v ↔ z = b))
    (hdisj : ∀ z ∈ P, z ∉ Q) :
    IsPathFrom G (P ++ [v]) a v ∧ ∀ z ∈ interior (P ++ [v]), z ∈ P.tail := by
  have hvQ : v ∈ Q := mem_of_getLast?_eq_some hQ.isPathFrom.2.2
  have hbP : b ∈ P := mem_of_getLast?_eq_some hP.isPathFrom.2.2
  have hvP : v ∉ P := fun hv => hdisj v hv hvQ
  have hvaP : G.Adj v b := ((hvonly b hbP).2 rfl).symm
  have hvotherP : ∀ z ∈ P, z ≠ b → ¬ G.Adj v z := fun z hz hzb hvz =>
    hzb ((hvonly z hz).1 hvz.symm)
  have hP₁ : IsPathFrom G (P ++ [v]) a v :=
    isPathFrom_concat hP.isPathFrom hvaP hvP hvotherP
  refine ⟨hP₁, ?_⟩
  intro z hz
  have hd := (mem_interior_iff_of_pathFrom hP₁).1 hz
  have hzP : z ∈ P := by
    rcases List.mem_append.mp hd.1 with hzP | hzv
    · exact hzP
    · exact absurd (List.mem_singleton.mp hzv) hd.2.2
  exact (mem_tail_iff_of_pathFrom hP.isPathFrom).2 ⟨hzP, hd.2.1⟩

omit [DecidableEq V] [Fintype V] in
/-- Under the separation hypotheses, `a` must have at least one neighbour on `Q`. -/
private theorem exists_adj_on_banister [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G s t R₁ R₂ R₃)
    {A C B : Set V} (hS : StepConnected G A C B)
    {a b r v : V} {P Q : List V}
    (hP : IsBanister G A C B a P b) (hQ : IsBanister G A C B r Q v)
    (hPlen : 2 ≤ P.length) (hP₁ : IsPathFrom G (P ++ [v]) a v)
    (hP₁int : ∀ z ∈ interior (P ++ [v]), z ∈ P.tail)
    (hnolink : ¬ ((({z : V | z ∈ P.tail} ∩ {z : V | z ∈ Q.dropLast}).Nonempty) ∨
      ∃ p ∈ P.tail, ∃ q ∈ Q.dropLast, G.Adj p q))
    (hdisj : ∀ z ∈ P, z ∉ Q) :
    ∃ z ∈ Q, G.Adj a z := by
  obtain ⟨a₁, ha₁⟩ := hS.nonempty.1
  have haP : a ∈ P := mem_of_head?_eq_some hP.isPathFrom.2.1
  have hnoMeet : ∀ p ∈ P.tail, ∀ q ∈ Q.dropLast, p ≠ q := fun p hp q hq hpq =>
    hnolink (Or.inl ⟨p, hp, hpq ▸ hq⟩)
  have hnoEdge := halves_anticomplete_of_not_linked hnolink
  by_contra hn
  push Not at hn
  have ha₁Q : a₁ ∉ Q := fun haQ => hQ.notMem a₁ haQ (Or.inl (Or.inl ha₁))
  have ha₁r : G.Adj a₁ r := (hQ.isLeftStar.complete a₁ ha₁).symm
  have ha₁other : ∀ z ∈ Q, z ≠ r → ¬ G.Adj a₁ z := by
    intro z hz hzr
    by_cases hzv : z = v
    · subst z
      exact fun h => hQ.isRightStar.anticomplete a₁ (Or.inl ha₁) h.symm
    · intro h
      exact hQ.interior_anticomplete
        ((mem_interior_iff_of_pathFrom hQ.isPathFrom).2 ⟨hz, hzr, hzv⟩)
        (Or.inl (Or.inl ha₁)) h.symm
  have htail : IsPathFrom G (a₁ :: Q) a₁ v :=
    isPathFrom_cons hQ.isPathFrom ha₁r ha₁Q ha₁other
  have ha_ne_a₁ : a ≠ a₁ := fun haa =>
    hP.isLeftStar.notMem (haa ▸ Or.inl (Or.inl ha₁))
  have haQ : a ∉ Q := fun haq => hdisj a haP haq
  have ha_tail : a ∉ a₁ :: Q := by
    simp only [List.mem_cons, not_or]
    exact ⟨ha_ne_a₁, haQ⟩
  have hP₂ : IsPathFrom G (a :: a₁ :: Q) a v :=
    isPathFrom_cons htail (hP.isLeftStar.complete a₁ ha₁) ha_tail (by
      intro z hz hza₁
      rcases List.mem_cons.mp hz with h | h
      · exact absurd h hza₁
      · exact hn z h)
  have hP₂int : ∀ z ∈ interior (a :: a₁ :: Q), z = a₁ ∨ z ∈ Q.dropLast := by
    intro z hz
    have hd := (mem_interior_iff_of_pathFrom hP₂).1 hz
    rcases List.mem_cons.mp hd.1 with hza | hzrest
    · exact absurd hza hd.2.1
    rcases List.mem_cons.mp hzrest with hza₁ | hzQ
    · exact Or.inl hza₁
    · exact Or.inr ((mem_dropLast_iff_of_pathFrom hQ.isPathFrom).2 ⟨hzQ, hd.2.2⟩)
  have hdisjInt : ∀ z ∈ interior (P ++ [v]), z ∉ interior (a :: a₁ :: Q) := by
    intro z hz₁ hz₂
    have hzTail := hP₁int z hz₁
    rcases hP₂int z hz₂ with hza₁ | hzQ
    · subst z
      exact hP.notMem a₁ (List.mem_of_mem_tail hzTail) (Or.inl (Or.inl ha₁))
    · exact hnoMeet z hzTail z hzQ rfl
  have hantiInt : ∀ z ∈ interior (P ++ [v]), ∀ y ∈ interior (a :: a₁ :: Q), ¬ G.Adj z y := by
    intro z hz₁ y hy₂
    have hzTail := hP₁int z hz₁
    rcases hP₂int y hy₂ with hya₁ | hyQ
    · subst y
      have hzP : z ∈ P := List.mem_of_mem_tail hzTail
      have hzneA : z ≠ a := (mem_tail_iff_of_pathFrom hP.isPathFrom).1 hzTail |>.2
      by_cases hzb : z = b
      · subst z
        exact hP.isRightStar.anticomplete a₁ (Or.inl ha₁)
      · exact hP.interior_anticomplete
          ((mem_interior_iff_of_pathFrom hP.isPathFrom).2 ⟨hzP, hzneA, hzb⟩)
          (Or.inl (Or.inl ha₁))
    · exact hnoEdge z hzTail y hyQ
  have hP₁len : 3 ≤ (P ++ [v]).length := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hP₂len : 3 ≤ (a :: a₁ :: Q).length := by
    have hQpos : 0 < Q.length := path_length_pos hQ.isPathFrom.1
    simp only [List.length_cons]
    omega
  obtain ⟨hhole, hhlen⟩ := odd_hole_of_two_paths hP₁ hP₂ hP₁len hP₂len hdisjInt hantiInt
  have he := hG.even_of_isHoleList hhole
  rw [hhlen] at he
  obtain ⟨kp, hkp⟩ := (odd_rungs_and_odd_banister G hG heven A C B hS a b P hP).2
  obtain ⟨kq, hkq⟩ := (odd_rungs_and_odd_banister G hG heven A C B hS r v Q hQ).2
  obtain ⟨ke, hke⟩ := he
  have hPlength := length_eq_pathLength_add_one hP.isPathFrom.1
  have hQlength := length_eq_pathLength_add_one hQ.isPathFrom.1
  simp only [pathLength, List.length_append, List.length_cons, List.length_nil]
    at hkp hkq hke hPlength hQlength
  omega

omit [DecidableEq V] [Fintype V] in
/-- Adding `a` before and `v` after a strip rung `a₁-U-d` gives an induced path `a :: (U ++ [v])`
whose interior lies in `U`. -/
private theorem path_via_rung
    {G : SimpleGraph V} {A C B : Set V} {a b r v a₁ d : V} {P Q U : List V}
    (hP : IsBanister G A C B a P b) (hQ : IsBanister G A C B r Q v)
    (hU : IsRungOfStrip G A C B a₁ U d) (hav : ¬ G.Adj a v) (hab : a ≠ v) :
    IsPathFrom G (a :: (U ++ [v])) a v ∧ ∀ y ∈ interior (a :: (U ++ [v])), y ∈ U := by
  have haU : a ∉ U := fun haU => hP.isLeftStar.notMem (rung_mem_strip hU a haU)
  have hvU : v ∉ U := fun hvU => hQ.isRightStar.notMem (rung_mem_strip hU v hvU)
  have haotherU : ∀ y ∈ U, y ≠ a₁ → ¬ G.Adj a y := by
    intro y hy hya₁
    rcases rung_mem_strip hU y hy with (hyA | hyB) | hyC
    · exact absurd (hU.eq_left y hy hyA) hya₁
    · exact hP.isLeftStar.anticomplete y (Or.inl hyB)
    · exact hP.isLeftStar.anticomplete y (Or.inr hyC)
  have hvotherU : ∀ y ∈ U, y ≠ d → ¬ G.Adj v y := by
    intro y hy hyd
    rcases rung_mem_strip hU y hy with (hyA | hyB) | hyC
    · exact hQ.isRightStar.anticomplete y (Or.inl hyA)
    · exact absurd (hU.eq_right y hy hyB) hyd
    · exact hQ.isRightStar.anticomplete y (Or.inr hyC)
  have hP₃ : IsPathFrom G (a :: (U ++ [v])) a v :=
    isPathFrom_cons_concat hU.isPathFrom
      (hP.isLeftStar.complete a₁ hU.left_mem) (hQ.isRightStar.complete d hU.right_mem)
      hav hab haU hvU haotherU hvotherU
  refine ⟨hP₃, ?_⟩
  intro y hy
  have hd := (mem_interior_iff_of_pathFrom hP₃).1 hy
  rcases List.mem_cons.mp hd.1 with hya | hyrest
  · exact absurd hya hd.2.1
  rcases List.mem_append.mp hyrest with hyU | hyv
  · exact hyU
  · exact absurd (List.mem_singleton.mp hyv) hd.2.2

omit [DecidableEq V] [Fintype V] in
/-- Under the separation hypotheses, any neighbour of `a` on `Q` must equal `r`. -/
private theorem eq_left_end_of_adj_on_banister [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G s t R₁ R₂ R₃)
    {A C B : Set V} (hS : StepConnected G A C B)
    {a b r v : V} {P Q : List V}
    (hP : IsBanister G A C B a P b) (hQ : IsBanister G A C B r Q v)
    (hPlen : 2 ≤ P.length) (hQlen : 2 ≤ Q.length)
    (hav : ¬ G.Adj a v) (hab : a ≠ v)
    (hP₁ : IsPathFrom G (P ++ [v]) a v)
    (hP₁int : ∀ z ∈ interior (P ++ [v]), z ∈ P.tail)
    (hnolink : ¬ ((({z : V | z ∈ P.tail} ∩ {z : V | z ∈ Q.dropLast}).Nonempty) ∨
      ∃ p ∈ P.tail, ∃ q ∈ Q.dropLast, G.Adj p q))
    {z : V} (hzQ : z ∈ Q) (haz : G.Adj a z) : z = r := by
  obtain ⟨a₁, ha₁⟩ := hS.nonempty.1
  have hvQ : v ∈ Q := mem_of_getLast?_eq_some hQ.isPathFrom.2.2
  have hnoMeet : ∀ p ∈ P.tail, ∀ q ∈ Q.dropLast, p ≠ q := fun p hp q hq hpq =>
    hnolink (Or.inl ⟨p, hp, hpq ▸ hq⟩)
  have hnoEdge := halves_anticomplete_of_not_linked hnolink
  by_contra hzr
  have hzTail : z ∈ Q.tail := (mem_tail_iff_of_pathFrom hQ.isPathFrom).2 ⟨hzQ, hzr⟩
  have hQtailConn : ConnectedSet G {q : V | q ∈ Q.tail} :=
    connectedSet_setOf_mem_of_isPathList (isPathList_tail hQ.isPathFrom.1 hQlen)
  have hconn : ConnectedSet G ({q : V | q ∈ Q.tail} ∪ {a}) :=
    connectedSet_union_singleton hQtailConn ⟨z, hzTail, haz⟩
  have hvTail : v ∈ Q.tail :=
    (mem_tail_iff_of_pathFrom hQ.isPathFrom).2 ⟨hvQ, fun hvr =>
      hQ.isRightStar.anticomplete a₁ (Or.inl ha₁) (hvr ▸ hQ.isLeftStar.complete a₁ ha₁)⟩
  obtain ⟨M, hM, hMmem⟩ :=
    exists_isPathFrom_of_connected hconn (Or.inr rfl) (Or.inl hvTail)
  have hMintQ : ∀ q ∈ interior M, q ∈ interior Q := by
    intro q hq
    have hd := (mem_interior_iff_of_pathFrom hM).1 hq
    rcases hMmem q hd.1 with hqTail | hqa
    · have hqt := (mem_tail_iff_of_pathFrom hQ.isPathFrom).1 hqTail
      exact (mem_interior_iff_of_pathFrom hQ.isPathFrom).2 ⟨hqt.1, hqt.2, hd.2.2⟩
    · exact False.elim (hd.2.1 (Set.mem_singleton_iff.mp hqa))
  have hMintDrop : ∀ q ∈ interior M, q ∈ Q.dropLast := by
    intro q hq
    have hqi := (mem_interior_iff_of_pathFrom hQ.isPathFrom).1 (hMintQ q hq)
    exact (mem_dropLast_iff_of_pathFrom hQ.isPathFrom).2 ⟨hqi.1, hqi.2.2⟩
  have hMlen2 : 2 ≤ M.length := path_length_two_of_ne hM hab
  have hMlen3 : 3 ≤ M.length := by
    by_contra hlt
    have htwo : M.length = 2 := by omega
    have hlength : pathLength M = 1 := by rw [pathLength.eq_1, htwo]
    exact hav (isPathFrom_ends_adj_of_length_one hM hlength)
  have hP₁len : 3 ≤ (P ++ [v]).length := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  obtain ⟨hhole₁, hhlen₁⟩ := odd_hole_of_two_paths hM hP₁ hMlen3 hP₁len
    (fun q hq hqP => hnoMeet q (hP₁int q hqP) q (hMintDrop q hq) rfl)
    (fun q hq p hp hqp => hnoEdge p (hP₁int p hp) q (hMintDrop q hq) hqp.symm)
  obtain ⟨c, U, d, hU, ha₁U⟩ := hS.exists_rung a₁ (Or.inl (Or.inl ha₁))
  have hc : c = a₁ := (hU.eq_left a₁ ha₁U ha₁).symm
  subst c
  have hUlen : 2 ≤ U.length := path_length_two_of_ne hU.isPathFrom (fun ha₁d =>
    Set.disjoint_left.mp hS.disjoint.1 ha₁ (ha₁d ▸ hU.right_mem))
  obtain ⟨hP₃, hP₃int⟩ := path_via_rung hP hQ hU hav hab
  have hP₃len : 3 ≤ (a :: (U ++ [v])).length := by
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega
  obtain ⟨hhole₃, hhlen₃⟩ := odd_hole_of_two_paths hM hP₃ hMlen3 hP₃len
    (fun q hq hqP => hQ.notMem q ((mem_interior_iff_of_pathFrom hQ.isPathFrom).1 (hMintQ q hq)).1
      (rung_mem_strip hU q (hP₃int q hqP)))
    (fun q hq y hy => hQ.interior_anticomplete (hMintQ q hq) (rung_mem_strip hU y (hP₃int y hy)))
  have he₁ := hG.even_of_isHoleList hhole₁
  have he₃ := hG.even_of_isHoleList hhole₃
  rw [hhlen₁] at he₁
  rw [hhlen₃] at he₃
  obtain ⟨kp, hkp⟩ := (odd_rungs_and_odd_banister G hG heven A C B hS a b P hP).2
  obtain ⟨ku, hku⟩ := (odd_rungs_and_odd_banister G hG heven A C B hS a b P hP).1 a₁ U d hU
  obtain ⟨ke₁, hke₁⟩ := he₁
  obtain ⟨ke₃, hke₃⟩ := he₃
  have hPlength := length_eq_pathLength_add_one hP.isPathFrom.1
  have hUlength := length_eq_pathLength_add_one hU.isPathFrom.1
  have hMlength := length_eq_pathLength_add_one hM.1
  simp only [pathLength, List.length_append, List.length_cons, List.length_nil]
    at hkp hku hke₁ hke₃ hPlength hUlength hMlength
  omega

omit [DecidableEq V] [Fintype V] in
/-- In a Berge graph with no even prism, let `a-P-b` and `r-Q-v` be disjoint banisters with no link
between their halves. If `a` misses `v` and `v` sees exactly `b` on `P`, then `a` sees exactly `r`
on `Q`. -/
theorem left_end_sees_exactly_left_end [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V),
      IsEvenPrism G s t R₁ R₂ R₃)
    {A C B : Set V} (hS : StepConnected G A C B)
    {a b r v : V} {P Q : List V}
    (hP : IsBanister G A C B a P b)
    (hQ : IsBanister G A C B r Q v)
    (hav : ¬ G.Adj a v)
    (hvonly : ∀ z ∈ P, (G.Adj z v ↔ z = b))
    (hnolink : ¬ ((({z : V | z ∈ P.tail} ∩ {z : V | z ∈ Q.dropLast}).Nonempty) ∨
      ∃ p ∈ P.tail, ∃ q ∈ Q.dropLast, G.Adj p q))
    (hdisj : ∀ z ∈ P, z ∉ Q) :
    ∀ z ∈ Q, (G.Adj a z ↔ z = r) := by
  obtain ⟨a₁, ha₁⟩ := hS.nonempty.1
  have hab : a ≠ v := fun hav' =>
    hQ.isRightStar.anticomplete a₁ (Or.inl ha₁) (hav' ▸ hP.isLeftStar.complete a₁ ha₁)
  have hPlen : 2 ≤ P.length := path_length_two_of_ne hP.isPathFrom (fun hab' =>
    hP.isRightStar.anticomplete a₁ (Or.inl ha₁) (hab' ▸ hP.isLeftStar.complete a₁ ha₁))
  have hQlen : 2 ≤ Q.length := path_length_two_of_ne hQ.isPathFrom (fun hrv =>
    hQ.isRightStar.anticomplete a₁ (Or.inl ha₁) (hrv ▸ hQ.isLeftStar.complete a₁ ha₁))
  obtain ⟨hP₁, hP₁int⟩ := extended_banister_path hP hQ hvonly hdisj
  have hsome : ∃ z ∈ Q, G.Adj a z :=
    exists_adj_on_banister hG heven hS hP hQ hPlen hP₁ hP₁int hnolink hdisj
  have honly : ∀ z ∈ Q, G.Adj a z → z = r := fun _ hzQ haz =>
    eq_left_end_of_adj_on_banister hG heven hS hP hQ hPlen hQlen hav hab hP₁ hP₁int hnolink hzQ haz
  obtain ⟨z, hzQ, haz⟩ := hsome
  have har : G.Adj a r := honly z hzQ haz ▸ haz
  intro z hzQ
  exact ⟨honly z hzQ, fun hzr => hzr.symm ▸ har⟩

end PaperLib.PerfectGraph
