/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.HoleIndices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.BanisterPrism
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.StepConnectedStrip.BalancedPair
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.AntipathOnHole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.OddPathLeap
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.ParityCount
import Mathlib.Tactic.TypeStar

/-!
# The final contradiction for a shortest antipath

A banister with a step, both rungs odd, together with a shortest antipath `q₁-⋯-qₙ` where `n ≥ 2`
and a balanced pair, give a contradiction. The antipath, the banister ends and the step ends close
an odd antihole or an odd hole.

## Main results

* `false_of_minimal_antipath_balanced`: the contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Prepending `a₀` and appending `b₁` to `R₂` yields a path from `a₀` to `b₁`, and `b₁` has no
other neighbour on `R₂` besides `b₂`. -/
private theorem isPathFrom_extended_rung {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ : V} {R₀ : List V} (hban : IsBanister G A C B a₀ R₀ b₀)
    {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V} (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) :
    IsPathFrom G (a₀ :: (R₂ ++ [b₁])) a₀ b₁ ∧
      (∀ x ∈ R₂, x ≠ b₂ → ¬ G.Adj b₁ x) := by
  obtain ⟨hR₁, hR₂, hRdisj, hRcross⟩ := hstep
  have hR₂S : ∀ x ∈ R₂, x ∈ A ∪ B ∪ C := fun x hx => forall_mem_rung_mem_strip hR₂ x hx
  have hb₂R₂ : b₂ ∈ R₂ := (isPathFrom_ends_mem hR₂.isPathFrom).2
  have hb₁R₁ : b₁ ∈ R₁ := (isPathFrom_ends_mem hR₁.isPathFrom).2
  have ha₂A : a₂ ∈ A := hR₂.left_mem
  have hb₁B : b₁ ∈ B := hR₁.right_mem
  have ha₀a₂ : G.Adj a₀ a₂ := hban.isLeftStar.complete a₂ ha₂A
  have hb₁b₂ : G.Adj b₁ b₂ := (hRcross b₁ hb₁R₁ b₂ hb₂R₂).2 (Or.inr ⟨rfl, rfl⟩)
  have ha₀b₁ : ¬ G.Adj a₀ b₁ := hban.isLeftStar.anticomplete b₁ (Or.inl hb₁B)
  have ha₀b₁ne : a₀ ≠ b₁ := fun he => hban.isLeftStar.notMem (he ▸ Or.inl (Or.inr hb₁B))
  have ha₀R₂ : a₀ ∉ R₂ := fun hm => hban.isLeftStar.notMem (hR₂S a₀ hm)
  have hb₁R₂ : b₁ ∉ R₂ := hRdisj b₁ hb₁R₁
  have ha₀other : ∀ x ∈ R₂, x ≠ a₂ → ¬ G.Adj a₀ x := by
    intro x hx hxa hadj
    rcases hR₂S x hx with (hxA | hxB) | hxC
    · exact hxa (hR₂.eq_left x hx hxA)
    · exact hban.isLeftStar.anticomplete x (Or.inl hxB) hadj
    · exact hban.isLeftStar.anticomplete x (Or.inr hxC) hadj
  have hb₁other : ∀ x ∈ R₂, x ≠ b₂ → ¬ G.Adj b₁ x := by
    intro x hx hxb hadj
    rcases (hRcross b₁ hb₁R₁ x hx).1 hadj with ⟨he, -⟩ | ⟨-, he⟩
    · exact hban.isLeftStar.anticomplete b₁ (Or.inl hb₁B)
        (he ▸ hban.isLeftStar.complete a₁ hR₁.left_mem)
    · exact hxb he
  exact ⟨isPathFrom_cons_concat hR₂.isPathFrom ha₀a₂ hb₁b₂ ha₀b₁ ha₀b₁ne
    ha₀R₂ hb₁R₂ ha₀other hb₁other, hb₁other⟩

omit [DecidableEq V] [Fintype V] in
/-- The extended odd path `a₀ :: (R₂ ++ [b₁])` contains an edge `uv` complete to `qs`, with both
`u` and `v` equal to `a₀` or lying on `R₂ \ {b₂}`. -/
private theorem exists_complete_edge_on_extended_rung [Finite V] {G : SimpleGraph V}
    (hG : IsBerge G) {A C B : Set V}
    {a₀ b₀ : V} {R₀ : List V} (hban : IsBanister G A C B a₀ R₀ b₀)
    {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V} (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hR₂odd : Odd (pathLength R₂))
    {qs : List V} {q₁ qn : V} (hqs : IsAntipathFrom G qs q₁ qn)
    (hqsS : ∀ x ∈ qs, x ∉ A ∪ B ∪ C) (hqsR₀ : ∀ x ∈ qs, x ∉ R₀)
    (ha₀qs : ∀ x ∈ qs, G.Adj a₀ x) (hb₁qs : ∀ x ∈ qs, G.Adj b₁ x)
    (hb₂qn : ¬ G.Adj b₂ qn)
    (hbal : Balanced G (A ∪ B ∪ C) (insert b₀ {x : V | x ∈ qs})) :
    let X : Set V := {x : V | x ∈ qs}
    ∃ u v : V, EdgeComplete G X u v ∧
      (u = a₀ ∨ (u ∈ R₂ ∧ u ≠ b₂)) ∧ (v = a₀ ∨ (v ∈ R₂ ∧ v ≠ b₂)) ∧
      u ∉ qs ∧ v ∉ qs := by
  have := Fintype.ofFinite V
  classical
  let X : Set V := {x : V | x ∈ qs}
  have hXanti : AnticonnectedSet G X := anticonnectedSet_setOf_mem_of_isAntipathList hqs.1
  have hqnX : qn ∈ X := mem_of_getLast?_eq_some hqs.2.2
  have hR₂ := hstep.rung₂
  have hR₂S : ∀ x ∈ R₂, x ∈ A ∪ B ∪ C := fun x hx => forall_mem_rung_mem_strip hR₂ x hx
  have hb₁B : b₁ ∈ B := hstep.rung₁.right_mem
  have ha₀b₁ : ¬ G.Adj a₀ b₁ := hban.isLeftStar.anticomplete b₁ (Or.inl hb₁B)
  let P : List V := a₀ :: (R₂ ++ [b₁])
  obtain ⟨hP, hb₁other⟩ : IsPathFrom G P a₀ b₁ ∧ (∀ x ∈ R₂, x ≠ b₂ → ¬ G.Adj b₁ x) :=
    isPathFrom_extended_rung hban hstep
  have hPmem : ∀ x : V, x ∈ P ↔ x = a₀ ∨ x ∈ R₂ ∨ x = b₁ := fun x => by
    simp only [P, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
  have hPintS : ∀ x ∈ interior P, x ∈ A ∪ B ∪ C := by
    intro x hx
    obtain ⟨hxmem, hxne0, hxne1⟩ := (mem_interior_iff_of_pathFrom hP).1 hx
    rcases (hPmem x).1 hxmem with h | h | h
    · exact absurd h hxne0
    · exact hR₂S x h
    · exact absurd h hxne1
  have hb₀ne : b₀ ≠ a₀ := fun he =>
    hban.isLeftStar.anticomplete b₁ (Or.inl hb₁B) (he ▸ hban.isRightStar.complete b₁ hb₁B)
  have hb₀P : b₀ ∉ P := by
    intro hm
    rcases (hPmem b₀).1 hm with h | h | h
    · exact hb₀ne h
    · exact hban.isRightStar.notMem (hR₂S b₀ h)
    · exact hban.isRightStar.notMem (h ▸ Or.inl (Or.inr hb₁B))
  have hPX : ∀ x ∈ P, x ∉ X := by
    intro x hx hxX
    rcases (hPmem x).1 hx with h | h | h
    · exact hqsR₀ x hxX (h ▸ (isPathFrom_ends_mem hban.isPathFrom).1)
    · exact hqsS x hxX (hR₂S x h)
    · exact hqsS x hxX (h ▸ Or.inl (Or.inr hb₁B))
  have hPbigAvoid : ∀ x ∈ P, x ∉ insert b₀ X := by
    intro x hx hxin
    rcases hxin with rfl | hxX
    · exact hb₀P hx
    · exact hPX x hx hxX
  have hPodd : Odd (pathLength P) := by
    obtain ⟨k, hk⟩ := hR₂odd
    have hpos := path_length_pos hR₂.isPathFrom.1
    simp only [pathLength] at hk
    refine ⟨k + 1, ?_⟩
    simp only [P, pathLength, List.length_cons, List.length_append, List.length_nil]
    omega
  have hcompleteEdge : ∃ u ∈ P, ∃ v ∈ P, EdgeComplete G X u v := by
    rcases completeEdge_or_leap_or_short_antipath G hG X hXanti P a₀ b₁ hP hPX
      hPodd (fun x hx => ha₀qs x hx) (fun x hx => hb₁qs x hx) with hedge | hleap | hanti
    · exact hedge
    · obtain ⟨-, a, haX, b, hbX, hlp⟩ := hleap
      exact (not_leap_of_balanced_path hbal hPintS hPbigAvoid hPodd
        (Or.inr haX) (Or.inr hbX) hlp).elim
    · obtain ⟨hP3, c, d, hInt, Q, hQ, hQodd, hQint⟩ := hanti
      have hPlen4 : 4 ≤ P.length := by rw [pathLength] at hP3; omega
      have hcInt : c ∈ interior P := by rw [hInt]; exact List.mem_cons_self
      have hdInt : d ∈ interior P := by
        rw [hInt]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      have hcd : G.Adj c d := by
        have hi := isPathFrom_interior hP.1 (by omega)
        rw [hInt] at hi
        exact path_adj_succ hi.1 (i := 0) (by simp only [List.length_cons, List.length_nil]; omega)
      exact (hbal.2 c d Q (hPintS c hcInt) (hPintS d hdInt) hcd hQ
        (fun x hx => Or.inr (hQint x hx)) hQodd).elim
  obtain ⟨u, huP, v, hvP, huv, huX, hvX⟩ := hcompleteEdge
  have hb₂notX : ¬ VertexComplete G b₂ X := fun hc => hb₂qn (hc qn hqnX)
  have hub₂ : u ≠ b₂ := fun he => hb₂notX (he ▸ huX)
  have hvb₂ : v ≠ b₂ := fun he => hb₂notX (he ▸ hvX)
  have hub₁ : u ≠ b₁ := by
    intro he
    rcases (hPmem v).1 hvP with hv0 | hvR | hv1
    · exact ha₀b₁ (he ▸ hv0 ▸ huv.symm)
    · exact hb₁other v hvR hvb₂ (he ▸ huv)
    · exact huv.ne (he.trans hv1.symm)
  have hvb₁ : v ≠ b₁ := by
    intro he
    rcases (hPmem u).1 huP with hu0 | huR | hu1
    · exact ha₀b₁ (hu0 ▸ he ▸ huv)
    · exact hb₁other u huR hub₂ (he ▸ huv.symm)
    · exact huv.ne (hu1.trans he.symm)
  have huCand : u = a₀ ∨ (u ∈ R₂ ∧ u ≠ b₂) := by
    rcases (hPmem u).1 huP with h | h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hub₂⟩
    · exact absurd h hub₁
  have hvCand : v = a₀ ∨ (v ∈ R₂ ∧ v ≠ b₂) := by
    rcases (hPmem v).1 hvP with h | h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hvb₂⟩
    · exact absurd h hvb₁
  exact ⟨u, v, ⟨huv, huX, hvX⟩, huCand, hvCand, hPX u huP, hPX v hvP⟩

omit [DecidableEq V] [Fintype V] in
/-- The banister `R₀` and the reversed rung `R₂` glue into a hole `R₀ ++ R₂.reverse`, with the
standard cross-edge characterizations from the banister-step prism. -/
private theorem isHoleList_banister_rung {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ : V} {R₀ : List V} (hban : IsBanister G A C B a₀ R₀ b₀)
    (hR₀odd : Odd (pathLength R₀))
    {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V} (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hR₂odd : Odd (pathLength R₂)) :
    IsHoleList G (R₀ ++ R₂.reverse) ∧
      (∀ x ∈ R₀, ∀ y ∈ R₂, G.Adj x y ↔ (x = a₀ ∧ y = a₂) ∨ (x = b₀ ∧ y = b₂)) ∧
      (∀ y ∈ R₁, ∀ x ∈ R₀, G.Adj y x ↔ (y = a₁ ∧ x = a₀) ∨ (y = b₁ ∧ x = b₀)) := by
  have hform := formPrism_of_banister_and_step hban hstep
  obtain ⟨-, -, -, -, -, -, -, hcross₁₀', hcross₂₀'⟩ := hform
  have hcross₁₀ : ∀ y ∈ R₁, ∀ x ∈ R₀, G.Adj y x ↔ (y = a₁ ∧ x = a₀) ∨ (y = b₁ ∧ x = b₀) :=
    hcross₁₀'
  have hcross₀₂ : ∀ x ∈ R₀, ∀ y ∈ R₂, G.Adj x y ↔ (x = a₀ ∧ y = a₂) ∨ (x = b₀ ∧ y = b₂) := by
    intro x hx y hy
    rw [SimpleGraph.adj_comm, hcross₂₀' y hy x hx]
    exact or_congr and_comm and_comm
  have hR₂S : ∀ x ∈ R₂, x ∈ A ∪ B ∪ C := fun x hx => forall_mem_rung_mem_strip hstep.rung₂ x hx
  have hdisjRev : ∀ x ∈ R₀, x ∉ R₂.reverse := fun x hx hm =>
    hban.notMem x hx (hR₂S x (List.mem_reverse.1 hm))
  have hcrossRev : ∀ x ∈ R₀, ∀ y ∈ R₂.reverse,
      G.Adj x y ↔ (x = b₀ ∧ y = b₂) ∨ (x = a₀ ∧ y = a₂) := by
    intro x hx y hy
    rw [hcross₀₂ x hx y (List.mem_reverse.1 hy)]
    exact or_comm
  refine ⟨glue_hole hban.isPathFrom (isPathFrom_reverse hstep.rung₂.isPathFrom)
    hdisjRev hcrossRev ?_, hcross₀₂, hcross₁₀⟩
  have h0 := path_length_pos hban.isPathFrom.1
  have h2 := path_length_pos hstep.rung₂.isPathFrom.1
  obtain ⟨k0, hk0⟩ := hR₀odd
  obtain ⟨k2, hk2⟩ := hR₂odd
  simp only [pathLength] at hk0 hk2
  rw [List.length_reverse]
  omega

omit [DecidableEq V] [Fintype V] in
/-- Prepending `b₀` and appending `b₂` to `qs` gives an antipath from `b₀` to `b₂`. -/
private theorem isAntipathFrom_b₀_qs_b₂ {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ : V} {R₀ : List V} (hban : IsBanister G A C B a₀ R₀ b₀)
    {b₂ : V} (hb₂B : b₂ ∈ B)
    {qs : List V} {q₁ qn : V} (hqs : IsAntipathFrom G qs q₁ qn)
    (hqsS : ∀ x ∈ qs, x ∉ A ∪ B ∪ C) (hqsR₀ : ∀ x ∈ qs, x ∉ R₀)
    (hb₀q₁ : ¬ G.Adj b₀ q₁) (hb₀tail : ∀ x ∈ qs.tail, G.Adj b₀ x)
    (hb₂qn : ¬ G.Adj b₂ qn) (hb₂drop : ∀ x ∈ qs.dropLast, G.Adj b₂ x) :
    IsPathFrom Gᶜ (b₀ :: (qs ++ [b₂])) b₀ b₂ := by
  obtain ⟨hqsPath, hqsHead, hqsLast⟩ := id hqs
  obtain ⟨hqsne, hqsNd, -⟩ := id hqsPath
  have hq₁X : q₁ ∈ qs := mem_of_head?_eq_some hqsHead
  have hqnX : qn ∈ qs := mem_of_getLast?_eq_some hqsLast
  have hmemTail : ∀ x : V, x ∈ qs.tail ↔ x ∈ qs ∧ x ≠ q₁ := by
    intro x
    constructor
    · intro hx
      refine ⟨List.mem_of_mem_tail hx, fun he => ?_⟩
      cases qs with
      | nil => exact hqsne rfl
      | cons y ys =>
        have hy : y = q₁ := Option.some_injective _ hqsHead
        subst y
        exact (List.nodup_cons.1 hqsNd).1 (he ▸ hx)
    · rintro ⟨hx, hxne⟩
      cases qs with
      | nil => exact (hqsne rfl).elim
      | cons y ys =>
        have hy : y = q₁ := Option.some_injective _ hqsHead
        subst y
        simp only [List.tail_cons, List.mem_cons] at hx ⊢
        exact hx.resolve_left hxne
  have hlast : qs.getLast hqsne = qn := by
    rw [List.getLast?_eq_some_getLast hqsne] at hqsLast
    exact Option.some_injective _ hqsLast
  have hmemDrop : ∀ x : V, x ∈ qs.dropLast ↔ x ∈ qs ∧ x ≠ qn := fun x => by
    rw [mem_dropLast_iff hqsNd hqsne, hlast]
  have hb₀qs : b₀ ∉ qs := fun h => hqsR₀ b₀ h (isPathFrom_ends_mem hban.isPathFrom).2
  have hb₂qs : b₂ ∉ qs := fun h => hqsS b₂ h (Or.inl (Or.inr hb₂B))
  have hb₀b₂ : G.Adj b₀ b₂ := hban.isRightStar.complete b₂ hb₂B
  exact isPathFrom_cons_concat hqs
    ((G.compl_adj b₀ q₁).2 ⟨fun he => hb₀qs (he ▸ hq₁X), hb₀q₁⟩)
    ((G.compl_adj b₂ qn).2 ⟨fun he => hb₂qs (he ▸ hqnX), hb₂qn⟩)
    (fun h => h.2 hb₀b₂) hb₀b₂.ne hb₀qs hb₂qs
    (fun x hx hne hc => hc.2 (hb₀tail x ((hmemTail x).2 ⟨hx, hne⟩)))
    (fun x hx hne hc => hc.2 (hb₂drop x ((hmemDrop x).2 ⟨hx, hne⟩)))

omit [DecidableEq V] [Fintype V] in
/-- When `R₀ ++ R₂.reverse` has length `4`, both `a₀b₀` and `a₂b₂` are edges and `a₂` is complete
to `qs`. -/
private theorem short_hole_edges_and_a₂_complete {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ : V} {R₀ : List V} (hban : IsBanister G A C B a₀ R₀ b₀)
    (hR₀odd : Odd (pathLength R₀))
    {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V} (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hR₂odd : Odd (pathLength R₂))
    {qs : List V} {u v : V} (huv : G.Adj u v)
    (huX : VertexComplete G u {x : V | x ∈ qs}) (hvX : VertexComplete G v {x : V | x ∈ qs})
    (huCand : u = a₀ ∨ (u ∈ R₂ ∧ u ≠ b₂)) (hvCand : v = a₀ ∨ (v ∈ R₂ ∧ v ≠ b₂))
    (hH4 : holeLength (R₀ ++ R₂.reverse) = 4) :
    G.Adj a₀ b₀ ∧ G.Adj a₂ b₂ ∧ VertexComplete G a₂ {x : V | x ∈ qs} := by
  have hR₂ := hstep.rung₂
  have hsum : R₀.length + R₂.length = 4 := by
    simpa only [holeLength, List.length_append, List.length_reverse] using hH4
  obtain ⟨k₀, hk₀⟩ := hR₀odd
  obtain ⟨k₂, hk₂⟩ := hR₂odd
  have hR₀pos := path_length_pos hban.isPathFrom.1
  have hR₂pos := path_length_pos hR₂.isPathFrom.1
  simp only [pathLength] at hk₀ hk₂
  obtain ⟨r₀, r₁, hR₀shape'⟩ := length_eq_two (by omega : R₀.length = 2)
  have hR₀shape : R₀ = [a₀, b₀] := by
    have h1 := hban.isPathFrom.2.1; have h2 := hban.isPathFrom.2.2
    rw [hR₀shape'] at h1 h2
    simp only [List.getLast?_cons_cons, List.getLast?_singleton] at h2
    rw [hR₀shape', Option.some_injective _ h1, Option.some_injective _ h2]
  obtain ⟨s₀, s₁, hR₂shape'⟩ := length_eq_two (by omega : R₂.length = 2)
  have hR₂shape : R₂ = [a₂, b₂] := by
    have h1 := hR₂.isPathFrom.2.1; have h2 := hR₂.isPathFrom.2.2
    rw [hR₂shape'] at h1 h2
    simp only [List.getLast?_cons_cons, List.getLast?_singleton] at h2
    rw [hR₂shape', Option.some_injective _ h1, Option.some_injective _ h2]
  have ha₀b₀ : G.Adj a₀ b₀ := by
    have hp := hban.isPathFrom.1; rw [hR₀shape] at hp
    exact path_adj_succ hp (i := 0) (by simp only [List.length_cons, List.length_nil]; omega)
  have ha₂b₂adj : G.Adj a₂ b₂ := by
    have hp := hR₂.isPathFrom.1; rw [hR₂shape] at hp
    exact path_adj_succ hp (i := 0) (by simp only [List.length_cons, List.length_nil]; omega)
  have huShort : u = a₀ ∨ u = a₂ := by
    rcases huCand with h | ⟨huR, hub⟩
    · exact Or.inl h
    · simp only [hR₂shape, List.mem_cons, List.not_mem_nil, or_false] at huR
      exact Or.inr (huR.resolve_right hub)
  have hvShort : v = a₀ ∨ v = a₂ := by
    rcases hvCand with h | ⟨hvR, hvb⟩
    · exact Or.inl h
    · simp only [hR₂shape, List.mem_cons, List.not_mem_nil, or_false] at hvR
      exact Or.inr (hvR.resolve_right hvb)
  have ha₂X : VertexComplete G a₂ {x : V | x ∈ qs} := by
    rcases huShort with rfl | rfl
    · have hv₂ : v = a₂ := hvShort.resolve_left (fun hv₀ => huv.ne hv₀.symm)
      exact hv₂ ▸ hvX
    · exact huX
  exact ⟨ha₀b₀, ha₂b₂adj, ha₂X⟩

omit [DecidableEq V] [Fintype V] in
/-- Prepending `a₂` and then `b₁` to `b₀ :: (qs ++ [b₂])` produces antipaths to `b₂`. -/
private theorem isAntipathFrom_b₁_a₂_Q₀ {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ : V} {R₀ : List V} (hban : IsBanister G A C B a₀ R₀ b₀)
    {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V} (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    {qs : List V} (hqsS : ∀ x ∈ qs, x ∉ A ∪ B ∪ C) (hb₁qs : ∀ x ∈ qs, G.Adj b₁ x)
    (ha₂b₂adj : G.Adj a₂ b₂) (ha₂X : VertexComplete G a₂ {x : V | x ∈ qs})
    (hQ₀ : IsPathFrom Gᶜ (b₀ :: (qs ++ [b₂])) b₀ b₂) :
    IsAntipathFrom G (a₂ :: b₀ :: (qs ++ [b₂])) a₂ b₂ ∧
      IsAntipathFrom G (b₁ :: a₂ :: b₀ :: (qs ++ [b₂])) b₁ b₂ := by
  let Q₀ : List V := b₀ :: (qs ++ [b₂])
  obtain ⟨hR₁, hR₂, hRdisj, hRcross⟩ := hstep
  have ha₂A : a₂ ∈ A := hR₂.left_mem
  have hb₁B : b₁ ∈ B := hR₁.right_mem
  have hb₂B : b₂ ∈ B := hR₂.right_mem
  have ha₂R₂ : a₂ ∈ R₂ := (isPathFrom_ends_mem hR₂.isPathFrom).1
  have hb₂R₂ : b₂ ∈ R₂ := (isPathFrom_ends_mem hR₂.isPathFrom).2
  have hb₁R₁ : b₁ ∈ R₁ := (isPathFrom_ends_mem hR₁.isPathFrom).2
  have hb₁b₂ : G.Adj b₁ b₂ := (hRcross b₁ hb₁R₁ b₂ hb₂R₂).2 (Or.inr ⟨rfl, rfl⟩)
  have ha₂b₂ : a₂ ≠ b₂ := fun he =>
    hban.isLeftStar.anticomplete b₂ (Or.inl hb₂B) (he ▸ hban.isLeftStar.complete a₂ ha₂A)
  have ha₂b₀ne : a₂ ≠ b₀ := fun he => hban.isRightStar.notMem (he ▸ Or.inl (Or.inl ha₂A))
  have ha₂b₀c : Gᶜ.Adj a₂ b₀ := (G.compl_adj a₂ b₀).2
    ⟨ha₂b₀ne, fun hadj => hban.isRightStar.anticomplete a₂ (Or.inl ha₂A) hadj.symm⟩
  have ha₂Q₀ : a₂ ∉ Q₀ := by
    simp only [Q₀, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    rintro (h | h | h)
    · exact ha₂b₀ne h
    · exact hqsS a₂ h (Or.inl (Or.inl ha₂A))
    · exact ha₂b₂ h
  have ha₂other : ∀ x ∈ Q₀, x ≠ b₀ → ¬ Gᶜ.Adj a₂ x := by
    intro x hx hxne hc
    simp only [Q₀, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | rfl
    · exact hxne rfl
    · exact hc.2 (ha₂X x hx)
    · exact hc.2 ha₂b₂adj
  have hPₛ : IsAntipathFrom G (a₂ :: Q₀) a₂ b₂ := isPathFrom_cons hQ₀ ha₂b₀c ha₂Q₀ ha₂other
  have hb₁a₂ne : b₁ ≠ a₂ := fun he => hRdisj b₁ hb₁R₁ (he.symm ▸ ha₂R₂)
  have hb₁a₂n : ¬ G.Adj b₁ a₂ := by
    intro hadj
    rcases (hRcross b₁ hb₁R₁ a₂ ha₂R₂).1 hadj with ⟨he, -⟩ | ⟨-, he⟩
    · exact hban.isLeftStar.anticomplete b₁ (Or.inl hb₁B)
        (he ▸ hban.isLeftStar.complete a₁ hR₁.left_mem)
    · exact ha₂b₂ he
  have hb₁Q₀ : VertexComplete G b₁ {x : V | x ∈ Q₀} := by
    intro x hx
    simp only [Q₀, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | rfl
    · exact (hban.isRightStar.complete b₁ hb₁B).symm
    · exact hb₁qs x hx
    · exact hb₁b₂
  have hb₁Pₛ : b₁ ∉ a₂ :: Q₀ := by
    simp only [Q₀, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    rintro (h | h | h | h)
    · exact hb₁a₂ne h
    · exact hban.isRightStar.notMem (h ▸ Or.inl (Or.inr hb₁B))
    · exact hqsS b₁ h (Or.inl (Or.inr hb₁B))
    · exact hb₁b₂.ne h
  have hb₁otherPₛ : ∀ x ∈ a₂ :: Q₀, x ≠ a₂ → ¬ Gᶜ.Adj b₁ x := by
    intro x hx hxne hc
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hxne rfl
    · exact hc.2 (hb₁Q₀ x hx)
  exact ⟨hPₛ, isPathFrom_cons hPₛ ((G.compl_adj b₁ a₂).2 ⟨hb₁a₂ne, hb₁a₂n⟩) hb₁Pₛ hb₁otherPₛ⟩

omit [DecidableEq V] [Fintype V] in
/-- When the hole `R₀ ++ R₂.reverse` has length `4`, extending `Q₀` by `a₂` and `b₁` closes an
antihole with `a₀`, forcing `qs` to have odd length and contradicting the balanced pair. -/
private theorem false_of_short_banister_rung_hole {G : SimpleGraph V} (hG : IsBerge G)
    {A C B : Set V} {a₀ b₀ : V} {R₀ : List V} (hban : IsBanister G A C B a₀ R₀ b₀)
    (hR₀odd : Odd (pathLength R₀))
    {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V} (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hR₂odd : Odd (pathLength R₂))
    {qs : List V} (hlen2 : 2 ≤ qs.length)
    (hqsS : ∀ x ∈ qs, x ∉ A ∪ B ∪ C) (hqsR₀ : ∀ x ∈ qs, x ∉ R₀)
    (ha₀qs : ∀ x ∈ qs, G.Adj a₀ x) (hb₁qs : ∀ x ∈ qs, G.Adj b₁ x)
    (hbal : Balanced G (A ∪ B ∪ C) (insert b₀ {x : V | x ∈ qs}))
    {u v : V} (huv : G.Adj u v)
    (huX : VertexComplete G u {x : V | x ∈ qs}) (hvX : VertexComplete G v {x : V | x ∈ qs})
    (huCand : u = a₀ ∨ (u ∈ R₂ ∧ u ≠ b₂)) (hvCand : v = a₀ ∨ (v ∈ R₂ ∧ v ≠ b₂))
    (hQ₀ : IsPathFrom Gᶜ (b₀ :: (qs ++ [b₂])) b₀ b₂)
    (hH4 : holeLength (R₀ ++ R₂.reverse) = 4) : False := by
  let X : Set V := {x : V | x ∈ qs}
  let Q₀ : List V := b₀ :: (qs ++ [b₂])
  have ha₂A : a₂ ∈ A := hstep.rung₂.left_mem
  have hb₁B : b₁ ∈ B := hstep.rung₁.right_mem
  have hb₂B : b₂ ∈ B := hstep.rung₂.right_mem
  have ha₀a₂ : G.Adj a₀ a₂ := hban.isLeftStar.complete a₂ ha₂A
  have ha₀b₁ : ¬ G.Adj a₀ b₁ := hban.isLeftStar.anticomplete b₁ (Or.inl hb₁B)
  have ha₀b₁ne : a₀ ≠ b₁ := fun he => hban.isLeftStar.notMem (he ▸ Or.inl (Or.inr hb₁B))
  have hb₀ne : b₀ ≠ a₀ := fun he =>
    hban.isLeftStar.anticomplete b₁ (Or.inl hb₁B) (he ▸ hban.isRightStar.complete b₁ hb₁B)
  have hQ₀len : Q₀.length = qs.length + 2 := by
    simp only [Q₀, List.length_cons, List.length_append, List.length_nil]
  obtain ⟨ha₀b₀, ha₂b₂adj, ha₂X⟩ := short_hole_edges_and_a₂_complete hban hR₀odd hstep hR₂odd
    huv huX hvX huCand hvCand hH4
  let Pₛ : List V := a₂ :: Q₀
  let P₁ : List V := b₁ :: Pₛ
  obtain ⟨hPₛ, hP₁⟩ : IsAntipathFrom G Pₛ a₂ b₂ ∧ IsAntipathFrom G P₁ b₁ b₂ :=
    isAntipathFrom_b₁_a₂_Q₀ hban hstep hqsS hb₁qs ha₂b₂adj ha₂X hQ₀
  have ha₀b₂ne : a₀ ≠ b₂ := fun he => hban.isLeftStar.notMem (he ▸ Or.inl (Or.inr hb₂B))
  have ha₀P₁ : a₀ ∉ P₁ := by
    simp only [P₁, Pₛ, Q₀, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    rintro (h | h | h | h | h)
    · exact ha₀b₁ne h
    · exact ha₀a₂.ne h
    · exact hb₀ne h.symm
    · exact hqsR₀ a₀ h ((isPathFrom_ends_mem hban.isPathFrom).1)
    · exact ha₀b₂ne h
  have ha₀int : ∀ x ∈ interior P₁, ¬ Gᶜ.Adj a₀ x := by
    intro x hx hc
    obtain ⟨hxmem, hxne1, hxne2⟩ := (mem_interior_iff_of_pathFrom hP₁).1 hx
    simp only [P₁, Pₛ, Q₀, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hxmem
    rcases hxmem with rfl | rfl | rfl | hxqs | rfl
    · exact hxne1 rfl
    · exact hc.2 ha₀a₂
    · exact hc.2 ha₀b₀
    · exact hc.2 (ha₀qs x hxqs)
    · exact hxne2 rfl
  have hAntiShort : IsHoleList Gᶜ (a₀ :: P₁) :=
    isHoleList_of_path_add_vertex hP₁
      (by simp only [pathLength, P₁, Pₛ, List.length_cons, hQ₀len]; omega)
      ((G.compl_adj a₀ b₁).2 ⟨ha₀b₁ne, ha₀b₁⟩)
      ((G.compl_adj a₀ b₂).2 ⟨ha₀b₂ne, hban.isLeftStar.anticomplete b₂ (Or.inl hb₂B)⟩)
      ha₀P₁ ha₀int
  have hqsOdd : Odd qs.length := by
    obtain ⟨k, hk⟩ := hG.even_of_isHoleList_compl hAntiShort
    simp only [holeLength, List.length_cons, P₁, Pₛ, hQ₀len] at hk
    exact ⟨k - 3, by omega⟩
  have hPₛodd : Odd (pathLength Pₛ) := by
    obtain ⟨k, hk⟩ := hqsOdd
    refine ⟨k + 1, ?_⟩
    simp only [pathLength, Pₛ, List.length_cons, hQ₀len]
    omega
  have hPₛint : ∀ x ∈ interior Pₛ, x ∈ insert b₀ X := by
    intro x hx
    obtain ⟨hxmem, hxne1, hxne2⟩ := (mem_interior_iff_of_pathFrom hPₛ).1 hx
    simp only [Pₛ, Q₀, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hxmem
    rcases hxmem with rfl | rfl | hxqs | rfl
    · exact absurd rfl hxne1
    · exact Or.inl rfl
    · exact Or.inr hxqs
    · exact absurd rfl hxne2
  exact hbal.2 a₂ b₂ Pₛ (Or.inl (Or.inl ha₂A)) (Or.inl (Or.inr hb₂B)) ha₂b₂adj hPₛ hPₛint hPₛodd

omit [DecidableEq V] [Fintype V] in
/-- When the hole `R₀ ++ R₂.reverse` has length at least `6`, at least one endpoint of the edge
`uv` is nonadjacent to both `b₀` and `b₂`. -/
private theorem exists_nonadj_ends_of_long_hole {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ : V} {R₀ : List V} (hban : IsBanister G A C B a₀ R₀ b₀)
    {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V} (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hcross₀₂ : ∀ x ∈ R₀, ∀ y ∈ R₂, G.Adj x y ↔ (x = a₀ ∧ y = a₂) ∨ (x = b₀ ∧ y = b₂))
    {u v : V} (huv : G.Adj u v)
    (huCand : u = a₀ ∨ (u ∈ R₂ ∧ u ≠ b₂)) (hvCand : v = a₀ ∨ (v ∈ R₂ ∧ v ≠ b₂))
    (hH6 : 6 ≤ holeLength (R₀ ++ R₂.reverse)) :
    ∃ w : V, (w = u ∨ w = v) ∧ ¬ G.Adj w b₀ ∧ ¬ G.Adj w b₂ := by
  classical
  obtain ⟨hR₁, hR₂, -, -⟩ := hstep
  obtain ⟨hR₂path, -, hR₂last⟩ := id hR₂.isPathFrom
  obtain ⟨-, hR₂nd, -⟩ := id hR₂path
  have hb₁B : b₁ ∈ B := hR₁.right_mem
  have hb₂B : b₂ ∈ B := hR₂.right_mem
  have hb₂R₂ : b₂ ∈ R₂ := (isPathFrom_ends_mem hR₂.isPathFrom).2
  have hR₀memA : a₀ ∈ R₀ := (isPathFrom_ends_mem hban.isPathFrom).1
  have hR₀memB : b₀ ∈ R₀ := (isPathFrom_ends_mem hban.isPathFrom).2
  have hb₀ne : b₀ ≠ a₀ := fun he =>
    hban.isLeftStar.anticomplete b₁ (Or.inl hb₁B) (he ▸ hban.isRightStar.complete b₁ hb₁B)
  have ha₂b₂ : a₂ ≠ b₂ := fun he =>
    hban.isLeftStar.anticomplete b₂ (Or.inl hb₂B) (he ▸ hban.isLeftStar.complete a₂ hR₂.left_mem)
  have end_adj_forces_two : ∀ {p : List V} {s t : V}, IsPathFrom G p s t →
      G.Adj s t → p.length = 2 := by
    intro p s t hp hadj
    have hpos := path_length_pos hp.1
    have h0 : p[0]'hpos = s := getElem_zero_of_head? hp.2.1 hpos
    have hl : p[p.length - 1]'(by omega) = t := getElem_last_of_getLast? hp.2.2 hpos
    have hadj' : G.Adj (p[0]'hpos) (p[p.length - 1]'(by omega)) := by rw [h0, hl]; exact hadj
    rcases (path_adj_iff hp.1 hpos (by omega)).1 hadj' with h | h <;> omega
  have last_neighbour_unique : ∀ {x y : V}, x ∈ R₂ → y ∈ R₂ → x ≠ b₂ → y ≠ b₂ →
      G.Adj x b₂ → G.Adj y b₂ → x = y := by
    intro x y hx hy hxb hyb hxbAdj hybAdj
    obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hx
    obtain ⟨j, hj, hjy⟩ := List.getElem_of_mem hy
    have hpos := path_length_pos hR₂path
    have hl : R₂[R₂.length - 1]'(by omega) = b₂ := getElem_last_of_getLast? hR₂last hpos
    have hiadj : G.Adj (R₂[i]'hi) (R₂[R₂.length - 1]'(by omega)) := by rw [hix, hl]; exact hxbAdj
    have hjadj : G.Adj (R₂[j]'hj) (R₂[R₂.length - 1]'(by omega)) := by rw [hjy, hl]; exact hybAdj
    have hine : i ≠ R₂.length - 1 := fun he =>
      hxb (by rw [← hix, ← hl]; exact hR₂nd.getElem_inj_iff.2 he)
    have hjne : j ≠ R₂.length - 1 := fun he =>
      hyb (by rw [← hjy, ← hl]; exact hR₂nd.getElem_inj_iff.2 he)
    have hi1 := (path_adj_iff hR₂path hi (by omega)).1 hiadj
    have hj1 := (path_adj_iff hR₂path hj (by omega)).1 hjadj
    rw [← hix, ← hjy]
    exact hR₂nd.getElem_inj_iff.2 (by omega)
  have bad_class : ∀ z : V, (z = a₀ ∨ (z ∈ R₂ ∧ z ≠ b₂)) →
      (G.Adj z b₀ ∨ G.Adj z b₂) →
      (z = a₀ ∧ G.Adj a₀ b₀) ∨ (z ∈ R₂ ∧ z ≠ b₂ ∧ G.Adj z b₂) := by
    intro z hz hbad
    rcases hz with hz0 | ⟨hzR, hzb₂⟩
    · subst z
      have hna₂ : ¬ G.Adj a₀ b₂ := by
        intro hadj
        rcases (hcross₀₂ a₀ hR₀memA b₂ hb₂R₂).1 hadj with ⟨-, he⟩ | ⟨he, -⟩
        · exact ha₂b₂ he.symm
        · exact hb₀ne he.symm
      exact Or.inl ⟨rfl, hbad.resolve_right hna₂⟩
    · have hnb₀ : ¬ G.Adj z b₀ := by
        intro hadj
        rcases (hcross₀₂ b₀ hR₀memB z hzR).1 hadj.symm with ⟨he, -⟩ | ⟨-, he⟩
        · exact hb₀ne he
        · exact hzb₂ he
      exact Or.inr ⟨hzR, hzb₂, hbad.resolve_left hnb₀⟩
  by_cases hgu : ¬ G.Adj u b₀ ∧ ¬ G.Adj u b₂
  · exact ⟨u, Or.inl rfl, hgu⟩
  by_cases hgv : ¬ G.Adj v b₀ ∧ ¬ G.Adj v b₂
  · exact ⟨v, Or.inr rfl, hgv⟩
  have hgu' : G.Adj u b₀ ∨ G.Adj u b₂ := by tauto
  have hgv' : G.Adj v b₀ ∨ G.Adj v b₂ := by tauto
  have hHlen : holeLength (R₀ ++ R₂.reverse) = R₀.length + R₂.length := by
    simp only [holeLength, List.length_append, List.length_reverse]
  rcases bad_class u huCand hgu' with ⟨hu0, ha₀b₀⟩ | ⟨huR, hub₂, hub₂Adj⟩
  · rcases bad_class v hvCand hgv' with ⟨hv0, -⟩ | ⟨hvR, -, hvb₂Adj⟩
    · exact absurd (hu0.trans hv0.symm) huv.ne
    · have hva₂ : v = a₂ := by
        rcases (hcross₀₂ a₀ hR₀memA v hvR).1 (hu0 ▸ huv) with h | h
        · exact h.2
        · exact absurd h.1 hb₀ne.symm
      have hR₀two := end_adj_forces_two hban.isPathFrom ha₀b₀
      have hR₂two := end_adj_forces_two hR₂.isPathFrom (hva₂ ▸ hvb₂Adj)
      omega
  · rcases bad_class v hvCand hgv' with ⟨hv0, ha₀b₀⟩ | ⟨hvR, hvb₂, hvb₂Adj⟩
    · have hua₂ : u = a₂ := by
        rcases (hcross₀₂ a₀ hR₀memA u huR).1 (hv0 ▸ huv.symm) with h | h
        · exact h.2
        · exact absurd h.1 hb₀ne.symm
      have hR₀two := end_adj_forces_two hban.isPathFrom ha₀b₀
      have hR₂two := end_adj_forces_two hR₂.isPathFrom (hua₂ ▸ hub₂Adj)
      omega
    · exact absurd (last_neighbour_unique huR hvR hub₂ hvb₂ hub₂Adj hvb₂Adj) huv.ne

omit [DecidableEq V] [Fintype V] in
/-- A vertex `w` complete to `qs` and nonadjacent to both `b₀` and `b₂` closes an antihole with
`b₀ :: (qs ++ [b₂])`, forcing `qs.length` to be odd. -/
private theorem odd_qs_length_of_complete_nonadj_ends {G : SimpleGraph V} (hG : IsBerge G)
    {b₀ b₂ : V} {qs : List V} (hlen2 : 2 ≤ qs.length)
    (hQ₀ : IsPathFrom Gᶜ (b₀ :: (qs ++ [b₂])) b₀ b₂)
    {w : V} (hwX : VertexComplete G w {x : V | x ∈ qs}) (hwqs : w ∉ qs)
    (hwb₀ne : w ≠ b₀) (hwb₂ne : w ≠ b₂) (hwb₀ : ¬ G.Adj w b₀) (hwb₂ : ¬ G.Adj w b₂) :
    Odd qs.length := by
  let Q₀ : List V := b₀ :: (qs ++ [b₂])
  have hQ₀len : Q₀.length = qs.length + 2 := by
    simp only [Q₀, List.length_cons, List.length_append, List.length_nil]
  have hwQ₀ : w ∉ Q₀ := by
    simp only [Q₀, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    rintro (h | h | h)
    · exact hwb₀ne h
    · exact hwqs h
    · exact hwb₂ne h
  have hwQ₀int : ∀ x ∈ interior Q₀, ¬ Gᶜ.Adj w x := by
    intro x hx hc
    obtain ⟨hxmem, hxne0, hxne2⟩ := (mem_interior_iff_of_pathFrom hQ₀).1 hx
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hxmem
    rcases hxmem with h | h | h
    · exact absurd h hxne0
    · exact hc.2 (hwX x h)
    · exact absurd h hxne2
  have hAnti : IsHoleList Gᶜ (w :: Q₀) :=
    isHoleList_of_path_add_vertex hQ₀ (by rw [pathLength, hQ₀len]; omega)
      ((G.compl_adj w b₀).2 ⟨hwb₀ne, hwb₀⟩) ((G.compl_adj w b₂).2 ⟨hwb₂ne, hwb₂⟩) hwQ₀ hwQ₀int
  obtain ⟨k, hk⟩ := hG.even_of_isHoleList_compl hAnti
  simp only [holeLength, List.length_cons, hQ₀len] at hk
  exact ⟨k - 2, by omega⟩

omit [DecidableEq V] [Fintype V] in
/-- Rotating `R₀ ++ R₂.reverse` by `R₀.length - 1` produces a hole starting with `b₀ :: b₂`. -/
private theorem rotated_banister_rung_hole_shape {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ : V} {R₀ : List V} (hban : IsBanister G A C B a₀ R₀ b₀)
    {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V} (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hH : IsHoleList G (R₀ ++ R₂.reverse)) (hH6 : 6 ≤ holeLength (R₀ ++ R₂.reverse)) :
    let D : List V := (R₀ ++ R₂.reverse).rotate (R₀.length - 1)
    IsHoleList G D ∧ 6 ≤ D.length ∧ ∃ d₂ rest, D = b₀ :: b₂ :: d₂ :: rest := by
  let H : List V := R₀ ++ R₂.reverse
  let r : ℕ := R₀.length - 1
  let D : List V := H.rotate r
  have hR₂ := hstep.rung₂
  have hR₀pos := path_length_pos hban.isPathFrom.1
  have hR₂pos := path_length_pos hR₂.isPathFrom.1
  have hHlen : H.length = R₀.length + R₂.length := by
    simp only [H, List.length_append, List.length_reverse]
  have hD : IsHoleList G D := isHoleList_rotate hH r
  have hDlen : D.length = H.length := List.length_rotate H r
  have hrH : r < H.length := by dsimp only [r]; omega
  have hD0 : D[0]'(by omega) = b₀ := by
    dsimp only [D]
    rw [getElem_rotate_eq (C := H) (by omega)]
    have hm : (0 + r) % H.length = r := by rw [Nat.zero_add, Nat.mod_eq_of_lt hrH]
    have hrR : r < R₀.length := by dsimp only [r]; omega
    calc H[(0 + r) % H.length]'_ = H[r]'hrH := getElem_congr_idx H _ hrH hm
      _ = R₀[r]'hrR := List.getElem_append_left hrR
      _ = b₀ := getElem_last_of_getLast? hban.isPathFrom.2.2 hR₀pos
  have hD1 : D[1]'(by omega) = b₂ := by
    dsimp only [D]
    rw [getElem_rotate_eq (C := H) (by omega)]
    have hm : (1 + r) % H.length = R₀.length := by
      rw [Nat.mod_eq_of_lt (by dsimp only [r]; omega)]
      dsimp only [r]; omega
    have hglobal : R₀.length < H.length := by omega
    have hrev0 : 0 < R₂.reverse.length := by rw [List.length_reverse]; omega
    calc H[(1 + r) % H.length]'_ = H[R₀.length]'hglobal := getElem_congr_idx H _ hglobal hm
      _ = R₂.reverse[0]'hrev0 := by
        simp only [H, List.getElem_append_right (le_refl R₀.length), Nat.sub_self]
      _ = R₂[R₂.length - 1]'(by omega) := by simp only [List.getElem_reverse]; congr 1
      _ = b₂ := getElem_last_of_getLast? hR₂.isPathFrom.2.2 hR₂pos
  have hD6 : 6 ≤ D.length := by rw [hDlen]; exact hH6
  obtain ⟨d₀, d₁, d₂, rest, hDshape⟩ : ∃ d₀ d₁ d₂ rest, D = d₀ :: d₁ :: d₂ :: rest := by
    have hD6' : 6 ≤ D.length := hD6
    generalize hDeq : D = D' at hD6' ⊢
    rcases D' with _ | ⟨d₀, _ | ⟨d₁, _ | ⟨d₂, rest⟩⟩⟩
    · simp only [List.length_nil] at hD6'; omega
    · simp only [List.length_cons, List.length_nil] at hD6'; omega
    · simp only [List.length_cons, List.length_nil] at hD6'; omega
    · exact ⟨d₀, d₁, d₂, rest, rfl⟩
  have hd₀ : d₀ = b₀ := by simpa only [hDshape, List.getElem_cons_zero] using hD0
  have hd₁ : d₁ = b₂ := by
    simpa only [hDshape, List.getElem_cons_succ, List.getElem_cons_zero] using hD1
  rw [hd₀, hd₁] at hDshape
  exact ⟨hD, hD6, d₂, rest, hDshape⟩

omit [DecidableEq V] [Fintype V] in
/-- The vertex `b₁` is complete to `b₀ :: (qs ++ [b₂])` and anticomplete to `D.drop 2` on the
rotated hole `D`. -/
private theorem b₁_complete_and_anticomplete_on_rotated_hole {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ : V} {R₀ : List V} (hban : IsBanister G A C B a₀ R₀ b₀)
    {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V} (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hcross₁₀ : ∀ y ∈ R₁, ∀ x ∈ R₀, G.Adj y x ↔ (y = a₁ ∧ x = a₀) ∨ (y = b₁ ∧ x = b₀))
    {qs : List V} (hb₁qs : ∀ x ∈ qs, G.Adj b₁ x)
    {d₂ : V} {rest : List V}
    (hD : IsHoleList G ((R₀ ++ R₂.reverse).rotate (R₀.length - 1)))
    (hDshape : (R₀ ++ R₂.reverse).rotate (R₀.length - 1) = b₀ :: b₂ :: d₂ :: rest) :
    let D : List V := (R₀ ++ R₂.reverse).rotate (R₀.length - 1)
    VertexComplete G b₁ {x : V | x ∈ b₀ :: (qs ++ [b₂])} ∧
      VertexAnticomplete G b₁ {x : V | x ∈ D.drop 2} := by
  let H : List V := R₀ ++ R₂.reverse
  let Q₀ : List V := b₀ :: (qs ++ [b₂])
  let D : List V := H.rotate (R₀.length - 1)
  obtain ⟨hR₁, hR₂, -, hRcross⟩ := hstep
  have hb₁B : b₁ ∈ B := hR₁.right_mem
  have hb₁R₁ : b₁ ∈ R₁ := (isPathFrom_ends_mem hR₁.isPathFrom).2
  have hb₂R₂ : b₂ ∈ R₂ := (isPathFrom_ends_mem hR₂.isPathFrom).2
  have hb₁Q₀ : VertexComplete G b₁ {x : V | x ∈ Q₀} := by
    intro x hx
    simp only [Q₀, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | hxb₂
    · exact (hban.isRightStar.complete b₁ hb₁B).symm
    · exact hb₁qs x hx
    · rw [hxb₂]
      exact (hRcross b₁ hb₁R₁ b₂ hb₂R₂).2 (Or.inr ⟨rfl, rfl⟩)
  have hb₁a₁ : b₁ ≠ a₁ := fun he =>
    hban.isLeftStar.anticomplete b₁ (Or.inl hb₁B) (he ▸ hban.isLeftStar.complete a₁ hR₁.left_mem)
  have hnodD : (b₀ :: b₂ :: d₂ :: rest).Nodup := hDshape ▸ hD.2.1
  have hb₀drop : b₀ ∉ D.drop 2 := by
    dsimp only [D]
    rw [hDshape, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero]
    exact fun hm => (List.nodup_cons.1 hnodD).1 (List.mem_cons_of_mem b₂ hm)
  have hb₂dropD : b₂ ∉ D.drop 2 := by
    dsimp only [D]
    rw [hDshape, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero]
    exact (List.nodup_cons.1 (List.nodup_cons.1 hnodD).2).1
  refine ⟨hb₁Q₀, fun x hx hadj => ?_⟩
  have hxH : x ∈ H := List.mem_rotate.1 (List.mem_of_mem_drop hx)
  have hxb₀ : x ≠ b₀ := fun he => hb₀drop (he ▸ hx)
  have hxb₂ : x ≠ b₂ := fun he => hb₂dropD (he ▸ hx)
  simp only [H, List.mem_append, List.mem_reverse] at hxH
  rcases hxH with hxR₀ | hxR₂
  · rcases (hcross₁₀ b₁ hb₁R₁ x hxR₀).1 hadj with ⟨he, -⟩ | ⟨-, he⟩
    · exact hb₁a₁ he
    · exact hxb₀ he
  · rcases (hRcross b₁ hb₁R₁ x hxR₂).1 hadj with ⟨he, -⟩ | ⟨-, he⟩
    · exact hb₁a₁ he
    · exact hxb₂ he

omit [DecidableEq V] [Fintype V] in
/-- When the hole `H = R₀ ++ R₂.reverse` has length at least `6`, a vertex `w` complete to `qs`
and nonadjacent to `b₀` and `b₂` contradicts uniqueness of complete vertices of an antipath on the
rotated hole `D`. -/
private theorem false_of_long_banister_rung_hole [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {A C B : Set V} {a₀ b₀ : V} {R₀ : List V} (hban : IsBanister G A C B a₀ R₀ b₀)
    {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V} (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hcross₁₀ : ∀ y ∈ R₁, ∀ x ∈ R₀, G.Adj y x ↔ (y = a₁ ∧ x = a₀) ∨ (y = b₁ ∧ x = b₀))
    (hH : IsHoleList G (R₀ ++ R₂.reverse)) (hH6 : 6 ≤ holeLength (R₀ ++ R₂.reverse))
    {qs : List V} (hlen2 : 2 ≤ qs.length) (hb₁qs : ∀ x ∈ qs, G.Adj b₁ x)
    (hQ₀ : IsPathFrom Gᶜ (b₀ :: (qs ++ [b₂])) b₀ b₂)
    {w : V} (hwX : VertexComplete G w {x : V | x ∈ qs})
    (hwCand : w = a₀ ∨ (w ∈ R₂ ∧ w ≠ b₂)) (hwqs : w ∉ qs)
    (hwb₀ : ¬ G.Adj w b₀) (hwb₂ : ¬ G.Adj w b₂) : False := by
  have := Fintype.ofFinite V
  classical
  let H : List V := R₀ ++ R₂.reverse
  let Q₀ : List V := b₀ :: (qs ++ [b₂])
  let D : List V := H.rotate (R₀.length - 1)
  have hb₁B : b₁ ∈ B := hstep.rung₁.right_mem
  have hb₂B : b₂ ∈ B := hstep.rung₂.right_mem
  have hR₂S : ∀ x ∈ R₂, x ∈ A ∪ B ∪ C := fun x hx => forall_mem_rung_mem_strip hstep.rung₂ x hx
  have hR₀memA : a₀ ∈ R₀ := (isPathFrom_ends_mem hban.isPathFrom).1
  have hb₀ne : b₀ ≠ a₀ := fun he =>
    hban.isLeftStar.anticomplete b₁ (Or.inl hb₁B) (he ▸ hban.isRightStar.complete b₁ hb₁B)
  have hQ₀len : Q₀.length = qs.length + 2 := by
    simp only [Q₀, List.length_cons, List.length_append, List.length_nil]
  have hwb₀ne : w ≠ b₀ := by
    rcases hwCand with h | ⟨hwR, -⟩
    · exact fun he => hb₀ne (he.symm.trans h)
    · exact fun he => hban.isRightStar.notMem (hR₂S b₀ (he ▸ hwR))
  have hwb₂ne : w ≠ b₂ := by
    rcases hwCand with rfl | ⟨-, hne⟩
    · exact fun he => hban.isLeftStar.notMem (he ▸ Or.inl (Or.inr hb₂B))
    · exact hne
  have hqsOdd : Odd qs.length :=
    odd_qs_length_of_complete_nonadj_ends hG hlen2 hQ₀ hwX hwqs hwb₀ne hwb₂ne hwb₀ hwb₂
  obtain ⟨hD, hD6, d₂, rest, hDshape⟩ :
      IsHoleList G D ∧ 6 ≤ D.length ∧ ∃ d₂ rest, D = b₀ :: b₂ :: d₂ :: rest :=
    rotated_banister_rung_hole_shape hban hstep hH hH6
  have hDne : D ≠ [] := by rw [hDshape]; exact List.cons_ne_nil _ _
  let pm : V := D.getLast hDne
  have hpm : D.getLast? = some pm := List.getLast?_eq_some_getLast hDne
  obtain ⟨hb₁Q₀, hb₁D⟩ :
      VertexComplete G b₁ {x : V | x ∈ Q₀} ∧ VertexAnticomplete G b₁ {x : V | x ∈ D.drop 2} :=
    b₁_complete_and_anticomplete_on_rotated_hole hban hstep hcross₁₀ hb₁qs hD hDshape
  have hQ₀even : Even (pathLength Q₀) := by
    obtain ⟨k, hk⟩ := hqsOdd
    rw [pathLength, hQ₀len]
    exact ⟨k + 1, by omega⟩
  have hQ₀long : 4 ≤ pathLength Q₀ := by
    rw [pathLength, hQ₀len]
    obtain ⟨k, hk⟩ := hqsOdd
    omega
  have hwH : w ∈ H := by
    rcases hwCand with rfl | ⟨hwR, -⟩
    · exact List.mem_append_left _ hR₀memA
    · exact List.mem_append_right _ (List.mem_reverse.2 hwR)
  have hwDrop : w ∈ D.drop 2 := by
    have hwD : w ∈ D := List.mem_rotate.2 hwH
    rw [hDshape] at hwD ⊢
    rw [List.drop_succ_cons, List.drop_succ_cons, List.drop_zero]
    simp only [List.mem_cons] at hwD ⊢
    rcases hwD with h | h | h
    · exact absurd h hwb₀ne
    · exact absurd h hwb₂ne
    · exact h
  have hwSmallComplete : VertexComplete G w {x : V | x ∈ qs.dropLast} :=
    fun x hx => hwX x (List.mem_of_mem_dropLast hx)
  have hboundary := (unique_complete_vertex_of_antipath_on_hole G hG D b₀ b₂ d₂ pm rest
    hD hD6 hDshape hpm qs Q₀ rfl hQ₀ hQ₀long hQ₀even b₁ hb₁Q₀ hb₁D).2 w hwDrop
    (Or.inl hwSmallComplete)
  rcases hboundary with hwd₂ | hwpm
  · have hb₂d₂ : G.Adj b₂ d₂ := by
      have h := hole_adj_succ hD (i := 1) (by omega)
      simpa only [hDshape, List.getElem_cons_succ, List.getElem_cons_zero] using h
    exact hwb₂ (hwd₂ ▸ hb₂d₂.symm)
  · have hpmb₀ : G.Adj pm b₀ := by
      have h := hole_adj_wrap hD
      have hlast : D[D.length - 1]'(by omega) = pm := getElem_last_of_getLast? hpm (by omega)
      have hzero : D[0]'(by omega) = b₀ := by simp only [hDshape, List.getElem_cons_zero]
      rw [hlast, hzero] at h
      exact h
    exact hwb₀ (hwpm ▸ hpmb₀)

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge. Let `a₀-R₀-b₀` be an odd banister and `a₁-R₁-b₁`, `a₂-R₂-b₂` a step. Let
`q₁-⋯-qₙ` be an antipath outside the strip and the banister, with `n ≥ 2`, such that `a₀` and `b₁`
are complete to it, `b₀` misses only `q₁`, and `b₂` misses only `qₙ`. If the strip and the set of
`b₀` and the antipath vertices form a balanced pair, we get a contradiction. -/
theorem false_of_minimal_antipath_balanced [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    (A C B : Set V)
    (a₀ b₀ : V) (R₀ : List V) (hban : IsBanister G A C B a₀ R₀ b₀)
    (hR₀odd : Odd (pathLength R₀))
    (a₁ b₁ a₂ b₂ : V) (R₁ R₂ : List V) (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hR₂odd : Odd (pathLength R₂))
    (qs : List V) (q₁ qn : V) (hqs : IsAntipathFrom G qs q₁ qn)
    (hlen2 : 2 ≤ qs.length)
    (hqsS : ∀ x ∈ qs, x ∉ A ∪ B ∪ C)
    (hqsR₀ : ∀ x ∈ qs, x ∉ R₀)
    (ha₀qs : ∀ x ∈ qs, G.Adj a₀ x)
    (hb₁qs : ∀ x ∈ qs, G.Adj b₁ x)
    (hb₀q₁ : ¬ G.Adj b₀ q₁)
    (hb₀tail : ∀ x ∈ qs.tail, G.Adj b₀ x)
    (hb₂qn : ¬ G.Adj b₂ qn)
    (hb₂drop : ∀ x ∈ qs.dropLast, G.Adj b₂ x)
    (hbal : Balanced G (A ∪ B ∪ C) (insert b₀ {x : V | x ∈ qs})) :
    False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨u, v, ⟨huv, huX, hvX⟩, huCand, hvCand, huqs, hvqs⟩ :=
    exists_complete_edge_on_extended_rung hG hban hstep hR₂odd hqs hqsS hqsR₀ ha₀qs hb₁qs hb₂qn hbal
  obtain ⟨hH, hcross₀₂, hcross₁₀⟩ := isHoleList_banister_rung hban hR₀odd hstep hR₂odd
  have hQ₀ := isAntipathFrom_b₀_qs_b₂ hban hstep.rung₂.right_mem hqs hqsS hqsR₀
    hb₀q₁ hb₀tail hb₂qn hb₂drop
  by_cases hH4 : holeLength (R₀ ++ R₂.reverse) = 4
  · exact false_of_short_banister_rung_hole hG hban hR₀odd hstep hR₂odd hlen2 hqsS hqsR₀
      ha₀qs hb₁qs hbal huv huX hvX huCand hvCand hQ₀ hH4
  · have hH6 : 6 ≤ holeLength (R₀ ++ R₂.reverse) := by
      obtain ⟨k, hk⟩ := hG.even_of_isHoleList hH
      have h4 := hH.1
      simp only [holeLength] at hH4 hk ⊢
      omega
    obtain ⟨w, hwuv, hwb₀, hwb₂⟩ :=
      exists_nonadj_ends_of_long_hole hban hstep hcross₀₂ huv huCand hvCand hH6
    exact false_of_long_banister_rung_hole hG hban hstep hcross₁₀ hH hH6 hlen2 hb₁qs hQ₀
      (hwuv.elim (· ▸ huX) (· ▸ hvX)) (hwuv.elim (· ▸ huCand) (· ▸ hvCand))
      (hwuv.elim (· ▸ huqs) (· ▸ hvqs)) hwb₀ hwb₂

end PaperLib.PerfectGraph
