/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.OddRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.AntipathOnHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.BalancedLeap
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

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ a₁ b₁ a₂ b₂ : V}
  {R₀ R₁ R₂ qs : List V}

/-- The path `a₀-a₂-R₂-b₂-b₁`. -/
private theorem isPathFrom_extended_rung (hban : IsBanister G A C B a₀ R₀ b₀)
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) : IsPathFrom G (a₀ :: (R₂ ++ [b₁])) a₀ b₁ := by
  have ha₀ := hban.first_mem
  have hb₁ := hstep.rung₁.last_mem
  refine hstep.rung₂.isPathFrom.cons_concat (hban.isLeftStar.complete a₂ hstep.rung₂.left_mem)
    ((hstep.adj_iff b₁ hb₁ b₂ hstep.rung₂.last_mem).mpr (Or.inr ⟨rfl, rfl⟩))
    (hban.isLeftStar.anticomplete b₁ (Or.inl hstep.rung₁.right_mem))
    (fun he => hban.isLeftStar.notMem (he ▸ Or.inl (Or.inr hstep.rung₁.right_mem)))
    (fun x hx hxa hadj => ?_) fun x hx hxb hadj => ?_
  · rcases (hban.adj_rung_iff hstep.rung₂ a₀ ha₀ x hx).mp hadj with h | h
    · exact hxa h.2
    · exact hban.ends_ne ⟨a₂, hstep.rung₂.left_mem⟩ h.1
  · rcases (hstep.adj_iff b₁ hb₁ x hx).mp hadj with h | h
    · exact hstep.rung₁.ends_ne hban.disjoint h.1.symm
    · exact hxb h.2

/-- The odd path `a₀-a₂-R₂-b₂-b₁` contains an edge complete to `qs`. Its ends are `a₀` or vertices
of `R₂` other than `b₂`, because `b₂` misses `qₙ` and `b₂` is the only neighbour of `b₁`. -/
private theorem exists_complete_edge_on_extended_rung [Finite V]
    (hG : IsBerge G) (hban : IsBanister G A C B a₀ R₀ b₀)
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) (hR₂odd : Odd (pathLength R₂))
    {q₁ qn : V} (hqs : IsAntipathFrom G qs q₁ qn)
    (ha₀qs : ∀ x ∈ qs, G.Adj a₀ x) (hb₁qs : ∀ x ∈ qs, G.Adj b₁ x) (hb₂qn : ¬ G.Adj b₂ qn)
    (hbal : IsBalanced G (A ∪ B ∪ C) (insert b₀ {x : V | x ∈ qs})) :
    ∃ u v : V, EdgeComplete G {x : V | x ∈ qs} u v ∧
      (u = a₀ ∨ (u ∈ R₂ ∧ u ≠ b₂)) ∧ (v = a₀ ∨ (v ∈ R₂ ∧ v ≠ b₂)) := by
  have hP := isPathFrom_extended_rung hban hstep
  obtain ⟨u, hu, v, hv, huv, huX, hvX⟩ := exists_completeEdge_of_balanced hG
    (hbal.mono subset_rfl (Set.subset_insert b₀ _))
    hqs.isAntipathList.anticonnectedSet_setOf_mem hP
    (odd_pathLength_cons_append_singleton a₀ b₁ hR₂odd)
    (fun x hx => hstep.rung₂.mem_strip x (interior_cons_append_singleton a₀ b₁ R₂ ▸ hx))
    ha₀qs hb₁qs
  have key : ∀ {x y : V}, x ∈ a₀ :: (R₂ ++ [b₁]) → y ∈ a₀ :: (R₂ ++ [b₁]) → G.Adj x y →
      VertexComplete G x {x | x ∈ qs} → VertexComplete G y {x | x ∈ qs} →
      x = a₀ ∨ (x ∈ R₂ ∧ x ≠ b₂) := by
    intro x y hx hy hxy hxX hyX
    have hqn := hqs.ends_mem.2
    rcases mem_cons_append_singleton.mp hx with h | h | rfl
    · exact Or.inl h
    · exact Or.inr ⟨h, fun he => hb₂qn (he ▸ hxX qn hqn)⟩
    · obtain rfl := hP.reverse.eq_of_adj_head (List.mem_reverse.mpr hy) hxy
        (List.mem_reverse.mpr
          (mem_cons_append_singleton.mpr (Or.inr (Or.inl hstep.rung₂.last_mem))))
        ((hstep.adj_iff _ hstep.rung₁.last_mem b₂ hstep.rung₂.last_mem).mpr (Or.inr ⟨rfl, rfl⟩))
      exact absurd (hyX qn hqn) hb₂qn
  exact ⟨u, v, ⟨huv, huX, hvX⟩, key hu hv huv huX hvX, key hv hu huv.symm hvX huX⟩

/-- Suppose the banister `a₀-b₀` is an edge and `a₂` is adjacent to `b₂` and complete to `qs`. The
antipath `b₁-a₂-b₀-qs-b₂` closes to an antihole through `a₀`, so `a₂-b₀-qs-b₂` is an odd antipath
between two adjacent vertices of the strip. This contradicts the balanced pair. -/
private theorem false_of_adjacent_banister_ends (hG : IsBerge G)
    (hban : IsBanister G A C B a₀ R₀ b₀) (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hqsS : ∀ x ∈ qs, x ∉ A ∪ B ∪ C)
    (ha₀qs : ∀ x ∈ qs, G.Adj a₀ x) (hb₁qs : ∀ x ∈ qs, G.Adj b₁ x)
    (hbal : IsBalanced G (A ∪ B ∪ C) (insert b₀ {x : V | x ∈ qs}))
    (hQ₀ : IsPathFrom Gᶜ (b₀ :: (qs ++ [b₂])) b₀ b₂)
    (ha₀b₀ : G.Adj a₀ b₀) (ha₂b₂ : G.Adj a₂ b₂) (ha₂qs : ∀ x ∈ qs, G.Adj a₂ x) : False := by
  have ha₂A := hstep.rung₂.left_mem
  have hb₁B := hstep.rung₁.right_mem
  have hb₂B := hstep.rung₂.right_mem
  have hb₁b₂ : G.Adj b₁ b₂ :=
    (hstep.adj_iff b₁ hstep.rung₁.last_mem b₂ hstep.rung₂.last_mem).mpr (Or.inr ⟨rfl, rfl⟩)
  have ha₂b₁ : ¬ G.Adj a₂ b₁ := hstep.symm.not_adj_left_right hban.disjoint
  have ha₂b₀ : a₂ ≠ b₀ := fun he => hban.isRightStar.notMem (he ▸ Or.inl (Or.inl ha₂A))
  have hP : IsAntipathFrom G (a₂ :: b₀ :: (qs ++ [b₂])) a₂ b₂ := by
    refine hQ₀.cons ⟨ha₂b₀, fun h =>
      hban.isRightStar.anticomplete a₂ (Or.inl ha₂A) h.symm⟩ ?_ fun x hx hxb₀ hc => ?_
    · rw [mem_cons_append_singleton]
      rintro (h | h | h)
      exacts [ha₂b₀ h, hqsS a₂ h (Or.inl (Or.inl ha₂A)), ha₂b₂.ne h]
    · rcases mem_cons_append_singleton.mp hx with h | h | rfl
      exacts [hxb₀ h, hc.2 (ha₂qs x h), hc.2 ha₂b₂]
  have hP₁ : IsAntipathFrom G (b₁ :: a₂ :: b₀ :: (qs ++ [b₂])) b₁ b₂ := by
    refine IsPathFrom.cons hP ⟨(hban.disjoint.ne_of_mem ha₂A hb₁B).symm, fun h => ha₂b₁ h.symm⟩
      ?_ fun x hx hxa₂ hc => ?_
    · rw [List.mem_cons, mem_cons_append_singleton]
      rintro (h | h | h | h)
      exacts [hban.disjoint.ne_of_mem ha₂A hb₁B h.symm,
        hban.isRightStar.notMem (h ▸ Or.inl (Or.inr hb₁B)), hqsS b₁ h (Or.inl (Or.inr hb₁B)),
        hb₁b₂.ne h]
    · rcases (List.mem_cons.mp hx).imp_right mem_cons_append_singleton.mp with h | rfl | h | rfl
      exacts [hxa₂ h, hc.2 (hban.isRightStar.complete b₁ hb₁B).symm, hc.2 (hb₁qs x h),
        hc.2 hb₁b₂]
  have hne : ∀ b ∈ B, a₀ ≠ b := fun b hb he =>
    hban.isLeftStar.notMem (he ▸ Or.inl (Or.inr hb))
  have heven : Even (pathLength (b₁ :: a₂ :: b₀ :: (qs ++ [b₂]))) := by
    refine even_pathLength_of_witness hG (X := {x | x = a₂ ∨ x = b₀ ∨ x ∈ qs}) hb₁b₂ ?_
      (hban.isLeftStar.anticomplete b₁ (Or.inl hb₁B))
      (hban.isLeftStar.anticomplete b₂ (Or.inl hb₂B)) hP₁ ?_
    · rintro x (rfl | rfl | hx)
      exacts [hban.isLeftStar.complete x ha₂A, ha₀b₀, ha₀qs x hx]
    · intro x hx
      rw [← List.cons_append, ← List.cons_append, interior_cons_append_singleton] at hx
      simpa using hx
  refine hbal.2 a₂ b₂ _ (Or.inl (Or.inl ha₂A)) (Or.inl (Or.inr hb₂B)) ha₂b₂ hP
    (fun x hx => ?_) ?_
  · rw [← List.cons_append, interior_cons_append_singleton] at hx
    simpa using hx
  rw [pathLength_cons, List.length_cons] at heven
  exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)

/-- Let `uv` and `xy` be edges with no common end in a hole of length at least five. Then `u` or `v`
misses both `x` and `y`, because the hole has no triangle and no four-cycle. -/
private theorem exists_end_not_adj_of_disjoint_edges {c : List V} (hc : IsHoleList G c)
    (h5 : 5 ≤ c.length) {u v x y : V} (hu : u ∈ c) (hv : v ∈ c) (hx : x ∈ c) (hy : y ∈ c)
    (huv : G.Adj u v) (hxy : G.Adj x y) (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y) :
    (¬ G.Adj u x ∧ ¬ G.Adj u y) ∨ (¬ G.Adj v x ∧ ¬ G.Adj v y) := by
  by_contra! h
  by_cases hux' : G.Adj u x <;> by_cases hvx' : G.Adj v x
  · exact hc.no_triangle hu hv hx huv hvx' hux'
  · exact hc.no_four_cycle h5 hx hu hv hy hvx.symm huy hux'.symm huv (h.2 hvx') hxy.symm
  · exact hc.no_four_cycle h5 hx hv hu hy hux.symm hvy hvx'.symm huv.symm (h.1 hux') hxy.symm
  · exact hc.no_triangle hu hv hy huv (h.2 hvx') (h.1 hux')

/-- Let `p₁p₂` be an edge of a hole of length at least six and let `p₁-q-p₂` be an antipath, where
`q` has at least two vertices. Suppose some vertex `z` is complete to the antipath and sees no other
vertex of the hole. Then no vertex `w` of the hole that is complete to `q` misses both `p₁` and
`p₂`. Such a vertex would close the antipath to an antihole, so statement 3.3 applies and puts `w`
next to `p₁` or `p₂`. -/
private theorem false_of_complete_vertex_on_hole [Finite V] (hG : IsBerge G)
    {p₁ p₂ z w : V} {c q : List V} (hc : IsHoleList G c) (h6 : 6 ≤ c.length) (hp₁ : p₁ ∈ c)
    (hp₂ : p₂ ∈ c) (hp : G.Adj p₁ p₂) (hq : 2 ≤ q.length)
    (hQ : IsAntipathFrom G (p₁ :: (q ++ [p₂])) p₁ p₂)
    (hzQ : VertexComplete G z {x | x ∈ p₁ :: (q ++ [p₂])})
    (hzc : ∀ x ∈ c, x ≠ p₁ → x ≠ p₂ → ¬ G.Adj z x) (hw : w ∈ c)
    (hwq : VertexComplete G w {x | x ∈ q}) (hw₁ : ¬ G.Adj w p₁) (hw₂ : ¬ G.Adj w p₂) : False := by
  have hwp₁ : w ≠ p₁ := fun h => hw₂ (h ▸ hp)
  have hwp₂ : w ≠ p₂ := fun h => hw₁ (h ▸ hp.symm)
  have heven := even_pathLength_of_witness hG hp hwq hw₁ hw₂ hQ
    fun x hx => interior_cons_append_singleton p₁ p₂ q ▸ hx
  have h4 : 4 ≤ pathLength (p₁ :: (q ++ [p₂])) := by
    rw [pathLength_cons_append_singleton] at heven ⊢
    obtain ⟨k, hk⟩ := heven
    omega
  exact ((unique_complete_vertex_of_antipath_on_hole hG hc h6 hp₁ hp₂ hp hQ h4 heven hzQ hzc).2 w
    hw hwp₁ hwp₂ (.inl fun x hx => hwq x (List.mem_of_mem_dropLast hx))).elim hw₁ hw₂

/-- Let `G` be Berge. Let `a₀-R₀-b₀` be a banister and `a₁-R₁-b₁`, `a₂-R₂-b₂` a step, where `R₂` is
odd. Let `q₁-⋯-qₙ` be an antipath outside the strip and the banister, with `n ≥ 2`, such that `a₀`
and `b₁` are complete to it, `b₀` misses only `q₁`, and `b₂` misses only `qₙ`. If the strip and the
set of `b₀` and the antipath vertices form a balanced pair, we get a contradiction. -/
theorem false_of_minimal_antipath_balanced [Finite V] (hG : IsBerge G)
    (hban : IsBanister G A C B a₀ R₀ b₀) (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hR₂odd : Odd (pathLength R₂))
    {q₁ qn : V} (hqs : IsAntipathFrom G qs q₁ qn) (hlen2 : 2 ≤ qs.length)
    (hqsS : ∀ x ∈ qs, x ∉ A ∪ B ∪ C) (hqsR₀ : ∀ x ∈ qs, x ∉ R₀)
    (ha₀qs : ∀ x ∈ qs, G.Adj a₀ x) (hb₁qs : ∀ x ∈ qs, G.Adj b₁ x)
    (hb₀q : ∀ x ∈ qs, (¬ G.Adj b₀ x ↔ x = q₁)) (hb₂q : ∀ x ∈ qs, (¬ G.Adj b₂ x ↔ x = qn))
    (hbal : IsBalanced G (A ∪ B ∪ C) (insert b₀ {x : V | x ∈ qs})) : False := by
  have ha₂A := hstep.rung₂.left_mem
  have hb₁B := hstep.rung₁.right_mem
  have hb₂B := hstep.rung₂.right_mem
  have hb₀R₀ := hban.last_mem
  have hb₀b₂ : G.Adj b₀ b₂ := hban.isRightStar.complete b₂ hb₂B
  have ha₀b₀ : a₀ ≠ b₀ := hban.ends_ne ⟨a₂, ha₂A⟩
  have ha₂b₂ : a₂ ≠ b₂ := hstep.rung₂.ends_ne hban.disjoint
  obtain ⟨hq₁, hqn⟩ := hqs.ends_mem
  have hb₂qn := (hb₂q qn hqn).mpr rfl
  have hb₀qs : b₀ ∉ qs := fun h => hqsR₀ b₀ h hb₀R₀
  have hb₂qs : b₂ ∉ qs := fun h => hqsS b₂ h (Or.inl (Or.inr hb₂B))
  have hQ₀ : IsPathFrom Gᶜ (b₀ :: (qs ++ [b₂])) b₀ b₂ :=
    hqs.cons_concat
      ⟨fun he => hb₀qs (he ▸ hq₁), (hb₀q q₁ hq₁).mpr rfl⟩ ⟨fun he => hb₂qs (he ▸ hqn), hb₂qn⟩
      (fun h => h.2 hb₀b₂) hb₀b₂.ne
      (fun x hx hne hc => hne ((hb₀q x hx).mp hc.2)) fun x hx hne hc => hne ((hb₂q x hx).mp hc.2)
  obtain ⟨u, v, ⟨huv, huX, hvX⟩, hu, hv⟩ :=
    exists_complete_edge_on_extended_rung hG hban hstep hR₂odd hqs ha₀qs hb₁qs hb₂qn hbal
  have hlen₀ := hban.isPathFrom.two_le_length_of_ends_ne ha₀b₀
  have hlen₂ := hstep.rung₂.isPathFrom.two_le_length_of_ends_ne ha₂b₂
  by_cases hshort : R₀.length = 2 ∧ R₂.length = 2
  · -- Both paths are edges, so the complete edge is `a₀a₂`.
    have hone₀ : pathLength R₀ = 1 := by rw [pathLength]; omega
    have hone₂ : pathLength R₂ = 1 := by rw [pathLength]; omega
    have h₂ : ∀ x, x = a₀ ∨ (x ∈ R₂ ∧ x ≠ b₂) → x = a₀ ∨ x = a₂ := fun x => Or.imp_right
      fun h => (hstep.rung₂.isPathFrom.eq_or_eq_of_pathLength_one hone₂ x h.1).resolve_right h.2
    refine false_of_adjacent_banister_ends hG hban hstep hqsS ha₀qs hb₁qs hbal hQ₀
      (hban.isPathFrom.adj_ends_iff.mpr hone₀)
      (hstep.rung₂.isPathFrom.adj_ends_iff.mpr hone₂) ?_
    rcases h₂ u hu with rfl | rfl
    · exact (h₂ v hv).resolve_left huv.ne' ▸ hvX
    · exact huX
  -- The hole `b₀-b₂-R₂-a₂-a₀-R₀-b₀` has length at least six.
  have hH := hban.isHoleList_append_rung hstep.rung₂
  have hH6 : 6 ≤ (R₀ ++ R₂.reverse).length := by
    obtain ⟨k, hk⟩ := hG.even_of_isHoleList hH
    rw [List.length_append, List.length_reverse] at hk ⊢
    omega
  have hb₀H : b₀ ∈ R₀ ++ R₂.reverse := List.mem_append_left _ hb₀R₀
  have hb₂H : b₂ ∈ R₀ ++ R₂.reverse :=
    List.mem_append_right _ (List.mem_reverse.mpr hstep.rung₂.last_mem)
  have hmem : ∀ {x}, x = a₀ ∨ (x ∈ R₂ ∧ x ≠ b₂) → x ∈ R₀ ++ R₂.reverse ∧ x ≠ b₀ ∧ x ≠ b₂ := by
    rintro x (rfl | h)
    · exact ⟨List.mem_append_left _ hban.first_mem, ha₀b₀,
        fun he => hban.isLeftStar.notMem (he ▸ Or.inl (Or.inr hb₂B))⟩
    · exact ⟨List.mem_append_right _ (List.mem_reverse.mpr h.1),
        fun he => hban.isRightStar.notMem (he ▸ hstep.rung₂.mem_strip x h.1), h.2⟩
  obtain ⟨huH, hu₀, hu₂⟩ := hmem hu
  obtain ⟨hvH, hv₀, hv₂⟩ := hmem hv
  -- One end of the complete edge misses both `b₀` and `b₂`.
  obtain ⟨w, hw, hwX, hwb₀, hwb₂⟩ : ∃ w ∈ R₀ ++ R₂.reverse, VertexComplete G w {x | x ∈ qs} ∧
      ¬ G.Adj w b₀ ∧ ¬ G.Adj w b₂ :=
    (exists_end_not_adj_of_disjoint_edges hH (by omega) huH hvH hb₀H hb₂H huv hb₀b₂ hu₀ hu₂ hv₀
      hv₂).elim (fun h => ⟨u, huH, huX, h⟩) fun h => ⟨v, hvH, hvX, h⟩
  refine false_of_complete_vertex_on_hole hG hH hH6 hb₀H hb₂H hb₀b₂ hlen2 hQ₀ (z := b₁) ?_ ?_ hw hwX
    hwb₀ hwb₂
  · intro x hx
    rcases mem_cons_append_singleton.mp hx with rfl | h | rfl
    · exact (hban.isRightStar.complete b₁ hb₁B).symm
    · exact hb₁qs x h
    · exact (hstep.adj_iff b₁ hstep.rung₁.last_mem x hstep.rung₂.last_mem).mpr (Or.inr ⟨rfl, rfl⟩)
  · intro x hx hx₀ hx₂ hadj
    rcases List.mem_append.mp hx with hx | hx
    · exact hx₀ ((hban.adj_right_iff hb₁B hx).mp hadj)
    · exact ((hstep.adj_iff b₁ hstep.rung₁.last_mem x (List.mem_reverse.mp hx)).mp hadj).elim
        (fun h => hstep.rung₁.ends_ne hban.disjoint h.1.symm) fun h => hx₂ h.2

end PaperLib.PerfectGraph
