/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BreakerFree
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.StepAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.StepTriangle
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.VertexClassification.NonminorVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts

/-!
# Vertices outside a maximal staircase

For a maximal staircase in a Berge graph with no appearance of `K₄`, no even prism and no 1-breaker,
a vertex outside the staircase falls in exactly one of three cases. It is minor, or it is major and
diagonal or central, or it is a star with a neighbour on the banister away from its own end.

A vertex that is not minor is a star, diagonal or central. A diagonal vertex that is not a star is
major, by a link onto the triangle of a step. A minor vertex that is complete to `A` is a left-star,
because otherwise it sees both rungs of a step and not the banister, against statement 10.4.

## Main results

* `existsUnique_staircase_vertex_case`: exactly one case holds
* `isLeftStar_or_major_of_vertexComplete`, `isRightStar_or_major_of_vertexComplete`: a vertex
  complete to `A` is a left-star or major, and a vertex complete to `B` is a right-star or major
* `MajorForStaircase.diagonal_or_central`: a major vertex is diagonal or central
* `MajorForStaircase.diagonal`: with no 2-breaker, a major vertex is left-diagonal or
  right-diagonal

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 12.1)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ v : V} {R₀ : List V}

/-- A right-diagonal vertex is a right-star or major. If it has a neighbour in `A ∪ C`, then it can
be linked onto the triangle of `a₀` and the left ends of a step, so it has a neighbour in `A`. -/
private theorem isRightStar_or_major_of_rightDiagonal (hG : IsBerge G)
    (hK : IsStaircase G A C B a₀ R₀ b₀) (hv : RightDiagonal G A C B a₀ R₀ v) :
    IsRightStar G A C B v ∨ MajorForStaircase G A C B R₀ v := by
  have hS := hK.stepConnected
  have hls := hK.isBanister.isLeftStar
  have hvB : VertexComplete G v B := fun x hx => hv.complete x (Or.inl hx)
  have hva₀ : G.Adj v a₀ := hv.complete a₀ (Or.inr rfl)
  refine or_iff_not_imp_left.mpr fun hstar => ?_
  obtain ⟨x, hx, hvx⟩ : ∃ x ∈ A ∪ C, G.Adj v x := by
    by_contra! h
    exact hstar ⟨fun h => hv.notMem (Or.inr h), hvB, h⟩
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hxR₁, hxb₁⟩ := hS.exists_step_ne_right hx
  have hb₂ := hstep.rung₂.right_mem
  -- Read the step backwards and use the path with the single vertex `a₀`.
  have hA : ∃ y ∈ A, G.Adj v y := by
    rcases adj_two_right_ends_of_linking_path (T := [a₀]) (v := v) hG hstep.swap
      hls.complete (isPathFrom_singleton G a₀)
      (fun y hy => List.mem_singleton.mp hy ▸ (isLeftStar_swap.mp hls).notMem)
      (fun y hy z hz hyz => by
        obtain rfl := List.mem_singleton.mp hy
        exact ⟨rfl, hz.resolve_right fun hzC => hls.anticomplete z (Or.inr hzC) hyz⟩)
      ⟨a₀, List.mem_singleton_self a₀, hva₀⟩ ⟨x, List.mem_reverse.mpr hxR₁, hxb₁, hvx⟩
      ⟨b₂, List.mem_reverse.mpr hstep.rung₂.last_mem, Or.inr fun y hy =>
        List.mem_singleton.mp hy ▸ hls.anticomplete b₂ (Or.inl hb₂), hvB b₂ hb₂⟩ with h | h | h
    exacts [⟨a₁, hstep.rung₁.left_mem, h.2⟩, ⟨a₂, hstep.rung₂.left_mem, h.2⟩,
      ⟨a₁, hstep.rung₁.left_mem, h.1⟩]
  exact ⟨hv.notMem, hA, ⟨b₂, hb₂, hvB b₂ hb₂⟩, a₀, hK.isBanister.first_mem, hva₀⟩

/-- A central vertex is not a star. If it is not minor, then it is major. -/
private theorem major_of_central (hK : IsStaircase G A C B a₀ R₀ b₀)
    (hv : CentralForStaircase G A C B a₀ R₀ b₀ v)
    (hmin : ¬ MinorForStaircase G A C B a₀ R₀ b₀ v) : MajorForStaircase G A C B R₀ v := by
  obtain ⟨a, ha⟩ := hK.stepConnected.left_nonempty
  obtain ⟨b, hb⟩ := hK.stepConnected.right_nonempty
  refine ⟨hv.notMem, ⟨a, ha, hv.complete a (Or.inl ha)⟩, ⟨b, hb, hv.complete b (Or.inr hb)⟩, ?_⟩
  exact ((hK.not_minor_iff hv.notMem).mp hmin).elim (fun ⟨_, r, hr, _, h⟩ => ⟨r, hr, h⟩)
    fun ⟨_, r, hr, _, h⟩ => ⟨r, hr, h⟩

/-- Suppose `G` is Berge with no appearance of `K₄`, no even prism and no 1-breaker. A vertex
outside a maximal staircase that is not minor is a star or major. -/
private theorem star_or_major_of_not_minor (hG : OneBreakerFree G)
    (hK : MaximalStaircase G A C B a₀ R₀ b₀) (hv : v ∉ staircaseVertices A C B R₀)
    (hmin : ¬ MinorForStaircase G A C B a₀ R₀ b₀ v) :
    IsLeftStar G A C B v ∨ IsRightStar G A C B v ∨ MajorForStaircase G A C B R₀ v := by
  rcases star_or_diagonal_or_central_of_not_minor hG hK hv hmin with
    h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact (isRightStar_or_major_of_rightDiagonal hG.isBerge hK.toIsStaircase.swap
      (leftDiagonal_swap.mp h)).imp isLeftStar_swap.mpr
      fun h => Or.inr (majorForStaircase_swap.mpr h)
  · exact Or.inr (isRightStar_or_major_of_rightDiagonal hG.isBerge hK.toIsStaircase h)
  · exact Or.inr (Or.inr (major_of_central hK.toIsStaircase h hmin))

/-- Let `G` be Berge with no appearance of `K₄`, no even prism and no 1-breaker, and take a maximal
staircase. A vertex outside the staircase that is complete to `A` is a left-star or major. -/
theorem isLeftStar_or_major_of_vertexComplete {G : SimpleGraph V} (hG : OneBreakerFree G)
    {A C B : Set V} {a₀ b₀ v : V} {R₀ : List V} (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    (hv : v ∉ staircaseVertices A C B R₀) (hvA : VertexComplete G v A) :
    IsLeftStar G A C B v ∨ MajorForStaircase G A C B R₀ v := by
  have hS := hK.stepConnected
  refine or_iff_not_imp_left.mpr fun hstar => ?_
  obtain ⟨w, hw, hvw⟩ : ∃ w ∈ B ∪ C, G.Adj v w := by
    by_contra! h
    exact hstar ⟨fun h => hv (Or.inr h), hvA, h⟩
  -- The vertex `v` sees both rungs of a step, so it sees the banister by statement 10.4.
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hwR, hwa⟩ := hS.exists_step_ne_left hw
  have ha₁ := hstep.rung₁.left_mem
  have ha₂ := hstep.rung₂.left_mem
  obtain ⟨r, hr, hvr⟩ := hstep.exists_adj_banister hG.toEvenPrismFree hK.isBanister hv
    ⟨w, hwR, hwa, hvw⟩ ⟨a₂, hstep.rung₂.first_mem, hstep.rung₂.ends_ne hS.disjoint_left_right,
        hvA a₂ ha₂⟩
  have hmin : ¬ MinorForStaircase G A C B a₀ R₀ b₀ v := by
    rw [hK.not_minor_iff hv]
    by_cases hra : r = a₀
    · exact Or.inr ⟨⟨w, hw, hvw⟩, r, hr, fun h =>
        hK.isBanister.ends_ne ⟨a₁, ha₁⟩ (hra.symm.trans h), hvr⟩
    · exact Or.inl ⟨⟨a₁, Or.inl ha₁, hvA a₁ ha₁⟩, r, hr, hra, hvr⟩
  exact ((star_or_major_of_not_minor hG hK hv hmin).resolve_left
    hstar).resolve_left fun h => h.anticomplete a₁ (Or.inl ha₁) (hvA a₁ ha₁)

/-- Let `G` be Berge with no appearance of `K₄`, no even prism and no 1-breaker, and take a maximal
staircase. A vertex outside the staircase that is complete to `B` is a right-star or major. -/
theorem isRightStar_or_major_of_vertexComplete {G : SimpleGraph V} (hG : OneBreakerFree G)
    {A C B : Set V} {a₀ b₀ v : V} {R₀ : List V} (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    (hv : v ∉ staircaseVertices A C B R₀) (hvB : VertexComplete G v B) :
    IsRightStar G A C B v ∨ MajorForStaircase G A C B R₀ v :=
  (isLeftStar_or_major_of_vertexComplete hG (maximalStaircase_swap.mp hK)
    (staircaseVertices_swap_ends A C B R₀ ▸ hv) hvB).imp isRightStar_swap.mpr
      majorForStaircase_swap.mpr

/-- Let `G` be Berge with no appearance of `K₄`, no even prism and no 1-breaker, and take a maximal
staircase. A major vertex is left-diagonal, right-diagonal or central. -/
theorem MajorForStaircase.diagonal_or_central {G : SimpleGraph V} (hG : OneBreakerFree G)
    {A C B : Set V} {a₀ b₀ v : V} {R₀ : List V} (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    (hv : MajorForStaircase G A C B R₀ v) :
    LeftDiagonal G A C B R₀ b₀ v ∨ RightDiagonal G A C B a₀ R₀ v ∨
      CentralForStaircase G A C B a₀ R₀ b₀ v := by
  obtain ⟨a, ha, hva⟩ := hv.exists_adj_left
  obtain ⟨b, hb, hvb⟩ := hv.exists_adj_right
  exact ((star_or_diagonal_or_central_of_not_minor hG hK hv.notMem
    (hK.not_minor_of_major hv)).resolve_left fun h =>
      h.anticomplete b (Or.inl hb) hvb).resolve_left fun h => h.anticomplete a (Or.inl ha) hva

/-- Suppose `G` is Berge with no appearance of `K₄`, no even prism and no 1-breaker. For a maximal
staircase and a vertex `v` outside it, exactly one of the following holds: `v` is minor, and it is a
left-star or not `A`-complete, and a right-star or not `B`-complete; or `v` is major and
left-diagonal, right-diagonal or central; or `v` is a left-star with a neighbour in `R₀ \ a₀` or a
right-star with a neighbour in `R₀ \ b₀`. This is statement 12.1 of Chudnovsky, Robertson, Seymour
and Thomas (2006). -/
theorem existsUnique_staircase_vertex_case (G : SimpleGraph V) (hG : OneBreakerFree G)
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V) (hK : MaximalStaircase G A C B a₀ R₀ b₀) (v : V)
    (hv : v ∉ staircaseVertices A C B R₀) :
    ∃! i : Fin 3,
      ![
        MinorForStaircase G A C B a₀ R₀ b₀ v ∧
          (IsLeftStar G A C B v ∨ ¬ VertexComplete G v A) ∧
          (IsRightStar G A C B v ∨ ¬ VertexComplete G v B),
        MajorForStaircase G A C B R₀ v ∧
          (LeftDiagonal G A C B R₀ b₀ v ∨ RightDiagonal G A C B a₀ R₀ v ∨
            CentralForStaircase G A C B a₀ R₀ b₀ v),
        (IsLeftStar G A C B v ∧ ∃ x ∈ R₀, x ≠ a₀ ∧ G.Adj v x) ∨
          (IsRightStar G A C B v ∧ ∃ x ∈ R₀, x ≠ b₀ ∧ G.Adj v x)] i := by
  have hmin := hK.not_minor_iff hv
  have hmaj := hK.not_minor_of_major (v := v)
  have hdiag := MajorForStaircase.diagonal_or_central (v := v) hG hK
  have hA := isLeftStar_or_major_of_vertexComplete hG hK hv
  have hB := isRightStar_or_major_of_vertexComplete hG hK hv
  have hstar := star_or_major_of_not_minor hG hK hv
  obtain ⟨a, ha⟩ := hK.stepConnected.left_nonempty
  obtain ⟨b, hb⟩ := hK.stepConnected.right_nonempty
  -- A left-star sees `A ∪ C` and not `B ∪ C`, and a right-star sees `B ∪ C` and not `A ∪ C`.
  have hl : IsLeftStar G A C B v →
      (∃ u ∈ A ∪ C, G.Adj v u) ∧ (¬ ∃ u ∈ B ∪ C, G.Adj v u) ∧ ¬ MajorForStaircase G A C B R₀ v :=
    fun h => ⟨⟨a, Or.inl ha, h.complete a ha⟩, fun ⟨u, hu, hvu⟩ => h.anticomplete u hu hvu,
      fun hm => hm.exists_adj_right.elim fun u hu => h.anticomplete u (Or.inl hu.1) hu.2⟩
  have hr : IsRightStar G A C B v →
      (∃ u ∈ B ∪ C, G.Adj v u) ∧ (¬ ∃ u ∈ A ∪ C, G.Adj v u) ∧ ¬ MajorForStaircase G A C B R₀ v :=
    fun h => ⟨⟨b, Or.inl hb, h.complete b hb⟩, fun ⟨u, hu, hvu⟩ => h.anticomplete u hu hvu,
      fun hm => hm.exists_adj_left.elim fun u hu => h.anticomplete u (Or.inl hu.1) hu.2⟩
  by_cases hm : MinorForStaircase G A C B a₀ R₀ b₀ v
  · have h₁ : ¬ MajorForStaircase G A C B R₀ v := fun h => hmaj h hm
    refine ⟨0, ⟨hm, or_iff_not_imp_right.mpr fun h => (hA (not_not.mp h)).resolve_right h₁,
      or_iff_not_imp_right.mpr fun h => (hB (not_not.mp h)).resolve_right h₁⟩, fun j hj => ?_⟩
    fin_cases j
    · rfl
    · exact absurd hj.1 h₁
    · exact absurd hm (hmin.mpr (hj.imp (fun h => ⟨(hl h.1).1, h.2⟩) fun h => ⟨(hr h.1).1, h.2⟩))
  by_cases hM : MajorForStaircase G A C B R₀ v
  · refine ⟨1, ⟨hM, hdiag hM⟩, fun j hj => ?_⟩
    fin_cases j
    · exact absurd hj.1 hm
    · rfl
    · exact absurd hM (hj.elim (fun h => (hl h.1).2.2) fun h => (hr h.1).2.2)
  · refine ⟨2, ?_, fun j hj => ?_⟩
    · have := hmin.mp hm
      exact (hstar hm).imp
        (fun h => ⟨h, (this.resolve_right fun h' => (hl h).2.1 h'.1).2⟩)
        fun h => ⟨h.resolve_right hM,
          (this.resolve_left fun h' => (hr (h.resolve_right hM)).2.1 h'.1).2⟩
    · fin_cases j
      exacts [absurd hj.1 hm, absurd hj.1 hM, rfl]

/-- Let `G` be Berge with no appearance of `K₄`, no even prism, no 1-breaker and no 2-breaker, and
take a strongly maximal staircase. A major vertex is left-diagonal or right-diagonal, because a
central major vertex alone gives a 2-breaker. -/
theorem MajorForStaircase.diagonal {G : SimpleGraph V} (hG : TwoBreakerFree G) {A C B : Set V}
    {a₀ b₀ v : V} {R₀ : List V} (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (hv : MajorForStaircase G A C B R₀ v) :
    LeftDiagonal G A C B R₀ b₀ v ∨ RightDiagonal G A C B a₀ R₀ v := by
  refine (or_assoc.mpr (hv.diagonal_or_central hG.toOneBreakerFree
    hK.toMaximalStaircase)).resolve_right fun hc => hG.not_isTwoBreaker ?_
  obtain ⟨hvK, ⟨a, ha, hva⟩, ⟨b, hb, hvb⟩, r, hr, hvr⟩ := hv
  simp only [← vertexComplete_singleton (x := v), G.adj_comm v] at hva hvb hvr
  exact ⟨A, C, B, a₀, R₀, b₀, {v}, hK, Set.forall_mem_singleton.mpr hvK,
    anticonnectedSet_singleton v, ⟨a, ha, hva⟩, ⟨b, hb, hvb⟩,
    fun h => hc.not_adj_left (h v rfl).symm, fun h => hc.not_adj_right (h v rfl).symm, r, hr, hvr⟩

end PaperLib.PerfectGraph
