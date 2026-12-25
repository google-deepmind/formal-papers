/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleCatching
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Adjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OneSidedStrip
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleReflection
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.HoleAntiholeMeet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.CenterHole
import Mathlib.Tactic.TypeStar

/-!
# Triangles caught by `A`

In the setting of the proof of the height-two theorem, the set `A` is connected, contains no
neighbour of `z`, and contains neighbours of `x₀`, `x₁`, `x₂` and `y`. So `A ∪ {x₁}` catches the
triangle `{z, x₀, x₂}` if `x₂` is adjacent to `x₀`, and `A ∪ {x₂}` catches the triangle
`{z, x₁, y}`. The result on caught triangles gives a common neighbour in `A` of the two vertices
other than `z`, or a reflection of the triangle. This file rules out the reflection in several
situations. It also shows that if `y` has only one neighbour in `A`, then `x₂` is adjacent to `y` or
to this neighbour.

## Main results

* `HeightTwoCounterexample.exists_common_neighbour_x0_x2`: a common neighbour of `x₀` and `x₂`
* `HeightTwoCounterexample.common_neighbour_or_reflection`: the two cases for `{z, x₁, y}`
* `HeightTwoCounterexample.exists_common_neighbour_x1_hub`: a common neighbour of `x₁` and `y`
* `HeightTwoCounterexample.adj_hub_of_unique_neighbours`: `y` sees the only neighbour of `x₁`
* `HeightTwoCounterexample.adj_hub_or_adj_last`: `y` sees `x₂` or the last vertex of a path
* `HeightTwoCounterexample.adj_x2_of_unique_hub_neighbour`: `x₂` sees the only neighbour of `y`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {z x₀ x₁ x₂ y f p : V} {Y A : Set V}

namespace HeightTwoCounterexample

/-- In the setting of `HeightTwoCounterexample`, suppose `x₂` is adjacent to `x₀`. Then some vertex
of `A` is adjacent to both `x₀` and `x₂`. In a reflection of the triangle `{z, x₀, x₂}`, the vertex
of `A` matched with `x₀` would be adjacent to both `x₀` and `x₁`. -/
theorem exists_common_neighbour_x0_x2 (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y)
    (h20 : G.Adj x₂ x₀) : ∃ a ∈ A, G.Adj x₀ a ∧ G.Adj x₂ a := by
  rcases cases_of_attached_neighbour h.inF7 h.adj_x0 h.adj_x2 h20.symm h.adj_x1 h.connectedSet
      h.z_notMem h.not_adj_z h.exists_adj_x1 h.exists_adj_x0 h.exists_adj_x2 with
    h01 | h21 | hcommon | ⟨v, hv, w, -, hr⟩
  exacts [(h.not_adj_x0_x1 h01).elim, (h.not_adj_x2_x1 h20 h21).elim, hcommon,
    (h.not_adj_x1 v hv hr.adj₂ hr.reflection_adj₁₂).elim]

/-- In the setting of `HeightTwoCounterexample`, suppose `x₂` is adjacent to neither `x₁` nor `y`.
Then `x₁` and `y` have a common neighbour in `A`, or some `v, w ∈ A` form with `x₂` a reflection of
the triangle `{z, x₁, y}`. -/
theorem common_neighbour_or_reflection (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y)
    (h21 : ¬ G.Adj x₂ x₁) (h2y : ¬ G.Adj x₂ y) :
    (∃ a ∈ A, G.Adj x₁ a ∧ G.Adj y a) ∨
      ∃ v ∈ A, ∃ w ∈ A, IsReflectionOfTriangle G z x₁ y x₂ v w :=
  ((cases_of_attached_neighbour h.inF7 h.adj_x1 h.hub_adj (h.complete_x1 y h.hub_mem) h.adj_x2
    h.connectedSet h.z_notMem h.not_adj_z h.exists_adj_x2 h.exists_adj_x1
    h.exists_adj_hub).resolve_left fun h12 => h21 h12.symm).resolve_left fun hy2 => h2y hy2.symm

/-- In the setting of `HeightTwoCounterexample`, suppose `x₂` is adjacent to `x₀` but not to `y`.
Then some vertex of `A` is adjacent to both `x₁` and `y`. In a reflection of the triangle
`{z, x₁, y}`, the vertex `v` of `A` matched with `x₁` would give a hole `v-x₂-x₀-y-x₁-v` of length
five. -/
theorem exists_common_neighbour_x1_hub (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y)
    (h20 : G.Adj x₂ x₀) (h2y : ¬ G.Adj x₂ y) : ∃ a ∈ A, G.Adj x₁ a ∧ G.Adj y a := by
  have h21 := h.not_adj_x2_x1 h20
  refine (h.common_neighbour_or_reflection h21 h2y).resolve_right ?_
  rintro ⟨v, hv, w, -, hr⟩
  have h1v : G.Adj x₁ v := hr.adj₂
  obtain ⟨-, -, -, hyv⟩ := hr.not_adj
  exact false_of_induced_five_cycle h.inF7.isBerge hr.reflection_adj₁₂.symm h20
    (h.complete_x0 y h.hub_mem)
    (h.complete_x1 y h.hub_mem).symm h1v (fun hv0 => h.not_adj_x1 v hv hv0.symm h1v)
    (fun hvy => hyv hvy.symm) h2y h21 h.not_adj_x0_x1

/-- In the setting of `HeightTwoCounterexample`, suppose `x₂` has only one neighbour `f` in `A`,
`x₁` has only one neighbour `p` in `A`, and `f ≠ p`. If `x₂` is adjacent to neither `x₁` nor `y`,
then `y` is adjacent to `p`. A reflection of the triangle `{z, x₁, y}` would contain a common
neighbour of `x₁` and `x₂` in `A`. -/
theorem adj_hub_of_unique_neighbours (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y)
    (hf : ∀ a ∈ A, G.Adj x₂ a → a = f) (hp : ∀ a ∈ A, G.Adj x₁ a → a = p) (hfp : f ≠ p)
    (h21 : ¬ G.Adj x₂ x₁) (h2y : ¬ G.Adj x₂ y) : G.Adj y p := by
  rcases h.common_neighbour_or_reflection h21 h2y with ⟨a, ha, h1a, hya⟩ | ⟨v, hv, w, -, hr⟩
  · exact hp a ha h1a ▸ hya
  · exact (hfp ((hf v hv hr.reflection_adj₁₂).symm.trans (hp v hv hr.adj₂))).elim

/-- In the setting of `HeightTwoCounterexample`, let `A` be the set of interior vertices of a path
`P` from `x₀` to `x₁`, and let `p` be the only neighbour of `x₁` in `A`. If `x₂` is not adjacent to
`x₁`, then `x₂` is adjacent to `y`, or `y` is adjacent to `p`. A reflection of the triangle
`{z, x₁, y}` would share three vertices with the hole `z-P`. -/
theorem adj_hub_or_adj_last (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y) {P : List V}
    (hP : IsPathFrom G P x₀ x₁) (hPA : {w | w ∈ interior P} = A) (h21 : ¬ G.Adj x₂ x₁)
    (hp : ∀ a ∈ A, G.Adj x₁ a → a = p) : G.Adj x₂ y ∨ G.Adj y p := by
  refine or_iff_not_imp_left.mpr fun h2y => ?_
  rcases h.common_neighbour_or_reflection h21 h2y with ⟨a, ha, h1a, hya⟩ | ⟨v, hv, w, -, hr⟩
  · exact hp a ha h1a ▸ hya
  · obtain ⟨hC, hC6⟩ := h.isHoleList_cons hP fun w hw => hPA.subset hw
    exact (not_isReflectionOfTriangle_of_hole h.inF7.toInF6 hC (by omega) List.mem_cons_self
      (List.mem_cons_of_mem _ hP.ends_mem.2)
      (Or.inr (List.mem_cons_of_mem _ (interior_subset (hPA.superset hv)))) hr).elim

/-- In the setting of `HeightTwoCounterexample`, suppose `x₂` is not adjacent to `y`. If `f` is the
only neighbour of `y` in `A`, then `x₂` is adjacent to `f`. Otherwise the one-sided strip lemma for
the path `x₂-z-y-f` and the set `{x₀, x₁}` says that `x₀` or `x₁` misses `A`. -/
theorem adj_x2_of_unique_hub_neighbour (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y)
    (h2y : ¬ G.Adj x₂ y) (hf : ∀ a ∈ A, G.Adj y a → a = f) : G.Adj x₂ f := by
  by_contra h2f
  obtain ⟨hfA, hyA⟩ := mem_and_adj_iff_of_unique h.exists_adj_hub hf
  obtain ⟨a, ha, h0a⟩ := h.exists_adj_x0
  obtain ⟨b, hb, h1b⟩ := h.exists_adj_x1
  obtain ⟨w, rfl | rfl, hwA⟩ := exists_vertex_anticomplete_of_attached h.inF7 h.connectedSet
    h.anticonnectedSet_pair h.adj_x2.symm h.hub_adj h2y h.exists_adj_x2 h.z_notMem h.not_adj_z hfA
    ((hyA f hfA).mpr rfl) hf h2f h.complete_pair_z (h.complete_pair_of_mem h.hub_mem)
    h.not_complete_pair_x2 (h.not_complete_pair hfA)
  exacts [hwA a ha h0a, hwA b hb h1b]

end HeightTwoCounterexample

end PaperLib.PerfectGraph
