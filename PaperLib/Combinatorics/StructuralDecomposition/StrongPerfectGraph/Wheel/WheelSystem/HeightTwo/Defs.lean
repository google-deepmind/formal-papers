/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Adjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import Mathlib.Tactic.TypeStar

/-!
# Definitions for the height-two theorem

The height-two theorem is about a wheel system `x₀, x₁, x₂` with frame `(z, A₀)` and a hub `Y`. Its
proof uses only a few properties of the set `A₁`, so this file states the theorem for every
connected set `A` with these properties. Then the theorem can be applied to a smaller hub and to a
smaller set `A` in the same graph. The proof takes sets `Y` and `A` for which the theorem fails,
such that it does not fail for smaller sets, and a suitable vertex `y` of `Y`. One structure
collects the properties of these objects. The hypotheses are symmetric in `x₀` and `x₁`.

## Main definitions

* `HeightTwoHypothesis`: the hypotheses on `Y` and `A`
* `HeightTwoConclusion`: the conclusion for `Y` and `A`
* `HeightTwoCounterexample`: the setting of the proof

## Main results

* `HeightTwoHypothesis.not_adj`: a neighbour of `x₀` and a neighbour of `x₁` in `A` are not adjacent
* `HeightTwoCounterexample.conclusion`: the theorem holds for smaller subsets of `Y`
* `HeightTwoCounterexample.swap`: the setting stays the same when `x₀` and `x₁` are swapped

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-! ### Definitions -/

/-- The hypotheses of the height-two theorem. The graph `G` is in `F₇`, and `z` is adjacent to `x₀`,
`x₁` and `x₂`. The vertices `x₀` and `x₁` are not adjacent, and `x₂` is not adjacent to both of
them. The set `A` is connected, contains neighbours of `x₀`, `x₁` and `x₂`, and contains no
neighbour of `z` and no common neighbour of `x₀` and `x₁`. The set `Y` is anticonnected and contains
neither `z` nor `x₂`. The vertices `x₀` and `x₁` are `Y`-complete, and `x₂` is not. Every member of
`Y` nonadjacent to `x₂` is adjacent to `z` and has a neighbour in `A`. -/
structure HeightTwoHypothesis (G : SimpleGraph V) (z x₀ x₁ x₂ : V) (Y A : Set V) : Prop where
  /-- The graph `G` is in `F₇`. -/
  inF7 : InF7 G
  /-- The vertex `z` is adjacent to `x₀`. -/
  adj_x0 : G.Adj z x₀
  /-- The vertex `z` is adjacent to `x₁`. -/
  adj_x1 : G.Adj z x₁
  /-- The vertex `z` is adjacent to `x₂`. -/
  adj_x2 : G.Adj z x₂
  /-- The vertices `x₀` and `x₁` are not adjacent. -/
  not_adj_x0_x1 : ¬ G.Adj x₀ x₁
  /-- The vertex `x₂` is not adjacent to both `x₀` and `x₁`. -/
  not_adj_x2_x1 : G.Adj x₂ x₀ → ¬ G.Adj x₂ x₁
  /-- The set `A` is connected. -/
  connectedSet : ConnectedSet G A
  /-- No vertex of `A` is adjacent to `z`. -/
  not_adj_z : ∀ a ∈ A, ¬ G.Adj z a
  /-- No vertex of `A` is adjacent to both `x₀` and `x₁`. -/
  not_adj_x1 : ∀ a ∈ A, G.Adj x₀ a → ¬ G.Adj x₁ a
  /-- The vertex `x₀` has a neighbour in `A`. -/
  exists_adj_x0 : ∃ a ∈ A, G.Adj x₀ a
  /-- The vertex `x₁` has a neighbour in `A`. -/
  exists_adj_x1 : ∃ a ∈ A, G.Adj x₁ a
  /-- The vertex `x₂` has a neighbour in `A`. -/
  exists_adj_x2 : ∃ a ∈ A, G.Adj x₂ a
  /-- The vertex `z` is not in `Y`. -/
  z_notMem_hub : z ∉ Y
  /-- The vertex `x₂` is not in `Y`. -/
  x2_notMem_hub : x₂ ∉ Y
  /-- The set `Y` is anticonnected. -/
  anticonnected : AnticonnectedSet G Y
  /-- The vertex `x₀` is `Y`-complete. -/
  complete_x0 : VertexComplete G x₀ Y
  /-- The vertex `x₁` is `Y`-complete. -/
  complete_x1 : VertexComplete G x₁ Y
  /-- The vertex `x₂` is not `Y`-complete. -/
  not_complete_x2 : ¬ VertexComplete G x₂ Y
  /-- Every member of `Y` nonadjacent to `x₂` is adjacent to `z`. -/
  adj_z_of_not_adj : ∀ w ∈ Y, ¬ G.Adj x₂ w → G.Adj z w
  /-- Every member of `Y` nonadjacent to `x₂` has a neighbour in `A`. -/
  exists_adj_of_not_adj : ∀ w ∈ Y, ¬ G.Adj x₂ w → ∃ a ∈ A, G.Adj w a

/-- The conclusions of the height-two theorem. The vertex `z` is `Y`-complete, and there is a wheel
with hub `Y` whose rim contains `x₀`, `x₁` and `z` and lies in `{x₀, x₁, z} ∪ A`. -/
structure HeightTwoConclusion (G : SimpleGraph V) (z x₀ x₁ : V) (Y A : Set V) : Prop where
  /-- The vertex `z` is `Y`-complete. -/
  complete_z : VertexComplete G z Y
  /-- There is a wheel with hub `Y` whose rim contains `x₀`, `x₁` and `z` and lies in
  `{x₀, x₁, z} ∪ A`. -/
  exists_wheel : ∃ C : List V, IsWheel G C Y ∧ x₀ ∈ C ∧ x₁ ∈ C ∧ z ∈ C ∧
    {v | v ∈ C} ⊆ ({x₀, x₁, z} : Set V) ∪ A

/-- A minimal counterexample to the height-two theorem. The sets `Y` and `A` satisfy the hypotheses
of the theorem but not its conclusion. The theorem holds for `A` and all proper subsets of `Y`, and
no proper subset of `A` satisfies the hypotheses together with `Y`. The vertex `y ∈ Y` is adjacent
to `z` and has a neighbour in `A`, and `Y \ {y}` is anticonnected. The theorem says that a finite
graph has no such counterexample, so the structure only holds the assumptions of a proof by
contradiction. -/
structure HeightTwoCounterexample (G : SimpleGraph V) (z x₀ x₁ x₂ : V) (Y A : Set V) (y : V) :
    Prop extends HeightTwoHypothesis G z x₀ x₁ x₂ Y A where
  /-- The conclusion of the theorem fails. -/
  not_conclusion : ¬ HeightTwoConclusion G z x₀ x₁ Y A
  /-- The theorem holds for `A` and all proper subsets of `Y`. -/
  conclusion_of_ssubset : ∀ Y₀ ⊂ Y, HeightTwoHypothesis G z x₀ x₁ x₂ Y₀ A →
    HeightTwoConclusion G z x₀ x₁ Y₀ A
  /-- No proper subset of `A` satisfies the hypotheses together with `Y`. -/
  eq_of_subset : ∀ F ⊆ A, HeightTwoHypothesis G z x₀ x₁ x₂ Y F → F = A
  /-- The vertex `y` is in `Y`. -/
  hub_mem : y ∈ Y
  /-- The vertex `y` is adjacent to `z`. -/
  hub_adj : G.Adj z y
  /-- The vertex `y` has a neighbour in `A`. -/
  exists_adj_hub : ∃ a ∈ A, G.Adj y a
  /-- The set `Y \ {y}` is anticonnected. It may be empty. -/
  anticonnected_sdiff : AnticonnectedSet G (Y \ {y})

variable {G : SimpleGraph V} {z x₀ x₁ x₂ y a b : V} {Y A : Set V}

/-! ### Consequences of the hypotheses -/

namespace HeightTwoHypothesis

/-- The set `Y` is nonempty, since `x₂` is not complete to it. -/
theorem nonempty (h : HeightTwoHypothesis G z x₀ x₁ x₂ Y A) : Y.Nonempty :=
  nonempty_of_not_vertexComplete h.not_complete_x2

/-- The vertices `x₀` and `x₁` are different, since they have no common neighbour in `A`. -/
theorem ne_x0_x1 (h : HeightTwoHypothesis G z x₀ x₁ x₂ Y A) : x₀ ≠ x₁ := by
  rintro rfl
  obtain ⟨a, ha, h0a⟩ := h.exists_adj_x0
  exact h.not_adj_x1 a ha h0a h0a

/-- The vertices `x₀` and `x₂` are different, since only the first is `Y`-complete. -/
theorem ne_x0_x2 (h : HeightTwoHypothesis G z x₀ x₁ x₂ Y A) : x₀ ≠ x₂ := fun he =>
  h.not_complete_x2 (he ▸ h.complete_x0)

/-- The vertices `x₁` and `x₂` are different, since only the first is `Y`-complete. -/
theorem ne_x1_x2 (h : HeightTwoHypothesis G z x₀ x₁ x₂ Y A) : x₁ ≠ x₂ := fun he =>
  h.not_complete_x2 (he ▸ h.complete_x1)

/-- The vertex `x₀` is not in `Y`, since it is `Y`-complete. -/
theorem x0_notMem_hub (h : HeightTwoHypothesis G z x₀ x₁ x₂ Y A) : x₀ ∉ Y := fun h0 =>
  G.irrefl (h.complete_x0 x₀ h0)

/-- The vertex `x₁` is not in `Y`, since it is `Y`-complete. -/
theorem x1_notMem_hub (h : HeightTwoHypothesis G z x₀ x₁ x₂ Y A) : x₁ ∉ Y := fun h1 =>
  G.irrefl (h.complete_x1 x₁ h1)

/-- The vertex `z` is not in `A`, since it is adjacent to both `x₀` and `x₁`. -/
theorem z_notMem (h : HeightTwoHypothesis G z x₀ x₁ x₂ Y A) : z ∉ A := fun hz =>
  h.not_adj_x1 z hz h.adj_x0.symm h.adj_x1.symm

/-- The vertex `x₀` is not in `A`, since it is adjacent to `z`. -/
theorem x0_notMem (h : HeightTwoHypothesis G z x₀ x₁ x₂ Y A) : x₀ ∉ A := fun h0 =>
  h.not_adj_z x₀ h0 h.adj_x0

/-- The vertex `x₁` is not in `A`, since it is adjacent to `z`. -/
theorem x1_notMem (h : HeightTwoHypothesis G z x₀ x₁ x₂ Y A) : x₁ ∉ A := fun h1 =>
  h.not_adj_z x₁ h1 h.adj_x1

/-- The vertex `x₂` is not in `A`, since it is adjacent to `z`. -/
theorem x2_notMem (h : HeightTwoHypothesis G z x₀ x₁ x₂ Y A) : x₂ ∉ A := fun h2 =>
  h.not_adj_z x₂ h2 h.adj_x2

/-- No vertex of `A` is in `Y`, since every vertex of `Y` is adjacent to both `x₀` and `x₁`. -/
theorem notMem_hub (h : HeightTwoHypothesis G z x₀ x₁ x₂ Y A) (ha : a ∈ A) : a ∉ Y := fun haY =>
  h.not_adj_x1 a ha (h.complete_x0 a haY) (h.complete_x1 a haY)

/-- The set `{x₀, x₁}` is anticonnected. -/
theorem anticonnectedSet_pair (h : HeightTwoHypothesis G z x₀ x₁ x₂ Y A) :
    AnticonnectedSet G {x₀, x₁} :=
  PerfectGraph.anticonnectedSet_pair h.not_adj_x0_x1

/-- The vertex `z` is `{x₀, x₁}`-complete. -/
theorem complete_pair_z (h : HeightTwoHypothesis G z x₀ x₁ x₂ Y A) :
    VertexComplete G z {x₀, x₁} :=
  vertexComplete_pair.mpr ⟨h.adj_x0, h.adj_x1⟩

/-- Every member of `Y` is `{x₀, x₁}`-complete. -/
theorem complete_pair_of_mem (h : HeightTwoHypothesis G z x₀ x₁ x₂ Y A) (ha : a ∈ Y) :
    VertexComplete G a {x₀, x₁} :=
  vertexComplete_pair.mpr ⟨(h.complete_x0 a ha).symm, (h.complete_x1 a ha).symm⟩

/-- No vertex of `A` is `{x₀, x₁}`-complete. -/
theorem not_complete_pair (h : HeightTwoHypothesis G z x₀ x₁ x₂ Y A) (ha : a ∈ A) :
    ¬ VertexComplete G a {x₀, x₁} := fun hc =>
  h.not_adj_x1 a ha (vertexComplete_pair.mp hc).1.symm (vertexComplete_pair.mp hc).2.symm

/-- The vertex `x₂` is not `{x₀, x₁}`-complete. -/
theorem not_complete_pair_x2 (h : HeightTwoHypothesis G z x₀ x₁ x₂ Y A) :
    ¬ VertexComplete G x₂ {x₀, x₁} := fun hc =>
  h.not_adj_x2_x1 (vertexComplete_pair.mp hc).1 (vertexComplete_pair.mp hc).2

/-- If `a, b ∈ A`, `a` is adjacent to `x₀` and `b` is adjacent to `x₁`, then `a` and `b` are not
adjacent. Otherwise `z-x₀-a-b-x₁-z` is a hole of length five. -/
theorem not_adj (h : HeightTwoHypothesis G z x₀ x₁ x₂ Y A) (ha : a ∈ A) (hb : b ∈ A)
    (h0a : G.Adj x₀ a) (h1b : G.Adj x₁ b) : ¬ G.Adj a b := fun hab =>
  false_of_induced_five_cycle h.inF7.isBerge h.adj_x0 h0a hab h1b.symm h.adj_x1.symm
    (h.not_adj_z a ha) (h.not_adj_z b hb) (fun h0b => h.not_adj_x1 b hb h0b h1b) h.not_adj_x0_x1
    fun ha1 => h.not_adj_x1 a ha h0a ha1.symm

/-- If `x₂` is `Y \ {y}`-complete, then it is not adjacent to `y`. -/
theorem not_adj_of_complete_sdiff (h : HeightTwoHypothesis G z x₀ x₁ x₂ Y A)
    (h2 : VertexComplete G x₂ (Y \ {y})) : ¬ G.Adj x₂ y := fun hadj =>
  h.not_complete_x2 (h2.of_diff_singleton hadj)

/-- The hypotheses hold for every anticonnected subset of `Y` to which `x₂` is not complete. -/
theorem of_subset_hub (h : HeightTwoHypothesis G z x₀ x₁ x₂ Y A) {Y₀ : Set V} (hsub : Y₀ ⊆ Y)
    (hY₀ : AnticonnectedSet G Y₀) (h2 : ¬ VertexComplete G x₂ Y₀) :
    HeightTwoHypothesis G z x₀ x₁ x₂ Y₀ A :=
  { h with
    z_notMem_hub := fun hz => h.z_notMem_hub (hsub hz)
    x2_notMem_hub := fun h2 => h.x2_notMem_hub (hsub h2)
    anticonnected := hY₀
    complete_x0 := h.complete_x0.mono hsub
    complete_x1 := h.complete_x1.mono hsub
    not_complete_x2 := h2
    adj_z_of_not_adj := fun w hw => h.adj_z_of_not_adj w (hsub hw)
    exists_adj_of_not_adj := fun w hw => h.exists_adj_of_not_adj w (hsub hw) }

/-- The hypotheses stay the same when `x₀` and `x₁` are swapped. -/
theorem swap (h : HeightTwoHypothesis G z x₀ x₁ x₂ Y A) : HeightTwoHypothesis G z x₁ x₀ x₂ Y A :=
  { h with
    adj_x0 := h.adj_x1
    adj_x1 := h.adj_x0
    not_adj_x0_x1 := fun h10 => h.not_adj_x0_x1 h10.symm
    not_adj_x2_x1 := fun h21 h20 => h.not_adj_x2_x1 h20 h21
    not_adj_x1 := fun a ha h1a h0a => h.not_adj_x1 a ha h0a h1a
    exists_adj_x0 := h.exists_adj_x1
    exists_adj_x1 := h.exists_adj_x0
    complete_x0 := h.complete_x1
    complete_x1 := h.complete_x0 }

end HeightTwoHypothesis

/-- The conclusion stays the same when `x₀` and `x₁` are swapped. -/
theorem HeightTwoConclusion.swap (h : HeightTwoConclusion G z x₀ x₁ Y A) :
    HeightTwoConclusion G z x₁ x₀ Y A := by
  obtain ⟨hz, C, hC, h0, h1, hzC, hsub⟩ := h
  exact ⟨hz, C, hC, h1, h0, hzC, by rwa [Set.insert_comm]⟩

/-- If the conclusion holds for `F ⊆ A`, then it holds for `A`. -/
theorem HeightTwoConclusion.mono {F : Set V} (h : HeightTwoConclusion G z x₀ x₁ Y F) (hF : F ⊆ A) :
    HeightTwoConclusion G z x₀ x₁ Y A := by
  obtain ⟨hz, C, hC, h0, h1, hzC, hsub⟩ := h
  exact ⟨hz, C, hC, h0, h1, hzC, hsub.trans (Set.union_subset_union_right _ hF)⟩

/-! ### The setting of the proof -/

namespace HeightTwoCounterexample

/-- The theorem holds for `A` and every anticonnected proper subset of `Y` to which `x₂` is not
complete. -/
theorem conclusion (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y) {Y₀ : Set V} (hsub : Y₀ ⊂ Y)
    (hY₀ : AnticonnectedSet G Y₀) (h2 : ¬ VertexComplete G x₂ Y₀) :
    HeightTwoConclusion G z x₀ x₁ Y₀ A :=
  h.conclusion_of_ssubset Y₀ hsub (h.of_subset_hub hsub.le hY₀ h2)

/-- The setting stays the same when `x₀` and `x₁` are swapped. -/
theorem swap (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y) :
    HeightTwoCounterexample G z x₁ x₀ x₂ Y A y :=
  { h.toHeightTwoHypothesis.swap, h with
    not_conclusion := fun hc => h.not_conclusion hc.swap
    conclusion_of_ssubset := fun Y₀ hY₀ hH => (h.conclusion_of_ssubset Y₀ hY₀ hH.swap).swap
    eq_of_subset := fun F hF hH => h.eq_of_subset F hF hH.swap }

/-- If `z` is not `Y`-complete, then it is not `Y \ {y}`-complete, since it is adjacent to `y`. -/
theorem not_complete_sdiff_z (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y)
    (hz : ¬ VertexComplete G z Y) : ¬ VertexComplete G z (Y \ {y}) := fun hz0 =>
  hz (hz0.of_diff_singleton h.hub_adj)

/-- The vertex `x₂` is `Y \ {y}`-complete or `z` is `Y`-complete. This is the theorem for the
smaller hub `Y \ {y}`. -/
theorem complete_or_complete (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y) :
    VertexComplete G x₂ (Y \ {y}) ∨ VertexComplete G z Y :=
  or_iff_not_imp_left.mpr fun h2 => (h.conclusion (Set.sdiff_singleton_ssubset.mpr h.hub_mem)
    h.anticonnected_sdiff h2).complete_z.of_diff_singleton h.hub_adj

/-- If `x₂` is adjacent to `y`, then `z` is `Y`-complete, because `x₂` is not
`Y \ {y}`-complete. -/
theorem complete_z_of_adj (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y) (h2y : G.Adj x₂ y) :
    VertexComplete G z Y :=
  h.complete_or_complete.resolve_left fun h2 => h.not_adj_of_complete_sdiff h2 h2y

end HeightTwoCounterexample

end PaperLib.PerfectGraph
