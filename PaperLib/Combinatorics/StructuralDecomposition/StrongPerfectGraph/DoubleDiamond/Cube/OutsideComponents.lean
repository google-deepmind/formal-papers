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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Anticomponent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.AttachmentSides
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.MinorOrMajor
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.FourSets
import Mathlib.Tactic.TypeStar

/-!
# Components of the vertices outside a cube

Let `(A, B, C, D)` be a maximal cube in a graph `G` in `F₅`. Every vertex outside it is minor or
major, and not both. The rest of the proof works with the components of the set of minor vertices
and with the anticomponents of the set of major vertices. Passing to `Gᶜ` and the cube `(D, C, A,
B)` exchanges the two kinds.

By statement 14.2, vertices of `A ∪ C` and of `B ∪ D` that both see the same component are adjacent.
In the complement this says that every edge between `A ∪ D` and `B ∪ C` has an end that is complete
to a given anticomponent.

All balanced skew partitions of this part of the proof come from one cutset. It consists of an
anticomponent `Y₁` of the major vertices, the other major vertices and a set `S` of vertices of the
cube that is complete to `Y₁`.

## Main definitions

* `IsMinorComponent`: a component of the set of minor vertices
* `IsMajorAnticomponent`: an anticomponent of the set of major vertices
* `withMinors`: a set together with all components of minor vertices that it sees
* `CubeSetup`: a maximal cube in a graph in `F₅` without a balanced skew partition

## Main results

* `IsCube.isMinorComponent_compl_iff`, `IsCube.isMajorAnticomponent_compl_iff`: passing to the
  complement
* `IsMinorComponent.adj`, `IsMajorAnticomponent.complete_or_complete`: statement 14.2 for a
  component and for an anticomponent
* `balancedSkewPartition_of_anticomponent`: the cutset

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A B C D F₁ Y₁ N S L : Set V} {p q v x : V}

/-! ### Components and anticomponents -/

/-- The set `F₁` is a component of the set of minor vertices of `(A, B, C, D)`, and it is not
empty. -/
structure IsMinorComponent (G : SimpleGraph V) (A B C D F₁ : Set V) : Prop where
  /-- The set is a component. -/
  isComponent : IsComponent G {v | MinorForCube G A B C D v} F₁
  /-- The set is not empty. -/
  nonempty : F₁.Nonempty

/-- The set `Y₁` is an anticomponent of the set of major vertices of `(A, B, C, D)`, and it is not
empty. -/
structure IsMajorAnticomponent (G : SimpleGraph V) (A B C D Y₁ : Set V) : Prop where
  /-- The set is an anticomponent. -/
  isAnticomponent : IsAnticomponent G {v | MajorForCube G A B C D v} Y₁
  /-- The set is not empty. -/
  nonempty : Y₁.Nonempty

/-- The minor components of the complementary cube are the major anticomponents of the cube. -/
theorem IsCube.isMinorComponent_compl_iff (h : IsCube G A B C D) :
    IsMinorComponent Gᶜ D C A B Y₁ ↔ IsMajorAnticomponent G A B C D Y₁ := by
  have hset : {v | MinorForCube Gᶜ D C A B v} = {v | MajorForCube G A B C D v} :=
    Set.ext fun _ => h.minorForCube_compl_iff
  exact ⟨fun ⟨h, hne⟩ => ⟨hset ▸ h, hne⟩, fun ⟨h, hne⟩ => ⟨hset ▸ h, hne⟩⟩

/-- The major anticomponents of the complementary cube are the minor components of the cube. -/
theorem IsCube.isMajorAnticomponent_compl_iff (h : IsCube G A B C D) :
    IsMajorAnticomponent Gᶜ D C A B F₁ ↔ IsMinorComponent G A B C D F₁ := by
  rw [← h.compl.isMinorComponent_compl_iff, compl_compl]
  have hset : {v | MinorForCube G B A D C v} = {v | MinorForCube G A B C D v} :=
    Set.ext fun _ => h.minorForCube_swap_iff
  exact ⟨fun ⟨h, hne⟩ => ⟨hset ▸ h, hne⟩, fun ⟨h, hne⟩ => ⟨hset ▸ h, hne⟩⟩

/-- The cubes `(A, B, C, D)` and `(B, A, D, C)` have the same minor components. -/
theorem IsCube.isMinorComponent_swap_iff (h : IsCube G A B C D) :
    IsMinorComponent G B A D C F₁ ↔ IsMinorComponent G A B C D F₁ := by
  rw [← h.isMajorAnticomponent_compl_iff, ← h.compl.isMinorComponent_compl_iff, compl_compl]

/-- The cubes `(A, B, C, D)` and `(B, A, D, C)` have the same major anticomponents. -/
theorem IsCube.isMajorAnticomponent_swap_iff (h : IsCube G A B C D) :
    IsMajorAnticomponent G B A D C Y₁ ↔ IsMajorAnticomponent G A B C D Y₁ := by
  rw [← h.isMinorComponent_compl_iff, ← h.compl.isMajorAnticomponent_compl_iff, compl_compl]

/-- Every minor vertex lies in a component of the minor vertices. -/
theorem MinorForCube.exists_isMinorComponent_mem (hv : MinorForCube G A B C D v) :
    ∃ F₁, IsMinorComponent G A B C D F₁ ∧ v ∈ F₁ := by
  obtain ⟨F₁, hF₁, hvF₁⟩ := exists_isComponent_mem G {v | MinorForCube G A B C D v} hv
  exact ⟨F₁, ⟨hF₁, v, hvF₁⟩, hvF₁⟩

/-- Every major vertex lies in an anticomponent of the major vertices. -/
theorem MajorForCube.exists_isMajorAnticomponent_mem (hv : MajorForCube G A B C D v) :
    ∃ Y₁, IsMajorAnticomponent G A B C D Y₁ ∧ v ∈ Y₁ := by
  obtain ⟨Y₁, hY₁, hvY₁⟩ := exists_isComponent_mem Gᶜ {v | MajorForCube G A B C D v} hv
  exact ⟨Y₁, ⟨hY₁, v, hvY₁⟩, hvY₁⟩

namespace IsMinorComponent

/-- The vertices of a minor component are minor. -/
theorem minor (h : IsMinorComponent G A B C D F₁) (hx : x ∈ F₁) : MinorForCube G A B C D x :=
  h.isComponent.subset hx

/-- A minor component contains all minor neighbours of its vertices. -/
theorem mem_of_adj (h : IsMinorComponent G A B C D F₁) (hx : x ∈ F₁)
    (hv : MinorForCube G A B C D v) (hxv : G.Adj x v) : v ∈ F₁ :=
  h.isComponent.mem_of_adj hx hv hxv

/-- Let `(A, B, C, D)` be a maximal cube in a graph `G` in `F₅`. If `p ∈ A ∪ C` and `q ∈ B ∪ D` both
see the minor component `F₁`, then they are adjacent. This is statement 14.2 for `F₁`. -/
theorem adj (h : IsMinorComponent G A B C D F₁) (hG : InF5 G) (hcube : MaximalCube G A B C D)
    (hp : p ∈ A ∪ C) (hq : q ∈ B ∪ D) (hpF : ∃ x ∈ F₁, G.Adj p x) (hqF : ∃ x ∈ F₁, G.Adj q x) :
    G.Adj p q :=
  adj_of_adj_minor hG hcube h.isComponent.connectedSet (fun _ => h.minor) hp hq hpF hqF

end IsMinorComponent

namespace IsMajorAnticomponent

/-- The vertices of a major anticomponent are major. -/
theorem major (h : IsMajorAnticomponent G A B C D Y₁) (hx : x ∈ Y₁) : MajorForCube G A B C D x :=
  h.isAnticomponent.subset hx

/-- Let `(A, B, C, D)` be a maximal cube in a graph `G` in `F₅`. For every edge `pq` with
`p ∈ A ∪ D` and `q ∈ B ∪ C`, one of `p` and `q` is complete to the major anticomponent `Y₁`. This is
statement 14.2 in the complement. -/
theorem complete_or_complete (h : IsMajorAnticomponent G A B C D Y₁) (hG : InF5 G)
    (hcube : MaximalCube G A B C D) (hp : p ∈ A ∪ D) (hq : q ∈ B ∪ C) (hpq : G.Adj p q) :
    VertexComplete G p Y₁ ∨ VertexComplete G q Y₁ := by
  by_contra! hno
  have hsee : ∀ v ∈ A ∪ B ∪ C ∪ D, ¬ VertexComplete G v Y₁ → ∃ x ∈ Y₁, Gᶜ.Adj v x := by
    intro v hv hv'
    obtain ⟨x, hx, hvx⟩ := not_vertexComplete_iff.mp hv'
    exact ⟨x, hx, fun hvx' => (h.major hx).notMem (hvx' ▸ hv), hvx⟩
  refine ((hcube.toIsCube.isMinorComponent_compl_iff.mpr h).adj hG.compl hcube.compl hp.symm
    hq.symm (hsee p ?_ hno.1) (hsee q ?_ hno.2)).2 hpq
  · exact hp.elim (fun h => Or.inl (Or.inl (Or.inl h))) Or.inr
  · exact hq.elim (fun h => Or.inl (Or.inl (Or.inr h))) fun h => Or.inl (Or.inr h)

end IsMajorAnticomponent

/-! ### Adding the components that a set sees -/

/-- The set `N` together with all minor components that contain a neighbour of a vertex of `N`. -/
@[expose] def withMinors (G : SimpleGraph V) (A B C D N : Set V) : Set V :=
  N ∪ {v | ∃ F₁, IsMinorComponent G A B C D F₁ ∧ v ∈ F₁ ∧ ∃ n ∈ N, ∃ x ∈ F₁, G.Adj n x}

/-- A minor neighbour of a vertex of `withMinors G A B C D N` lies in this set. -/
theorem mem_withMinors_of_adj (hx : x ∈ withMinors G A B C D N)
    (hv : MinorForCube G A B C D v) (hxv : G.Adj x v) : v ∈ withMinors G A B C D N := by
  rcases hx with hx | ⟨F₁, hF₁, hxF₁, hN⟩
  · obtain ⟨F₁, hF₁, hvF₁⟩ := hv.exists_isMinorComponent_mem
    exact Or.inr ⟨F₁, hF₁, hvF₁, x, hx, v, hvF₁, hxv⟩
  · exact Or.inr ⟨F₁, hF₁, hF₁.mem_of_adj hxF₁ hv hxv, hN⟩

/-- A vertex of `withMinors G A B C D N` lies in `N` or is minor. -/
theorem mem_or_minor_of_mem_withMinors (hx : x ∈ withMinors G A B C D N) :
    x ∈ N ∨ MinorForCube G A B C D x :=
  hx.imp_right fun ⟨_, hF₁, hxF₁, _⟩ => hF₁.minor hxF₁

/-! ### The cutset -/

/-- Let `(A, B, C, D)` be a maximal cube in a graph `G` in `F₅`, let `Y₁` be an anticomponent of the
major vertices, and let `S` be a nonempty set that is complete to `Y₁`. Let `L` be a nonempty set of
vertices that are not major, disjoint from `S`, such that every minor neighbour of `L` lies in `L`
and every neighbour of `L` in the cube lies in `S ∪ L`. Suppose some vertex of the cube is not in `S
∪ L`. If some vertex of `S` has no neighbour in `L`, or if `(L, Y₁)` is balanced, then `G` admits a
balanced skew partition. -/
theorem balancedSkewPartition_of_anticomponent [Finite V] (hG : InF5 G)
    (hcube : MaximalCube G A B C D) (hY₁ : IsMajorAnticomponent G A B C D Y₁)
    (hS : S.Nonempty) (hSY₁ : G.IsCompleteBetween S Y₁) (hL : L.Nonempty)
    (hSL : Disjoint S L) (hLmajor : ∀ x ∈ L, ¬ MajorForCube G A B C D x)
    (hLminor : ∀ x ∈ L, ∀ v, MinorForCube G A B C D v → G.Adj x v → v ∈ L)
    (hLK : ∀ x ∈ L, ∀ v ∈ A ∪ B ∪ C ∪ D, G.Adj x v → v ∈ S ∪ L)
    (hout : ∃ v ∈ A ∪ B ∪ C ∪ D, v ∉ S ∪ L)
    (h : (∃ v ∈ S, VertexAnticomplete G v L) ∨ IsBalanced G L Y₁) :
    AdmitsBalancedSkewPartition G := by
  -- the cutset consists of `Y₁`, the other major vertices and `S`
  refine balancedSkewPartition_of_cutset hG.isBerge
    (X := S ∪ {v | MajorForCube G A B C D v ∧ v ∉ Y₁}) (hS.mono Set.subset_union_left) hY₁.nonempty
    hL (Set.disjoint_union_left.mpr ⟨hSL, Set.disjoint_left.mpr fun x hx hxL => hLmajor x hxL hx.1⟩)
    (Set.disjoint_left.mpr fun x hx hxL => hLmajor x hxL (hY₁.major hx)) ?_ ?_ ?_
    (h.imp (fun ⟨v, hv, h⟩ => ⟨v, Or.inl (Or.inl hv), h⟩) Or.inr)
  · obtain ⟨v, hvK, hv⟩ := hout
    refine ⟨v, ?_⟩
    rintro (((hvS | hvY) | hvY) | hvL)
    exacts [hv (Or.inl hvS), hvY.1.notMem hvK, (hY₁.major hvY).notMem hvK, hv (Or.inr hvL)]
  · rintro x (hx | hx) y hy
    exacts [hSY₁ hx hy, hY₁.isAnticomponent.vertexComplete_of_notMem hx.1 hx.2 y hy]
  · intro x hx v hxv
    by_cases hvK : v ∈ A ∪ B ∪ C ∪ D
    · exact (hLK x hx v hvK hxv).imp (fun h => Or.inl (Or.inl h)) id
    rcases minor_or_major hG hcube hvK with hv | hv
    · exact Or.inr (hLminor x hx v hv hxv)
    · by_cases hvY₁ : v ∈ Y₁
      exacts [Or.inl (Or.inr hvY₁), Or.inl (Or.inl (Or.inr ⟨hv, hvY₁⟩))]

/-! ### Examples -/

section Examples

/-- In the graph with two vertices and no edge, the vertex `1` is the only vertex off the quadruple
`({0}, ∅, ∅, ∅)`. It has no neighbour, so it is minor and forms a minor component. -/
example : IsMinorComponent (⊥ : SimpleGraph (Fin 2)) {0} ∅ ∅ ∅ {1} := by
  have h : {v | MinorForCube (⊥ : SimpleGraph (Fin 2)) {0} ∅ ∅ ∅ v} = {1} := by
    ext v
    fin_cases v <;> simp [minorForCube_def, SimpleGraph.IsCompleteBetween]
  exact ⟨by rw [h]; exact (connectedSet_singleton _ _).isComponent_self, 1, rfl⟩

/-- In the graph with two vertices and one edge, the vertex `1` is the only vertex off the quadruple
`({0}, ∅, ∅, ∅)`. It is adjacent to `0`, so it is major and forms a major anticomponent. -/
example : IsMajorAnticomponent (⊤ : SimpleGraph (Fin 2)) {0} ∅ ∅ ∅ {1} := by
  have h : {v | MajorForCube (⊤ : SimpleGraph (Fin 2)) {0} ∅ ∅ ∅ v} = {1} := by
    ext v
    fin_cases v <;> simp [majorForCube_def, SimpleGraph.IsAntiCompleteBetween]
  exact ⟨by rw [h]; exact (connectedSet_singleton _ _).isComponent_self, 1, rfl⟩

end Examples

/-! ### Graphs without a balanced skew partition -/

/-- The setting of the proof that a graph in `F₅` with a double diamond has a decomposition. The
graph `G` lies in `F₅` and admits no balanced skew partition, and `(A, B, C, D)` is a maximal cube
in `G`. -/
structure CubeSetup (G : SimpleGraph V) (A B C D : Set V) : Prop
    extends MaximalCube G A B C D, InF5 G where
  /-- The graph admits no balanced skew partition. -/
  not_admitsBalancedSkewPartition : ¬ AdmitsBalancedSkewPartition G

/-- The setting is symmetric under the exchange of `(A, B, C, D)` with `(B, A, D, C)`. -/
theorem CubeSetup.swap (h : CubeSetup G A B C D) : CubeSetup G B A D C :=
  { h.toMaximalCube.swap, h.toInF5 with
    not_admitsBalancedSkewPartition := h.not_admitsBalancedSkewPartition }

/-- The setting passes to the complement with the cube `(D, C, A, B)`. -/
theorem CubeSetup.compl (h : CubeSetup G A B C D) : CubeSetup Gᶜ D C A B :=
  { h.toMaximalCube.compl, h.toInF5.compl with
    not_admitsBalancedSkewPartition := fun h' =>
      h.not_admitsBalancedSkewPartition (admitsBalancedSkewPartition_compl.mp h') }

end PaperLib.PerfectGraph
