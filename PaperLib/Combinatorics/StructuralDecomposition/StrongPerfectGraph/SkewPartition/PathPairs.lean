/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Anticomponent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.LeapPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddPathLeap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.MixedParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.NotLoose
import Mathlib.Tactic.TypeStar

/-!
# Path pairs and antipath pairs

Let `(A, B)` be a skew partition of a Berge graph that is neither loose nor balanced. This file
shows that every component of `A` and every anticomponent of `B` form a path pair, or that they all
form an antipath pair. By taking complements we may start from a path pair `(A₁, B₁)`. An odd path
can be moved into any other component of `A`. If one of the odd paths has length at least five, then
the Roussel-Rubio lemma gives a leap for it in every other anticomponent, so all pairs are path
pairs. Otherwise all of them have length three. A path `u-x-y-v` is also the antipath `x-v-u-y`, so
all pairs with `B₁` are antipath pairs, and the antipaths can be moved into any other anticomponent.

## Main results

* `loose_or_balanced_or_pairs`: the three outcomes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 4.4)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {A B A₁ B₁ A' B' : Set V}

/-- The path pairs of the complement are the antipath pairs. -/
private theorem isPathPair_compl : IsPathPair Gᶜ B A B₁ A₁ ↔ IsAntipathPair G A B A₁ B₁ := by
  constructor
  · rintro ⟨hBA, hB₁, hA₁, p, u, v, hu, hv, huv, hp, hint, hodd⟩
    have hne : u ≠ v := by rintro rfl; exact hp.not_odd_pathLength_of_ends_eq hodd
    exact ⟨isSkewPartition_compl.mp hBA, isAnticomponent_compl.mp hA₁, hB₁, p, u, v, hu, hv,
      by_contra fun h => huv ⟨hne, h⟩, hp, hint, hodd⟩
  · rintro ⟨hAB, hA₁, hB₁, p, u, v, hu, hv, huv, hp, hint, hodd⟩
    exact ⟨isSkewPartition_compl.mpr hAB, hB₁, isAnticomponent_compl.mpr hA₁, p, u, v, hu, hv,
      fun h => h.2 huv, hp, hint, hodd⟩

/-- If the skew partition is not loose, a path pair stays one when its component is replaced by
another component of `A`. -/
private theorem IsPathPair.of_isComponent (hG : IsBerge G) (hnl : ¬ IsLooseSkewPartition G A B)
    (h : IsPathPair G A B A₁ B₁) (hA' : IsComponent G A A') : IsPathPair G A B A' B₁ := by
  obtain ⟨hAB, hA₁, hB₁, p, u, v, hu, hv, huv, hp, hint, hodd⟩ := h
  obtain ⟨q, hq, hq', hodd'⟩ := exists_odd_path_in_component hG hAB hnl (hB₁.subset hu)
    (hB₁.subset hv) huv hp (fun x hx => hA₁.subset (hint x hx)) hodd hA'
  exact ⟨hAB, hA', hB₁, q, u, v, hu, hv, huv, hq, hq', hodd'⟩

/-- If the skew partition is not loose, an antipath pair stays one when its anticomponent is
replaced by another anticomponent of `B`. -/
private theorem IsAntipathPair.of_isAnticomponent (hG : IsBerge G)
    (hnl : ¬ IsLooseSkewPartition G A B) (h : IsAntipathPair G A B A₁ B₁)
    (hB' : IsAnticomponent G B B') : IsAntipathPair G A B A₁ B' :=
  isPathPair_compl.mp ((isPathPair_compl.mpr h).of_isComponent hG.compl
    (mt IsLooseSkewPartition.of_compl hnl) hB')

/-- An odd path of length at least five with ends in the anticomponent `B₁` and interior in the
component `A₁` makes `A₁` a path pair with every anticomponent `B'` of `B`. The two ends are
`B'`-complete and no interior vertex is, so `B'` contains a leap for the path. -/
private theorem isPathPair_of_long_path [Finite V] (hG : IsBerge G) (hAB : IsSkewPartition G A B)
    (hnl : ¬ IsLooseSkewPartition G A B) (hA₁ : IsComponent G A A₁) (hB₁ : IsAnticomponent G B B₁)
    {p : List V} {u v : V} (hu : u ∈ B₁) (hv : v ∈ B₁) (hp : IsPathFrom G p u v)
    (hint : ∀ x ∈ interior p, x ∈ A₁) (hodd : Odd (pathLength p)) (h5 : 5 ≤ pathLength p)
    (hB' : IsAnticomponent G B B') : IsPathPair G A B A₁ B' := by
  rcases eq_or_ne B₁ B' with rfl | hne
  · exact ⟨hAB, hA₁, hB', p, u, v, hu, hv, hp.not_adj_of_two_le_pathLength (by omega), hp, hint,
      hodd⟩
  have hcomp : ∀ x ∈ B₁, VertexComplete G x B' := fun x hx => hB'.vertexComplete_of_notMem
    (hB₁.subset hx) (Set.disjoint_left.mp (hB₁.disjoint hB' hne) hx)
  obtain ⟨a, ha, b, hb, hleap⟩ := exists_leap_of_long_odd_path hG hp hodd h5 hB'.connectedSet
    (fun x hx => hAB.not_vertexComplete_of_not_loose hnl (hA₁.subset (hint x hx)) hB') (hcomp u hu)
    (hcomp v hv)
  refine ⟨hAB, hA₁, hB', _, a, b, ha, hb, hleap.not_adj,
    hleap.isPathFrom, fun x hx => ?_, by rwa [hleap.pathLength_eq]⟩
  rw [interior_cons_append_singleton] at hx
  exact hint x hx

/-- Let `(A, B)` be a skew partition of a Berge graph that is not loose. If there is a path pair,
then all pairs are path pairs, or all pairs are antipath pairs. -/
private theorem pairs_of_isPathPair [Finite V] (hG : IsBerge G) (hnl : ¬ IsLooseSkewPartition G A B)
    (h : IsPathPair G A B A₁ B₁) :
    (∀ A' B', IsComponent G A A' → IsAnticomponent G B B' → IsPathPair G A B A' B') ∨
      ∀ A' B', IsComponent G A A' → IsAnticomponent G B B' → IsAntipathPair G A B A' B' := by
  obtain ⟨hAB, -, hB₁, -⟩ := id h
  by_cases hlong : ∃ (C : Set V) (p : List V) (u v : V), IsComponent G A C ∧ u ∈ B₁ ∧ v ∈ B₁ ∧
      IsPathFrom G p u v ∧ (∀ x ∈ interior p, x ∈ C) ∧ Odd (pathLength p) ∧ 5 ≤ pathLength p
  · obtain ⟨C, p, u, v, hC, hu, hv, hp, hint, hodd, h5⟩ := hlong
    exact Or.inl fun A' B' hA' hB' => (isPathPair_of_long_path hG hAB hnl hC hB₁ hu hv hp hint hodd
      h5 hB').of_isComponent hG hnl hA'
  · refine Or.inr fun A' B' hA' hB' => IsAntipathPair.of_isAnticomponent hG hnl (B₁ := B₁) ?_ hB'
    obtain ⟨-, -, -, p, u, v, hu, hv, huv, hp, hint, hodd⟩ := h.of_isComponent hG hnl hA'
    obtain ⟨x, y, rfl⟩ := hp.exists_eq_four_of_odd_pathLength hodd
      (not_le.mp fun h5 => hlong ⟨A', p, u, v, hA', hu, hv, hp, hint, hodd, h5⟩) huv
    exact ⟨hAB, hA', hB₁, [x, v, u, y], x, y, hint x (by simp [interior]),
      hint y (by simp [interior]), (isPathList_four_iff.mp hp.isPathList).2.1,
      ⟨hp.isPathList.compl_four, rfl, rfl⟩, by simp [interior, hu, hv], ⟨1, rfl⟩⟩

/-- If an odd path with interior in `A` joins two nonadjacent vertices of `B`, then some component
of `A` and some anticomponent of `B` form a path pair. -/
private theorem exists_isPathPair (hAB : IsSkewPartition G A B) {p : List V} {u v : V} (hu : u ∈ B)
    (hv : v ∈ B) (huv : ¬ G.Adj u v) (hp : IsPathFrom G p u v) (hint : ∀ x ∈ interior p, x ∈ A)
    (hodd : Odd (pathLength p)) : ∃ A₁ B₁, IsPathPair G A B A₁ B₁ := by
  have hne : u ≠ v := by rintro rfl; exact hp.not_odd_pathLength_of_ends_eq hodd
  obtain ⟨A₁, hA₁, hpA₁⟩ := hp.isPathList.connectedSet_interior.exists_isComponent_superset hint
  obtain ⟨B₁, hB₁, huB₁⟩ := exists_isComponent_mem Gᶜ B hu
  exact ⟨A₁, B₁, hAB, hA₁, hB₁, p, u, v, huB₁, hB₁.mem_of_adj huB₁ hv ⟨hne, huv⟩, huv, hp, hpA₁,
    hodd⟩

/-- Let `G` be Berge with a skew partition `(A, B)`. Then `(A, B)` is loose or balanced, or every
component of `A` and every anticomponent of `B` form a path pair, or every component of `A` and
every anticomponent of `B` form an antipath pair. This is statement 4.4 of Chudnovsky, Robertson,
Seymour and Thomas (2006). -/
theorem loose_or_balanced_or_pairs [Finite V] (G : SimpleGraph V) (hG : IsBerge G) (A B : Set V)
    (hAB : IsSkewPartition G A B) :
    (IsLooseSkewPartition G A B ∨ IsBalancedSkewPartition G A B) ∨
    (∀ A' B' : Set V, IsComponent G A A' → IsAnticomponent G B B' →
      IsPathPair G A B A' B') ∨
    (∀ A' B' : Set V, IsComponent G A A' → IsAnticomponent G B B' →
      IsAntipathPair G A B A' B') := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  obtain ⟨hnl, hbal⟩ := not_or.mp h
  by_cases hodd : ∃ A₁ B₁, IsPathPair G A B A₁ B₁
  · obtain ⟨A₁, B₁, h⟩ := hodd
    exact pairs_of_isPathPair hG hnl h
  · -- otherwise some odd antipath breaks the balance, and we argue in the complement
    have hABc := isSkewPartition_compl.mpr hAB
    obtain ⟨u, v, q, hu, hv, huv, hq, hint, hodd'⟩ : ∃ (u v : V) (q : List V), u ∈ A ∧ v ∈ A ∧
        G.Adj u v ∧ IsAntipathFrom G q u v ∧ (∀ x ∈ interior q, x ∈ B) ∧ Odd (pathLength q) := by
      by_contra! hq
      exact hbal ⟨hAB, fun u v p hu hv huv hp hint hodd' =>
        hodd (exists_isPathPair hAB hu hv huv hp hint hodd'), fun u v q hu hv huv hq' hint =>
        Nat.not_odd_iff_even.mpr (hq u v q hu hv huv hq' hint)⟩
    obtain ⟨B₁, A₁, h⟩ := exists_isPathPair hABc hu hv (fun h => h.2 huv) hq hint hodd'
    refine (pairs_of_isPathPair hG.compl (mt IsLooseSkewPartition.of_compl hnl) h).symm.imp
      (fun h A' B' hA' hB' => ?_) fun h A' B' hA' hB' => ?_
    · simpa only [compl_compl] using
        isPathPair_compl.mpr (h B' A' hB' (isAnticomponent_compl.mpr hA'))
    · exact isPathPair_compl.mp (h B' A' hB' (isAnticomponent_compl.mpr hA'))

end PaperLib.PerfectGraph
