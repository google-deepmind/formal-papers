/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Positions
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.CompleteRange
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.CoveringSubpath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.SingleVertex.IncompleteVertex
import Mathlib.Tactic.TypeStar

/-!
# A smallest set without a covering subpath is a path

Let `(X, Y, P)` be an optimal pseudowheel in the class `F₇`, and suppose that some attaching set has
no covering subpath. Let `F` be a smallest one. Mostly the reason for this is that two vertices `f`
and `g` of `F` have certain neighbours on `P`. Then every connected subset of `F` with `f` and `g`
has no covering subpath either. Since `F` is smallest, it is the vertex set of a path from `f` to
`g`. This file collects the hypotheses on this path in one structure.

A single vertex has a covering subpath, so `f ≠ g`. Removing `f` or `g` leaves a connected set, and
this set has a covering subpath. So if `f` has a neighbour before a `Y`-complete vertex of `P`, then
no vertex of `F` except `g` has a neighbour after that vertex.

Let the `Y`-complete vertices of `P` other than the first vertex be between the positions `i` and
`j`. If all neighbours of `f` are up to position `i`, all neighbours of `g` are from position `j`
on, and the other vertices of `F` have no neighbours on `P`, then the path from `f` to `g` closes a
hole that contains all `Y`-complete edges of `P`. This is impossible.

## Main definitions

* `IsUncoveredPath`: a path whose vertex set is a smallest set without a covering subpath

## Main results

* `IsMinimalUncoveredSet.exists_isUncoveredPath`: the path from `f` to `g` exists
* `IsUncoveredPath.hasCoveringSubpath_ne_first`, `IsUncoveredPath.hasCoveringSubpath_ne_last`: the
  vertices other than one end have a covering subpath
* `IsUncoveredPath.le_of_adj_of_lt`, `IsUncoveredPath.le_of_adj_of_gt`: neighbours of all vertices
  except one end
* `IsUncoveredPath.false_of_adj`: the hole through the path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 18.6)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {X Y F : Set V} {P R : List V} {p₁ pₙ f g : V} {i j : ℕ}

/-- The graph `G` is in `F₇` and `(X, Y, P)` is an optimal pseudowheel whose range of complete
positions is from `i` to `j`. The list `R` is a path from `f` to `g`, and its vertex set is a
smallest attaching set without a covering subpath. The structure collects the hypotheses of the
proof that there is no such path. -/
structure IsUncoveredPath (G : SimpleGraph V) (X Y : Set V) (P : List V) (p₁ pₙ : V) (i j : ℕ)
    (R : List V) (f g : V) : Prop
    extends OptimalPseudowheel G X Y P p₁ pₙ, IsCompleteRange G Y P i j,
      IsMinimalUncoveredSet G X Y P {u | u ∈ R} where
  /-- The graph is in `F₇`. -/
  inF7 : InF7 G
  /-- The list `R` is a path from `f` to `g`. -/
  isPathFrom_inside : IsPathFrom G R f g

/-- Let `(X, Y, P)` be an optimal pseudowheel in a graph of the class `F₇`. Let `F` be a smallest
attaching set without a covering subpath and let `f, g ∈ F`. If no set that contains `f` and `g` has
a covering subpath, then there is a path from `f` to `g` in `F` whose vertex set is a smallest
attaching set without a covering subpath. -/
theorem IsMinimalUncoveredSet.exists_isUncoveredPath [Finite V]
    (hF : IsMinimalUncoveredSet G X Y P F) (h : OptimalPseudowheel G X Y P p₁ pₙ)
    (hr : IsCompleteRange G Y P i j) (hG : InF7 G) (hf : f ∈ F) (hg : g ∈ F)
    (hunc : ∀ F' : Set V, f ∈ F' → g ∈ F' → ¬ HasCoveringSubpath G X Y P F') :
    ∃ R : List V, (∀ u ∈ R, u ∈ F) ∧ IsUncoveredPath G X Y P p₁ pₙ i j R f g := by
  obtain ⟨R, hR, hRF⟩ := hF.connectedSet.exists_isPathFrom hf hg
  exact ⟨R, hRF, { h, hr with
    inF7 := hG
    isPathFrom_inside := hR
    notMem_sets := fun u hu => hF.notMem_sets u (hRF u hu)
    notMem_path := fun u hu => hF.notMem_path u (hRF u hu)
    connectedSet := hR.isPathList.connectedSet_setOf_mem
    not_vertexComplete := fun u hu => hF.not_vertexComplete u (hRF u hu)
    not_hasCoveringSubpath := hunc _ hR.ends_mem.1 hR.ends_mem.2
    hasCoveringSubpath_of_lt := fun F' hF' hlt => hF.hasCoveringSubpath_of_lt F' hF'
      (hlt.trans_le (Set.ncard_le_ncard hRF (Set.toFinite _))) }⟩

namespace IsUncoveredPath

/-- The first vertex `f` is on `R`. -/
theorem first_mem_inside (h : IsUncoveredPath G X Y P p₁ pₙ i j R f g) : f ∈ R :=
  h.isPathFrom_inside.ends_mem.1

/-- The last vertex `g` is on `R`. -/
theorem last_mem_inside (h : IsUncoveredPath G X Y P p₁ pₙ i j R f g) : g ∈ R :=
  h.isPathFrom_inside.ends_mem.2

/-- The reverse of `R` is a path from `g` to `f` with the same vertex set. -/
theorem reverse (h : IsUncoveredPath G X Y P p₁ pₙ i j R f g) :
    IsUncoveredPath G X Y P p₁ pₙ i j R.reverse g f := by
  have heq : {u | u ∈ R.reverse} = {u | u ∈ R} := Set.ext fun _ => List.mem_reverse
  exact { h.toOptimalPseudowheel, h.toIsCompleteRange, heq ▸ h.toIsMinimalUncoveredSet with
    inF7 := h.inF7
    isPathFrom_inside := h.isPathFrom_inside.reverse }

/-- The two ends of `R` are different, since a single vertex has a covering subpath. -/
theorem ne [Finite V] (h : IsUncoveredPath G X Y P p₁ pₙ i j R f g) : f ≠ g := by
  rintro rfl
  obtain rfl := h.isPathFrom_inside.eq_singleton_of_self
  have hf := h.first_mem_inside
  refine h.not_hasCoveringSubpath ?_
  simpa only [List.mem_singleton, Set.ofPred_eq_eq_singleton] using
    h.toOptimalPseudowheel.hasCoveringSubpath_singleton h.inF7 (h.notMem_sets f hf).1
      (h.notMem_sets f hf).2 (h.notMem_path f hf) (h.not_vertexComplete f hf)

/-- The path `R` has at least two vertices. -/
theorem two_le_length [Finite V] (h : IsUncoveredPath G X Y P p₁ pₙ i j R f g) :
    2 ≤ R.length :=
  h.isPathFrom_inside.two_le_length_of_ends_ne h.ne

/-- The set of the vertices of `R` other than the end `g` has a covering subpath. -/
theorem hasCoveringSubpath_ne_last [Finite V] (h : IsUncoveredPath G X Y P p₁ pₙ i j R f g) :
    HasCoveringSubpath G X Y P {u | u ∈ R ∧ u ≠ g} := by
  have hR := h.isPathFrom_inside
  have heq : {u | u ∈ R ∧ u ≠ g} = {u | u ∈ R.dropLast} :=
    Set.ext fun _ => hR.mem_dropLast_iff.symm
  exact h.hasCoveringSubpath_of_lt _ ⟨fun u hu => h.notMem_sets u hu.1,
    fun u hu => h.notMem_path u hu.1, heq ▸ IsPathList.connectedSet_setOf_mem
      (hR.isPathList.dropLast h.two_le_length),
    fun u hu => h.not_vertexComplete u hu.1⟩ (Set.ncard_lt_ncard
      ((Set.ssubset_iff_of_subset fun _ => And.left).mpr
        ⟨g, h.last_mem_inside, fun hg => hg.2 rfl⟩) (Set.toFinite _))

/-- The set of the vertices of `R` other than the end `f` has a covering subpath. -/
theorem hasCoveringSubpath_ne_first [Finite V] (h : IsUncoveredPath G X Y P p₁ pₙ i j R f g) :
    HasCoveringSubpath G X Y P {u | u ∈ R ∧ u ≠ f} := by
  simpa only [List.mem_reverse] using h.reverse.hasCoveringSubpath_ne_last

/-- Suppose `f` has a neighbour before a `Y`-complete vertex of `P`. Then no vertex of `R` except
`g` has a neighbour after that vertex. -/
theorem le_of_adj_of_lt [Finite V] (h : IsUncoveredPath G X Y P p₁ pₙ i j R f g) {c s : ℕ}
    (hc : c ∈ positions P (G.Adj f)) (hs : s ∈ positions P (VertexComplete G · Y)) (hcs : c < s) :
    ∀ u ∈ R, u ≠ g → ∀ t ∈ positions P (G.Adj u), t ≤ s :=
  fun _ hu hne _ ht => h.hasCoveringSubpath_ne_last.le_of_lt hs hcs
    ⟨h.first_mem_inside, h.ne⟩ hc ⟨hu, hne⟩ ht

/-- Suppose `g` has a neighbour after a `Y`-complete vertex of `P`. Then no vertex of `R` except `f`
has a neighbour before that vertex. -/
theorem le_of_adj_of_gt [Finite V] (h : IsUncoveredPath G X Y P p₁ pₙ i j R f g) {k s : ℕ}
    (hk : k ∈ positions P (G.Adj g)) (hs : s ∈ positions P (VertexComplete G · Y)) (hsk : s < k) :
    ∀ u ∈ R, u ≠ f → ∀ t ∈ positions P (G.Adj u), s ≤ t := by
  intro u hu hne t ht
  by_contra hlt
  exact hsk.not_ge (h.hasCoveringSubpath_ne_first.le_of_lt hs (not_le.mp hlt) ⟨hu, hne⟩ ht
    ⟨h.last_mem_inside, h.ne.symm⟩ hk)

/-- It is impossible that `f` and `g` have neighbours on `P`, all neighbours of vertices except `g`
are up to position `i`, and all neighbours of vertices except `f` are from position `j` on. -/
theorem false_of_adj [Finite V] (h : IsUncoveredPath G X Y P p₁ pₙ i j R f g)
    (hleft : ∀ u ∈ R, u ≠ g → ∀ t ∈ positions P (G.Adj u), t ≤ i)
    (hright : ∀ u ∈ R, u ≠ f → ∀ t ∈ positions P (G.Adj u), j ≤ t)
    (hf : ∃ x ∈ P, G.Adj f x) (hg : ∃ x ∈ P, G.Adj g x) : False := by
  have hij := h.add_three_le
  obtain ⟨b, hb⟩ := exists_isGreatest_positions hf
  obtain ⟨a, ha⟩ := exists_isLeast_positions hg
  refine h.false_of_path_around h.inF7 h.toIsCompleteRange (hleft f h.first_mem_inside h.ne b hb.1)
    (hright g h.last_mem_inside h.ne.symm a ha.1) (lt_length_of_mem_positions ha.1)
    h.isPathFrom_inside h.notMem_path h.not_vertexComplete fun u hu t ht hbt hta => ?_
  by_cases huf : u = f
  · rw [huf, getElem_iff_eq_of_isGreatest hb ht hbt]
    simp only [true_and, h.ne, false_and, or_false]
  by_cases hug : u = g
  · rw [hug, getElem_iff_eq_of_isLeast ha ht hta]
    simp only [true_and, h.ne.symm, false_and, false_or]
  refine iff_of_false (fun hadj => ?_) fun he => he.elim (huf ·.1) (hug ·.1)
  have := hleft u hu hug t ⟨ht, hadj⟩
  have := hright u hu huf t ⟨ht, hadj⟩
  omega

end IsUncoveredPath

end PaperLib.PerfectGraph
