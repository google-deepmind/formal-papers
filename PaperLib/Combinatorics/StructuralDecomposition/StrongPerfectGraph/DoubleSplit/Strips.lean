/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import Mathlib.Tactic.TypeStar

/-!
# Rungs of strips and reversed strips

A strip is a triple `(A, C, B)` of sets, and each of its rungs is a path from `A` to `B` with
interior in `C`. This file records where the vertices of a rung lie. A strip has at least two
vertices, and a strip with exactly two has the form `({a}, ∅, {b})`. The reverse of the strip is the
triple `(B, C, A)`. Its rungs are the rungs of the strip read backwards. Reversing a strip or an
antistrip exchanges parallel and co-parallel. Every path with at least two vertices gives a strip,
the path strip, whose end sets are the two ends and whose middle set is the interior.

## Main definitions

* `pathStrip`: the strip of a path

## Main results

* `IsSRung.exists_ends`, `IsSRung.ends_mem`: the ends of a rung
* `IsSRung.mem_vertices`: a rung lies in the vertex set of the strip
* `IsStrip.exists_eq_of_ncard_eq_two`: the shape of a strip with two vertices
* `IsStrip.reverse`: the reverse of a strip is a strip
* `parallel_reverse_left`, `coParallel_reverse_left`: reversing the strip exchanges parallel and
  co-parallel
* `IsPathFrom.isStrip_pathStrip`: the path strip is a strip

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V ι κ : Type*} {G : SimpleGraph V} {S T : StripTriple V} {p : List V} {a b v : V}

/-! ### The vertices of a triple -/

namespace StripTriple

/-- The first end set lies in the vertex set. -/
theorem left_subset (S : StripTriple V) : S.left ⊆ S.vertices := fun _ h => Or.inl (Or.inl h)

/-- The last end set lies in the vertex set. -/
theorem right_subset (S : StripTriple V) : S.right ⊆ S.vertices := fun _ h => Or.inl (Or.inr h)

/-- The middle set lies in the vertex set. -/
theorem middle_subset (S : StripTriple V) : S.middle ⊆ S.vertices := fun _ h => Or.inr h

/-- Reversing a triple twice gives the triple back. -/
@[simp] theorem reverse_reverse (S : StripTriple V) : S.reverse.reverse = S := rfl

/-- Reversing a triple does not change its vertex set. -/
@[simp] theorem vertices_reverse (S : StripTriple V) : S.reverse.vertices = S.vertices :=
  congrArg (· ∪ S.middle) (Set.union_comm S.right S.left)

end StripTriple

/-- Every strip lies in the vertex set of the striation. -/
theorem strip_subset_striationVertices (S : ι → StripTriple V) (T : κ → StripTriple V) (i : ι) :
    (S i).vertices ⊆ striationVertices S T :=
  (Set.subset_iUnion (fun i => (S i).vertices) i).trans Set.subset_union_left

/-- Every antistrip lies in the vertex set of the striation. -/
theorem antistrip_subset_striationVertices (S : ι → StripTriple V) (T : κ → StripTriple V)
    (j : κ) : (T j).vertices ⊆ striationVertices S T :=
  (Set.subset_iUnion (fun j => (T j).vertices) j).trans Set.subset_union_right

/-! ### Rungs -/

/-- A rung of the triple `(A, C, B)` runs from a vertex of `A` to a vertex of `B`. -/
theorem IsSRung.exists_ends (hp : IsSRung G S p) :
    ∃ a b : V, IsPathFrom G p a b ∧ a ∈ S.left ∧ b ∈ S.right :=
  have ⟨a, b, hp⟩ := hp
  ⟨a, b, hp.isPathFrom, hp.left_mem, hp.right_mem⟩

/-- If a rung of the triple `(A, C, B)` runs from `a` to `b`, then `a ∈ A` and `b ∈ B`. -/
theorem IsSRung.ends_mem (hp : IsSRung G S p) (hab : IsPathFrom G p a b) :
    a ∈ S.left ∧ b ∈ S.right := by
  obtain ⟨a', b', hpath, ha, hb⟩ := hp.exists_ends
  obtain ⟨rfl, rfl⟩ := hpath.ends_unique hab
  exact ⟨ha, hb⟩

/-- The two ends of a rung of a strip are distinct. -/
theorem IsStrip.ends_ne_of_isSRung (hS : IsStrip G S) (hp : IsSRung G S p)
    (hab : IsPathFrom G p a b) : a ≠ b :=
  have ⟨ha, hb⟩ := hp.ends_mem hab
  hS.disjoint_left_right.ne_of_mem ha hb

/-- Let a rung of the triple `(A, C, B)` run from `a` to `b`. Its only vertex in `A` is `a`, and its
only vertex in `B` is `b`. -/
theorem IsSRung.eq_ends (hp : IsSRung G S p) (hab : IsPathFrom G p a b) :
    (∀ v ∈ p, v ∈ S.left → v = a) ∧ ∀ v ∈ p, v ∈ S.right → v = b := by
  obtain ⟨a', b', hp⟩ := hp
  obtain ⟨rfl, rfl⟩ := hp.isPathFrom.ends_unique hab
  exact ⟨hp.eq_left, hp.eq_right⟩

/-- The interior of a rung of the triple `(A, C, B)` lies in `C`. -/
theorem IsSRung.mem_middle_of_mem_interior (hp : IsSRung G S p) : ∀ v ∈ interior p, v ∈ S.middle :=
  have ⟨_, _, hp⟩ := hp
  hp.interior_mem

/-- Every vertex of a rung lies in the vertex set of the triple. -/
theorem IsSRung.mem_vertices (h : IsSRung G S p) (hv : v ∈ p) : v ∈ S.vertices := by
  obtain ⟨a, b, hp⟩ := h
  rcases hp.isPathFrom.mem_ends_or_mem_of_interior_subset hp.interior_mem hv with rfl | rfl | h
  exacts [S.left_subset hp.left_mem, S.right_subset hp.right_mem, S.middle_subset h]

/-- Every vertex of a rung of a strip lies in the vertex set of the striation. -/
theorem IsSRung.mem_striationVertices_left {S : ι → StripTriple V} {T : κ → StripTriple V} {i : ι}
    (h : IsSRung G (S i) p) (hv : v ∈ p) : v ∈ striationVertices S T :=
  strip_subset_striationVertices S T i (h.mem_vertices hv)

/-- Every vertex of an antirung of an antistrip lies in the vertex set of the striation. -/
theorem IsSRung.mem_striationVertices_right {S : ι → StripTriple V} {T : κ → StripTriple V} {j : κ}
    (h : IsSRung G (T j) p) (hv : v ∈ p) : v ∈ striationVertices S T :=
  antistrip_subset_striationVertices S T j (h.mem_vertices hv)

/-- Let the three sets of `S` lie in the three sets of `S'`, and suppose no vertex of `S` outside
its end sets lies in the matching end set of `S'`. Then every rung of `S` is a rung of `S'`. -/
theorem IsSRung.of_subset {S' : StripTriple V} (hp : IsSRung G S p) (hA : S.left ⊆ S'.left)
    (hC : S.middle ⊆ S'.middle) (hB : S.right ⊆ S'.right)
    (hA' : ∀ v ∈ S.vertices, v ∈ S'.left → v ∈ S.left)
    (hB' : ∀ v ∈ S.vertices, v ∈ S'.right → v ∈ S.right) : IsSRung G S' p :=
  have ⟨a, b, h⟩ := hp
  ⟨a, b, h.isPathFrom, hA h.left_mem, hB h.right_mem,
    fun v hv hvA => h.eq_left v hv (hA' v (hp.mem_vertices hv) hvA),
    fun v hv hvB => h.eq_right v hv (hB' v (hp.mem_vertices hv) hvB),
    fun v hv => hC (h.interior_mem v hv)⟩

/-- The vertex set of a rung is connected. -/
theorem IsSRung.connectedSet (h : IsSRung G S p) : ConnectedSet G {v | v ∈ p} :=
  have ⟨_, _, hp⟩ := h
  hp.isPathFrom.isPathList.connectedSet_setOf_mem

/-- A rung of a strip with a vertex in the middle set does not have length one. -/
theorem IsStrip.pathLength_ne_one_of_mem_middle (hS : IsStrip G S) (hp : IsSRung G S p)
    (hvp : v ∈ p) (hv : v ∈ S.middle) : pathLength p ≠ 1 := by
  intro hone
  obtain ⟨a, b, hab, ha, hb⟩ := hp.exists_ends
  rw [hab.eq_pair_of_length_one hone, List.mem_pair] at hvp
  rcases hvp with rfl | rfl
  exacts [Set.disjoint_left.mp hS.disjoint_left_middle ha hv,
    Set.disjoint_left.mp hS.disjoint_right_middle hb hv]

/-! ### Vertices and rungs of a strip -/

/-- The vertex set of a strip is nonempty. -/
theorem IsStrip.vertices_nonempty (hS : IsStrip G S) : S.vertices.Nonempty :=
  hS.left_nonempty.mono S.left_subset

/-- Every strip has a rung. -/
theorem IsStrip.exists_isSRung (hS : IsStrip G S) : ∃ p : List V, IsSRung G S p :=
  have ⟨_, hv⟩ := hS.vertices_nonempty
  (hS.exists_isSRung_mem hv).imp fun _ => And.left

/-- A strip has at least two vertices. -/
theorem IsStrip.two_le_ncard [Finite V] (hS : IsStrip G S) : 2 ≤ S.vertices.ncard :=
  have ⟨a, ha⟩ := hS.left_nonempty
  have ⟨b, hb⟩ := hS.right_nonempty
  (Set.one_lt_ncard (Set.toFinite _)).mpr
    ⟨a, S.left_subset ha, b, S.right_subset hb, hS.disjoint_left_right.ne_of_mem ha hb⟩

/-- A strip with exactly two vertices has one vertex in each end set and an empty middle set. -/
theorem IsStrip.exists_eq_of_ncard_eq_two (hS : IsStrip G S) (h : S.vertices.ncard = 2) :
    ∃ a b, S = ⟨{a}, ∅, {b}⟩ := by
  obtain ⟨a, ha⟩ := hS.left_nonempty
  obtain ⟨b, hb⟩ := hS.right_nonempty
  have hAB := hS.disjoint_left_right
  have hpair : ({a, b} : Set V) = S.vertices := Set.eq_of_subset_of_ncard_le
    (Set.pair_subset (S.left_subset ha) (S.right_subset hb))
    (by rw [h, Set.ncard_pair (hAB.ne_of_mem ha hb)])
    (Set.finite_of_ncard_ne_zero (by rw [h]; decide))
  have hmem : ∀ x ∈ S.vertices, x = a ∨ x = b := fun x hx => hpair.superset hx
  refine ⟨a, b, StripTriple.ext ?_ ?_ ?_⟩
  · exact Set.eq_singleton_iff_unique_mem.mpr ⟨ha, fun x hx =>
      (hmem x (S.left_subset hx)).resolve_right (hAB.ne_of_mem hx hb)⟩
  · exact Set.eq_empty_iff_forall_notMem.mpr fun x hx => (hmem x (S.middle_subset hx)).elim
      (hS.disjoint_left_middle.ne_of_mem ha hx).symm
      (hS.disjoint_right_middle.ne_of_mem hb hx).symm
  · exact Set.eq_singleton_iff_unique_mem.mpr ⟨hb, fun x hx =>
      (hmem x (S.right_subset hx)).resolve_left (hAB.ne_of_mem ha hx).symm⟩

/-! ### Reversing a strip -/

/-- A rung of a triple read backwards is a rung of the reversed triple. -/
theorem IsSRung.reverse (h : IsSRung G S p) : IsSRung G S.reverse p.reverse :=
  have ⟨a, b, h⟩ := h
  ⟨b, a, h.swap⟩

/-- The reverse of a strip is a strip. -/
theorem IsStrip.reverse (h : IsStrip G S) : IsStrip G S.reverse where
  disjoint_left_right := h.disjoint_left_right.symm
  disjoint_left_middle := h.disjoint_right_middle
  disjoint_right_middle := h.disjoint_left_middle
  left_nonempty := h.right_nonempty
  right_nonempty := h.left_nonempty
  exists_isSRung_mem hv :=
    have ⟨p, hp, hvp⟩ := h.exists_isSRung_mem (S.vertices_reverse.subset hv)
    ⟨p.reverse, hp.reverse, List.mem_reverse.mpr hvp⟩

/-- The reverse of a strip is parallel to an antistrip exactly when the strip is co-parallel to it.
-/
theorem parallel_reverse_left : ParallelStripAntistrip G S.reverse T ↔ CoParallel G S T :=
  ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₂, h₁, h₄, h₃⟩, fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₂, h₁, h₄, h₃⟩⟩

/-- The reverse of a strip is co-parallel to an antistrip exactly when the strip is parallel to it.
-/
theorem coParallel_reverse_left : CoParallel G S.reverse T ↔ ParallelStripAntistrip G S T := by
  rw [CoParallel, parallel_reverse_left, CoParallel, StripTriple.reverse_reverse]

/-! ### The path strip -/

/-- The path strip of `R`: the triple whose end sets are `{a}` and `{b}` and whose middle set is the
interior of `R`. -/
@[expose] def pathStrip (R : List V) (a b : V) : StripTriple V := ⟨{a}, {v | v ∈ interior R}, {b}⟩

/-- The path strip of the reverse of `R` is the reverse of the path strip of `R`. -/
theorem pathStrip_reverse (R : List V) (a b : V) :
    pathStrip R.reverse b a = (pathStrip R a b).reverse := by
  simp only [pathStrip, StripTriple.reverse, mem_interior_reverse]

/-- The vertex set of the path strip of `R` is the vertex set of `R`. -/
theorem IsPathFrom.vertices_pathStrip {R : List V} (hR : IsPathFrom G R a b) :
    (pathStrip R a b).vertices = {v | v ∈ R} := by
  obtain ⟨ha, hb⟩ := hR.ends_mem
  refine Set.ext fun v => ⟨?_, fun hv => ?_⟩
  · rintro ((rfl | rfl) | hv)
    exacts [ha, hb, interior_subset hv]
  · exact (hR.eq_or_eq_or_mem_interior hv).elim (fun h => Or.inl (Or.inl h)) (Or.imp Or.inr id)

/-- If `R` is a path from `a` to `b ≠ a`, then its path strip is a strip, and `R` is a rung through
each of its vertices. -/
theorem IsPathFrom.isStrip_pathStrip {R : List V} (hR : IsPathFrom G R a b) (hab : a ≠ b) :
    IsStrip G (pathStrip R a b) where
  disjoint_left_right := Set.disjoint_singleton.mpr hab
  disjoint_left_middle := Set.disjoint_singleton_left.mpr fun h =>
    (hR.mem_interior_iff.mp h).2.1 rfl
  disjoint_right_middle := Set.disjoint_singleton_left.mpr fun h =>
    (hR.mem_interior_iff.mp h).2.2 rfl
  left_nonempty := Set.singleton_nonempty a
  right_nonempty := Set.singleton_nonempty b
  exists_isSRung_mem hv := ⟨R, ⟨a, b, hR, rfl, rfl, fun _ _ h => h, fun _ _ h => h, fun _ h => h⟩,
    hR.vertices_pathStrip.subset hv⟩

end PaperLib.PerfectGraph
