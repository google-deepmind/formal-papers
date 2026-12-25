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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Strips
import Mathlib.Tactic.TypeStar

/-!
# Offspring of an antistrip

Let `T = (X, Z, Y)` be an antistrip, so that every antirung runs from `X` to `Y`. For a set `W`, the
offspring of `T` belonging to `W` is the part of `T` covered by the antirungs whose end in `X` lies
in `W`. This file defines its vertex set and the offspring itself, and shows that a nonempty
offspring is an antistrip. Being parallel or co-parallel is kept when the three sets of an antistrip
shrink, so each offspring keeps the relation of `T` to every strip.

The file also defines `IsPathOffStrips`, for an odd path `R` from `r` to `s` off a striation with no
neighbours on the strips, whose ends share the antistrips in the way the two ends of a strip do. The
antistrips have two offspring each, one for the neighbours of `r` and one for those of `s`.

## Main definitions

* `offspringVertices`: the vertices covered by antirungs starting in `W`
* `offspring`: the offspring of an antistrip
* `IsPathOffStrips`: a path with no neighbours on the strips that shares the antistrips
* `pathOffspring`: the offspring of an antistrip for one end of the path

## Main results

* `IsAntistrip.offspring`: a nonempty offspring is an antistrip
* `ParallelStripAntistrip.to_offspring`, `CoParallel.to_offspring`: offspring keep the relations
* `IsTwist.offspring`: replacing the antistrips of a twist by offspring
* `IsPathOffStrips.exists_mem_pathOffspring`: the two offspring cover the antistrip

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### The offspring of an antistrip -/

/-- The union of the vertex sets of all antirungs of `T` whose first vertex lies in `W`. The first
vertex of an antirung is its end in the first set of `T`. -/
@[expose] def offspringVertices (G : SimpleGraph V) (T : StripTriple V) (W : Set V) :
    Set V :=
  {v : V | ∃ (Q : List V) (x y : V), IsSRung Gᶜ T Q ∧ IsPathFrom Gᶜ Q x y ∧ v ∈ Q ∧ x ∈ W}

/-- The offspring of `T` belonging to `W`: the three sets of `T`, each cut down to
`offspringVertices G T W`. -/
@[expose] def offspring (G : SimpleGraph V) (T : StripTriple V) (W : Set V) : StripTriple V :=
  ⟨offspringVertices G T W ∩ T.left, offspringVertices G T W ∩ T.middle,
    offspringVertices G T W ∩ T.right⟩

/-- The offspring vertices of `T` lie in the vertex set of `T`. -/
theorem offspringVertices_subset (T : StripTriple V) (W : Set V) :
    offspringVertices G T W ⊆ T.vertices := fun _ ⟨_, _, _, hQ, _, hv, _⟩ => hQ.mem_vertices hv

/-- The vertex set of `offspring G T W` is `offspringVertices G T W`. -/
theorem vertices_offspring (T : StripTriple V) (W : Set V) :
    (offspring G T W).vertices = offspringVertices G T W := by
  simp only [offspring, StripTriple.vertices, ← Set.inter_union_distrib_left]
  exact Set.inter_eq_left.mpr (offspringVertices_subset T W)

/-- An offspring vertex in the first set of `T` lies in `W`, since it is the first vertex of the
antirung that puts it in the offspring. -/
theorem mem_of_mem_offspringVertices_left {T : StripTriple V} {W : Set V} {v : V}
    (hv : v ∈ offspringVertices G T W) (hvX : v ∈ T.left) : v ∈ W := by
  obtain ⟨Q, x, y, hQ, hxy, hvQ, hxW⟩ := hv
  rw [(hQ.eq_ends hxy).1 v hvQ hvX]
  exact hxW

/-- An antirung of `T` whose end in the first set lies in `W` is an antirung of the offspring of `T`
belonging to `W`. -/
private theorem isSRung_offspring {T : StripTriple V} {W : Set V} {Q : List V} {x y : V}
    (hQ : IsSRung Gᶜ T Q) (hxy : IsPathFrom Gᶜ Q x y) (hxW : x ∈ W) :
    IsSRung Gᶜ (offspring G T W) Q := by
  have hmem : ∀ v ∈ Q, v ∈ offspringVertices G T W := fun v hv => ⟨Q, x, y, hQ, hxy, hv, hxW⟩
  obtain ⟨hxQ, hyQ⟩ := hxy.ends_mem
  obtain ⟨hx, hy⟩ := hQ.ends_mem hxy
  obtain ⟨hleft, hright⟩ := hQ.eq_ends hxy
  exact ⟨x, y, hxy, ⟨hmem x hxQ, hx⟩, ⟨hmem y hyQ, hy⟩, fun v hv hvX => hleft v hv hvX.2,
    fun v hv hvY => hright v hv hvY.2, fun v hv =>
      ⟨hmem v (interior_subset hv), hQ.mem_middle_of_mem_interior v hv⟩⟩

/-- An antirung of an offspring of `T` is an antirung of `T`. -/
theorem IsSRung.of_offspring {T : StripTriple V} {W : Set V} {Q : List V}
    (hQ : IsSRung Gᶜ (offspring G T W) Q) : IsSRung Gᶜ T Q :=
  hQ.of_subset Set.inter_subset_right Set.inter_subset_right Set.inter_subset_right
    (fun _ hv hvX => ⟨(vertices_offspring T W).subset hv, hvX⟩)
    fun _ hv hvY => ⟨(vertices_offspring T W).subset hv, hvY⟩

/-- If `T` is an antistrip and its offspring belonging to `W` is nonempty, then this offspring is an
antistrip. -/
protected theorem IsAntistrip.offspring {T : StripTriple V} (hT : IsAntistrip G T) {W : Set V}
    (hne : (offspring G T W).vertices.Nonempty) : IsAntistrip G (offspring G T W) := by
  rw [vertices_offspring] at hne
  obtain ⟨v₀, Q₀, x₀, y₀, hQ₀, hxy₀, -, hx₀⟩ := hne
  obtain ⟨x, y, -, hx, hy⟩ := (isSRung_offspring hQ₀ hxy₀ hx₀).exists_ends
  refine ⟨hT.disjoint_left_right.mono Set.inter_subset_right Set.inter_subset_right,
    hT.disjoint_left_middle.mono Set.inter_subset_right Set.inter_subset_right,
    hT.disjoint_right_middle.mono Set.inter_subset_right Set.inter_subset_right, ⟨x, hx⟩, ⟨y, hy⟩,
    fun hv => ?_⟩
  obtain ⟨Q, x, y, hQ, hxy, hvQ, hxW⟩ := (vertices_offspring T W).subset hv
  exact ⟨Q, isSRung_offspring hQ hxy hxW, hvQ⟩

/-! ### Offspring keep the parallel relations -/

/-- If `S` is parallel to `T`, then `S` is parallel to every triple whose three sets lie in the
three sets of `T`. -/
private theorem ParallelStripAntistrip.mono {S T T' : StripTriple V}
    (h : ParallelStripAntistrip G S T) (h₁ : T'.left ⊆ T.left) (h₂ : T'.middle ⊆ T.middle)
    (h₃ : T'.right ⊆ T.right) : ParallelStripAntistrip G S T' where
  complete_left _ ha _ hw := h.complete_left ha (Set.union_subset_union h₁ h₂ hw)
  complete_right _ hb _ hw := h.complete_right hb (Set.union_subset_union h₃ h₂ hw)
  anticomplete_left _ hx := h.anticomplete_left (h₁ hx)
  anticomplete_right _ hy := h.anticomplete_right (h₃ hy)

/-- If a strip is parallel to `T`, then it is parallel to every offspring of `T`. -/
theorem ParallelStripAntistrip.to_offspring {S T : StripTriple V} (h : ParallelStripAntistrip G S T)
    (W : Set V) : ParallelStripAntistrip G S (offspring G T W) :=
  h.mono Set.inter_subset_right Set.inter_subset_right Set.inter_subset_right

/-- If a strip is co-parallel to `T`, then it is co-parallel to every offspring of `T`. -/
theorem CoParallel.to_offspring {S T : StripTriple V} (h : CoParallel G S T) (W : Set V) :
    CoParallel G S (offspring G T W) :=
  ParallelStripAntistrip.mono (T := T.reverse) h Set.inter_subset_right Set.inter_subset_right
    Set.inter_subset_right

/-- Let `(S₁, S₂, T₁, T₂)` be a twist. Then it stays a twist when `T₁` and `T₂` are replaced by
offspring. -/
protected theorem IsTwist.offspring {S₁ S₂ T₁ T₂ : StripTriple V} (W₁ W₂ : Set V)
    (h : IsTwist G S₁ S₂ T₁ T₂) :
    IsTwist G S₁ S₂ (offspring G T₁ W₁) (offspring G T₂ W₂) :=
  h.imp (fun h => h.to_offspring W₁) (fun h => h.to_offspring W₂) (fun h => h.to_offspring W₁)
    (fun h => h.to_offspring W₂) (fun h => h.to_offspring W₁) (fun h => h.to_offspring W₂)
    (fun h => h.to_offspring W₁) (fun h => h.to_offspring W₂)

/-! ### Paths off the strips -/

section PathOffStrips

variable {ι κ : Type*} {S : ι → StripTriple V} {T : κ → StripTriple V}
  {R : List V} {r s : V}

/-- The path `R` from `r` to `s` has odd length, lies off the striation `(S, T)`, and has no
neighbours on the strips. Its ends share the antistrips. Every vertex of an antistrip is adjacent to
`r` or to `s`, every vertex of a middle set to both, and no vertex of an end set to both. The
interior of `R` has no neighbours on the antistrips. -/
structure IsPathOffStrips (G : SimpleGraph V) {ι κ : Type*} (S : ι → StripTriple V)
    (T : κ → StripTriple V) (R : List V) (r s : V) : Prop where
  /-- The list `R` is a path from `r` to `s`. -/
  isPathFrom : IsPathFrom G R r s
  /-- The path `R` has odd length. -/
  odd : Odd (pathLength R)
  /-- The path `R` lies off the striation. -/
  notMem : ∀ v ∈ R, v ∉ striationVertices S T
  /-- The path `R` has no neighbours on the strips. -/
  not_adj_strip : ∀ v ∈ R, ∀ i, ∀ w ∈ (S i).vertices, ¬ G.Adj v w
  /-- Every vertex of an antistrip is adjacent to `r` or to `s`. -/
  adj_or_adj : ∀ j, ∀ w ∈ (T j).vertices, G.Adj r w ∨ G.Adj s w
  /-- Every vertex of the middle set of an antistrip is adjacent to `r` and to `s`. -/
  adj_middle : ∀ j, ∀ w ∈ (T j).middle, G.Adj r w ∧ G.Adj s w
  /-- No vertex of an end set of an antistrip is adjacent to both `r` and `s`. -/
  not_adj_both : ∀ j, ∀ w ∈ (T j).left ∪ (T j).right, ¬ (G.Adj r w ∧ G.Adj s w)
  /-- The interior of `R` has no neighbours on the antistrips. -/
  not_adj_interior : ∀ v ∈ interior R, ∀ j, ∀ w ∈ (T j).vertices, ¬ G.Adj v w

/-- If the path `R` from `r` to `s` is off the strips and shares the antistrips, then so does its
reverse, from `s` to `r`. -/
theorem IsPathOffStrips.reverse (hR : IsPathOffStrips G S T R r s) :
    IsPathOffStrips G S T R.reverse s r where
  isPathFrom := hR.isPathFrom.reverse
  odd := by rw [pathLength_reverse]; exact hR.odd
  notMem v hv := hR.notMem v (List.mem_reverse.mp hv)
  not_adj_strip v hv := hR.not_adj_strip v (List.mem_reverse.mp hv)
  adj_or_adj j w hw := (hR.adj_or_adj j w hw).symm
  adj_middle j w hw := (hR.adj_middle j w hw).symm
  not_adj_both j w hw h := hR.not_adj_both j w hw h.symm
  not_adj_interior v hv := hR.not_adj_interior v (mem_interior_reverse.mp hv)

/-- The two ends of a path off the strips that shares the antistrips are distinct. -/
theorem IsPathOffStrips.ends_ne (hR : IsPathOffStrips G S T R r s) : r ≠ s :=
  hR.isPathFrom.ends_ne (by obtain ⟨k, hk⟩ := hR.odd; omega)

/-- The offspring of the antistrip `T j` for one end of a path from `r` to `s`, where `p = (j, b)`.
It belongs to the neighbours of `r` if `b` is `true`, and to the neighbours of `s` if `b` is
`false`. -/
@[expose] def pathOffspring (G : SimpleGraph V) {κ : Type*} (T : κ → StripTriple V)
    (r s : V) (p : κ × Bool) : StripTriple V :=
  offspring G (T p.1) {z : V | G.Adj (cond p.2 r s) z}

/-- The offspring of an antistrip for an end of a path lies in the antistrip. -/
theorem vertices_pathOffspring_subset (p : κ × Bool) :
    (pathOffspring G T r s p).vertices ⊆ (T p.1).vertices := by
  rw [pathOffspring, vertices_offspring]
  exact offspringVertices_subset _ _

/-- The two offspring of an antistrip for the ends `r` and `s` cover the antistrip. Every vertex
lies on an antirung, and the first end of that antirung is adjacent to `r` or to `s`. -/
theorem IsPathOffStrips.exists_mem_pathOffspring (hL : IsStriation G S T)
    (hR : IsPathOffStrips G S T R r s) {j : κ} {w : V} (hw : w ∈ (T j).vertices) :
    ∃ b, w ∈ (pathOffspring G T r s (j, b)).vertices := by
  obtain ⟨Q, hQ, hwQ⟩ := (hL.isAntistrip j).exists_isSRung_mem hw
  obtain ⟨x, y, hxy, -⟩ := hQ.exists_ends
  have key : ∀ b, G.Adj (cond b r s) x → w ∈ (pathOffspring G T r s (j, b)).vertices := by
    intro b hb
    rw [pathOffspring, vertices_offspring]
    exact ⟨Q, x, y, hQ, hxy, hwQ, hb⟩
  rcases hR.adj_or_adj j x (hQ.mem_vertices hxy.ends_mem.1) with h | h
  · exact ⟨true, key true h⟩
  · exact ⟨false, key false h⟩

end PathOffStrips

end PaperLib.PerfectGraph
