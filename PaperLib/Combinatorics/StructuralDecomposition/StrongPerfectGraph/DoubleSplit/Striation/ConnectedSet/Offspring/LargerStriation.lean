/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.ConnectedSet.Offspring.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.EndPatterns
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.PathCopies
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.ConnectedSet.Offspring.CompleteOffspring
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.ConnectedSet.Offspring.PathStripParallel
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.ConnectedSet.Offspring.TwistOrCopy
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.StripReplacement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Strips
import Mathlib.Tactic.TypeStar

/-!
# A larger striation from a path off the strips

Let `R` be an odd path from `r` to `s` off a striation of a Berge graph, with no neighbours on the
strips, whose ends share the antistrips. This file shows that `R` can be added to the striation.
Each antistrip splits into two offspring, one for the neighbours of `r` and one for those of `s`.
The path strip of `R` is parallel to the first and co-parallel to the second. If every strip forms a
twist with the path strip on two nonempty offspring, then the strips, the path strip and the
nonempty offspring form a striation. Otherwise the path strip agrees with some strip, or with its
reverse, on all offspring. Then `r` and `s` copy the ends of that strip, and `R` can be added to it.

## Main results

* `IsPathOffStrips.hasStriationOn_union`: the larger striation

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {m n : ℕ} {S : Fin m → StripTriple V}
  {T : Fin n → StripTriple V} {R : List V} {r s : V}

/-- The family of old strips together with the new path strip at `none`. -/
private def stripsWithNew (S : Fin m → StripTriple V) (R : List V) (r s : V) :
    Option (Fin m) → StripTriple V
  | none => pathStrip R r s
  | some i => S i

/-- Any two different offspring of the antistrips are complete to each other. -/
private theorem pathOffspring_complete (hG : IsBerge G) (hL : IsStriation G S T)
    (hR : IsPathOffStrips G S T R r s) {p q : Fin n × Bool} (hpq : p ≠ q) :
    G.IsCompleteBetween (pathOffspring G T r s p).vertices
      (pathOffspring G T r s q).vertices := by
  obtain ⟨j, b⟩ := p
  obtain ⟨j', b'⟩ := q
  by_cases hjj' : j = j'
  · subst hjj'
    have h := hR.offspring_complete hG hL j
    cases b <;> cases b'
    · exact absurd rfl hpq
    · exact h.symm
    · exact h
    · exact absurd rfl hpq
  · exact fun _ hv _ hw => hL.complete_antistrips hjj'
      (vertices_pathOffspring_subset (j, b) hv)
      (vertices_pathOffspring_subset (j', b') hw)

/-- Any two different offspring form a twist with two strips of the enlarged family. -/
private theorem exists_twist_of_ne_offspring (hG : IsBerge G) (hL : IsStriation G S T)
    (hR : IsPathOffStrips G S T R r s) {p q : Fin n × Bool} (hpq : p ≠ q) :
    ∃ o o' : Option (Fin m), o ≠ o' ∧
      IsTwist G (stripsWithNew S R r s o) (stripsWithNew S R r s o')
        (pathOffspring G T r s p) (pathOffspring G T r s q) := by
  obtain ⟨j, b⟩ := p
  obtain ⟨j', b'⟩ := q
  by_cases hjj' : j = j'
  · subst hjj'
    have ⟨i, _⟩ := hL.nontrivial_strips
    have hne : (none : Option (Fin m)) ≠ some i := (Option.some_ne_none i).symm
    have h : IsTwist G (pathStrip R r s) (S i) (pathOffspring G T r s (j, true))
        (pathOffspring G T r s (j, false)) := by
      have hp := hR.parallel_offspring hG hL j
      have hc := hR.coParallel_offspring hG hL j
      rcases hL.parallel_or_coParallel i j with h | h
      · exact Or.inl ⟨Or.inl ⟨hp, h.to_offspring _⟩, Or.inr ⟨hc, h.to_offspring _⟩⟩
      · exact Or.inr ⟨Or.inr ⟨hc, h.to_offspring _⟩, Or.inl ⟨hp, h.to_offspring _⟩⟩
    cases b <;> cases b'
    · exact absurd rfl hpq
    · exact ⟨none, some i, hne, h.swap_antistrips⟩
    · exact ⟨none, some i, hne, h⟩
    · exact absurd rfl hpq
  · obtain ⟨i, i', hii', h⟩ := hL.exists_isTwist_of_antistrips hjj'
    exact ⟨some i, some i', (Option.some_injective _).ne hii', h.offspring _ _⟩

/-- Suppose every strip forms a twist with the path strip on two nonempty offspring. Then any two
strips of the enlarged family form a twist with two nonempty offspring. -/
private theorem exists_twist_of_ne_stripsWithNew (hL : IsStriation G S T)
    (hR : IsPathOffStrips G S T R r s)
    (htw : ∀ i, ∃ p q : Fin n × Bool, p ≠ q ∧
      (pathOffspring G T r s p).vertices.Nonempty ∧
      (pathOffspring G T r s q).vertices.Nonempty ∧
      IsTwist G (pathStrip R r s) (S i) (pathOffspring G T r s p) (pathOffspring G T r s q))
    {o o' : Option (Fin m)} (hoo' : o ≠ o') :
    ∃ p q : {p : Fin n × Bool // (pathOffspring G T r s p).vertices.Nonempty}, p ≠ q ∧
      IsTwist G (stripsWithNew S R r s o) (stripsWithNew S R r s o')
        (pathOffspring G T r s p.val) (pathOffspring G T r s q.val) := by
  rcases o with _ | i <;> rcases o' with _ | i'
  · exact absurd rfl hoo'
  · obtain ⟨p, q, hpq, hp, hq, h⟩ := htw i'
    exact ⟨⟨p, hp⟩, ⟨q, hq⟩, fun h => hpq (congrArg Subtype.val h), h⟩
  · obtain ⟨p, q, hpq, hp, hq, h⟩ := htw i
    exact ⟨⟨p, hp⟩, ⟨q, hq⟩, fun h => hpq (congrArg Subtype.val h), h.swap_strips⟩
  · obtain ⟨j, j', hjj', h⟩ :=
      hL.exists_isTwist_of_strips fun hii' : i = i' => hoo' (congrArg some hii')
    obtain ⟨w, hw⟩ := (hL.isAntistrip j).vertices_nonempty
    obtain ⟨w', hw'⟩ := (hL.isAntistrip j').vertices_nonempty
    obtain ⟨b, hb⟩ := hR.exists_mem_pathOffspring hL hw
    obtain ⟨b', hb'⟩ := hR.exists_mem_pathOffspring hL hw'
    exact ⟨⟨(j, b), ⟨w, hb⟩⟩, ⟨(j', b'), ⟨w', hb'⟩⟩,
      fun h => hjj' (congrArg (fun x => (Subtype.val x).1) h), h.offspring _ _⟩

/-- The nonempty offspring cover the antistrips. -/
private theorem iUnion_pathOffspring (hL : IsStriation G S T) (hR : IsPathOffStrips G S T R r s) :
    (⋃ p : {p : Fin n × Bool // (pathOffspring G T r s p).vertices.Nonempty},
      (pathOffspring G T r s p.val).vertices) = ⋃ j, (T j).vertices := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun p w hw => ?_) fun w hw => ?_
  · exact Set.mem_iUnion_of_mem p.val.1 (vertices_pathOffspring_subset p.val hw)
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hw
    obtain ⟨b, hb⟩ := hR.exists_mem_pathOffspring hL hj
    exact Set.mem_iUnion_of_mem ⟨(j, b), ⟨w, hb⟩⟩ hb

/-- If every strip forms a twist with the path strip on two nonempty offspring, then the strips, the
path strip and the nonempty offspring form a striation. -/
private theorem hasStriationOn_union_of_twists (hG : IsBerge G) (hL : IsStriation G S T)
    (hR : IsPathOffStrips G S T R r s)
    (htw : ∀ i, ∃ p q : Fin n × Bool, p ≠ q ∧
      (pathOffspring G T r s p).vertices.Nonempty ∧
      (pathOffspring G T r s q).vertices.Nonempty ∧
      IsTwist G (pathStrip R r s) (S i) (pathOffspring G T r s p) (pathOffspring G T r s q)) :
    HasStriationOn G (striationVertices S T ∪ {v | v ∈ R}) := by
  have ⟨i₀, _⟩ := hL.nontrivial_strips
  obtain ⟨p₀, q₀, hpq₀, hp₀, hq₀, -⟩ := htw i₀
  have hnew : IsStrip G (pathStrip R r s) := hR.isPathFrom.isStrip_pathStrip hR.ends_ne
  have hvert : (pathStrip R r s).vertices = {v | v ∈ R} := hR.isPathFrom.vertices_pathStrip
  have hanti : ∀ p, (pathOffspring G T r s p).vertices.Nonempty →
      IsAntistrip G (pathOffspring G T r s p) := fun p hp =>
    (hL.isAntistrip p.1).offspring hp
  -- the path strip is disjoint from the strips and the offspring, and has no edges to the strips
  have hnewS : ∀ i, Disjoint (pathStrip R r s).vertices (S i).vertices := fun i =>
    hvert ▸ Set.disjoint_left.mpr fun v hv hvS =>
      hR.notMem v hv (strip_subset_striationVertices S T i hvS)
  have hnewT : ∀ p, Disjoint (pathStrip R r s).vertices (pathOffspring G T r s p).vertices :=
    fun p => hvert ▸ Set.disjoint_left.mpr fun v hv hvT => hR.notMem v hv
      (antistrip_subset_striationVertices S T p.1 (vertices_pathOffspring_subset p hvT))
  have hnewSa : ∀ i, G.IsAntiCompleteBetween (pathStrip R r s).vertices (S i).vertices :=
    fun i => hvert ▸ fun v hv w hw => hR.not_adj_strip v hv i w hw
  have hpc := hR.parallel_or_coParallel_pathOffspring hG hL
  -- the strips with the path strip, together with the nonempty offspring, form a striation
  have h : IsStriation G (stripsWithNew S R r s)
      fun p : {p : Fin n × Bool // (pathOffspring G T r s p).vertices.Nonempty} =>
        pathOffspring G T r s p.val :=
    { nontrivial_strips := ⟨none, some i₀, (Option.some_ne_none i₀).symm⟩
      nontrivial_antistrips := ⟨⟨p₀, hp₀⟩, ⟨q₀, hq₀⟩, fun h => hpq₀ (congrArg Subtype.val h)⟩
      isStrip := Option.forall.mpr ⟨hnew, hL.isStrip⟩
      isAntistrip := fun p => hanti p.val p.property
      disjoint_strips := by
        rintro (_ | i) (_ | i') hii'
        · exact absurd rfl hii'
        · exact hnewS i'
        · exact (hnewS i).symm
        · exact hL.disjoint_strips fun h : i = i' => hii' (congrArg some h)
      disjoint_strip_antistrip := Option.forall.mpr ⟨fun p => hnewT p.val, fun i p =>
        (hL.disjoint_strip_antistrip i p.val.1).mono_right (vertices_pathOffspring_subset p.val)⟩
      odd_of_isSRung := Option.forall.mpr
        ⟨odd_rung_of_two_complete_antistrips hG hnew (hanti p₀ hp₀) (hanti q₀ hq₀)
          (pathOffspring_complete hG hL hR hpq₀) (hpc p₀) (hpc q₀),
        fun i => hL.odd_of_isSRung i⟩
      odd_of_isSRung_compl := fun p _ hq =>
        hL.odd_of_isSRung_compl p.val.1 hq.of_offspring
      anticomplete_strips := by
        rintro (_ | i) (_ | i') hii'
        · exact absurd rfl hii'
        · exact hnewSa i'
        · exact (hnewSa i).symm
        · exact hL.anticomplete_strips fun h : i = i' => hii' (congrArg some h)
      complete_antistrips := fun hpq =>
        pathOffspring_complete hG hL hR (Subtype.val_injective.ne hpq)
      parallel_or_coParallel := Option.forall.mpr ⟨fun p => hpc p.val, fun i p =>
        (hL.parallel_or_coParallel i p.val.1).imp (fun h => h.to_offspring _)
          fun h => h.to_offspring _⟩
      exists_isTwist_of_strips := exists_twist_of_ne_stripsWithNew hL hR htw
      exists_isTwist_of_antistrips := fun hpq =>
        exists_twist_of_ne_offspring hG hL hR (Subtype.val_injective.ne hpq) }
  -- the new family covers the old striation together with `R`
  have hS : (⋃ o, (stripsWithNew S R r s o).vertices) = {v | v ∈ R} ∪ ⋃ i, (S i).vertices := by
    rw [Set.iUnion_option, ← hvert]
    rfl
  have h := h.hasStriationOn
  rwa [striationVertices, hS, iUnion_pathOffspring hL hR, Set.union_assoc, Set.union_comm] at h

/-- Let `G` be Berge with a striation `(S, T)`, and let `R` be a path off the strips that shares the
antistrips. Then `G` has a striation on the vertex set of `(S, T)` together with that of `R`. -/
theorem IsPathOffStrips.hasStriationOn_union (hG : IsBerge G) (hL : IsStriation G S T)
    (hR : IsPathOffStrips G S T R r s) :
    HasStriationOn G (striationVertices S T ∪ {v | v ∈ R}) := by
  by_cases hcopy : ∃ i S₀, (S₀ = S i ∨ S₀ = (S i).reverse) ∧
      ∀ p, (pathOffspring G T r s p).vertices.Nonempty →
        AgreeOn G (pathStrip R r s) S₀ (pathOffspring G T r s p)
  · obtain ⟨i, S₀, hS₀, hag⟩ := hcopy
    have hF : {v | v ∈ R} ⊆ (striationVertices S T)ᶜ := hR.notMem
    have hanti : ∀ k, k ≠ i → G.IsAntiCompleteBetween {v | v ∈ R} (S k).vertices :=
      fun k _ v hv w hw => hR.not_adj_strip v hv k w hw
    -- the ends of the path copy the ends of the strip
    have hends : ∀ a ∈ S₀.left, ∀ b ∈ S₀.right,
        IsPathCopyingEnds G {v | v ∈ R} a b (⋃ j, (T j).vertices) R r s := by
      intro a ha b hb
      have hadj : ∀ w ∈ ⋃ j, (T j).vertices,
          (G.Adj r w ↔ G.Adj a w) ∧ (G.Adj s w ↔ G.Adj b w) := by
        intro w hw
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hw
        obtain ⟨c, hc⟩ := hR.exists_mem_pathOffspring hL hj
        exact (hag (j, c) ⟨w, hc⟩).adj_iff (Set.mem_singleton r) (Set.mem_singleton s) ha hb hc
      refine ⟨hR.isPathFrom, rfl, hR.odd, fun w hw => (hadj w hw).1, fun w hw => (hadj w hw).2,
        fun f hf hfr hfs w hw => ?_⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hw
      exact hR.not_adj_interior f
        (hR.isPathFrom.mem_interior_iff.mpr ⟨hf, hfr, hfs⟩) j w hj
    obtain ⟨a, ha⟩ := (hL.isStrip i).left_nonempty
    obtain ⟨b, hb⟩ := (hL.isStrip i).right_nonempty
    rcases hS₀ with hS₀ | hS₀ <;> subst hS₀
    · exact hasStriationOn_union_of_copied_ends hG hL hF hanti ha hb (hends a ha b hb)
    · exact hasStriationOn_union_of_copied_ends hG hL hF hanti ha hb (hends b hb a ha).reverse
  · exact hasStriationOn_union_of_twists hG hL hR fun i =>
      (hR.exists_isTwist_or_agreeOn hG hL i).resolve_right fun h => hcopy ⟨i, h⟩

end PaperLib.PerfectGraph
