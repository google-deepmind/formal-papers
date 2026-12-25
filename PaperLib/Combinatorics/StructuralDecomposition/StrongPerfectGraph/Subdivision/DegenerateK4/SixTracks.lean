/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.WitnessSubgraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# A subdivision of `K₄` from six tracks

A subdivision of `K₄` is given by four branch-vertices and six tracks between them. The tracks may
meet only in the branch-vertices. This file states that condition as one list without repeated
entries. It also shows when the subdivision is degenerate. A degenerate subdivision has a four-cycle
through its four branch-vertices, and each edge of this cycle is a whole track. Two edges of `K₄` at
the same vertex cannot both be off a four-cycle, so one of their tracks is a single edge.

## Main results

* `exists_k4_subdivWitness_of_six_tracks`: the subdivision of `K₄`
* `SubdivWitness.exists_four_cycle`: the four-cycle of a degenerate subdivision
* `SubdivWitness.length_eq_two_or_length_eq_two`: of two tracks at the same branch-vertex of a
  degenerate subdivision, one is a single edge
* `exists_nondegenerate_k4_of_six_tracks`: the subdivision is nondegenerate when two tracks at the
  same branch-vertex are longer

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 5.3)
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} {H : SimpleGraph W}

/-- Let `a, b, c, d` be joined by six tracks of `H`, and suppose that the four vertices and the
internal vertices of the six tracks are all distinct. Then the six tracks place a subdivision of
`K₄` inside `H`. -/
theorem exists_k4_subdivWitness_of_six_tracks {a b c d : W} {P₀₁ P₀₂ P₀₃ P₁₂ P₁₃ P₂₃ : List W}
    (h₀₁ : IsTrackFrom H P₀₁ a b) (h₀₂ : IsTrackFrom H P₀₂ a c) (h₀₃ : IsTrackFrom H P₀₃ a d)
    (h₁₂ : IsTrackFrom H P₁₂ b c) (h₁₃ : IsTrackFrom H P₁₃ b d) (h₂₃ : IsTrackFrom H P₂₃ c d)
    (hnd : [[a, b, c, d], interior P₀₁, interior P₀₂, interior P₀₃, interior P₁₂, interior P₁₃,
      interior P₂₃].flatten.Nodup) :
    ∃ T : Fin 4 → Fin 4 → List W, SubdivWitness (⊤ : SimpleGraph (Fin 4)) H ![a, b, c, d] T ∧
      T 0 1 = P₀₁ ∧ T 0 2 = P₀₂ ∧ T 0 3 = P₀₃ ∧ T 1 2 = P₁₂ ∧ T 1 3 = P₁₃ ∧ T 2 3 = P₂₃ := by
  -- the four vertices and the six interiors are seven pairwise disjoint lists
  let L : List (List W) := [[a, b, c, d], interior P₀₁, interior P₀₂, interior P₀₃, interior P₁₂,
    interior P₁₃, interior P₂₃]
  obtain ⟨hnds, hdisj⟩ := List.nodup_flatten.mp hnd
  have hinj : Function.Injective ![a, b, c, d] :=
    List.nodup_ofFn.mp (by simpa using hnds [a, b, c, d] (by simp))
  have hpos : ∀ {i j : Fin 7} {w : W}, w ∈ L[i.val]'i.isLt → w ∈ L[j.val]'j.isLt → i = j := by
    intro i j w hwi hwj
    by_contra hij
    rcases lt_or_gt_of_ne hij with h | h
    exacts [List.pairwise_iff_getElem.mp hdisj _ _ _ _ h hwi hwj,
      List.pairwise_iff_getElem.mp hdisj _ _ _ _ h hwj hwi]
  let T : Fin 4 → Fin 4 → List W :=
    ![![[], P₀₁, P₀₂, P₀₃], ![P₀₁.reverse, [], P₁₂, P₁₃],
      ![P₀₂.reverse, P₁₂.reverse, [], P₂₃], ![P₀₃.reverse, P₁₃.reverse, P₂₃.reverse, []]]
  -- the interior of `T u v` has the vertices of the list at position `pos u v`
  let pos : Fin 4 → Fin 4 → Fin 7 := ![![0, 1, 2, 3], ![1, 0, 4, 5], ![2, 4, 0, 6], ![3, 5, 6, 0]]
  have hmem : ∀ {u v : Fin 4} {w : W}, w ∈ interior (T u v) →
      w ∈ L[(pos u v).val]'(pos u v).isLt := by
    intro u v w hw
    fin_cases u <;> fin_cases v
    all_goals first
      | exact hw
      | exact mem_interior_reverse.mp hw
      | exact absurd hw List.not_mem_nil
  have htrack : ∀ u v : Fin 4, u ≠ v →
      IsTrackFrom H (T u v) (![a, b, c, d] u) (![a, b, c, d] v) := by
    intro u v huv
    fin_cases u <;> fin_cases v
    exacts [absurd rfl huv, h₀₁, h₀₂, h₀₃, h₀₁.reverse, absurd rfl huv, h₁₂, h₁₃,
      h₀₂.reverse, h₁₂.reverse, absurd rfl huv, h₂₃,
      h₀₃.reverse, h₁₃.reverse, h₂₃.reverse, absurd rfl huv]
  have hnew : ∀ u v : Fin 4, u ≠ v → ∀ w ∈ interior (T u v), w ∉ Set.range ![a, b, c, d] := by
    rintro u v huv w hw ⟨k, rfl⟩
    exact (by decide : ∀ u v : Fin 4, u ≠ v → pos u v ≠ 0) u v huv
      (hpos (hmem hw) (by fin_cases k <;> simp [L]))
  refine ⟨T, ⟨hinj, htrack, fun u v huv => (htrack u v huv).one_le_pathLength_iff.mpr (hinj.ne huv),
    fun u v _ => ?_, fun u v u' v' huv huv' hne w hw hw' => ?_, hnew⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · fin_cases u <;> fin_cases v <;> simp [T]
  · rcases (htrack u' v' huv').eq_or_eq_or_mem_interior hw' with rfl | rfl | h
    · exact hnew u v huv _ hw ⟨u', rfl⟩
    · exact hnew u v huv _ hw ⟨v', rfl⟩
    · exact hne ((by decide : ∀ u v u' v' : Fin 4, u ≠ v → u' ≠ v' →
        pos u v = pos u' v' → s(u, v) = s(u', v')) u v u' v' huv huv'
        (hpos (hmem hw) (hmem h)))

variable {ι : Fin 4 → W} {T : Fin 4 → Fin 4 → List W}

/-- Let `ι` and `T` place a subdivision of `K₄` inside `H`. If some cycle of length four in `H`
contains every branch-vertex of `H`, then the four vertices `ι u` can be listed so that consecutive
ones, also the last and the first, are adjacent in `H`. -/
theorem SubdivWitness.exists_four_cycle (hS : SubdivWitness (⊤ : SimpleGraph (Fin 4)) H ι T)
    (hdeg : DegenerateK4Appearance H) :
    ∃ e : Fin 4 → Fin 4, Function.Bijective e ∧ ∀ i, H.Adj (ι (e i)) (ι (e (i + 1))) := by
  obtain ⟨a, b, c, d, -, hab, hbc, hcd, hda, hsub⟩ := hdeg
  have hmem : ∀ u, ∃ i, ![a, b, c, d] i = ι u := fun u => by
    have h := hsub (hS.range_subset_branchVertices
      (SimpleGraph.IsVertexConnected.three_le_ncard_neighborSet (by norm_num)) ⟨u, rfl⟩)
    rcases h with h | h | h | h
    exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩, ⟨2, h.symm⟩, ⟨3, h.symm⟩]
  choose g hg using hmem
  have hginj : Function.Injective g := fun u v h => hS.inj (by rw [← hg u, ← hg v, h])
  let e := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
  have he : ∀ i, ι (e.symm i) = ![a, b, c, d] i := fun i => by
    rw [← hg]
    exact congrArg _ (e.apply_symm_apply i)
  refine ⟨e.symm, e.symm.bijective, fun i => ?_⟩
  rw [he, he]
  fin_cases i
  exacts [hab, hbc, hcd, hda]

/-- Let four branch-vertices and six tracks place a subdivision of `K₄` inside `H`, and suppose that
its line graph is degenerate. Then one of any two tracks at the same branch-vertex is a single
edge. -/
theorem SubdivWitness.length_eq_two_or_length_eq_two
    (hS : SubdivWitness (⊤ : SimpleGraph (Fin 4)) H ι T)
    (hdeg : DegenerateK4Appearance hS.subgraph.coe) {u v w : Fin 4} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) : (T u v).length = 2 ∨ (T u w).length = 2 := by
  obtain ⟨P, hPT, hP⟩ := hS.exists_isSubdivisionWith_subgraph
  obtain ⟨e, he, hadj⟩ := hP.toSubdivWitness.exists_four_cycle hdeg
  obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩, ⟨k, rfl⟩⟩ := And.intro (he.2 u) (And.intro (he.2 v) (he.2 w))
  -- an edge of the subgraph between two branch-vertices is a whole track
  have hshort : ∀ {x y : Fin 4}, x ≠ y → (y = x + 1 ∨ x = y + 1) → (T (e x) (e y)).length = 2 := by
    intro x y hxy h
    rw [← hPT _ _ (he.1.ne hxy), List.length_map]
    refine hP.length_track_eq_two_of_adj ?_
    rcases h with rfl | rfl
    exacts [hadj x, (hadj y).symm]
  have hcases : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      (j = i + 1 ∨ i = j + 1) ∨ (k = i + 1 ∨ i = k + 1) := by decide
  exact (hcases i j k (ne_of_apply_ne e huv) (ne_of_apply_ne e huw) (ne_of_apply_ne e hvw)).imp
    (hshort (ne_of_apply_ne e huv)) (hshort (ne_of_apply_ne e huw))

/-- Let `a, b, c, d` be joined by six tracks of `H`, and suppose that the four vertices and the
internal vertices of the six tracks are all distinct. If the tracks from `a` to `b` and to `c` have
at least three vertices, then `H` has a subgraph that is a nondegenerate subdivision of `K₄`. -/
theorem exists_nondegenerate_k4_of_six_tracks {a b c d : W} {P₀₁ P₀₂ P₀₃ P₁₂ P₁₃ P₂₃ : List W}
    (h₀₁ : IsTrackFrom H P₀₁ a b) (h₀₂ : IsTrackFrom H P₀₂ a c) (h₀₃ : IsTrackFrom H P₀₃ a d)
    (h₁₂ : IsTrackFrom H P₁₂ b c) (h₁₃ : IsTrackFrom H P₁₃ b d) (h₂₃ : IsTrackFrom H P₂₃ c d)
    (hnd : [[a, b, c, d], interior P₀₁, interior P₀₂, interior P₀₃, interior P₁₂, interior P₁₃,
      interior P₂₃].flatten.Nodup) (hlen₁ : 3 ≤ P₀₁.length) (hlen₂ : 3 ≤ P₀₂.length) :
    ∃ S : H.Subgraph, IsSubdivision (⊤ : SimpleGraph (Fin 4)) S.coe ∧
      NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) S.coe := by
  obtain ⟨T, hS, rfl, rfl, -⟩ := exists_k4_subdivWitness_of_six_tracks h₀₁ h₀₂ h₀₃ h₁₂ h₁₃ h₂₃ hnd
  refine ⟨hS.subgraph, hS.isSubdivision_subgraph, nondegenerateAppearance_K4_iff.mpr fun hdeg => ?_⟩
  rcases hS.length_eq_two_or_length_eq_two hdeg (u := 0) (v := 1) (w := 2) (by decide) (by decide)
    (by decide) with h | h <;> omega

end PaperLib.PerfectGraph
