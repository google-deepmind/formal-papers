/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# Adding an edge to a subdivided graph

Suppose that a branch map `ι` and tracks `T` place a subdivision of `J` inside `H`, as in
`SubdivWitness`. If `H` has one more track between two vertices `ι a` and `ι b`, and this track
meets the rest only in its ends, then `H` also contains a subdivision of `J` with the edge `ab`
added. This file proves this.

## Main results

* `SubdivWitness.exists_sup_edge`: one more edge and its track

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {U W : Type*} {J : SimpleGraph U} {H : SimpleGraph W} {ι : U → W} {T : U → U → List W}

/-- Let `ι` and `T` place a subdivision of `J` inside `H`, and let `a ≠ b` be nonadjacent in `J`.
Let `q` be a track of `H` from `ι a` to `ι b` whose internal vertices are not in the image of `ι`
and on no track `T u v`. Then `H` also contains a subdivision of `J` with the edge `ab` added, where
`q` is the track of the new edge and the old edges keep their tracks. -/
theorem SubdivWitness.exists_sup_edge (hS : SubdivWitness J H ι T) {a b : U} (hab : a ≠ b)
    (hn : ¬ J.Adj a b) {q : List W} (hq : IsTrackFrom H q (ι a) (ι b))
    (hnew : ∀ w ∈ interior q, w ∉ Set.range ι)
    (hdisj : ∀ w ∈ interior q, ∀ u v, J.Adj u v → w ∉ T u v) :
    ∃ R, SubdivWitness (J ⊔ SimpleGraph.edge a b) H ι R ∧ R a b = q ∧
      ∀ u v, J.Adj u v → R u v = T u v := by
  classical
  let R : U → U → List W := fun u v =>
    if u = a ∧ v = b then q else if u = b ∧ v = a then q.reverse else T u v
  have hR : R a b = q := by simp [R]
  have hRr : R b a = q.reverse := by simp [R, hab, hab.symm]
  have hRo : ∀ u v, J.Adj u v → R u v = T u v := by
    intro u v huv
    have h1 : ¬ (u = a ∧ v = b) := by rintro ⟨rfl, rfl⟩; exact hn huv
    have h2 : ¬ (u = b ∧ v = a) := by rintro ⟨rfl, rfl⟩; exact hn huv.symm
    simp [R, h1, h2]
  have hadj : ∀ u v, (J ⊔ SimpleGraph.edge a b).Adj u v →
      J.Adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := fun u v h =>
    h.imp_right fun h => ((SimpleGraph.edge_adj ..).mp h).1
  -- the vertices and the internal vertices of the tracks
  have hcases : ∀ u v, (J ⊔ SimpleGraph.edge a b).Adj u v → (J.Adj u v ∧ R u v = T u v) ∨
      (s(u, v) = s(a, b) ∧ ∀ w, (w ∈ R u v → w ∈ q) ∧ (w ∈ interior (R u v) → w ∈ interior q)) := by
    intro u v h
    rcases hadj u v h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨h, hRo u v h⟩
    · exact Or.inr ⟨rfl, fun w => hR.symm ▸ ⟨id, id⟩⟩
    · exact Or.inr ⟨Sym2.eq_swap, fun w => hRr.symm ▸
        ⟨List.mem_reverse.mp, mem_interior_reverse.mp⟩⟩
  refine ⟨R, ⟨hS.inj, fun u v h => ?_, fun u v h => ?_, fun u v h => ?_, fun u v u' v' h h' hne w hw
    hw' => ?_, fun u v h w hw => ?_⟩, hR, hRo⟩
  · rcases hadj u v h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hRo u v h ▸ hS.track u v h, hR.symm ▸ hq, hRr.symm ▸ hq.reverse]
  · rcases hadj u v h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hRo u v h ▸ hS.len u v h, hR.symm ▸ hq.one_le_pathLength_iff.mpr (hS.inj.ne hab),
      hRr.symm ▸ hq.reverse.one_le_pathLength_iff.mpr (hS.inj.ne hab.symm)]
  · rcases hadj u v h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hRo u v h ▸ hRo v u h.symm ▸ hS.rev u v h, hR.symm ▸ hRr,
      hRr.symm ▸ hR.trans q.reverse_reverse.symm]
  · rcases hcases u v h with ⟨h, hT⟩ | ⟨he, hq'⟩ <;>
      rcases hcases u' v' h' with ⟨h', hT'⟩ | ⟨he', hq''⟩
    · exact hS.disj u v u' v' h h' hne w (hT ▸ hw) (hT' ▸ hw')
    · rcases hq.eq_or_eq_or_mem_interior ((hq'' w).1 hw') with rfl | rfl | hw'
      exacts [hS.new u v h _ (hT ▸ hw) ⟨a, rfl⟩, hS.new u v h _ (hT ▸ hw) ⟨b, rfl⟩,
        hdisj w hw' u v h (interior_subset (hT ▸ hw))]
    · exact hdisj w ((hq' w).2 hw) u' v' h' (hT' ▸ hw')
    · exact hne (he.trans he'.symm)
  · rcases hcases u v h with ⟨h, hT⟩ | ⟨-, hq'⟩
    exacts [hS.new u v h w (hT ▸ hw), hnew w ((hq' w).2 hw)]

end PaperLib.PerfectGraph
