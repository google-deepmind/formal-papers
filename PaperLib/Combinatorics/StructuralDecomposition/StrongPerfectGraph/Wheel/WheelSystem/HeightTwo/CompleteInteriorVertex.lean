/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.HoleAntiholeMeet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.CenterHole
import Mathlib.Tactic.TypeStar

/-!
# A complete interior vertex

In the setting of the proof of the height-two theorem, let `P` be a path from `x₀` to `x₁` through
`A`. This file shows that `z` is `Y`-complete if some internal vertex `w` of `P` is
`Y ∪ {x₂}`-complete. Otherwise there is an antihole through `z`, `y`, `x₂` and `w`. It has length at
least five and shares at least three vertices with the hole `z-P`, which is impossible.

## Main results

* `HeightTwoCounterexample.complete_z_of_interior_complete`: `z` is `Y`-complete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {z x₀ x₁ x₂ y w : V} {Y A : Set V}

/-- In the setting of `HeightTwoCounterexample`, let `P` be a path from `x₀` to `x₁` with interior
in `A`. If some internal vertex of `P` is `Y`-complete and adjacent to `x₂`, then `z` is
`Y`-complete. -/
theorem HeightTwoCounterexample.complete_z_of_interior_complete [Finite V]
    (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y) {P : List V} (hP : IsPathFrom G P x₀ x₁)
    (hPA : ∀ w ∈ interior P, w ∈ A) (hw : w ∈ interior P) (hwY : VertexComplete G w Y)
    (h2w : G.Adj x₂ w) : VertexComplete G z Y := by
  by_contra hzY
  have hwA := hPA w hw
  -- The vertex `x₂` is complete to `Y \ {y}`, and so it is not adjacent to `y`.
  have h20 := h.complete_or_complete.resolve_right hzY
  have h2y := h.not_adj_of_complete_sdiff h20
  -- Take an antipath `R` from `x₂` to `w` with interior in `{x₀, x₁}`. Then `y-R-z` is an antipath.
  obtain ⟨R, hR, hRX⟩ := h.anticonnectedSet_pair.exists_antipath_interior_in h.not_complete_pair_x2
    (h.not_complete_pair hwA)
  have hyR : ∀ a ∈ R, a ≠ x₂ → G.Adj y a := fun a ha ha2 => by
    rcases hR.eq_or_eq_or_mem_interior ha with rfl | rfl | ha
    exacts [(ha2 rfl).elim, (hwY y h.hub_mem).symm, h.complete_pair_of_mem h.hub_mem a (hRX a ha)]
  have hzR : ∀ a ∈ R, a ≠ w → G.Adj z a := fun a ha haw => by
    rcases hR.eq_or_eq_or_mem_interior ha with rfl | rfl | ha
    exacts [h.adj_x2, (haw rfl).elim, h.complete_pair_z a (hRX a ha)]
  have hy2 : y ≠ x₂ := ne_of_mem_of_not_mem h.hub_mem h.x2_notMem_hub
  have hzw : z ≠ w := (ne_of_mem_of_not_mem hwA h.z_notMem).symm
  have hS : IsAntipathFrom G (y :: (R ++ [z])) y z :=
    hR.cons_concat ⟨hy2, fun hy2 => h2y hy2.symm⟩ ⟨hzw, h.not_adj_z w hwA⟩
      (fun hc => hc.2 h.hub_adj.symm) h.hub_adj.ne' (fun a ha ha2 hc => hc.2 (hyR a ha ha2))
      fun a ha haw hc => hc.2 (hzR a ha haw)
  -- An antipath from `y` to `z` through `Y \ {y}` closes it to an antihole. Three vertices of this
  -- antihole lie on the hole `z-P`, namely `z`, `w` and one of `x₀` and `x₁`.
  obtain ⟨Q, hQ, hQY⟩ := h.anticonnected.exists_antipath_from_mem h.hub_mem hzY
  have hint : ∀ {a}, a ∈ R → a ∈ interior (y :: (R ++ [z])) := fun ha => by
    rwa [interior_cons_append_singleton]
  have hR3 := hR.three_le_length_of_adj h2w
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ (interior_ne_nil hR3)
  have hrP : r ∈ P := (hRX r hr).elim (fun h0 => h0 ▸ hP.ends_mem.1) fun h1 =>
    h1 ▸ hP.ends_mem.2
  obtain ⟨hC, hC6⟩ := h.isHoleList_cons hP hPA
  refine false_of_antihole_meets_hole h.inF7.toInF6 h.hub_adj.symm hQ hQY hS
    (by grind)
    (fun a ha b hb => ?_) hC (by omega) hzw
    (fun he => (List.nodup_cons.mp hC.nodup).1 (he ▸ hrP))
    (hR.mem_interior_iff.mp hr).2.2.symm
    ⟨List.mem_cons_self, Or.inl hQ.ends_mem.2⟩
    ⟨List.mem_cons_of_mem _ (interior_subset hw), Or.inr (hint hR.ends_mem.2)⟩
    ⟨List.mem_cons_of_mem _ hrP, Or.inr (hint (interior_subset hr))⟩
  rw [interior_cons_append_singleton] at ha
  rcases hR.eq_or_eq_or_mem_interior ha with rfl | rfl | ha
  exacts [h20 b hb, hwY b hb.1, (h.complete_pair_of_mem hb.1 a (hRX a ha)).symm]

end PaperLib.PerfectGraph
