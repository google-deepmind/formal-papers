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
import TauCeti.Combinatorics.SimpleGraph.Maps
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.InducedInjection
import Mathlib.Tactic.TypeStar

/-!
# The classes are closed under induced subgraphs

Each of the classes `F₁, …, F₇` is defined by the Berge condition and by forbidding certain induced
subgraphs of the graph or its complement. Such conditions pass to induced subgraphs. This is used to
apply an induction inside an induced subgraph.

## Main results

* `inF7_induce`: `F₇` is closed under induced subgraphs

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {S : Set V}

private theorem hf : Function.Injective (Subtype.val : ↥S → V) := Subtype.val_injective

/-! ### The individual conditions -/

/-- An induced subgraph of `G|S` is an induced subgraph of `G`. -/
private theorem exists_induce_iso {α : Type*} {H : SimpleGraph α}
    (h : ∃ K : Set ↥S, Nonempty ((G.induce S).induce K ≃g H)) :
    ∃ K : Set V, Nonempty (G.induce K ≃g H) := by
  obtain ⟨K, ⟨e⟩⟩ := h
  exact ⟨(Subtype.val : ↥S → V) '' K,
    ⟨((inducedImageIso hf (fun _ _ => SimpleGraph.induce_adj) K).symm).trans e⟩⟩

private theorem inF1_induce (h : InF1 G) : InF1 (G.induce S) := by
  refine ⟨h.1.induce S, ?_⟩
  intro n H hH hex
  exact h.2 n H hH (exists_induce_iso hex)

private theorem inF2_induce (h : InF2 G) : InF2 (G.induce S) := by
  obtain ⟨hB, hF1, hF1c, hK⟩ := h
  refine ⟨hB.induce S, inF1_induce hF1, ?_, ?_⟩
  · have := @inF1_induce V Gᶜ S hF1c
    rwa [SimpleGraph.induce_compl] at this
  · rintro hex
    exact hK (exists_induce_iso hex)

private theorem inF3_induce (h : InF3 G) : InF3 (G.induce S) := by
  refine ⟨h.1.induce S, ?_⟩
  intro n H hH
  refine ⟨fun hex => (h.2 n H hH).1 (exists_induce_iso hex), fun hex => (h.2 n H hH).2 ?_⟩
  obtain ⟨K, ⟨e⟩⟩ := hex
  rw [← SimpleGraph.induce_compl] at e
  exact ⟨(Subtype.val : ↥S → V) '' K, ⟨((inducedImageIso hf (fun _ _ => SimpleGraph.induce_adj)
      K).symm).trans e⟩⟩

private theorem inF4_induce (h : InF4 G) : InF4 (G.induce S) := by
  refine ⟨inF3_induce h.1, ?_⟩
  rintro ⟨a, b, R₁, R₂, R₃, hp⟩
  exact h.2 ⟨_, _, _, _, _, isEvenPrism_map hf (fun _ _ => SimpleGraph.induce_adj) hp⟩

private theorem inF5_induce (h : InF5 G) : InF5 (G.induce S) := by
  refine ⟨inF4_induce h.1, ?_, ?_⟩
  · rintro ⟨a, b, P₁, P₂, P₃, hp⟩
    exact h.2.1 ⟨_, _, _, _, _, isLongPrism_map hf (fun _ _ => SimpleGraph.induce_adj) hp⟩
  · rintro ⟨a, b, P₁, P₂, P₃, hp⟩
    rw [← SimpleGraph.induce_compl] at hp
    exact h.2.2 ⟨_, _, _, _, _, isLongPrism_map hf (fun _ _ => SimpleGraph.induce_adj) hp⟩

private theorem inF6_induce (h : InF6 G) : InF6 (G.induce S) := by
  refine ⟨inF5_induce h.1, ?_⟩
  rintro ⟨a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄, hd⟩
  exact h.2 ⟨_, _, _, _, _, _, _, _, isDoubleDiamond_map hf (fun _ _ => SimpleGraph.induce_adj) hd⟩

/-- If `G` is in `F₇`, then every induced subgraph of `G` is in `F₇`. -/
theorem inF7_induce (h : InF7 G) (S : Set V) : InF7 (G.induce S) := by
  refine ⟨inF6_induce h.1, ?_, ?_⟩
  · rintro ⟨C, Y, hw⟩
    exact h.2.1 ⟨_, _, isOddWheel_map hf (fun _ _ => SimpleGraph.induce_adj) hw⟩
  · rintro ⟨C, Y, hw⟩
    rw [← SimpleGraph.induce_compl] at hw
    exact h.2.2 ⟨_, _, isOddWheel_map hf (fun _ _ => SimpleGraph.induce_adj) hw⟩

end PaperLib.PerfectGraph
