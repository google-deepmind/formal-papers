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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.MinimalConnector.Trichotomy
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.NoLongAntihole.ThreeSets.SpiderCase
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.NoLongAntihole.ThreeSets.ThroughPathCase
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.NoLongAntihole.ThreeSets.TriangleLegsCase
import Mathlib.Tactic.TypeStar

/-!
# A vertex complete to two of three complete sets

Let `G` be in `F₁₁`, and let `X₁, X₂, X₃` be disjoint, nonempty and anticonnected sets that are
pairwise complete. Let `F` be a connected set outside them that contains an `Xᵢ`-complete vertex for
each `i`. This file shows that some vertex of `F` is complete to two of the three sets. Suppose not,
and take a smallest connected subset of `F` that still contains an `Xᵢ`-complete vertex for each
`i`. By the result on minimal connectors it is a spider, a triangle with legs, or a through-path,
and the other files in this folder rule out each shape.

## Main results

* `exists_vertex_complete_to_two_of_three`: a vertex complete to two of the sets

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 24.4)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
/-- Packages three disjoint, nonempty, anticonnected, pairwise complete sets into a `Fin 3`-indexed
family with the corresponding properties. -/
private theorem fin3_family_of_three_sets {G : SimpleGraph V} {X₁ X₂ X₃ : Set V}
    (hd₁₂ : Disjoint X₁ X₂) (hd₁₃ : Disjoint X₁ X₃) (hd₂₃ : Disjoint X₂ X₃)
    (hne₁ : X₁.Nonempty) (hne₂ : X₂.Nonempty) (hne₃ : X₃.Nonempty)
    (ha₁ : AnticonnectedSet G X₁) (ha₂ : AnticonnectedSet G X₂) (ha₃ : AnticonnectedSet G X₃)
    (hc₁₂ : G.IsCompleteBetween X₁ X₂) (hc₁₃ : G.IsCompleteBetween X₁ X₃)
    (hc₂₃ : G.IsCompleteBetween X₂ X₃) :
    let X : Fin 3 → Set V := ![X₁, X₂, X₃]
    (∀ l₁ l₂ : Fin 3, l₁ ≠ l₂ → Disjoint (X l₁) (X l₂)) ∧
    (∀ l : Fin 3, (X l).Nonempty) ∧
    (∀ l : Fin 3, AnticonnectedSet G (X l)) ∧
    (∀ l₁ l₂ : Fin 3, l₁ ≠ l₂ → G.IsCompleteBetween (X l₁) (X l₂)) := by
  intro X
  have hcompsymm : ∀ A B : Set V, G.IsCompleteBetween A B → G.IsCompleteBetween B A :=
    fun _ _ h _ hb _ ha => (h ha hb).symm
  refine ⟨fun l₁ l₂ hl => ?_, fun l => ?_, fun l => ?_, fun l₁ l₂ hl => ?_⟩
  · fin_cases l₁ <;> fin_cases l₂ <;> first
      | exact absurd rfl hl | exact hd₁₂ | exact hd₁₃ | exact hd₂₃
      | exact hd₁₂.symm | exact hd₁₃.symm | exact hd₂₃.symm
  · fin_cases l <;> assumption
  · fin_cases l <;> assumption
  · fin_cases l₁ <;> fin_cases l₂ <;> first
      | exact absurd rfl hl | exact hc₁₂ | exact hc₁₃ | exact hc₂₃
      | exact hcompsymm _ _ hc₁₂ | exact hcompsymm _ _ hc₁₃ | exact hcompsymm _ _ hc₂₃

/-- Let `G` be in `F₁₁`, and let `X₁, X₂, X₃` be disjoint, nonempty, anticonnected and pairwise
complete. If a connected set `F` outside them contains an `Xᵢ`-complete vertex for each `i`, then
some vertex of `F` is complete to two of the three sets. This is statement 24.4 of Chudnovsky,
Robertson, Seymour and Thomas (2006). -/
theorem exists_vertex_complete_to_two_of_three [Finite V] (G : SimpleGraph V) (hG : InF11 G)
    (X₁ X₂ X₃ : Set V)
    (hd₁₂ : Disjoint X₁ X₂) (hd₁₃ : Disjoint X₁ X₃) (hd₂₃ : Disjoint X₂ X₃)
    (hne₁ : X₁.Nonempty) (hne₂ : X₂.Nonempty) (hne₃ : X₃.Nonempty)
    (ha₁ : AnticonnectedSet G X₁) (ha₂ : AnticonnectedSet G X₂)
    (ha₃ : AnticonnectedSet G X₃)
    (hc₁₂ : G.IsCompleteBetween X₁ X₂) (hc₁₃ : G.IsCompleteBetween X₁ X₃)
    (hc₂₃ : G.IsCompleteBetween X₂ X₃)
    (F : Set V) (hF : F ⊆ (X₁ ∪ X₂ ∪ X₃)ᶜ) (hFconn : ConnectedSet G F)
    (hF₁ : ∃ f ∈ F, VertexComplete G f X₁)
    (hF₂ : ∃ f ∈ F, VertexComplete G f X₂)
    (hF₃ : ∃ f ∈ F, VertexComplete G f X₃) :
    ∃ f ∈ F,
      (VertexComplete G f X₁ ∧ VertexComplete G f X₂) ∨
      (VertexComplete G f X₁ ∧ VertexComplete G f X₃) ∨
      (VertexComplete G f X₂ ∧ VertexComplete G f X₃) := by
  classical
  by_contra hcon
  have hnotwo : ∀ f ∈ F, ¬ (VertexComplete G f X₁ ∧ VertexComplete G f X₂) ∧
      ¬ (VertexComplete G f X₁ ∧ VertexComplete G f X₃) ∧
      ¬ (VertexComplete G f X₂ ∧ VertexComplete G f X₃) := fun f hf =>
    ⟨fun h => hcon ⟨f, hf, Or.inl h⟩, fun h => hcon ⟨f, hf, Or.inr (Or.inl h)⟩,
      fun h => hcon ⟨f, hf, Or.inr (Or.inr h)⟩⟩
  let X : Fin 3 → Set V := ![X₁, X₂, X₃]
  obtain ⟨hXdisj, hXne, hXanti, hXcomp⟩ :=
    fin3_family_of_three_sets hd₁₂ hd₁₃ hd₂₃ hne₁ hne₂ hne₃ ha₁ ha₂ ha₃ hc₁₂ hc₁₃ hc₂₃
  have hmemF : (fun S : Set V => S ⊆ F ∧ ConnectedSet G S ∧
      ∀ l : Fin 3, ∃ w ∈ S, VertexComplete G w (X l)) F :=
    ⟨subset_rfl, hFconn, fun l => by fin_cases l <;> assumption⟩
  obtain ⟨S, ⟨hSF, hSconn, hSmeet⟩, hSmin⟩ := exists_min_nat
    (fun S : Set V => S ⊆ F ∧ ConnectedSet G S ∧ ∀ l : Fin 3, ∃ w ∈ S, VertexComplete G w (X l))
    Set.ncard ⟨F, hmemF⟩
  have hFXS : ∀ w ∈ S, ∀ l : Fin 3, w ∉ X l := fun w hw l => by
    have hw' : w ∉ X₁ ∪ X₂ ∪ X₃ := hF (hSF hw)
    fin_cases l
    · exact fun h => hw' (Or.inl (Or.inl h))
    · exact fun h => hw' (Or.inl (Or.inr h))
    · exact fun h => hw' (Or.inr h)
  have hnoS : ∀ w ∈ S, ∀ l₁ l₂ : Fin 3, l₁ ≠ l₂ →
      ¬ (VertexComplete G w (X l₁) ∧ VertexComplete G w (X l₂)) := by
    rintro w hw l₁ l₂ hl ⟨h1, h2⟩
    obtain ⟨n12, n13, n23⟩ := hnotwo w (hSF hw)
    fin_cases l₁ <;> fin_cases l₂ <;> first
      | exact hl rfl
      | exact n12 ⟨h1, h2⟩ | exact n13 ⟨h1, h2⟩ | exact n23 ⟨h1, h2⟩
      | exact n12 ⟨h2, h1⟩ | exact n13 ⟨h2, h1⟩ | exact n23 ⟨h2, h1⟩
  have hSminimal : ∀ S' : Set V, S' ⊆ S → ConnectedSet G S' →
      (∀ l : Fin 3, ∃ w ∈ S', VertexComplete G w (X l)) → S.ncard ≤ S'.ncard :=
    fun S' hsub hconn hmeet => hSmin S' ⟨hsub.trans hSF, hconn, hmeet⟩
  rcases spider_or_triangleLegs_or_throughPath G S
      (fun l => {w : V | VertexComplete G w (X l)}) hSconn hSmeet hnoS hSminimal with
    ⟨v, u, P, hsp⟩ | ⟨v, u, P, hsp⟩ | ⟨i, j, k, P, a, b, hsp⟩
  · exact false_of_spider G hG X hXdisj hXanti hXcomp S v u P hsp
  · exact false_of_triangleLegs G hG X hXdisj hXanti hXcomp S hFXS v u P hsp
  · exact false_of_throughPath G hG X hXdisj hXne hXanti hXcomp S hFXS hnoS i j k P a b hsp

end PaperLib.PerfectGraph
