/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.CyclicallyThreeConnected
import Mathlib.Tactic.TypeStar

/-!
# A track through a component

Let `H` be cyclically 3-connected and `S` a set of at least two vertices. A vertex `v` outside `S`
lies in a component of the rest of the graph, and that component has at least two attachments in
`S`. This file shows that some track joins two distinct vertices of `S`, has at least one interior
vertex, and has its interior outside `S`. It walks inside the component between neighbours of two
attachments.

## Main results

* `exists_two_attachments_track`: the track

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*}

/-- **A track between two attachments of a connected set, with interior inside it.** -/
private theorem exists_track_through_connected {H : SimpleGraph W} {F : Set W}
    (hF : ConnectedSet H F) {u₁ u₂ f₁ f₂ : W}
    (hf₁ : f₁ ∈ F) (hf₂ : f₂ ∈ F) (hu₁ : u₁ ∉ F) (hu₂ : u₂ ∉ F) (hne : u₁ ≠ u₂)
    (ha₁ : H.Adj u₁ f₁) (ha₂ : H.Adj u₂ f₂) :
    ∃ P : List W, IsTrackFrom H P u₁ u₂ ∧ 2 ≤ trackLength P ∧
      (∀ w ∈ trackInterior P, w ∈ F) := by
  classical
  obtain ⟨p⟩ := hF ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩
  -- a *path* of `H.induce F` from `f₁` to `f₂`
  obtain ⟨q, hqpath⟩ := p.toPath
  set L : List W := q.support.map Subtype.val with hLdef
  have hLmem : ∀ w ∈ L, w ∈ F := by
    intro w hw
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hw
    exact x.2
  have hLnd : L.Nodup := hqpath.support_nodup.map Subtype.val_injective
  have hLne : L ≠ [] := by
    rw [hLdef]
    cases hcase : q.support with
    | nil => exact absurd hcase q.support_ne_nil
    | cons x t => simp
  have hLhead : L.head? = some f₁ := by
    rw [hLdef, List.head?_map, List.head?_eq_some_head q.support_ne_nil,
      SimpleGraph.Walk.head_support]
    rfl
  have hLlast : L.getLast? = some f₂ := by
    rw [hLdef, List.getLast?_map, List.getLast?_eq_some_getLast q.support_ne_nil,
      SimpleGraph.Walk.getLast_support]
    rfl
  have hLchain : List.IsChain H.Adj L := by
    rw [hLdef, List.isChain_map]
    exact q.isChain_adj_support
  -- assemble `u₁ :: L ++ [u₂]`
  have hheadapp : (L ++ [u₂]).head? = some f₁ := by rw [List.head?_append, hLhead]; rfl
  have hlastapp : (L ++ [u₂]).getLast? = some u₂ := by
    rw [List.getLast?_append_of_ne_nil _ (by simp)]; simp
  have hu₁L : u₁ ∉ L := fun h => hu₁ (hLmem u₁ h)
  have hu₂L : u₂ ∉ L := fun h => hu₂ (hLmem u₂ h)
  refine ⟨u₁ :: (L ++ [u₂]), ⟨⟨by simp, ?_, ?_⟩, rfl, ?_⟩, ?_, ?_⟩
  · -- `Nodup`
    refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hLnd, List.nodup_singleton _, ?_⟩⟩
    · intro hcon
      rcases List.mem_append.mp hcon with h | h
      · exact hu₁L h
      · exact hne (List.mem_singleton.mp h)
    · intro x hx y hy
      rw [List.mem_singleton] at hy
      rintro rfl
      exact hu₂L (hy ▸ hx)
  · -- adjacency along the list
    refine List.isChain_iff_getElem.mp (List.isChain_cons.mpr ⟨?_, ?_⟩)
    · intro y hy
      rw [Option.mem_def, hheadapp] at hy
      rw [← Option.some_injective _ hy]
      exact ha₁
    · refine List.isChain_append.mpr ⟨hLchain, List.isChain_singleton _, ?_⟩
      intro x hx y hy
      rw [Option.mem_def, hLlast] at hx
      rw [Option.mem_def, List.head?_singleton] at hy
      rw [← Option.some_injective _ hx, ← Option.some_injective _ hy]
      exact ha₂.symm
  · -- last vertex
    rw [List.getLast?_cons_of_ne_nil (by simp), hlastapp]
  · -- length
    have : 1 ≤ L.length := List.length_pos_iff.mpr hLne
    simp only [trackLength, List.length_cons, List.length_append]
    omega
  · -- interior
    intro w hw
    have hw' : w ∈ (L ++ [u₂]).dropLast := hw
    rw [List.dropLast_concat] at hw'
    exact hLmem w hw'

/-- Let `H` be cyclically 3-connected, `S` a set of at least two vertices, and `v ∉ S`. Then there
are distinct `u₁, u₂ ∈ S` and a track from `u₁` to `u₂` of length at least two whose interior avoids
`S`. -/
theorem exists_two_attachments_track [Finite W] {H : SimpleGraph W}
    (hc3 : CyclicallyThreeConnected H) (S : Set W) (hS : 2 ≤ S.ncard) {v : W} (hv : v ∉ S) :
    ∃ (u₁ u₂ : W) (P : List W), u₁ ∈ S ∧ u₂ ∈ S ∧ u₁ ≠ u₂ ∧
      IsTrackFrom H P u₁ u₂ ∧ 2 ≤ trackLength P ∧ (∀ w ∈ trackInterior P, w ∉ S) := by
  have := Fintype.ofFinite W
  classical
  obtain ⟨F, hF, hvF⟩ := exists_isComponent_mem H Sᶜ hv
  have hFS : ∀ w ∈ F, w ∉ S := fun w hw => hF.1 hw
  have hcard : 2 ≤ {w ∈ S | ∃ f ∈ F, H.Adj f w}.ncard :=
    two_attachments_of_component hc3 S F hF ⟨v, hvF⟩ hS
  obtain ⟨u₁, hu₁Att, u₂, hu₂Att, hne⟩ :=
    (Set.one_lt_ncard (s := {w ∈ S | ∃ f ∈ F, H.Adj f w}) (Set.toFinite _)).mp (by omega)
  obtain ⟨hu₁S, f₁, hf₁F, hadj₁⟩ := hu₁Att
  obtain ⟨hu₂S, f₂, hf₂F, hadj₂⟩ := hu₂Att
  obtain ⟨P, hP, hPlen, hPint⟩ :=
    exists_track_through_connected hF.2.1 hf₁F hf₂F (fun h => hFS u₁ h hu₁S)
      (fun h => hFS u₂ h hu₂S) hne hadj₁.symm hadj₂.symm
  exact ⟨u₁, u₂, P, hu₁S, hu₂S, hne, hP, hPlen, fun w hw => hFS w (hPint w hw)⟩

end PaperLib.PerfectGraph
