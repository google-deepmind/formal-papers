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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.NoAnticomponentAD
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# No component with attachments in `A ∪ C` or `B ∪ D`

Let `(A, B, C, D)` be a maximal cube in a graph `G` in `F₅`, where `G` admits no balanced skew
partition. Let `F` be the set of minor vertices and `Y` the set of major vertices outside the cube.
This file shows that no component of `F` has all its attachments in `A ∪ C` or all in `B ∪ D`. It
follows from the result on anticomponents of `Y` applied to the complement, since the complement of
a maximal cube is a maximal cube and minor vertices become major.

## Main results

* `false_of_component_attachments_ac_or_bd`: no such component

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-! ### The `(A,B,C,D) ↦ (B,A,D,C)` symmetry -/

/-- Reordering the union of the four cube sides preserves the set. -/
private theorem union4_comm (A B C D : Set V) : B ∪ A ∪ D ∪ C = A ∪ B ∪ C ∪ D := by
  ext x; simp only [Set.mem_union]; tauto

/-- A minor vertex for `(A, B, C, D)` is minor for `(B, A, D, C)`. -/
private theorem minorForCube_swap' {G : SimpleGraph V} {A B C D : Set V} {v : V}
    (h : MinorForCube G A B C D v) : MinorForCube G B A D C v := by
  have hKeq := union4_comm A B C D
  obtain ⟨hv, hsub, hcomp⟩ := h
  refine ⟨by rw [hKeq]; exact hv, ?_, ?_⟩
  · rw [hKeq]
    rcases hsub with h | h | h | h
    · exact Or.inl (fun x hx => (h hx).symm)
    · exact Or.inr (Or.inl (fun x hx => (h hx).symm))
    · exact Or.inr (Or.inr (Or.inr (fun x hx => h hx)))
    · exact Or.inr (Or.inr (Or.inl (fun x hx => h hx)))
  · rw [hKeq]
    exact hcomp.symm

/-- A major vertex for `(A, B, C, D)` is major for `(B, A, D, C)`. -/
theorem majorForCube_swap {G : SimpleGraph V} {A B C D : Set V} {v : V}
    (h : MajorForCube G A B C D v) : MajorForCube G B A D C v := by
  have hKeq := union4_comm A B C D
  obtain ⟨hv, hsup, hanti⟩ := h
  refine ⟨by rw [hKeq]; exact hv, ?_, ?_⟩
  · rw [hKeq]
    rcases hsup with h | h | h | h
    · exact Or.inl (fun x hx => h hx.symm)
    · exact Or.inr (Or.inl (fun x hx => h hx.symm))
    · exact Or.inr (Or.inr (Or.inr (fun x hx => h hx)))
    · exact Or.inr (Or.inr (Or.inl (fun x hx => h hx)))
  · rw [hKeq]
    exact hanti.symm

/-- If `(A, B, C, D)` is a maximal cube, so is `(B, A, D, C)`. -/
theorem maximalCube_swap {G : SimpleGraph V} {A B C D : Set V} (h : MaximalCube G A B C D) :
    MaximalCube G B A D C := by
  refine ⟨isCube_swap h.1, ?_⟩
  intro A' B' C' D' hcube' hB hA hD hC
  obtain ⟨e1, e2, e3, e4⟩ := h.2 B' A' D' C' (isCube_swap hcube') hA hB hC hD
  exact ⟨e2, e1, e4, e3⟩

/-! ### A major vertex of `G` is a minor vertex of `Gᶜ` -/

/-- For a cube `(A, B, C, D)` of `G`, a major vertex is minor for the cube `(D, C, A, B)` of `Gᶜ`.
-/
theorem minorForCube_compl {G : SimpleGraph V} {A B C D : Set V} (hcube : IsCube G A B C D)
    {v : V} (h : MajorForCube G A B C D v) : MinorForCube Gᶜ D C A B v := by
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, -⟩, -, -⟩ := hcube
  obtain ⟨hv, hsup, hanti⟩ := h
  have hKeq : D ∪ C ∪ A ∪ B = A ∪ B ∪ C ∪ D := by ext u; simp only [Set.mem_union]; tauto
  have hv' : v ∉ D ∪ C ∪ A ∪ B := by rw [hKeq]; exact hv
  have hnb : ∀ u : V, u ∈ A ∪ B ∪ C ∪ D →
      (u ∈ Gᶜ.neighborSet v ∩ (D ∪ C ∪ A ∪ B) ↔ u ∉ G.neighborSet v ∩ (A ∪ B ∪ C ∪ D)) := by
    intro u hu
    rw [hKeq]
    constructor
    · rintro ⟨hadj, -⟩ ⟨hadj', -⟩
      exact hadj.2 hadj'
    · intro hcon
      exact ⟨⟨fun he => hv (by rw [he]; exact hu), fun hadj => hcon ⟨hadj, hu⟩⟩, hu⟩
  have hmemK : ∀ u : V, u ∈ Gᶜ.neighborSet v ∩ (D ∪ C ∪ A ∪ B) → u ∈ A ∪ B ∪ C ∪ D := by
    intro u hu
    rw [← hKeq]
    exact hu.2
  refine ⟨hv', ?_, ?_⟩
  · rcases hsup with hs | hs | hs | hs
    · -- `A ∪ B ⊆ X`, so `X' ⊆ D ∪ C`
      refine Or.inl (fun u hu => ?_)
      have huK := hmemK u hu
      have hux := (hnb u huK).mp hu
      rcases huK with ((hh | hh) | hh) | hh
      · exact absurd (hs (Or.inl hh)) hux
      · exact absurd (hs (Or.inr hh)) hux
      · exact Or.inr hh
      · exact Or.inl hh
    · -- `C ∪ D ⊆ X`, so `X' ⊆ A ∪ B`
      refine Or.inr (Or.inl (fun u hu => ?_))
      have huK := hmemK u hu
      have hux := (hnb u huK).mp hu
      rcases huK with ((hh | hh) | hh) | hh
      · exact Or.inl hh
      · exact Or.inr hh
      · exact absurd (hs (Or.inl hh)) hux
      · exact absurd (hs (Or.inr hh)) hux
    · -- `A ∪ D ⊆ X`, so `X' ⊆ C ∪ B`
      refine Or.inr (Or.inr (Or.inr (fun u hu => ?_)))
      have huK := hmemK u hu
      have hux := (hnb u huK).mp hu
      rcases huK with ((hh | hh) | hh) | hh
      · exact absurd (hs (Or.inl hh)) hux
      · exact Or.inr hh
      · exact Or.inl hh
      · exact absurd (hs (Or.inr hh)) hux
    · -- `B ∪ C ⊆ X`, so `X' ⊆ D ∪ A`
      refine Or.inr (Or.inr (Or.inl (fun u hu => ?_)))
      have huK := hmemK u hu
      have hux := (hnb u huK).mp hu
      rcases huK with ((hh | hh) | hh) | hh
      · exact Or.inr hh
      · exact absurd (hs (Or.inl hh)) hux
      · exact absurd (hs (Or.inr hh)) hux
      · exact Or.inl hh
  · -- the `SimpleGraph.IsCompleteBetween` clause is the
    -- `SimpleGraph.IsAntiCompleteBetween` clause of `MajorForCube`
    intro s hs t ht
    have hsK : s ∈ A ∪ B ∪ C ∪ D := hmemK s hs.1
    have htK : t ∈ A ∪ B ∪ C ∪ D := hmemK t ht.1
    have hsAD : s ∈ (A ∪ D) \ (G.neighborSet v ∩ (A ∪ B ∪ C ∪ D)) := by
      refine ⟨?_, (hnb s hsK).mp hs.1⟩
      rcases hs.2 with hh | hh
      · exact Or.inr hh
      · exact Or.inl hh
    have htBC : t ∈ (B ∪ C) \ (G.neighborSet v ∩ (A ∪ B ∪ C ∪ D)) := by
      refine ⟨?_, (hnb t htK).mp ht.1⟩
      rcases ht.2 with hh | hh
      · exact Or.inr hh
      · exact Or.inl hh
    have hst : s ≠ t := by
      intro he
      rcases hsAD.1 with hh | hh
      · rcases htBC.1 with hh' | hh'
        · exact Set.disjoint_left.mp dAB hh (by rw [he]; exact hh')
        · exact Set.disjoint_left.mp dAC hh (by rw [he]; exact hh')
      · rcases htBC.1 with hh' | hh'
        · exact Set.disjoint_left.mp dBD hh' (by rw [← he]; exact hh)
        · exact Set.disjoint_left.mp dCD hh' (by rw [← he]; exact hh)
    exact ⟨hst, hanti hsAD htBC⟩

/-- For a cube `(A, B, C, D)` of `G`, a vertex that is major for the cube `(D, C, A, B)` of `Gᶜ` is
minor for the cube of `G`. -/
theorem minorForCube_of_compl {G : SimpleGraph V} {A B C D : Set V} (hcube : IsCube G A B C D)
    {v : V} (h : MajorForCube Gᶜ D C A B v) : MinorForCube G A B C D v := by
  have hcube' : IsCube Gᶜ D C A B := isCube_compl hcube
  have h1 : MinorForCube Gᶜᶜ B A D C v := minorForCube_compl hcube' h
  rw [compl_compl] at h1
  exact minorForCube_swap' h1

/-! ### No component with attachments in `A ∪ C` or `B ∪ D` -/

/-- Let `(A, B, C, D)` be a maximal cube in a graph `G` in `F₅`, where `G` admits no balanced skew
partition. Let `F` be the set of minor vertices and `Y` the set of major vertices outside the cube.
Then no component of `F` has all its attachments in `A ∪ C`, and none has all its attachments in `B
∪ D`. -/
theorem false_of_component_attachments_ac_or_bd [Finite V] {G : SimpleGraph V} {A B C D F : Set V}
    (hG : InF5 G) (hno : ¬ AdmitsBalancedSkewPartition G)
    (hcube : MaximalCube G A B C D)
    (hFdef : F = {v : V | MinorForCube G A B C D v}) (hFne : F.Nonempty)
    (F₁ : Set V) (hF₁ : IsComponent G F F₁)
    (hatt : (∀ w ∈ attachments G F₁ (A ∪ B ∪ C ∪ D), w ∈ A ∪ C) ∨
      (∀ w ∈ attachments G F₁ (A ∪ B ∪ C ∪ D), w ∈ B ∪ D)) :
    False := by
  classical
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, -⟩, -, -⟩ := hcube.1
  have hFmin : ∀ v ∈ F, MinorForCube G A B C D v := by intro v hv; rw [hFdef] at hv; exact hv
  have hFK : ∀ v ∈ F, v ∉ A ∪ B ∪ C ∪ D := fun v hv => (hFmin v hv).1
  have hGc : InF5 Gᶜ := inF5_compl.mpr hG
  have hnoc : ¬ AdmitsBalancedSkewPartition Gᶜ := fun hc =>
    hno (admitsBalancedSkewPartition_compl.mp hc)
  have hcubec : MaximalCube Gᶜ D C A B := maximalCube_compl hcube
  -- `F` is the set of majors of the complementary cube
  have hYdef : F = {v : V | MajorForCube Gᶜ D C A B v} := by
    ext v
    constructor
    · intro hv
      exact majorForCube_compl hcube.1 (hFmin v hv)
    · intro hv
      rw [hFdef]
      exact minorForCube_of_compl hcube.1 hv
  have hanti : IsAnticomponent Gᶜ F F₁ := by
    unfold IsAnticomponent
    rw [compl_compl]
    exact hF₁
  -- the two cases
  rcases hatt with hAC | hBD
  · -- attachments ⊆ `A ∪ C`, i.e. `F₁` is complete in `Gᶜ` to `D ∪ B = A' ∪ D'`
    refine false_of_anticomponent_complete_ad hGc hnoc hcubec hYdef hFne F₁ hanti ?_
    intro f hf u hu
    have hfF : f ∈ F := hF₁.1 hf
    have hfK : f ∉ A ∪ B ∪ C ∪ D := hFK f hfF
    have huK : u ∈ A ∪ B ∪ C ∪ D := by
      rcases hu with hh | hh
      · exact Or.inr hh
      · exact Or.inl (Or.inl (Or.inr hh))
    refine ⟨fun he => hfK (by rw [he]; exact huK), fun hadjG => ?_⟩
    have hatt' : u ∈ attachments G F₁ (A ∪ B ∪ C ∪ D) := ⟨huK, f, hf, hadjG.symm⟩
    rcases hu with hh | hh
    · rcases hAC u hatt' with h' | h'
      · exact Set.disjoint_left.mp dAD h' hh
      · exact Set.disjoint_left.mp dCD h' hh
    · rcases hAC u hatt' with h' | h'
      · exact Set.disjoint_left.mp dAB h' hh
      · exact Set.disjoint_left.mp dBC.symm h' hh
  · -- attachments ⊆ `B ∪ D`; use the swapped complementary cube `(C, D, B, A)`
    have hcubec' : MaximalCube Gᶜ C D B A := maximalCube_swap hcubec
    have hYdef' : F = {v : V | MajorForCube Gᶜ C D B A v} := by
      rw [hYdef]
      ext v
      exact ⟨fun hv => majorForCube_swap hv, fun hv => majorForCube_swap hv⟩
    refine false_of_anticomponent_complete_ad hGc hnoc hcubec' hYdef' hFne F₁ hanti ?_
    intro f hf u hu
    have hfF : f ∈ F := hF₁.1 hf
    have hfK : f ∉ A ∪ B ∪ C ∪ D := hFK f hfF
    have huK : u ∈ A ∪ B ∪ C ∪ D := by
      rcases hu with hh | hh
      · exact Or.inl (Or.inr hh)
      · exact Or.inl (Or.inl (Or.inl hh))
    refine ⟨fun he => hfK (by rw [he]; exact huK), fun hadjG => ?_⟩
    have hatt' : u ∈ attachments G F₁ (A ∪ B ∪ C ∪ D) := ⟨huK, f, hf, hadjG.symm⟩
    rcases hu with hh | hh
    · rcases hBD u hatt' with h' | h'
      · exact Set.disjoint_left.mp dBC h' hh
      · exact Set.disjoint_left.mp dCD.symm h' hh
    · rcases hBD u hatt' with h' | h'
      · exact Set.disjoint_left.mp dAB.symm h' hh
      · exact Set.disjoint_left.mp dAD.symm h' hh

end PaperLib.PerfectGraph
