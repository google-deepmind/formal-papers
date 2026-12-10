/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Complement
import Mathlib.Tactic.TypeStar

/-!
# Checking balance one component at a time

This file shows that a pair `(A, B)` is balanced as soon as every pair made of a component of `A`
and an anticomponent of `B` is balanced. An odd path between nonadjacent vertices of `B` with
interior in `A` has its ends in one anticomponent and its interior in one component, and the same
holds for antipaths. The fact is used at the end of the proof that a loose skew partition gives a
balanced skew partition.

## Main results

* `balanced_of_components`: componentwise balance gives balance

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
/-- The interior of a path is a connected set of vertices. -/
private theorem connectedSet_interior {G : SimpleGraph V} {p : List V}
    (hp : IsPathList G p) : ConnectedSet G {x : V | x ∈ interior p} := by
  by_cases h3 : 3 ≤ p.length
  · exact
        connectedSet_setOf_mem_of_isPathList
      (isPathFrom_interior hp h3).1
  · have hnil : interior p = [] := by
      have hl := length_interior p
      exact List.eq_nil_of_length_eq_zero (by omega)
    intro a b
    rw [hnil] at a
    exact absurd a.2 (by simp)

/-- A connected subset of `A` meeting a component `C` of `A` is contained in `C`. -/
private theorem subset_component {G : SimpleGraph V} {A S C : Set V}
    (hS : ConnectedSet G S) (hSA : S ⊆ A) (hC : IsComponent G A C)
    {x : V} (hxS : x ∈ S) (hxC : x ∈ C) : S ⊆ C := by
  have hcon : ConnectedSet G (C ∪ S) :=
    connectedSet_union hC.2.1 hS
      (Or.inl ⟨x, hxC, hxS⟩)
  have heq : C ∪ S = C :=
    hC.2.2 (C ∪ S) Set.subset_union_left (Set.union_subset hC.1 hSA) hcon
  intro y hy
  have : y ∈ C ∪ S := Or.inr hy
  rwa [heq] at this

/-- The path half of the statement, for an arbitrary graph; the antipath half is this
statement in `Ḡ` with the two sides interchanged. -/
private theorem clause_one [Finite V] {G : SimpleGraph V} {A B : Set V} (hA : A.Nonempty)
    (h : ∀ A' B' : Set V, IsComponent G A A' → IsAnticomponent G B B' →
      Balanced G A' B') :
    ∀ (u v : V) (p : List V), u ∈ B → v ∈ B → ¬ G.Adj u v → IsPathFrom G p u v →
      (∀ x ∈ interior p, x ∈ A) → ¬ Odd (pathLength p) := by
  classical
  have := Fintype.ofFinite V
  intro u v p hu hv hnadj hp hint hodd
  have hlen1 : 1 ≤ pathLength p := by
    obtain ⟨k, hk⟩ := hodd; omega
  have hne : u ≠ v := isPathFrom_ends_ne hp hlen1
  obtain ⟨B₁, hB₁, huB₁⟩ :=
    exists_isComponent_mem Gᶜ B hu
  obtain ⟨B₂, hB₂, hvB₂⟩ :=
    exists_isComponent_mem Gᶜ B hv
  have hBB : B₁ = B₂ := by
    by_contra hc
    exact anticomplete_of_isComponent Gᶜ hB₁
        hB₂ hc
      huB₁ hvB₂ ⟨hne, hnadj⟩
  have huB₂ : u ∈ B₂ := hBB ▸ huB₁
  by_cases hS : ({x : V | x ∈ interior p}).Nonempty
  · obtain ⟨w, hw⟩ := hS
    obtain ⟨A', hA', hwA'⟩ :=
      exists_isComponent_mem G A (hint w hw)
    have hsub : {x : V | x ∈ interior p} ⊆ A' :=
      subset_component (connectedSet_interior hp.isPathList) (fun x hx => hint x hx) hA' hw hwA'
    exact (h A' B₂ hA' hB₂).1 u v p huB₂ hvB₂ hnadj hp (fun x hx => hsub hx) hodd
  · obtain ⟨a, ha⟩ := hA
    obtain ⟨A', hA', -⟩ :=
      exists_isComponent_mem G A ha
    refine (h A' B₂ hA' hB₂).1 u v p huB₂ hvB₂ hnadj hp (fun x hx => ?_) hodd
    exact absurd (⟨x, hx⟩ : ({x : V | x ∈ interior p}).Nonempty) hS

/-- If `A` and `B` are nonempty and every pair made of a component of `A` and an anticomponent of
`B` is balanced, then `(A, B)` is balanced. -/
theorem balanced_of_components [Finite V] {G : SimpleGraph V} {A B : Set V}
    (hA : A.Nonempty) (hB : B.Nonempty)
    (h : ∀ A' B' : Set V, IsComponent G A A' → IsAnticomponent G B B' →
      Balanced G A' B') :
    Balanced G A B := by
  classical
  have := Fintype.ofFinite V
  have h' : ∀ B' A' : Set V, IsComponent Gᶜ B B' → IsAnticomponent Gᶜ A A' →
      Balanced Gᶜ B' A' := by
    intro B' A' hB' hA'
    have hA'' : IsComponent G A A' := by rwa [IsAnticomponent, compl_compl] at hA'
    exact balanced_compl.mpr (h A' B' hA'' hB')
  refine ⟨clause_one hA h, ?_⟩
  intro u v q hu hv hadj hq hint
  refine clause_one (G := Gᶜ) (A := B) (B := A) hB h' u v q hu hv ?_ hq hint
  intro hc
  exact ((SimpleGraph.compl_adj G u v).mp hc).2 hadj

end PaperLib.PerfectGraph
