/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.NoEvenTrackOutcomes
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.SmallSeparation
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The two covering vertices cover all of `X`

Let `A` be a large component with no edge of `X`, and let `c₁, c₂` cover the edges of `X` that meet
`A`. This file separates `H` into `A` with `c₁, c₂` and the rest with `c₁, c₂`. By the theorem on
two-vertex separations, `c₁, c₂` are not in a common branch and they cover every edge of `X`.

## Main results

* `extend_cover`: the two vertices cover all of `X` and share no branch

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [DecidableEq W] [Fintype W] in
/-- Let `A` have at least three vertices, lie in no branch, and have only edges of `X` leaving it.
If no branch meets every edge of `X` and `c₁, c₂` cover the edges of `X` that meet `A`, then `c₁,
c₂` are not in a common branch and they cover all of `X`. -/
theorem extend_cover [Finite W] (H : SimpleGraph W) (hc3 : CyclicallyThreeConnected H)
    (X : Set (Sym2 W)) (hXE : X ⊆ H.edgeSet) (hnoB : ¬ SomeBranchMeetsAll H X)
    (A : Set W) (hlarge : 3 ≤ A.ncard)
    (hnoA : ¬ ∃ q : List W, IsBranch H q ∧ A ⊆ {v | v ∈ q})
    (hboundary : ∀ u ∈ A, ∀ v ∉ A, H.Adj u v → s(u, v) ∈ X)
    (c₁ c₂ : W)
    (hlocal : ∀ e ∈ X, (∃ v ∈ A, v ∈ e) → c₁ ∈ e ∨ c₂ ∈ e) :
    (¬ ∃ q : List W, IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q) ∧
      X ⊆ incidentEdges H c₁ ∪ incidentEdges H c₂ := by
  have := Fintype.ofFinite W
  classical
  let P : Set W := {c₁, c₂}
  let CV : Set W := A ∪ P
  let DV : Set W := Aᶜ ∪ P
  let C : H.Subgraph := (⊤ : H.Subgraph).induce CV
  let D : H.Subgraph := (⊤ : H.Subgraph).induce DV
  have hcross : ∀ u ∈ A, ∀ v ∉ A, H.Adj u v → u ∈ P ∨ v ∈ P := by
    intro u hu v hv huv
    rcases hlocal s(u, v) (hboundary u hu v hv huv) ⟨u, hu, by simp⟩ with h | h
    · rcases Sym2.mem_iff.mp h with h | h
      · exact Or.inl (Or.inl h.symm)
      · exact Or.inr (Or.inl h.symm)
    · rcases Sym2.mem_iff.mp h with h | h
      · exact Or.inl (Or.inr h.symm)
      · exact Or.inr (Or.inr h.symm)
  have hunion : C ⊔ D = ⊤ := by
    apply le_antisymm le_top
    constructor
    · intro w _
      by_cases hw : w ∈ A
      · exact Or.inl (Or.inl hw)
      · exact Or.inr (Or.inl hw)
    · intro u v huv
      by_cases hu : u ∈ A
      · by_cases hv : v ∈ A
        · exact Or.inl ⟨Or.inl hu, Or.inl hv, huv⟩
        · rcases hcross u hu v hv huv with huP | hvP
          · exact Or.inr ⟨Or.inr huP, Or.inl hv, huv⟩
          · exact Or.inl ⟨Or.inl hu, Or.inr hvP, huv⟩
      · by_cases hv : v ∈ A
        · rcases hcross v hv u hu huv.symm with hvP | huP
          · exact Or.inr ⟨Or.inl hu, Or.inr hvP, huv⟩
          · exact Or.inl ⟨Or.inr huP, Or.inl hv, huv⟩
        · exact Or.inr ⟨Or.inl hu, Or.inl hv, huv⟩
  have hPcard : P.ncard ≤ 2 := by
    calc
      P.ncard ≤ ({c₂} : Set W).ncard + 1 := Set.ncard_insert_le c₁ {c₂}
      _ = 2 := by simp
  have hcap : (C ⊓ D).verts.ncard ≤ 2 := by
    apply le_trans (Set.ncard_le_ncard (t := P) ?_ (Set.toFinite _)) hPcard
    intro w hw
    simp only [C, D, CV, DV, SimpleGraph.Subgraph.verts_inf, SimpleGraph.Subgraph.induce_verts,
      Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff] at hw
    rcases hw.1 with hwA | hwP
    · exact hw.2.resolve_left (not_not.mpr hwA)
    · exact hwP
  have hDne : D.verts ≠ Set.univ := by
    intro hD
    have hAP : A ⊆ P := by
      intro w hw
      have hwD : w ∈ D.verts := hD.symm ▸ Set.mem_univ w
      simp only [D, DV, SimpleGraph.Subgraph.induce_verts, Set.mem_union, Set.mem_compl_iff] at hwD
      exact hwD.resolve_left (not_not.mpr hw)
    have := Set.ncard_le_ncard hAP (Set.toFinite _)
    omega
  have hXD : ∀ e ∈ X, ∃ w ∈ D.verts, w ∈ e := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      by_cases hu : u ∈ A
      · rcases hlocal s(u, v) he ⟨u, hu, by simp⟩ with hc | hc
        · exact ⟨c₁, Or.inr (Or.inl rfl), hc⟩
        · exact ⟨c₂, Or.inr (Or.inr rfl), hc⟩
      · exact ⟨u, Or.inl hu, by simp⟩
  have hCfull : C.verts = Set.univ := by
    by_contra hCne
    rcases subgraph_le_branch_of_small_separation
      H hc3 C D hunion hcap hCne hDne with ⟨q, hq, hCV, _⟩ | ⟨q, hq, hDV, _⟩
    · exact hnoA ⟨q, hq, fun _ hw => hCV (Or.inl hw)⟩
    · apply hnoB
      refine ⟨q, hq, ?_⟩
      intro e he
      obtain ⟨w, hw, hwe⟩ := hXD e he
      exact ⟨w, hDV hw, hwe⟩
  have hglobal : ∀ e ∈ X, c₁ ∈ e ∨ c₂ ∈ e := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huC : u ∈ C.verts := hCfull.symm ▸ Set.mem_univ u
      simp only [C, CV, SimpleGraph.Subgraph.induce_verts, Set.mem_union] at huC
      rcases huC with huA | huP
      · exact hlocal _ he ⟨u, huA, by simp⟩
      · rcases huP with rfl | rfl
        · exact Or.inl (by simp)
        · exact Or.inr (by simp)
  constructor
  · rintro ⟨q, hq, hc₁, hc₂⟩
    apply hnoB
    refine ⟨q, hq, ?_⟩
    intro e he
    rcases hglobal e he with h | h
    · exact ⟨c₁, hc₁, h⟩
    · exact ⟨c₂, hc₂, h⟩
  · intro e he
    rcases hglobal e he with h | h
    · exact Or.inl ⟨hXE he, h⟩
    · exact Or.inr ⟨hXE he, h⟩

end PaperLib.PerfectGraph
