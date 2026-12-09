/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Tracks
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Appearances
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Prisms
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Decompositions
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S07.Thm_7_3
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.HyperprismFromPrism
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PrismSymmetry
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm105Endgame
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm105Setup

/-!
# Section 10 — The even prism

The six numbered statements 10.1–10.6 of Chudnovsky–Robertson–Seymour–Thomas,
*The Strong Perfect Graph Theorem* (published/Annals version, printed pages 56–63).

All the defined terms used here are imported and never restated: *prism* / *form a prism*,
*even prism*, *saturates*, *major*, *local* (with respect to a prism) come from
`PaperLib.PerfectGraph.Types.Prisms`; *attachment* / *appearance* / *(non)degenerate appearance*
from
`PaperLib.PerfectGraph.Types.Appearances`; *Berge*, *connected set*, *path*, *length*, *interior*
from
`PaperLib.PerfectGraph.Types.Core`; *proper 2-join* and *balanced skew partition* from
`PaperLib.PerfectGraph.Types.Decompositions`.

Encoding conventions:

* the paper's indices `1,2,3` are `0,1,2 : Fin 3`, so `R₁,R₂,R₃` is a family
  `R : Fin 3 → List V` and `a₁,a₂,a₃` is `a : Fin 3 → V` (this matches `Prisms`);
* a path is the list of its vertices in order, and `V(P)` for such a list `P` is
  `{v | v ∈ P}`; "a path in `F`" is a path of `G` all of whose vertices lie in `F`;
* `K` is the vertex set of the prism, i.e. `V(R₁) ∪ V(R₂) ∪ V(R₃)`, and
  `F ⊆ V(G) \ V(K)` is `F ⊆ Kᶜ`;
* "there is a nondegenerate appearance of `K₄` in `G`" is spelled out at each use as
  `∃ n (H : SimpleGraph (Fin n)) (K' : Set V), IsAppearance G K₄ H K' ∧
   NondegenerateAppearance K₄ H`, where `K₄` is `(⊤ : SimpleGraph (Fin 4))`;
* "the only edges between `X` and `Y` are …" is rendered as: every edge between `X` and `Y`
  is one of the listed ones (the listed ones being asserted separately as conjuncts).
-/

@[expose] public section


namespace PaperLib.PerfectGraph.Statements.S10

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Tracks PaperLib.PerfectGraph.Types.Tracks.SPGT
open PaperLib.PerfectGraph.Types.Appearances PaperLib.PerfectGraph.Types.Appearances.SPGT
open PaperLib.PerfectGraph.Types.Prisms PaperLib.PerfectGraph.Types.Prisms.SPGT
open PaperLib.PerfectGraph.Types.Decompositions PaperLib.PerfectGraph.Types.Decompositions.SPGT

namespace SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]


omit [DecidableEq V] [Fintype V] in
/-- **10.5** (printed p. 59), introduced by *"The next result is a close relative of 7.5."*

PAPER: *"Let `G` be Berge, such that there is no nondegenerate appearance of `K₄` in `G`.  If
there is an even prism `K` in `G`, such that some vertex of `G` is major with respect to `K`,
then `G` admits a balanced skew partition."*

The even prism and the major vertex are named rather than existentially quantified, which is
the same statement. -/
theorem thm_10_5 [Finite V] (G : SimpleGraph V) (hG : Berge G)
    (hK4 : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (a b : Fin 3 → V) (R₁ R₂ R₃ : List V) (v : V)
    (hprism : IsEvenPrism G a b R₁ R₂ R₃)
    (hv : MajorForPrism G a b v) :
    AdmitsBalancedSkewPartition G := by
  have := Fintype.ofFinite V
  classical
  let R₀ : Fin 3 → List V := ![R₁, R₂, R₃]
  have hprism₀ : IsEvenPrism G a b (R₀ 0) (R₀ 1) (R₀ 2) := by
    simpa [R₀] using hprism
  obtain ⟨α, β, R, Y, hgood, hmin, hmax⟩ :=
    PaperLib.PerfectGraph.ProofLemmas.Thm105Setup.exists_optimal_choice
      G a b R₀ v hprism₀ hv
  obtain ⟨hchosen, hYne, hYanti, hYmajor⟩ := hgood
  have hYoutside : ∀ i : Fin 3, ∀ x ∈ R i, x ∉ Y := by
    intro i x hxR hxY
    apply PaperLib.PerfectGraph.ProofLemmas.Thm105Setup.major_not_mem_evenPrism
      G α β R hchosen x (hYmajor x hxY)
    fin_cases i
    exacts [Or.inl (Or.inl hxR), Or.inl (Or.inr hxR), Or.inr hxR]
  have hlength : ∀ i : Fin 3, 1 < pathLength (R i) := by
    intro i
    have hlist :=
      PaperLib.PerfectGraph.ProofLemmas.HyperprismFromPrism.formPrism_two_le_length hchosen.1 i
    have hpos : 1 ≤ pathLength (R i) := by
      simp only [pathLength]
      omega
    have heven : Even (pathLength (R i)) := by
      fin_cases i
      exacts [hchosen.2.1, hchosen.2.2.1, hchosen.2.2.2]
    obtain ⟨k, hk⟩ := heven
    omega
  have hsat : SaturatesPrism α β {x : V | VertexComplete G x Y} :=
    PaperLib.PerfectGraph.Statements.S07.SPGT.thm_7_3 G hG Y hYanti α β
      (R 0) (R 1) (R 2) hchosen.1 (hYoutside 0) (hYoutside 1)
      (hYoutside 2) (hlength 0) (hlength 1) (hlength 2) hYmajor
  have hαpairs :=
    PaperLib.PerfectGraph.ProofLemmas.Thm105Setup.two_members_of_saturated_triple
      α {x : V | VertexComplete G x Y} hsat.1
  have hβpairs :=
    PaperLib.PerfectGraph.ProofLemmas.Thm105Setup.two_members_of_saturated_triple
      β {x : V | VertexComplete G x Y} hsat.2
  obtain ⟨i, hαi, hβi⟩ : ∃ i : Fin 3,
      VertexComplete G (α i) Y ∧ VertexComplete G (β i) Y := by
    rcases hαpairs with hα01 | hα02 | hα12 <;>
      rcases hβpairs with hβ01 | hβ02 | hβ12
    · exact ⟨0, hα01.1, hβ01.1⟩
    · exact ⟨0, hα01.1, hβ02.1⟩
    · exact ⟨1, hα01.2, hβ12.1⟩
    · exact ⟨0, hα02.1, hβ01.1⟩
    · exact ⟨0, hα02.1, hβ02.1⟩
    · exact ⟨2, hα02.2, hβ12.2⟩
    · exact ⟨1, hα12.1, hβ01.2⟩
    · exact ⟨2, hα12.2, hβ02.2⟩
    · exact ⟨1, hα12.1, hβ12.1⟩
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 i
  let α' : Fin 3 → V := fun j ↦ α (σ j)
  let β' : Fin 3 → V := fun j ↦ β (σ j)
  let R' : Fin 3 → List V := fun j ↦ R (σ j)
  have hσ0 : σ 0 = i := by simp [σ]
  have heven : ∀ j : Fin 3, Even (pathLength (R j)) := by
    intro j
    fin_cases j
    exacts [hchosen.2.1, hchosen.2.2.1, hchosen.2.2.2]
  have hprism' : IsEvenPrism G α' β' (R' 0) (R' 1) (R' 2) := by
    refine ⟨?_, heven (σ 0), heven (σ 1), heven (σ 2)⟩
    exact PaperLib.PerfectGraph.ProofLemmas.PrismSymmetry.formPrism_perm hchosen.1 σ
  have hYmajor' : ∀ y ∈ Y, MajorForPrism G α' β' y := by
    intro y hy
    exact (PaperLib.PerfectGraph.ProofLemmas.PrismSymmetry.majorForPrism_perm σ).mpr
      (hYmajor y hy)
  have hmax' : ∀ Z : Set V, Y ⊆ Z → AnticonnectedSet G Z →
      (∀ z ∈ Z, MajorForPrism G α' β' z) → Z = Y := by
    intro Z hYZ hZanti hZmajor
    apply hmax Z hYZ hZanti
    intro z hz
    exact (PaperLib.PerfectGraph.ProofLemmas.PrismSymmetry.majorForPrism_perm σ).mp
      (hZmajor z hz)
  have hmin' : ∀ (a' b' : Fin 3 → V) (Q : Fin 3 → List V) (Z : Set V),
      PaperLib.PerfectGraph.ProofLemmas.Thm105Setup.GoodChoice G a' b' Q Z →
        PaperLib.PerfectGraph.ProofLemmas.Thm105Setup.triangleCompleteCount G α' β' Y ≤
          PaperLib.PerfectGraph.ProofLemmas.Thm105Setup.triangleCompleteCount G a' b' Z := by
    intro a' b' Q Z hgood'
    rw [show PaperLib.PerfectGraph.ProofLemmas.Thm105Setup.triangleCompleteCount G α' β' Y =
        PaperLib.PerfectGraph.ProofLemmas.Thm105Setup.triangleCompleteCount G α β Y by
      exact PaperLib.PerfectGraph.ProofLemmas.Thm105Setup.triangleCompleteCount_perm G α β Y σ]
    exact hmin a' b' Q Z hgood'
  have hsat' : SaturatesPrism α' β' {x : V | VertexComplete G x Y} :=
    (PaperLib.PerfectGraph.ProofLemmas.PrismSymmetry.saturatesPrism_perm σ).mpr hsat
  have hα0 : VertexComplete G (α' 0) Y := by
    change VertexComplete G (α (σ 0)) Y
    rwa [hσ0]
  have hβ0 : VertexComplete G (β' 0) Y := by
    change VertexComplete G (β (σ 0)) Y
    rwa [hσ0]
  exact PaperLib.PerfectGraph.ProofLemmas.Thm105Endgame.endgame G hG hK4 α' β' R' Y
    hprism' hYne hYanti hYmajor' hmax' hmin' hsat' hα0 hβ0


end SPGT

end PaperLib.PerfectGraph.Statements.S10
