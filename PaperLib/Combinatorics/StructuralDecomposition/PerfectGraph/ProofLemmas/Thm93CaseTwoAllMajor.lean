/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm93CaseTwoLeaps
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm93CaseTwoSixOne
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Overshadowed

/-! The two branches of the all-major paragraph in 9.3. -/

@[expose] public section


namespace PaperLib.PerfectGraph.ProofLemmas.Thm93CaseTwoAllMajor

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Tracks PaperLib.PerfectGraph.Types.Tracks.SPGT
open PaperLib.PerfectGraph.Types.Appearances PaperLib.PerfectGraph.Types.Appearances.SPGT
open PaperLib.PerfectGraph.Types.Overshadowed PaperLib.PerfectGraph.Types.Overshadowed.SPGT
open PaperLib.PerfectGraph.Types.Knots PaperLib.PerfectGraph.Types.Knots.SPGT
open PaperLib.PerfectGraph.Types.RousselRubio PaperLib.PerfectGraph.Types.RousselRubio.SPGT
open PaperLib.PerfectGraph.ProofLemmas.Thm93Infrastructure
    PaperLib.PerfectGraph.ProofLemmas.Thm93CaseTwoCommon
open PaperLib.PerfectGraph.ProofLemmas.Thm93CaseTwoSaturated
    PaperLib.PerfectGraph.ProofLemmas.Thm93CaseTwoPairs
open PaperLib.PerfectGraph.ProofLemmas.Thm93CaseTwoLeaps

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- The saturation branch of the all-major paragraph of 9.3. -/
theorem saturated_case [Finite V]
    (G : SimpleGraph V) (hG : Berge G)
    (P₁ P₂ Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (hP₁len : pathLength P₁ = 1) (hP₂len : pathLength P₂ = 1)
    (hQlong : ¬ (pathLength Q₁ = 1 ∧ pathLength Q₂ = 1))
    (K : Set V) (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (F : Set V) (hFsub : F ⊆ Kᶜ) (hFconn : ConnectedSet G F)
    (hFattach : ¬ LocalForKnot G P₁ P₂ Q₁ Q₂ (attachments G F K))
    {n : ℕ} (H : SimpleGraph (Fin n)) (phi : H.lineGraph ≃g Gᶜ.induce K)
    (happ : IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K)
    (c₁ c₂ c₃ c₄ : Fin n) (N : Fin n → Set V)
    (hdict : KnotAppearanceDictionary Gᶜ H K phi Q₁ Q₂ x₁ y₁ x₂ y₂ b₁ a₁ b₂ a₂
      c₁ c₂ c₃ c₄ N)
    (hsat : SaturatesLineGraph H {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
      VertexComplete Gᶜ (↑(phi ⟨e, he⟩) : V) F}) :
    PairData G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ F := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hPcommon, hmiss1, hmiss2⟩ := saturated_common_sets G hG P₁ P₂ Q₁ Q₂
    a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hknot hP₁ hP₂ hQ₁ hQ₂ hP₁len hP₂len K hK
    F hFsub hFconn hFattach H phi happ c₁ c₂ c₃ c₄ N hdict hsat
  obtain ⟨_, d1q1, d1q2, _, _, dq, _, _, _, _, _, hcomp, _, _, _, _, n11, n12, _, _⟩ :=
    KnotLabels.knot_labels hknot hP₁ hP₂ hQ₁ hQ₂
  have ha1 := (PathBasics.isPathFrom_ends_mem hP₁).1
  have hb1 := (PathBasics.isPathFrom_ends_mem hP₁).2
  have hab := PathBasics.isPathFrom_ends_adj_of_length_one hP₁ hP₁len
  have hp1 := extend_antipath hQ₁ hab (d1q1 _ ha1) (d1q1 _ hb1) n11
  have hp2 := extend_antipath hQ₂ hab (d1q2 _ ha1) (d1q2 _ hb1) n12
  have haX := hPcommon (Or.inl ha1)
  have hbX := hPcommon (Or.inl hb1)
  have hQ1K : ∀ w ∈ Q₁, w ∈ K := by rw [hK]; exact fun _ hw => Or.inl (Or.inr hw)
  have hQ2K : ∀ w ∈ Q₂, w ∈ K := by rw [hK]; exact fun _ hw => Or.inr hw
  obtain ⟨⟨_, _, ho1, ho2⟩, _⟩ := PaperLib.PerfectGraph.Statements.S09.SPGT.thm_9_1 G hG _ _ _ _
      hknot
  have hleap : (∃ f ∈ F, ∃ g ∈ F, IsLeapForPath Gᶜ (b₁ :: (Q₁ ++ [a₁])) f g) ∨
      (∃ f ∈ F, ∃ g ∈ F, IsLeapForPath Gᶜ (b₁ :: (Q₂ ++ [a₁])) f g) := by
    by_cases hl1 : 3 ≤ pathLength Q₁
    · exact Or.inl (leap_on_long_antipath hG hFsub hFconn hp1 ho1 hl1 hQ1K haX hbX hmiss1)
    · have hl2 : 3 ≤ pathLength Q₂ := by
        obtain ⟨i, hi⟩ := ho1
        obtain ⟨j, hj⟩ := ho2
        omega
      exact Or.inr (leap_on_long_antipath hG hFsub hFconn hp2 ho2 hl2 hQ2K haX hbX hmiss2)
  have hpairs := pairs_from_long_leap hG hFsub hQ₁ hQ₂ ho1 ho2 hp1 hp2
    hQ1K hQ2K haX hbX dq hcomp hleap
  exact pair_of_complement_pairs hknot hP₁ hP₂ hQ₁ hQ₂ hK hFsub hPcommon hpairs

omit [DecidableEq V] [Fintype V] in
/-- **The nonsaturating use of 6.1 and its four-cycle dictionary.**

PAPER (proof of 9.3, printed p. 49): "If `X` does not saturate `L(H)` in `G̅`, then by (2)
we may apply 6.1. Since `Q₁` has length > 1 it follows that the last outcome of 6.1 holds,
and hence statement 3 of the theorem holds."

The conclusion records the edge between the two vertices in the last outcome of 6.1,
their neighbours on the other three paths, and their possible edges to the replaced path.
`conclusion_of_pair` supplies the odd path.  The saturating branch, including both leaps,
is proved in `saturated_case`.
-/
theorem nonsaturating_pair_gap [Finite V]
    (G : SimpleGraph V) (hG : Berge G)
    (P₁ P₂ Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (hP₁len : pathLength P₁ = 1) (hP₂len : pathLength P₂ = 1)
    (hQlong : ¬ (pathLength Q₁ = 1 ∧ pathLength Q₂ = 1))
    (K : Set V) (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (_hnoenl : ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)),
      IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ (Appears G J' ∨ Appears Gᶜ J'))
    (hnoover : ¬ ∃ (n' : ℕ) (H' : SimpleGraph (Fin n')) (K' : Set V)
      (psi : H'.lineGraph ≃g G.induce K'),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H' K' ∧ IsOvershadowedAppearance G H' K' psi)
    (hnoovercompl : ¬ ∃ (n' : ℕ) (H' : SimpleGraph (Fin n')) (K' : Set V)
      (psi : H'.lineGraph ≃g Gᶜ.induce K'),
      IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H' K' ∧ IsOvershadowedAppearance Gᶜ H' K' psi)
    (F : Set V) (hFsub : F ⊆ Kᶜ) (hFconn : ConnectedSet G F)
    (_hFattach : ¬ LocalForKnot G P₁ P₂ Q₁ Q₂ (attachments G F K))
    {n : ℕ} (H : SimpleGraph (Fin n)) (phi : H.lineGraph ≃g Gᶜ.induce K)
    (happ : IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K)
    (c₁ c₂ c₃ c₄ : Fin n) (N : Fin n → Set V)
    (hdict : KnotAppearanceDictionary Gᶜ H K phi Q₁ Q₂ x₁ y₁ x₂ y₂ b₁ a₁ b₂ a₂
      c₁ c₂ c₃ c₄ N)
    (hallmajor : ∀ f ∈ F, MajorForLineGraph Gᶜ H K phi f) :
    (¬ SaturatesLineGraph H {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
      VertexComplete Gᶜ (↑(phi ⟨e, he⟩) : V) F}) →
    PairData G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ F := by
  classical
  have := Fintype.ofFinite V
  intro hnotsat
  exact PaperLib.PerfectGraph.ProofLemmas.Thm93CaseTwoSixOne.nonsaturating_pair G hG P₁ P₂ Q₁ Q₂
    a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hknot hP₁ hP₂ hQ₁ hQ₂ hP₁len hP₂len hQlong K hK
    hnoover hnoovercompl F hFsub hFconn H phi happ c₁ c₂ c₃ c₄ N hdict hallmajor hnotsat

omit [DecidableEq V] [Fintype V] in
/-- The final paragraph of 9.3, split according to saturation of the common neighbours. -/
theorem all_major [Finite V]
    (G : SimpleGraph V) (hG : Berge G)
    (P₁ P₂ Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (hP₁len : pathLength P₁ = 1) (hP₂len : pathLength P₂ = 1)
    (hQlong : ¬ (pathLength Q₁ = 1 ∧ pathLength Q₂ = 1))
    (K : Set V) (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (hnoenl : ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)),
      IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ (Appears G J' ∨ Appears Gᶜ J'))
    (hnoover : ¬ ∃ (n' : ℕ) (H' : SimpleGraph (Fin n')) (K' : Set V)
      (psi : H'.lineGraph ≃g G.induce K'),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H' K' ∧ IsOvershadowedAppearance G H' K' psi)
    (hnoovercompl : ¬ ∃ (n' : ℕ) (H' : SimpleGraph (Fin n')) (K' : Set V)
      (psi : H'.lineGraph ≃g Gᶜ.induce K'),
      IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H' K' ∧ IsOvershadowedAppearance Gᶜ H' K' psi)
    (F : Set V) (hFsub : F ⊆ Kᶜ) (hFconn : ConnectedSet G F)
    (hFattach : ¬ LocalForKnot G P₁ P₂ Q₁ Q₂ (attachments G F K))
    {n : ℕ} (H : SimpleGraph (Fin n)) (phi : H.lineGraph ≃g Gᶜ.induce K)
    (happ : IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K)
    (c₁ c₂ c₃ c₄ : Fin n) (N : Fin n → Set V)
    (hdict : KnotAppearanceDictionary Gᶜ H K phi Q₁ Q₂ x₁ y₁ x₂ y₂ b₁ a₁ b₂ a₂
      c₁ c₂ c₃ c₄ N)
    (hallmajor : ∀ f ∈ F, MajorForLineGraph Gᶜ H K phi f) :
    Conclusion G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ K F := by
  classical
  have := Fintype.ofFinite V
  by_cases hsat : SaturatesLineGraph H {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
      VertexComplete Gᶜ (↑(phi ⟨e, he⟩) : V) F}
  · apply conclusion_of_pair
    exact saturated_case G hG P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂
      hknot hP₁ hP₂ hQ₁ hQ₂ hP₁len hP₂len hQlong K hK F hFsub hFconn hFattach
      H phi happ c₁ c₂ c₃ c₄ N hdict hsat
  · apply conclusion_of_pair
    exact nonsaturating_pair_gap G hG P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hknot hP₁ hP₂ hQ₁ hQ₂
      hP₁len hP₂len hQlong K hK hnoenl hnoover hnoovercompl F hFsub hFconn hFattach
      H phi happ c₁ c₂ c₃ c₄ N hdict hallmajor hsat
end PaperLib.PerfectGraph.ProofLemmas.Thm93CaseTwoAllMajor
