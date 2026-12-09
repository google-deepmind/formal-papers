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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Overshadowed
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Knots
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.BasicClasses
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Decompositions
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S09.Thm_9_1
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S09.Thm_9_5
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S04.Thm_4_1
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S04.Thm_4_2
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm96Assembly
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm96Body

/-  Proof of the 9.6 leaf `MaximalStriationForcesThm96Conclusion`: the body of the printed
    proof of 9.6 (claims (1), (2), (3) and the closing paragraph), assembled in the paper's
    own order from `PaperLib.PerfectGraph.ProofLemmas.Thm96Body`. -/

@[expose] public section


namespace PaperLib.PerfectGraph.ProofLemmas.MaximalStriationForcesThm96Conclusion

open PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Tracks.SPGT
open PaperLib.PerfectGraph.Types.Appearances.SPGT
open PaperLib.PerfectGraph.Types.Overshadowed.SPGT
open PaperLib.PerfectGraph.Types.Knots.SPGT
open PaperLib.PerfectGraph.Types.BasicClasses.SPGT
open PaperLib.PerfectGraph.Types.Decompositions.SPGT

theorem maximalStriationForcesThm96Conclusion
    {V : Type*} [Finite V]
    (G : SimpleGraph V)
    (hG : Berge G)
    (hnoenl : ¬ ∃ (k : ℕ) (J' : SimpleGraph (Fin k)),
      IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧
        (Appears G J' ∨ Appears Gᶜ J'))
    (hnoover : ¬ ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (K' : Set V)
      (φ : H.lineGraph ≃g G.induce K'),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧
        IsOvershadowedAppearance G H K' φ)
    (hnoovercompl : ¬ ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (K' : Set V)
      (φ : H.lineGraph ≃g Gᶜ.induce K'),
      IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K' ∧
        IsOvershadowedAppearance Gᶜ H K' φ)
    (hcard : 8 ≤ Nat.card V)
    (m n : ℕ)
    (S : Fin m → Set V × Set V × Set V)
    (T : Fin n → Set V × Set V × Set V)
    (hmax : MaximalStriation G S T)
    (M N : Set V)
    (hpartition : M ∪ N = (striationVertices S T)ᶜ)
    (hdisjoint : Disjoint M N)
    (hMlocal : ∀ v ∈ M,
      LocalForStriation G S T (G.neighborSet v ∩ striationVertices S T))
    (hNresolves : ∀ v ∈ N,
      ResolvesStriation G S T (G.neighborSet v ∩ striationVertices S T)) :
    IsDoubleSplitGraph G ∨
      AdmitsBalancedSkewPartition G ∨
      (AdmitsProper2Join G ∨ AdmitsProper2Join Gᶜ) ∨
      (¬ Appears G (⊤ : SimpleGraph (Fin 4)) ∧
        ¬ Appears Gᶜ (⊤ : SimpleGraph (Fin 4))) := by
  classical
  have := Fintype.ofFinite V
  -- The standing hypotheses at the point where the printed proof reaches claim (1).
  have hsetup : Thm96Body.Setup G S T M N :=
    ⟨hG, hnoenl, hnoover, hnoovercompl, hcard, hmax, hpartition, hdisjoint,
      hMlocal, hNresolves⟩
  change Thm96Assembly.Concl G
  -- PAPER: *"(1) If there exists `f ∈ N` with a nonneighbour in `V(S₁) ∪ ⋯ ∪ V(S_m)` then the
  -- theorem holds."*
  by_cases hc1 : ∃ f ∈ N, ∃ u ∈ (⋃ i : Fin m, stripVertices (S i)), ¬ G.Adj f u
  · exact Thm96Body.claim1 hsetup hc1
  · -- PAPER: *"… and by taking complements, that `M` is anticomplete to
    -- `V(T₁) ∪ ⋯ ∪ V(T_n)`."*  This is claim (1) read in `Ḡ` with the strips and the
    -- antistrips — and hence `M` and `N` — exchanged.
    by_cases hc1' : ∃ f ∈ M, ∃ u ∈ (⋃ j : Fin n, stripVertices (T j)), ¬ Gᶜ.Adj f u
    · exact Thm96Assembly.concl_compl
        (Thm96Body.claim1 (Thm96Body.setup_compl hsetup) hc1')
    · -- PAPER: *"From (1) we may assume that `N` is complete to `V(S₁) ∪ ⋯ ∪ V(S_m)`, and by
      -- taking complements, that `M` is anticomplete to `V(T₁) ∪ ⋯ ∪ V(T_n)`."*
      have hbal : Thm96Body.Balanced G S T M N := by
        push Not at hc1 hc1'
        refine ⟨hc1, fun f hf u hu hadj => ?_⟩
        exact ((SimpleGraph.compl_adj G f u).mp (hc1' f hf u hu)).2 hadj
      rcases Set.eq_empty_or_nonempty M with hM | hM
      · rcases Set.eq_empty_or_nonempty N with hN | hN
        -- PAPER: *"(3) If `M, N` are both empty then the theorem holds."*
        · exact Thm96Body.claim3 hsetup hbal hM hN
        -- PAPER: *"From (2) and (3), and taking complements if necessary, we may assume that
        -- `N` is empty and `M` is nonempty."*  Here it is `M` that is empty, so the closing
        -- paragraph is run in `Ḡ`.
        · exact Thm96Assembly.concl_compl
            (Thm96Body.closing (Thm96Body.setup_compl hsetup)
              (Thm96Body.balanced_compl hsetup hbal) hM hN)
      · rcases Set.eq_empty_or_nonempty N with hN | hN
        -- PAPER: the closing paragraph, *"`N` is empty and `M` is nonempty"*.
        · exact Thm96Body.closing hsetup hbal hN hM
        -- PAPER: *"(2) If `M, N` are both nonempty then the theorem holds."*
        · exact Thm96Body.claim2 hsetup hbal hM hN

end PaperLib.PerfectGraph.ProofLemmas.MaximalStriationForcesThm96Conclusion
