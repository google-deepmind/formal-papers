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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm95Body

/-  Proof of statement 9.5 of Chudnovsky-Robertson-Seymour-Thomas,
    *The Strong Perfect Graph Theorem*.  Reproduces the printed proof
    (printed pp. 52–53) step for step, through
    `PaperLib.PerfectGraph.ProofLemmas.Thm95Body`. -/

@[expose] public section


namespace PaperLib.PerfectGraph.Statements.S09

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Tracks PaperLib.PerfectGraph.Types.Tracks.SPGT
open PaperLib.PerfectGraph.Types.Appearances PaperLib.PerfectGraph.Types.Appearances.SPGT
open PaperLib.PerfectGraph.Types.Overshadowed PaperLib.PerfectGraph.Types.Overshadowed.SPGT
open PaperLib.PerfectGraph.Types.Knots PaperLib.PerfectGraph.Types.Knots.SPGT
open PaperLib.PerfectGraph.Types.BasicClasses PaperLib.PerfectGraph.Types.BasicClasses.SPGT
open PaperLib.PerfectGraph.Types.Decompositions PaperLib.PerfectGraph.Types.Decompositions.SPGT
open PaperLib.PerfectGraph.ProofLemmas

namespace SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]


omit [DecidableEq V] [Fintype V] in
/-- **9.5** (printed p. 52)

PAPER: *"Let `G` be Berge, such that there is no appearance in `G` or in `Ḡ` of any
`K₄`-enlargement, and there is no overshadowed appearance of `K₄` in `G` or in `Ḡ`.  Let `L`
be a maximal striation in `G`.  Let `F ⊆ V(G) \ V(L)` be connected, such that for each
`f ∈ F`, the set of its neighbours in `V(L)` is local with respect to `L`.  Then the set of
attachments of `F` in `V(L)` is local with respect to `L`."*

Notes on the transcription.

* *"`F ⊆ V(G) \ V(L)` be connected"* is `F ⊆ (V(L))ᶜ` together with `Core.ConnectedSet`,
  which follows the paper in counting `∅` as connected.
* *"The set of attachments of `F` in `V(L)`"* is `Appearances.attachments G F (V(L))`, i.e.
  `{k ∈ V(L) | k has a neighbour in F}`. -/
theorem thm_9_5 [Finite V] (G : SimpleGraph V) (hG : Berge G)
    (hnoenl : ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)),
      IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ (Appears G J' ∨ Appears Gᶜ J'))
    (hnoover : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V)
      (φ : H.lineGraph ≃g G.induce K'),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance G H K' φ)
    (hnoovercompl : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V)
      (φ : H.lineGraph ≃g Gᶜ.induce K'),
      IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance Gᶜ H K' φ)
    (m n : ℕ) (S : Fin m → Set V × Set V × Set V) (T : Fin n → Set V × Set V × Set V)
    (hL : MaximalStriation G S T)
    (F : Set V) (hFsub : F ⊆ (striationVertices S T)ᶜ) (hFconn : ConnectedSet G F)
    (hFlocal : ∀ f ∈ F,
      LocalForStriation G S T (G.neighborSet f ∩ striationVertices S T)) :
    LocalForStriation G S T (attachments G F (striationVertices S T)) := by
  classical
  have := Fintype.ofFinite V
  -- PAPER: *"Let `L` have strips `Sᵢ = (Aᵢ, Cᵢ, Bᵢ)` and antistrips `Tⱼ = (Xⱼ, Zⱼ, Yⱼ)`."*
  have hs : Thm95Body.Setup G S T := ⟨hG, hnoenl, hnoover, hnoovercompl, hL⟩
  -- PAPER: *"Suppose not, and choose a counterexample `F` with `F` minimal."*  Choosing a
  -- minimal counterexample is induction on `|F|`: every strictly smaller admissible
  -- configuration inside `F` is already known to have local attachments.
  suffices H : ∀ k : ℕ, ∀ F' : Set V, F'.ncard ≤ k → Thm95Body.Cand G S T F' →
      LocalForStriation G S T (attachments G F' (striationVertices S T)) by
    exact H F.ncard F le_rfl ⟨hFsub, hFconn, hFlocal⟩
  intro k
  induction k with
  | zero =>
    intro F' hk hF'
    refine Thm95Body.local_of_minimal hs hF' ?_
    intro F'' _ hlt _
    exfalso
    omega
  | succ k ih =>
    intro F' hk hF'
    refine Thm95Body.local_of_minimal hs hF' ?_
    intro F'' _ hlt hF''
    exact ih F'' (by omega) hF''


end SPGT

end PaperLib.PerfectGraph.Statements.S09
