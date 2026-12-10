/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Overshadowed
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.ConnectedSet.LocalOfMinimal
import Mathlib.Tactic.TypeStar

/-!
# Attachments of a connected set to a maximal striation

Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either, and let `L` be a maximal striation. This file states that
a connected set `F` off `L`, each of whose vertices has local neighbours in `V(L)`, has local
attachments in `V(L)`. The proof takes a smallest counterexample. Its attachments meet at most one
strip and contain no whole antirung, and a pair of nonadjacent attachments on a strip and an
antistrip would let `F` be added to a strip, against maximality.

## Main results

* `localForStriation_attachments_of_connected`: the connected set theorem for striations

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 9.5)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either, and let `(S, T)` be a maximal striation. Let `F` be a
connected set off the striation such that every vertex of `F` has local neighbours in the striation.
Then the attachments of `F` in the striation are local. This is statement 9.5 of Chudnovsky,
Robertson, Seymour and Thomas (2006). -/
theorem localForStriation_attachments_of_connected [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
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
  have hs : MaximalStriationHypotheses G S T := ⟨hG, hnoenl, hnoover, hnoovercompl, hL⟩
  suffices H : ∀ k : ℕ, ∀ F' : Set V, F'.ncard ≤ k → ConnectedLocalSet G S T F' →
      LocalForStriation G S T (attachments G F' (striationVertices S T)) by
    exact H F.ncard F le_rfl ⟨hFsub, hFconn, hFlocal⟩
  intro k
  induction k with
  | zero =>
    intro F' hk hF'
    refine localForStriation_of_smallerSubsetsLocal hs hF' ?_
    intro F'' _ hlt _
    exfalso
    omega
  | succ k ih =>
    intro F' hk hF'
    refine localForStriation_of_smallerSubsetsLocal hs hF' ?_
    intro F'' _ hlt hF''
    exact ih F'' (by omega) hF''

end PaperLib.PerfectGraph
