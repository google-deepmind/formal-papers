/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.CliqueNumber
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.StableSetColouring
import Mathlib.Tactic.TypeStar

/-!
# Colouring with a stable set meeting all maximum cliques

Let `S` be a nonempty stable set meeting every maximum clique of `K`, and suppose `K` minus `S` is
perfect. The clique number of `K` minus `S` is one less than that of `K`, so it can be coloured with
one colour fewer. Giving `S` the last colour colours `K` with as many colours as its clique number.
This file proves this.

## Main results

* `colorable_cliqueNum_of_transversal`: the colouring

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- If `S` is a stable set meeting every maximum clique of `K` and `K` restricted to the
complement of `S` is perfect, then `K` can be coloured with as many colours as its clique number. -/
theorem colorable_cliqueNum_of_transversal
    {V : Type*} [Finite V]
    (K : SimpleGraph V) (S : Set V)
    (hSstable : K.IsIndepSet S)
    (hperfect : (K.induce Sᶜ).IsPerfect)
    (hhits : ∀ Q : Finset V, K.IsClique (↑Q : Set V) → Q.card = K.cliqueNum →
      ∃ q : V, q ∈ Q ∧ q ∈ S) :
    K.Colorable K.cliqueNum := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨Q, hQR, hQclique, hQcard⟩ :=
    exists_clique_card_eq_cliqueNum K Sᶜ
  have hclique_le : (K.induce Sᶜ).cliqueNum ≤ K.cliqueNum := by
    rw [← hQcard]
    exact SimpleGraph.IsClique.card_le_cliqueNum (tc := hQclique)
  have hclique_ne : (K.induce Sᶜ).cliqueNum ≠ K.cliqueNum := by
    intro heq
    obtain ⟨q, hqQ, hqS⟩ := hhits Q hQclique (hQcard.trans heq)
    exact (hQR hqQ) hqS
  have hclique_lt : (K.induce Sᶜ).cliqueNum < K.cliqueNum :=
    lt_of_le_of_ne hclique_le hclique_ne
  obtain ⟨cR⟩ :=
    colorable_cliqueNum_of_isPerfect (K.induce Sᶜ) hperfect
  let Y : Set V := Set.univ
  let S' : Set Y := {y | (y : V) ∈ S}
  have hS' : (K.induce Y).IsIndepSet S' := by
    intro a ha b hb hab
    exact hSstable ha hb (fun h => hab (Subtype.ext h))
  let lift (y : Y) (hy : y ∉ S') : (Sᶜ : Set V) :=
    ⟨y.1, by simpa [S'] using hy⟩
  have hcY : (K.induce Y).Colorable ((K.induce Sᶜ).cliqueNum + 1) :=
    colorable_add_one_of_indepSet K Y Sᶜ S' hS' cR lift (by
      intro a b ha hb hab
      exact hab)
  have hcK : K.Colorable ((K.induce Sᶜ).cliqueNum + 1) :=
    SimpleGraph.Colorable.of_hom (SimpleGraph.induceUnivIso K).symm.toHom hcY
  exact hcK.mono (Nat.succ_le_iff.mpr hclique_lt)

end PaperLib.PerfectGraph
