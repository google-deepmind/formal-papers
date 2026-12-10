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
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.MinimumImperfect.TwoJoin.EvenMarkerPalette
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.MinimumImperfect.TwoJoin.OddMarkerPalette
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.MinimumImperfect.TwoJoin.OneSidePalette
import Mathlib.Tactic.TypeStar

/-!
# Controlled colourings of a side of a 2-join

Let `K` be a graph containing a set `X` and a path `P` from `p_A` to `p_B` off `X`, where `p_A` sees
exactly the vertices of `A ⊆ X`, `p_B` sees exactly those of `B ⊆ X`, and the interior of `P` has no
neighbour in `X`. Suppose `K` restricted to `X` and `P` is perfect. This is how one side of a 2-join
looks after the other side is replaced by a path. This file collects the colourings of `K` on a
subset `T ⊆ X` that the proof for 2-joins needs. One kind controls the number of colours on one
boundary set. The other controls the number on both, and their overlap, according to the parity of
the length of `P`.

## Main results

* `exists_controlled_palette_colouring`: both kinds of colouring

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `K` restricted to `X` and the path `P` be perfect, where `P` has positive length and its
ends see exactly `A` and `B` in `X`, and let `T ⊆ X`. First, for `C = A` or `C = B`, if `n` is at
least the clique numbers of `K` on `C ∩ T` and on `T`, then some colouring of `K` on `T` with `n`
colours uses exactly `ω(C ∩ T)` colours on `C`. Second, if `n` is at least the clique number of `K`
on `T ∪ V(P)`, then some colouring uses exactly `a = ω(A ∩ T)` colours on `A` and `b = ω(B ∩ T)` on
`B`, with `a + b - n` common colours when `P` is odd and `min a b` when `P` is even. -/
theorem exists_controlled_palette_colouring
    {W : Type*} [Finite W]
    (K : SimpleGraph W)
    (X A B : Set W)
    (hA : A ⊆ X) (hB : B ⊆ X) (hAB : Disjoint A B)
    (P : List W) (pA pB : W)
    (hP : IsPathFrom K P pA pB)
    (hPpos : 1 ≤ pathLength P)
    (hPX : Disjoint X {v : W | v ∈ P})
    (hpA : ∀ x ∈ X, K.Adj pA x ↔ x ∈ A)
    (hpB : ∀ x ∈ X, K.Adj pB x ↔ x ∈ B)
    (hinternal : ∀ v ∈ interior P, ∀ x ∈ X, ¬ K.Adj v x)
    (hperfect : (K.induce (X ∪ {v : W | v ∈ P})).IsPerfect)
    (T : Set W) (hT : T ⊆ X) (n : ℕ) :
    (∀ C : Set W, C = A ∨ C = B →
      let c := (K.induce (C ∩ T)).cliqueNum
      c ≤ n → (K.induce T).cliqueNum ≤ n →
        ∃ col : (K.induce T).Coloring (Fin n),
          (col '' {v : T | (v : W) ∈ C}).ncard = c) ∧
    ((K.induce (T ∪ {v : W | v ∈ P})).cliqueNum ≤ n →
      let a := (K.induce (A ∩ T)).cliqueNum
      let b := (K.induce (B ∩ T)).cliqueNum
      ∃ col : (K.induce T).Coloring (Fin n),
        let PA : Set (Fin n) := col '' {v : T | (v : W) ∈ A}
        let PB : Set (Fin n) := col '' {v : T | (v : W) ∈ B}
        PA.ncard = a ∧ PB.ncard = b ∧
          (Odd (pathLength P) → (PA ∩ PB).ncard = a + b - n) ∧
          (Even (pathLength P) → (PA ∩ PB).ncard = min a b)) := by
  classical
  have := Fintype.ofFinite W
  constructor
  · intro C hC c hc hTn
    exact exists_colouring_one_boundary K X A B hA hB hAB P pA pB hP hPX hpA hpB hperfect T hT n
      C hC hc hTn
  · intro hn a b
    rcases Nat.even_or_odd (pathLength P) with hpar | hpar
    · obtain ⟨col, h1, h2, h3⟩ :=
        exists_colouring_even_marker K X A B hAB P pA pB hP hPpos hPX
          hpA hpB hinternal hperfect T hT n hn hpar
      refine ⟨col, h1, h2, ?_, ?_⟩
      · intro hodd
        exact absurd hpar (Nat.not_even_iff_odd.mpr hodd)
      · intro _
        exact h3
    · obtain ⟨col, h1, h2, h3⟩ :=
        exists_colouring_odd_marker K X A B hAB P pA pB hP hPX
          hpA hpB hinternal hperfect T hT n hn hpar
      refine ⟨col, h1, h2, ?_, ?_⟩
      · intro _
        exact h3
      · intro heven
        exact absurd hpar (Nat.not_odd_iff_even.mpr heven)

end PaperLib.PerfectGraph
