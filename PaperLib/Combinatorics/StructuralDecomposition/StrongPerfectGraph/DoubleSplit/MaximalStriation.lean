/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Defs
import Mathlib.Tactic.TypeStar

/-!
# Every striation extends to a maximal one

A striation is maximal if no striation has a strictly larger vertex set. Striations of a finite
graph have bounded size, so a striation with the largest vertex set among those containing a given
one exists. This file proves that every striation is contained in a maximal one.

## Main results

* `exists_maximalStriation`: a maximal striation

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V]

/-- Every striation `(S, T)` of `G` is contained in a maximal striation `(S', T')`, in the sense
that the vertex set of `(S, T)` lies in that of `(S', T')`. -/
theorem exists_maximalStriation (G : SimpleGraph V) {m n : ℕ}
    (S : Fin m → Set V × Set V × Set V) (T : Fin n → Set V × Set V × Set V)
    (hstr : IsStriation G S T) :
    ∃ (m' n' : ℕ) (S' : Fin m' → Set V × Set V × Set V)
      (T' : Fin n' → Set V × Set V × Set V),
      MaximalStriation G S' T' ∧ striationVertices S T ⊆ striationVertices S' T' := by
  classical
  -- Maximise the *vertex set* of a striation extending `(S, T)`, over the finite type `Set V`.
  obtain ⟨W, -, hmax⟩ :=
    Set.Finite.exists_le_maximal
      (s := {W : Set V | ∃ (m' n' : ℕ) (S' : Fin m' → Set V × Set V × Set V)
          (T' : Fin n' → Set V × Set V × Set V),
          IsStriation G S' T' ∧ striationVertices S' T' = W ∧
            striationVertices S T ⊆ W})
      (Set.toFinite _)
      (a := striationVertices S T)
      ⟨m, n, S, T, hstr, rfl, subset_rfl⟩
  obtain ⟨m', n', S', T', hstr', hWeq, hsub'⟩ := hmax.1
  subst hWeq
  refine ⟨m', n', S', T', ⟨hstr', ?_⟩, hsub'⟩
  -- A rival striation strictly containing this one would itself lie in the family.
  rintro ⟨m'', n'', S'', T'', hstr'', hlt⟩
  have hback : striationVertices S'' T'' ≤ striationVertices S' T' :=
    hmax.2 ⟨m'', n'', S'', T'', hstr'', rfl, hsub'.trans hlt.subset⟩ hlt.subset
  exact absurd (subset_antisymm hlt.subset hback) hlt.ne

end PaperLib.PerfectGraph
