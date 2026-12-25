/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.SimpleGraph.WeakPerfect.WeakPerfect
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import Mathlib.Tactic.TypeStar

/-!
# Isomorphisms and minimum counterexamples

The main proof takes a counterexample with as few vertices as possible among all finite graphs.
Every finite graph is isomorphic to a graph on some `Fin n`, so it is enough to compare graphs on
these vertex types. This file shows that a counterexample gives a minimum imperfect graph on some
`Fin n`, and that the complement of a minimum imperfect graph is minimum imperfect.

## Main results

* `exists_minimumImperfect`: a minimum counterexample exists
* `MinimumImperfect.compl`: its complement is minimum imperfect

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* L. Lovász, *Normal hypergraphs and the perfect graph conjecture*, Discrete Math. 2 (1972) 253–267,
  doi:10.1016/0012-365X(72)90006-4
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- If some finite Berge graph is not perfect, then there is a minimum imperfect graph on some
`Fin n`. -/
theorem exists_minimumImperfect [Finite V] (G : SimpleGraph V) (hB : IsBerge G)
    (hP : ¬ G.IsPerfect) : ∃ (n : ℕ) (H : SimpleGraph (Fin n)), MinimumImperfect H := by
  have := Fintype.ofFinite V
  have e := G.overFinIso rfl
  -- take a counterexample on some `Fin n` with `n` as small as possible
  obtain ⟨⟨n, H₀⟩, ⟨hB₀, hP₀⟩, hmin⟩ := exists_min_nat
    (fun K : Σ n : ℕ, SimpleGraph (Fin n) => IsBerge K.2 ∧ ¬ K.2.IsPerfect) (fun K => K.1)
    ⟨⟨_, _⟩, (PaperLib.SimpleGraph.Iso.isBerge_iff e).mp hB,
      fun h => hP ((SimpleGraph.Iso.isPerfect_iff e).mpr h)⟩
  exact ⟨n, H₀, hB₀, hP₀, fun m K hK hKP => by simpa using hmin ⟨m, K⟩ ⟨hK, hKP⟩⟩

variable {G : SimpleGraph V}

/-- The complement of a minimum imperfect graph is minimum imperfect. This uses Lovász's theorem
that the complement of a perfect graph is perfect. -/
theorem MinimumImperfect.compl (hG : MinimumImperfect G) : MinimumImperfect Gᶜ :=
  ⟨hG.isBerge.compl, fun h =>
    hG.not_isPerfect (SimpleGraph.isPerfect_compl_iff_of_weakPerfect.mp h), hG.card_le⟩

end PaperLib.PerfectGraph
