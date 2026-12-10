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
import PaperLib.Combinatorics.SimpleGraph.WeakPerfect.WeakPerfect
import Mathlib.Tactic.TypeStar

/-!
# Isomorphisms and minimum counterexamples

The main proof takes a counterexample with as few vertices as possible among all finite graphs,
while the formal statement fixes one vertex type. This file bridges the two. It shows that holes and
perfection are preserved by isomorphisms and that every finite graph is isomorphic to a graph on
`Fin n`. Then it shows that a counterexample gives a minimum imperfect graph on some `Fin n`, and
records the basic properties of minimum imperfect graphs.

## Main results

* `exists_minimumImperfect`: a minimum counterexample exists
* `minimumImperfect_berge`: a minimum imperfect graph is Berge
* `minimumImperfect_compl`: its complement is minimum imperfect

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* L. Lovász, *Normal hypergraphs and the perfect graph conjecture*, Discrete Math. 2 (1972) 253–267,
  doi:10.1016/0012-365X(72)90006-4
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V W : Type*}

/-! ## Complements and holes transport -/

section GroupA

variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- Mapping a list along an isomorphism does not change its hole length. -/
@[simp]
theorem holeLength_map (e : G ≃g H) (c : List V) :
    holeLength (c.map (⇑e)) = holeLength c := by
  simp [holeLength]

end GroupA

/-! ## The minimum counterexample transports -/

section GroupC

/-- Every finite graph is isomorphic to a graph on `Fin (Nat.card V)`. -/
theorem exists_iso_fin [Finite V] (G : SimpleGraph V) :
    ∃ H : SimpleGraph (Fin (Nat.card V)), Nonempty (G ≃g H) :=
  ⟨G.map (Finite.equivFin V).toEmbedding, ⟨SimpleGraph.Iso.map (Finite.equivFin V) G⟩⟩

/-- If some finite Berge graph is not perfect, then there is a minimum imperfect graph on some
`Fin n`. -/
theorem exists_minimumImperfect [Finite V] (G : SimpleGraph V) (hB : IsBerge G)
    (hP : ¬ G.IsPerfect) : ∃ (n : ℕ) (H : SimpleGraph (Fin n)), MinimumImperfect H := by
  classical
  have hex : ∃ n : ℕ, ∃ K : SimpleGraph (Fin n), IsBerge K ∧ ¬ K.IsPerfect := by
    obtain ⟨H, ⟨e⟩⟩ := exists_iso_fin G
    exact ⟨Nat.card V, H, (PaperLib.SimpleGraph.Iso.isBerge_iff e).mp hB,
      fun h => hP ((SimpleGraph.Iso.isPerfect_iff e).mpr h)⟩
  obtain ⟨H₀, hB₀, hP₀⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, H₀, hB₀, hP₀, ?_⟩
  intro m K hK hKP
  simpa using Nat.find_min' hex ⟨K, hK, hKP⟩

variable {G : SimpleGraph V}

/-- A minimum imperfect graph is not perfect. -/
theorem minimumImperfect_not_perfect (hG : MinimumImperfect G) : ¬ G.IsPerfect :=
  hG.2.1

/-- A minimum imperfect graph is Berge. -/
theorem minimumImperfect_berge (hG : MinimumImperfect G) : IsBerge G :=
  hG.1

/-- The complement of a minimum imperfect graph is minimum imperfect. This uses Lovász's theorem
that the complement of a perfect graph is perfect. -/
theorem minimumImperfect_compl (hG : MinimumImperfect G) : MinimumImperfect Gᶜ :=
  ⟨hG.1.compl, fun h => hG.2.1 (SimpleGraph.isPerfect_compl_iff_of_weakPerfect.mp h), hG.2.2⟩

end GroupC

end PaperLib.PerfectGraph
