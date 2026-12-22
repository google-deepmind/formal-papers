module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Moon–Moser Clique Bounds

This file develops foundational clique-counting lemmas and bounds relating the numbers of cliques
of consecutive sizes in a finite simple graph, following the classical Moon–Moser inequalities.

## References

* J. W. Moon and L. Moser, *On a problem of Turán*,
  Magyar Tud. Akad. Mat. Kutató Int. Közl. **7** (1962), 283–286.
* B. Bollobás, *Extremal Graph Theory*, Academic Press (1978).
-/

@[expose] public section

open Finset _root_.SimpleGraph

open scoped BigOperators

namespace PaperLib.SimpleGraph

section IncidentCliques

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of $1$-cliques in a finite simple graph equals the number of vertices. -/
@[simp]
theorem card_cliqueFinset_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(G.cliqueFinset 1) = Fintype.card V := by
  have h : G.cliqueFinset 1 = Finset.univ.image (fun v : V => ({v} : Finset V)) := by
    ext s
    rw [mem_cliqueFinset_iff, isNClique_iff, Finset.mem_image]
    constructor
    · rintro ⟨-, hs⟩
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hs
      exact ⟨v, Finset.mem_univ v, rfl⟩
    · rintro ⟨v, -, rfl⟩
      refine ⟨?_, Finset.card_singleton v⟩
      intro x hx y hy hne
      rw [Finset.mem_coe, Finset.mem_singleton] at hx hy
      exact (hne (hx.trans hy.symm)).elim
  rw [h, Finset.card_image_of_injective, Finset.card_univ]
  intro a b hab
  change ({a} : Finset V) = {b} at hab
  exact Finset.mem_singleton.mp (hab ▸ Finset.mem_singleton_self a)

end IncidentCliques

section MoonMoser

variable {V : Type*} [Fintype V] [DecidableEq V]

end MoonMoser

end PaperLib.SimpleGraph

end
