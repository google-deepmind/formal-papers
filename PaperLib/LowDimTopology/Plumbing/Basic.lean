module

public import TauCeti.LowDimTopology.Plumbing.SpinC

/-!
# Shared Plumbing-Graph Extensionality, Neighbor-Sum, and `A₂` Helpers

This module consolidates foundational `TauCeti.PlumbingGraph` lemmas shared across the
`PaperLib.LowDimTopology.Plumbing` modules:

1. **Extensionality (`TauCeti.PlumbingGraph.ext`)**: two plumbing graphs on the same vertex type
   agree when their underlying simple graphs and framing weight functions agree.
2. **Adjacency indicator sums (`TauCeti.PlumbingGraph.sum_ite_adj_const`)**: summing a constant
   `c` over vertices adjacent to `i` equals `degree i • c` in any additive commutative monoid.
3. **Framing weights of `A₂` (`TauCeti.a2Plumbing_weight`)**: every vertex of `TauCeti.a2Plumbing`
   has framing weight `-2`, mirroring `TauCeti.e8Plumbing_weight`.

## Main declarations

- `TauCeti.PlumbingGraph.ext`, `TauCeti.PlumbingGraph.ext_iff`: extensionality for
  `PlumbingGraph V` in `toSimpleGraph` and `weight`.
- `TauCeti.PlumbingGraph.sum_ite_adj_const`: constant adjacency indicator sum equals
  `P.toSimpleGraph.degree i • c`.
- `TauCeti.a2Plumbing_weight`: `a2Plumbing.weight v = -2` for all `v : Fin 2`.
-/

open scoped Matrix

public section

namespace TauCeti

namespace PlumbingGraph

/-- Two plumbing graphs on the same vertex type are equal if their underlying simple graphs
and framing weight functions agree. -/
@[ext (iff := false)]
theorem ext {V : Type*} {P Q : PlumbingGraph V}
    (hG : P.toSimpleGraph = Q.toSimpleGraph) (hw : P.weight = Q.weight) : P = Q := by
  cases P with | mk G₁ d₁ w₁ =>
  cases Q with | mk G₂ d₂ w₂ =>
  dsimp at hG hw
  subst hG hw
  have hd : d₁ = d₂ := Subsingleton.elim _ _
  subst hd
  rfl

/-- Two plumbing graphs on the same vertex type are equal if and only if their underlying simple
graphs and framing weight functions agree. -/
protected theorem ext_iff {V : Type*} {P Q : PlumbingGraph V} :
    P = Q ↔ P.toSimpleGraph = Q.toSimpleGraph ∧ P.weight = Q.weight :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨hG, hw⟩ ↦ ext hG hw⟩

/-- Summing a constant `c` over vertices adjacent to `i` equals `degree i • c`. -/
theorem sum_ite_adj_const {V M : Type*} [Fintype V] [AddCommMonoid M]
    (P : PlumbingGraph V) (i : V) (c : M) :
    (∑ j : V, if P.toSimpleGraph.Adj i j then c else 0) =
      P.toSimpleGraph.degree i • c := by
  rw [← Finset.sum_filter, ← SimpleGraph.neighborFinset_eq_filter, Finset.sum_const,
    SimpleGraph.card_neighborFinset_eq_degree]

end PlumbingGraph

/-- Every vertex of the `A₂` plumbing graph has framing weight `-2`. -/
@[simp]
theorem a2Plumbing_weight (v : Fin 2) : a2Plumbing.weight v = -2 := by
  rw [← a2Plumbing.intersectionMatrix_diag v, a2Plumbing_intersectionMatrix]
  match v with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

end TauCeti
