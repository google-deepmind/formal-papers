/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Interval.Finset.Nat
public import PaperLib.Probability.Independence.DependencyGraph

import PaperLib.Combinatorics.SimpleGraph.CyclePower

/-!
# Cycle Power Graphs

This module provides the `k`-th power `C_N^k` (`PaperLib.SimpleGraph.cyclePowerGraph N k`) of
the `N`-cycle on `Fin N` as an abbreviation for the canonical distance-power carrier
`(SimpleGraph.cycleGraph N).graphPower k` under standard Lean axioms, together with its decidable
adjacency instance, modular-arithmetic adjacency characterization, and monotonicity properties.

For metric, circulant, edge-cut, and critical-group theory of
`(SimpleGraph.cycleGraph N).graphPower k` and `SimpleGraph.squareCycleGraph`, see
`PaperLib.Combinatorics.SimpleGraph.CyclePower` and
`PaperLib.Combinatorics.SimpleGraph.SquareCycle`; this module keeps a minimal public import cone
for consumers such as `GraphMinor` and `HypergraphRegularity` while deriving modular adjacency
from `PaperLib.Combinatorics.SimpleGraph.CyclePower`.

## Main definitions

* `PaperLib.SimpleGraph.cyclePowerGraph`: abbreviation for
  `(SimpleGraph.cycleGraph N).graphPower k` on `Fin N`, where distinct vertices `x ≠ y` are
  adjacent iff `y.val ≡ x.val + s [MOD N]` or `x.val ≡ y.val + s [MOD N]` for some `1 ≤ s ≤ k`.
* `PaperLib.SimpleGraph.instDecidableRelCyclePowerGraph`: decidability of adjacency in
  `PaperLib.SimpleGraph.cyclePowerGraph`.

## Main results

* `PaperLib.SimpleGraph.cyclePowerGraph_adj`: modular-arithmetic adjacency characterization for
  `cyclePowerGraph`.
* `PaperLib.SimpleGraph.cyclePowerGraph_zero_right`: `cyclePowerGraph N 0 = ⊥`.
* `PaperLib.SimpleGraph.cyclePowerGraph_mono`: monotonicity of `cyclePowerGraph N k` in `k`.

## References

* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics 244, Springer,
  2007, DOI `10.1007/978-1-84628-970-5`.
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics 184, Springer, 1998,
  DOI `10.1007/978-1-4612-0619-4`.
-/

public section

namespace PaperLib.SimpleGraph

/-- The `k`-th power `C_N^k` of the `N`-cycle on `Fin N`, factored onto the canonical distance
power `(_root_.SimpleGraph.cycleGraph N).graphPower k` (where distinct vertices `x ≠ y` are
adjacent iff `y.val ≡ x.val + s [MOD N]` or `x.val ≡ y.val + s [MOD N]` for some `1 ≤ s ≤ k`). -/
abbrev cyclePowerGraph (N k : ℕ) : _root_.SimpleGraph (Fin N) :=
  (_root_.SimpleGraph.cycleGraph N).graphPower k

/-- Modular-arithmetic adjacency characterization in `PaperLib.SimpleGraph.cyclePowerGraph`. -/
@[grind =]
theorem cyclePowerGraph_adj {N k : ℕ} {x y : Fin N} :
    (cyclePowerGraph N k).Adj x y ↔
      x ≠ y ∧ ∃ s ∈ Finset.Icc 1 k, y.val ≡ x.val + s [MOD N] ∨ x.val ≡ y.val + s [MOD N] :=
  _root_.SimpleGraph.cycleGraph_graphPower_adj_iff_modEq

/-- Decidability of adjacency in `PaperLib.SimpleGraph.cyclePowerGraph`. -/
instance instDecidableRelCyclePowerGraph (N k : ℕ) :
    DecidableRel (cyclePowerGraph N k).Adj :=
  fun _ _ ↦ decidable_of_iff' _ cyclePowerGraph_adj

/-- The `0`-th power `C_N^0` of the `N`-cycle is the edgeless graph `⊥`. -/
theorem cyclePowerGraph_zero_right (N : ℕ) : cyclePowerGraph N 0 = ⊥ :=
  _root_.SimpleGraph.graphPower_zero _

/-- Increasing the power exponent `k` adds edges to `cyclePowerGraph N k`. -/
theorem cyclePowerGraph_mono {N k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    cyclePowerGraph N k₁ ≤ cyclePowerGraph N k₂ :=
  _root_.SimpleGraph.graphPower_mono le_rfl hk

example : (cyclePowerGraph 6 2).Adj 0 2 := by decide

example : ¬ (cyclePowerGraph 6 2).Adj 0 3 := by decide

end PaperLib.SimpleGraph
