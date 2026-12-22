module

public import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.Basic

import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.CircuitTuttePath
import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarity

/-!
# Tutte's 1956 Planar Hamiltonian Theorem and Planarity Transfers

This module proves **Tutte's Planar Hamiltonian Theorem** (Tutte, *Trans. Amer. Math. Soc.* 82
(1956), 99--116) on canonical finite `SimpleGraph` carriers (`namespace PaperLib.SimpleGraph`) via
Thomassen's 1983 circuit-graph Tutte-path theorem (`CircuitTuttePath`) and Thomassen's 1980 convex
drawing theorem (`ThomassenPlanarity`), and derives its consequences across Kuratowski,
topological, and straight-line planarity as well as Hamiltonian walk (spanning path) existence:

1. **Tutte's Planar Hamiltonian Theorem (`thm:pht_tutte_four_connected_planar`)**:
   `PaperLib.SimpleGraph.IsWagnerPlanar.tutte_isHamiltonian_of_isVertexConnected_four` proves that
   every finite `4`-vertex-connected Wagner-planar simple graph is Hamiltonian.
2. **Planarity transfers (`cor:pht_tutte_consequences`)**:
   - `PaperLib.SimpleGraph.IsKuratowskiPlanar.tutte_isHamiltonian_of_isVertexConnected_four`
   - `PaperLib.SimpleGraph.IsTopologicallyPlanar.tutte_isHamiltonian_of_isVertexConnected_four`
   - `PaperLib.SimpleGraph.IsStraightLinePlanar.tutte_isHamiltonian_of_isVertexConnected_four`
3. **Spanning path (Hamiltonian walk) corollaries (`cor:pht_tutte_consequences`)**:
   - `PaperLib.SimpleGraph.IsWagnerPlanar.tutte_exists_isHamiltonian_walk_of_isVertexConnected_four`
   - `PaperLib.SimpleGraph.IsKuratowskiPlanar.`
     `tutte_exists_isHamiltonian_walk_of_isVertexConnected_four`
   - `PaperLib.SimpleGraph.IsTopologicallyPlanar.`
     `tutte_exists_isHamiltonian_walk_of_isVertexConnected_four`
   - `PaperLib.SimpleGraph.IsStraightLinePlanar.`
     `tutte_exists_isHamiltonian_walk_of_isVertexConnected_four`

Base-case witnesses under standard Lean axioms (`antipodalOctahedronGraph` on `Fin 6`) and
hypothesis-sharpness counterexamples (`K_{4,5}`, `K_{4,6}`, and `K_{2,4}`) live in
`PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.Basic`.

## Main declarations

* `PaperLib.SimpleGraph.IsWagnerPlanar.tutte_isHamiltonian_of_isVertexConnected_four`
* `PaperLib.SimpleGraph.IsKuratowskiPlanar.tutte_isHamiltonian_of_isVertexConnected_four`,
  `PaperLib.SimpleGraph.IsTopologicallyPlanar.tutte_isHamiltonian_of_isVertexConnected_four`,
  `PaperLib.SimpleGraph.IsStraightLinePlanar.tutte_isHamiltonian_of_isVertexConnected_four`
* `PaperLib.SimpleGraph.IsWagnerPlanar.tutte_exists_isHamiltonian_walk_of_isVertexConnected_four`,
  `PaperLib.SimpleGraph.IsKuratowskiPlanar.`
  `tutte_exists_isHamiltonian_walk_of_isVertexConnected_four`,
  `PaperLib.SimpleGraph.IsTopologicallyPlanar.`
  `tutte_exists_isHamiltonian_walk_of_isVertexConnected_four`,
  `PaperLib.SimpleGraph.IsStraightLinePlanar.`
  `tutte_exists_isHamiltonian_walk_of_isVertexConnected_four`

## References

* Renzo Gómez, Juan Gutiérrez, *Path eccentricity of graphs*, arXiv:2202.02599 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section TuttePlanarHamiltonian

/-- **Tutte's Planar Hamiltonian Theorem** (W. T. Tutte, *A theorem on planar graphs*, Trans.
Amer. Math. Soc. 82 (1956), 99--116): every finite `4`-vertex-connected Wagner-planar simple graph
is Hamiltonian. -/
theorem IsWagnerPlanar.tutte_isHamiltonian_of_isVertexConnected_four
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hpl : G.IsWagnerPlanar) (h4 : G.IsVertexConnected 4) :
    G.IsHamiltonian := by
  obtain ⟨D⟩ := _root_.SimpleGraph.exists_convexDrawing_of_isVertexConnected_three
    (h4.anti (by norm_num)) hpl
  exact PaperLib.PlanarHamiltonian.isHamiltonian_of_isVertexConnected_four_of_circuitTuttePath
    D.planar.isTopologicallyPlanar h4 PaperLib.PlanarHamiltonian.exists_circuit_tuttePath

/-- **Tutte's Planar Hamiltonian Theorem (Kuratowski planarity)**: every finite
`4`-vertex-connected Kuratowski-planar simple graph is Hamiltonian. -/
theorem IsKuratowskiPlanar.tutte_isHamiltonian_of_isVertexConnected_four
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hpl : G.IsKuratowskiPlanar) (h4 : G.IsVertexConnected 4) :
    G.IsHamiltonian :=
  IsWagnerPlanar.tutte_isHamiltonian_of_isVertexConnected_four hpl.isWagnerPlanar h4

/-- **Tutte's Planar Hamiltonian Theorem (topological planarity)**: every finite
`4`-vertex-connected topologically planar simple graph is Hamiltonian. -/
theorem IsTopologicallyPlanar.tutte_isHamiltonian_of_isVertexConnected_four
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) (h4 : G.IsVertexConnected 4) :
    G.IsHamiltonian :=
  IsKuratowskiPlanar.tutte_isHamiltonian_of_isVertexConnected_four hpl.isKuratowskiPlanar h4

/-- **Tutte's Planar Hamiltonian Theorem (straight-line planarity)**: every finite
`4`-vertex-connected straight-line planar simple graph is Hamiltonian. -/
theorem IsStraightLinePlanar.tutte_isHamiltonian_of_isVertexConnected_four
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hpl : G.IsStraightLinePlanar) (h4 : G.IsVertexConnected 4) :
    G.IsHamiltonian :=
  IsTopologicallyPlanar.tutte_isHamiltonian_of_isVertexConnected_four hpl.isTopologicallyPlanar h4

/-- Every finite `4`-vertex-connected Wagner-planar simple graph admits a Hamiltonian walk
(spanning path) between some pair of vertices. -/
theorem IsWagnerPlanar.tutte_exists_isHamiltonian_walk_of_isVertexConnected_four
    {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (hpl : G.IsWagnerPlanar) (h4 : G.IsVertexConnected 4) :
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  cases nonempty_fintype V
  exact
    (IsWagnerPlanar.tutte_isHamiltonian_of_isVertexConnected_four hpl h4).exists_isHamiltonian_walk

/-- Every finite `4`-vertex-connected Kuratowski-planar simple graph admits a Hamiltonian walk
(spanning path) between some pair of vertices. -/
theorem IsKuratowskiPlanar.tutte_exists_isHamiltonian_walk_of_isVertexConnected_four
    {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (hpl : G.IsKuratowskiPlanar) (h4 : G.IsVertexConnected 4) :
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian :=
  IsWagnerPlanar.tutte_exists_isHamiltonian_walk_of_isVertexConnected_four hpl.isWagnerPlanar h4

/-- Every finite `4`-vertex-connected topologically planar simple graph admits a Hamiltonian walk
(spanning path) between some pair of vertices. -/
theorem IsTopologicallyPlanar.tutte_exists_isHamiltonian_walk_of_isVertexConnected_four
    {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) (h4 : G.IsVertexConnected 4) :
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian :=
  IsKuratowskiPlanar.tutte_exists_isHamiltonian_walk_of_isVertexConnected_four
    hpl.isKuratowskiPlanar h4

/-- Every finite `4`-vertex-connected straight-line planar simple graph admits a Hamiltonian walk
(spanning path) between some pair of vertices. -/
theorem IsStraightLinePlanar.tutte_exists_isHamiltonian_walk_of_isVertexConnected_four
    {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (hpl : G.IsStraightLinePlanar) (h4 : G.IsVertexConnected 4) :
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian :=
  IsTopologicallyPlanar.tutte_exists_isHamiltonian_walk_of_isVertexConnected_four
    hpl.isTopologicallyPlanar h4

end TuttePlanarHamiltonian

end PaperLib.SimpleGraph
