/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Berge
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.BasicClasses.LineGraph
import PaperLib.Combinatorics.WordRepresentable.Orientation
import TauCeti.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Tactic.TypeStar

/-!
# The line graph of `K₃,₃` is self-complementary

The line graph of `K₃,₃` is the `3 × 3` rook's graph `⊤ □ ⊤` on `Fin 3 × Fin 3`, where two cells are
adjacent if they share a row or a column. A shear of the board turns pairs of cells that share a row
or a column into pairs that differ in both, and back. So the rook's graph is isomorphic to its
complement. This file proves this, and it follows that a graph with no induced copy of the line
graph of `K₃,₃` has a complement with no induced copy either.

## Main definitions

* `cellShear`: the shear of the `3 × 3` board

## Main results

* `rookGraph_adj_iff`: adjacency in the rook's graph
* `isBerge_rookGraph`: a finite rook's graph is Berge
* `no_L33_induced_compl`: no induced copy in the complement

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-! ### The rook's graph -/

/-- Two cells are adjacent in the rook's graph exactly when they are distinct and share a row or a
column. -/
theorem rookGraph_adj_iff {α β : Type*} (p q : α × β) :
    ((⊤ : SimpleGraph α) □ (⊤ : SimpleGraph β)).Adj p q ↔ p ≠ q ∧ (p.1 = q.1 ∨ p.2 = q.2) := by
  rw [SimpleGraph.boxProd_adj, SimpleGraph.top_adj, SimpleGraph.top_adj, ne_eq, ne_eq, ne_eq,
    Prod.ext_iff]
  tauto

/-- A finite rook's graph is Berge, since it is the line graph of a complete bipartite graph, and
such a line graph is perfect. -/
theorem isBerge_rookGraph (α β : Type*) [Finite α] [Finite β] :
    PaperLib.SimpleGraph.IsBerge ((⊤ : SimpleGraph α) □ (⊤ : SimpleGraph β)) :=
  (PaperLib.SimpleGraph.Iso.isBerge_iff (SimpleGraph.completeBipartiteGraphLineGraphIso α β)).mp
    (PaperLib.SimpleGraph.IsPerfect.isBerge
      (isPerfect_lineGraph_of_isBipartite _ (SimpleGraph.IsBipartite.completeBipartiteGraph α β)))

/-- The shear `(i, j) ↦ (i - j, -i - j)` of the `3 × 3` board, with entries modulo `3`. A row or a
column is sent to three cells of which no two share a row or a column. -/
@[expose] def cellShear (p : Fin 3 × Fin 3) : Fin 3 × Fin 3 := (p.1 - p.2, -p.1 - p.2)

/-- The shear is a bijection of the board. -/
private theorem cellShear_bijective : Function.Bijective cellShear := by decide

/-- Two cells are adjacent in the complement of the rook's graph exactly when their images under the
shear are adjacent in the rook's graph. -/
private theorem compl_rookGraph_adj_iff (p q : Fin 3 × Fin 3) :
    ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3)))ᶜ.Adj p q ↔
      ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))).Adj (cellShear p) (cellShear q) := by
  rw [SimpleGraph.compl_adj, rookGraph_adj_iff, rookGraph_adj_iff]
  revert p q
  decide

/-! ### Self-complementarity -/

/-- The `3 × 3` rook's graph is isomorphic to its complement. -/
private noncomputable def rookGraphComplIso :
    ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3)))ᶜ ≃g
      (⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3)) where
  toEquiv := Equiv.ofBijective cellShear cellShear_bijective
  map_rel_iff' := fun {p q} => (compl_rookGraph_adj_iff p q).symm

/-- The line graph of `K₃,₃` is isomorphic to its complement. -/
private noncomputable def l33SelfCompl :
    (completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph ≃g
      ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph)ᶜ :=
  let e := SimpleGraph.completeBipartiteGraphLineGraphIso (Fin 3) (Fin 3)
  e.trans (rookGraphComplIso.symm.trans (SimpleGraph.Iso.compl e.symm))

/-- If no induced subgraph of `G` is isomorphic to the line graph of `K₃,₃`, then the same holds for
`Gᶜ`. -/
theorem no_L33_induced_compl {V : Type*} {G : SimpleGraph V}
    (h : ¬ ∃ K : Set V,
      Nonempty ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph ≃g G.induce K)) :
    ¬ ∃ K : Set V,
      Nonempty ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph ≃g Gᶜ.induce K) := by
  rintro ⟨K, ⟨e⟩⟩
  -- The complement of `Gᶜ.induce K` is `G.induce K`.
  have e' := SimpleGraph.Iso.compl e
  rw [SimpleGraph.induce_compl, compl_compl] at e'
  exact h ⟨K, ⟨l33SelfCompl.trans e'⟩⟩

end PaperLib.PerfectGraph
