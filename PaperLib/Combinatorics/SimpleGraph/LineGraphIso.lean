/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.Combinatorics.SimpleGraph.LineGraph.Whitney

/-!
# Whitney's Line Graph Isomorphism Theorem

This module provides compatibility wrappers delegating to the canonical formalization in
`PaperLib.Combinatorics.SimpleGraph.LineGraph.Whitney`:

- `SimpleGraph.Connected.lineGraph_of_nonempty`
- `SimpleGraph.not_nonempty_cycleGraph_three_iso_starGraph_four`
- `SimpleGraph.whitney_lineGraph_iso`
- `SimpleGraph.nonempty_iso_of_lineGraph_iso`
- `SimpleGraph.isContained_of_isIndContained_lineGraph`

## References

* Fran Herr, Legrand Jones, *Iterated Jump Graphs*, arXiv:2205.01796 (2022) (source licensed
  under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-- The line graph of a connected simple graph with at least one edge is connected. -/
theorem Connected.lineGraph_of_nonempty {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (he : G.edgeSet.Nonempty) :
    G.lineGraph.Connected :=
  PaperLib.SimpleGraph.Connected.lineGraph hG he

/-- The triangle `cycleGraph 3` and the claw `starGraph (0 : Fin 4)` are not isomorphic,
witnessing the sharpness of the exceptional pair in Whitney's theorem. -/
theorem not_nonempty_cycleGraph_three_iso_starGraph_four :
    ¬ Nonempty (cycleGraph 3 ≃g starGraph (0 : Fin 4)) := by
  rintro ⟨f⟩
  have h := Fintype.card_congr f.toEquiv
  simp at h

/-- **Whitney's Line Graph Isomorphism Theorem**: if `G` and `H` are finite connected simple
graphs with isomorphic line graphs, then either `G` and `H` are isomorphic, or `{G, H}` equals
`{cycleGraph 3, starGraph (0 : Fin 4)}` up to isomorphism. -/
theorem whitney_lineGraph_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected)
    (hiso : Nonempty (G.lineGraph ≃g H.lineGraph)) :
    Nonempty (G ≃g H) ∨
      (Nonempty (G ≃g cycleGraph 3) ∧ Nonempty (H ≃g starGraph (0 : Fin 4))) ∨
      (Nonempty (G ≃g starGraph (0 : Fin 4)) ∧ Nonempty (H ≃g cycleGraph 3)) := by
  obtain ⟨_, _⟩ := ‹Finite V›; obtain ⟨_, _⟩ := ‹Finite W›
  have hcyc : completeGraph (Fin 3) = cycleGraph 3 := cycleGraph_three_eq_top.symm
  rw [← hcyc]
  exact (PaperLib.SimpleGraph.lineGraph_iso_iff_of_connected hG hH).mp hiso

/-- If `G` and `H` are finite connected simple graphs whose line graphs are isomorphic and
`H.lineGraph` is not isomorphic to `(cycleGraph 3).lineGraph`, then `G` and `H` are isomorphic. -/
theorem nonempty_iso_of_lineGraph_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected)
    (hnot3 : ¬ Nonempty (H.lineGraph ≃g (cycleGraph 3).lineGraph))
    (hiso : Nonempty (G.lineGraph ≃g H.lineGraph)) :
    Nonempty (G ≃g H) := by
  obtain ⟨_, _⟩ := ‹Finite V›; obtain ⟨_, _⟩ := ‹Finite W›
  obtain ⟨φ⟩ := hiso
  refine PaperLib.SimpleGraph.iso_of_lineGraph_iso hG hH φ ?_ ?_
  · rintro ⟨_, ⟨isoH⟩⟩
    have hcyc : cycleGraph 3 = completeGraph (Fin 3) := cycleGraph_three_eq_top
    have hline : (completeGraph (Fin 3)).lineGraph ≃g (starGraph (0 : Fin 4)).lineGraph :=
      PaperLib.SimpleGraph.completeGraphFinThreeIsoLineGraph.symm.trans
        PaperLib.SimpleGraph.completeGraphFinThreeIsoLineGraphStarGraphFinFour
    exact hnot3 ⟨isoH.lineGraph.trans (hcyc ▸ hline.symm)⟩
  · rintro ⟨_, ⟨isoH⟩⟩
    exact hnot3 ⟨isoH.lineGraph⟩

/-- **Subgraph Containment from Induced Line-Graph Containment**: if `G` and `H` are finite
connected simple graphs, `H.lineGraph` is not isomorphic to `(cycleGraph 3).lineGraph`, and
`H.lineGraph` embeds as an induced subgraph into `G.lineGraph`, then `H` is contained as a
subgraph in `G`. -/
theorem isContained_of_isIndContained_lineGraph {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected)
    (hnotH : ¬ Nonempty (H.lineGraph ≃g (cycleGraph 3).lineGraph))
    (hind : H.lineGraph ⊴ G.lineGraph) :
    H ⊑ G := by
  obtain ⟨_, _⟩ := ‹Finite V›; obtain ⟨_, _⟩ := ‹Finite W›
  exact PaperLib.SimpleGraph.isContained_of_isIndContained_lineGraph hG hH hnotH hind

end SimpleGraph
