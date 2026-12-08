/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.Bridge
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.CuffSlide
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S35
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.Defs
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.Open
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S7
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S9
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Bridge
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.Cited
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.Bridge
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.Cited
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S5Final
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S6
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S710
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S76
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S77
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.Adapted
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.Bridge
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.Cited
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S8Core
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S9a
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S9b
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.Whitney
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S75Proof
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.Cited
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3Crosscap
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3Handle
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3Parallel
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S4
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM16.Cited
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM16.Defs
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM16.MainProof
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM16.S4
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM16.S4Proof
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM16.S5
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM16.S5Five
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM16.Theorem35Bridge
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM16.Tower
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.Bridge
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.PushNode
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.RegionBoundary
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.RegionDisc
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S5
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S8
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.Cited
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.Conditional
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.Conditional2
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.FeatureCount
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.FragmentForm
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.FragmentOrient
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.FragmentSimpler
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.S10f
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.S10s
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.S10t
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.S11g
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.S14ah
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.S15b
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.S15q
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.S2
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.S5o
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.S5r
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.S6a
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.S6Five
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.S6Six
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.S6Two
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.Thinning
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM20.Cited
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM20.Main
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Cuffs
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.TopologyStatements

import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM16.InductionsProved

import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S8Proved

import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.S2Proved

import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.S5oProved

import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.S6aProved

/-!
# The graph minor theorem, assembled

`GM20.graph_minor_theorem_assembled` proves the graph minor theorem of `Challenge.lean`, with no
hypotheses. Every named statement of the papers is discharged in the body of the proof, by its
theorem, along the real chain: XX from XVII and XIX, XVII from XVI (3.1), XVI from its hypotheses,
and so on down.


All universes are `0`, as in `GM20.graph_minor_theorem_of_cited`, which gets the theorem at all
universes of `Challenge.lean` from the case of `Type`.
-/

@[expose] public section

namespace PaperLib.GraphMinor.GM20

open Graph

/-- **The graph minor theorem** (Graph Minors XX, (10.5)). It takes no hypotheses. -/
theorem graph_minor_theorem_assembled
    {α β : Type*} (G : ℕ → Graph α β) (hV : ∀ n, V(G n).Finite) (hE : ∀ n, E(G n).Finite) :
    ∃ i j, i < j ∧ IsIsoMinor (G i) (G j) := by
  exact graph_minor_theorem_of_cited G hV hE

end PaperLib.GraphMinor.GM20
