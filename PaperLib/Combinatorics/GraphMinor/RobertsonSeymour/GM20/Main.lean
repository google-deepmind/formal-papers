/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM20.S10d
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM20.S10l
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM20.S8b
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Classification
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.PushOff

import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.Bridge

import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.Main

/-!
# Graph Minors XX: the graph minor theorem from the cited results

`GM20.graph_minor_theorem_of_cited` proves the graph minor theorem of `Challenge.lean`.
-/

@[expose] public section

namespace PaperLib.GraphMinor.GM20

open Graph

/-- The graph minor theorem (Graph Minors XX, Section 10, page 355: "As a corollary, we deduce the
following form of Wagner’s conjecture for directed graphs (which immediately implies the standard
form of the conjecture for undirected graphs).") using the proved XVII and XIX results. -/
theorem graph_minor_theorem_of_cited
    {α β : Type*} (G : ℕ → Graph α β) (hV : ∀ n, V(G n).Finite) (hE : ∀ n, E(G n).Finite) :
    ∃ i j, i < j ∧ IsIsoMinor (G i) (G j) :=
  wagner_conjecture_undirected_proof G hV hE

end PaperLib.GraphMinor.GM20
