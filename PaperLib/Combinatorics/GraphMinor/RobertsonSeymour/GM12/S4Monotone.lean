/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.Defs
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Statement
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S4Minor
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S4ControlComposition
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S4EdgeLabels
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Minor.Basic

/-!
# Graph Minors XII, (4.2): control passes to a target minor

Compose the controlled branch model with a model of the target minor.
Each new branch contains an old branch and the new target has no more
vertices, so the small-side exclusion is preserved.

The host edge-label type is assumed inhabited because `ControlsMinor`
uses total maps on ambient labels. `Section4AmbientEdges.lean` proves that this
assumption cannot be removed from that definition. The paper maps only
actual edges. An unused edge label on the intermediate target handles
its possible empty ambient edge type.
-/

public section

namespace PaperLib.GraphMinor.GM12

open Set Graph Hypergraph

/-- Graph Minors XII, (4.2), page 249. Control passes to any target minor.
The inhabited host edge-label assumption accounts for total edge maps
in `ControlsMinor`; it is automatic for drawings. -/
theorem theorem_4_2_proof {α β γ δ γ' δ' : Type*} [Nonempty β]
    {G : Graph α β} (hV : G.vertexSet.Finite) (hE : G.edgeSet.Finite)
    {L : Graph γ δ} {L' : Graph γ' δ'}
    (hV' : L'.vertexSet.Finite) (hE' : L'.edgeSet.Finite)
    (hminor : IsIsoMinor L L') {θ : ℕ}
    {T : Set (Hypergraph α β × Hypergraph α β)}
    (hc : ControlsMinor (Hypergraph.ofGraph G hV hE) θ T L') :
    ControlsMinor (Hypergraph.ofGraph G hV hE) θ T L := by
  obtain ⟨K, ⟨φ⟩, _, hVK, hEK⟩ := exists_option_edge_copy L' hV' hE'
  have hcK : ControlsMinor (Hypergraph.ofGraph G hV hE) θ T K :=
    controlsMinor_of_iso φ.symm hc
  have hminorK : IsIsoMinor L K := φ.isIsoMinor_right hminor
  obtain ⟨a, b, hm⟩ := exists_isMinorModel_of_isIsoMinor hVK hEK hminorK
  exact controlsMinor_of_target_model hV hE hm hVK hcK

end PaperLib.GraphMinor.GM12
