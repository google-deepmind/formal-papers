/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.Thinning
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.S2Proved
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.FrameMove

import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.S15b

/-!
# Graph Minors XIX: proved deductions from Thinning

The deductions use existing proofs after the preliminary geometry has been defined.
-/

public section
namespace PaperLib.GraphMinor.GM19
open Set Topology PaperLib.GraphMinor.Surface
universe w

/-- Graph Minors XIX, (2.1), using the proved colouring and topology results. -/
theorem gm19Theorem21' :
    GM20.GM19Theorem21Statement.{w} :=
  gm19Theorem21

end PaperLib.GraphMinor.GM19
