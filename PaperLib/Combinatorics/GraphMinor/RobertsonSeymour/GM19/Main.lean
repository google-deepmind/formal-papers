/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.Conditional
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM20.Cited
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.ThinningProved
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.S15b

/-!
# The main theorem of Graph Minors XIX

The proofs of the feature, inflation, wheel, and linkage steps supply (4.1).
The topology and thinning proofs then give (2.1), in the form used by XX.
-/

public section
namespace PaperLib.GraphMinor.GM19
universe u w

/-- Graph Minors XIX, (4.1), with its preceding deductions supplied by their proofs. -/
theorem theorem_4_1_main : Theorem41Statement.{u, w} := theorem_4_1_proof

/-- The main theorem of Graph Minors XIX, (2.1), in the form used by XX. -/
theorem gm19_main : GM20.GM19Theorem21Statement.{w} := gm19Theorem21'

end PaperLib.GraphMinor.GM19
