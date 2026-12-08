/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S74
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S75Defs

/-!
# XII (7.4) in the form used by (7.5)

`theorem_7_4` gives more than `Theorem74Statement` asks for, namely that the point set of `Γ'` is a
component of the point set of `Γ \ v`. This file drops that part.
-/

@[expose] public section

namespace PaperLib.GraphMinor.GM12

universe u

/-- Graph Minors XII, (7.4), pages 262--263, in the form of `Theorem74Statement`. -/
theorem gm12_theorem_7_4 : Theorem74Statement.{u} := by
  intro S _ _ _ hS Γ θ T d v hθ hd hv
  obtain ⟨Γ', T', d', r, hsub, -, hd', hr, hvr, hU, hi, hii, hiii⟩ := theorem_7_4_proof hS hθ hd hv
  exact ⟨Γ', T', d', r, hsub, hd'.1.1, hd', hr, hvr, hU, hi, hii, hiii⟩

end PaperLib.GraphMinor.GM12
