/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Decompositions
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Classes
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm155HoleCases

@[expose] public section


namespace PaperLib.PerfectGraph.Statements.S15

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Decompositions PaperLib.PerfectGraph.Types.Decompositions.SPGT
open PaperLib.PerfectGraph.Types.Classes PaperLib.PerfectGraph.Types.Classes.SPGT

namespace SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
theorem thm_15_5 [Finite V] (G : SimpleGraph V) (hG : InF6 G)
    (C : List V) (hC : IsHoleList G C)
    (X : Set V) (hXC : ∀ x ∈ X, x ∉ C) (hXanti : AnticonnectedSet G X)
    (P : List V) (u v : V) (hP : IsPathFrom G P u v)
    (hPC : ∃ k : ℕ, P <+: C.rotate k ∨ P.reverse <+: C.rotate k)
    (hPlen : 1 < pathLength P)
    (hu : VertexComplete G u X) (hv : VertexComplete G v X)
    (hint : ∀ w ∈ SPGT.interior P, ¬ VertexComplete G w X) :
    Even (pathLength P) := by
  classical
  have := Fintype.ofFinite V
  -- *"The claim is trivial if `C` has length 4, so we assume it has length ≥ 6."*
  -- `G ∈ F₆ ⊆ F₃` is Berge, so `holeLength C` is even; a hole has length `≥ 4`;
  -- hence the length is `4` or at least `6`.
  have hBerge : Berge G := hG.1.1.1
  have heven : Even (holeLength C) := hBerge.1 C hC
  have hge4 : 4 ≤ holeLength C := hC.1
  rcases Nat.lt_or_ge (holeLength C) 6 with hlt | hge
  · have h4 : holeLength C = 4 := by
      obtain ⟨m, hm⟩ := heven
      omega
    exact PaperLib.PerfectGraph.ProofLemmas.Thm155HoleCases.even_of_holeLength_four G C hC h4 P hP.1
        hPC hPlen
  · exact PaperLib.PerfectGraph.ProofLemmas.Thm155HoleCases.even_of_holeLength_ge_six G hG C hC hge
        X hXC
      hXanti P u v hP hPC hPlen hu hv hint


end SPGT

end PaperLib.PerfectGraph.Statements.S15
