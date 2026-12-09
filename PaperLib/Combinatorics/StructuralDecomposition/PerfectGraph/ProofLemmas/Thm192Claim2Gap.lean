/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Wheels
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.WheelSystems
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Classes
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm192Setup
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm192Claim2RimPath

/-!
# The wheel-to-path step in claim (2) of 19.2

Stated without the Berge hypothesis this step is false, and it stays false even when
`A = A₁`: a wheel can offer two disjoint hub-complete rim edges of which only one survives
on a path whose interior stays in `A`.  This version therefore includes the Berge and
complete-end hypotheses used in the parity argument, and requires the inductive wheel to
have its rim in `{x₀,x₁,z} ∪ A`; that wheel is supplied by
`Thm192Claim2Localization.inductive_wheel_with_rim_in_A`.
-/

@[expose] public section


namespace PaperLib.PerfectGraph.ProofLemmas.Thm192Claim2Gap

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Wheels PaperLib.PerfectGraph.Types.Wheels.SPGT
open PaperLib.PerfectGraph.Types.WheelSystems PaperLib.PerfectGraph.Types.WheelSystems.SPGT
open PaperLib.PerfectGraph.Types.Classes PaperLib.PerfectGraph.Types.Classes.SPGT
open PaperLib.PerfectGraph.ProofLemmas.Thm192Setup

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- PAPER (printed p. 118, claim (2)): *"From the minimality of `|Y|`, `z` is
`Y₀`-complete and therefore `Y`-complete, and there is a path as in the claim."*

Given the wheel in the required set, deleting `z` gives the path. The two complete
rim edges at `z` are removed, and 2.3 makes the remaining positive edge count even.
Minimality of `A` is not needed for this step. -/
theorem path_in_minimal_A_of_inductive_wheel [Finite V] (G : SimpleGraph V) (hG : Berge G) (z : V)
    (A₀ : Set V)
    (x : ℕ → V) (hws : IsWheelSystem G z A₀ x 2) (Y : Set V) (y : V)
    (A : Set V) (hA : GoodA G z A₀ x Y y A)
    (_hAmin : ∀ B : Set V, GoodA G z A₀ x Y y B → A.ncard ≤ B.ncard)
    (hx0 : VertexComplete G (x 0) (Y \ {y}))
    (hx1 : VertexComplete G (x 1) (Y \ {y}))
    (hcon : VertexComplete G z (Y \ {y}) ∧
      ∃ C : List V, IsWheel G C (Y \ {y}) ∧
        x 0 ∈ C ∧ x 1 ∈ C ∧ z ∈ C ∧
        {v : V | v ∈ C} ⊆ ({x 0, x 1, z} : Set V) ∪ A) :
    ∃ P : List V, IsPathFrom G P (x 0) (x 1) ∧
      (∀ w ∈ SPGT.interior P, w ∈ A) ∧
      2 ≤ {e : Sym2 V | ∃ u ∈ P, ∃ v ∈ P, e = s(u, v) ∧
        EdgeComplete G (Y \ {y}) u v}.ncard := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hz, C, hC, hx0C, hx1C, hzC, hsub⟩ := hcon
  have hne : x 0 ≠ x 1 := by
    intro he
    have := hws.2.1 0 (by omega) 1 (by omega) he
    omega
  exact Thm192Claim2RimPath.path_of_local_wheel hG hC hzC hx0C hx1C hne
    (hws.2.2.2.2.2.2 0 (by omega)) (hws.2.2.2.2.2.2 1 (by omega))
    hz hx0 hx1 hsub (fun v hv => wheelSystemA_no_z v (hA.1 hv))

end PaperLib.PerfectGraph.ProofLemmas.Thm192Claim2Gap
