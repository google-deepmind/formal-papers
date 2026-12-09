/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Decompositions
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.BasicClasses
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Replication
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Classes
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Prisms
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.DisconnectedSetAnticompleteSplit
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.StarSeparationStableMaximumCliqueTransversal
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.StableTransversalWithPerfectRemainderColorable
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.SmallerBergeGraphIsPerfect
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.MinimumImperfectNotCliqueNumColorable

@[expose] public section


namespace PaperLib.PerfectGraph.MainTheorem

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Decompositions
open PaperLib.PerfectGraph.Types.BasicClasses PaperLib.PerfectGraph.Types.Replication
open PaperLib.PerfectGraph.Types.Classes PaperLib.PerfectGraph.Types.Prisms

namespace SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- **E6**, due to Chvátal [6]; used inside the proof of 1.5. -/
theorem thm_E6_no_star_cutset_in_minimum_imperfect
    (G : SimpleGraph V) (hG : SPGT.MinimumImperfect G) :
    ¬ SPGT.AdmitsStarCutset G := by
  classical
  -- §0: unpack the star cutset.
  rintro ⟨A, B, ⟨hAB, hABdisj, hAconn, -⟩, v, hvB, hvcomplete⟩
  -- §1: the disconnected side splits into two nonempty anticomplete parts.
  obtain ⟨X, Y, hXne, hYne, hXYdisj, hXYA, hXYanti⟩ :=
    _root_.PaperLib.PerfectGraph.ProofLemmas.DisconnectedSetAnticompleteSplit G A hAconn
  -- §2: both `X ∪ B` and `Y ∪ B` are proper subsets of `V(G)`, hence perfect.
  have hXB : X ∪ B ≠ Set.univ := by
    obtain ⟨y, hyY⟩ := hYne
    have hyX : y ∉ X := fun h => Set.disjoint_left.mp hXYdisj h hyY
    have hyA : y ∈ A := by rw [← hXYA]; exact Or.inr hyY
    have hyB : y ∉ B := fun h => Set.disjoint_left.mp hABdisj hyA h
    intro hEq
    have hmem : y ∈ X ∪ B := by rw [hEq]; trivial
    rcases (Set.mem_union y X B).mp hmem with h | h
    · exact hyX h
    · exact hyB h
  have hYB : Y ∪ B ≠ Set.univ := by
    obtain ⟨x, hxX⟩ := hXne
    have hxY : x ∉ Y := fun h => Set.disjoint_left.mp hXYdisj hxX h
    have hxA : x ∈ A := by rw [← hXYA]; exact Or.inl hxX
    have hxB : x ∉ B := fun h => Set.disjoint_left.mp hABdisj hxA h
    intro hEq
    have hmem : x ∈ Y ∪ B := by rw [hEq]; trivial
    rcases (Set.mem_union x Y B).mp hmem with h | h
    · exact hxY h
    · exact hxB h
  have hperfX :=
    _root_.PaperLib.PerfectGraph.ProofLemmas.SmallerBergeGraphIsPerfect.isPerfect_induce_of_ne_univ
        hG hXB
  have hperfY :=
    _root_.PaperLib.PerfectGraph.ProofLemmas.SmallerBergeGraphIsPerfect.isPerfect_induce_of_ne_univ
        hG hYB
  -- §§3-5: the two centre colour classes glue to a stable maximum-clique transversal.
  have hcover : (X ∪ Y) ∪ B = Set.univ := by rw [hXYA]; exact hAB
  obtain ⟨S, hvS, hSind, hShit⟩ :=
    _root_.PaperLib.PerfectGraph.ProofLemmas.StarSeparationStableMaximumCliqueTransversal
      G X Y B v hvB hcover hXYdisj hXYanti hvcomplete hperfX hperfY
  -- §6: delete `S`, colour the perfect remainder, and add one colour.
  have hScompl : (Sᶜ : Set V) ≠ Set.univ := by
    intro hEq
    have hmem : v ∈ (Sᶜ : Set V) := by rw [hEq]; trivial
    exact hmem hvS
  have hperfR :=
    _root_.PaperLib.PerfectGraph.ProofLemmas.SmallerBergeGraphIsPerfect.isPerfect_induce_of_ne_univ
        hG hScompl
  have hcolor : G.Colorable G.cliqueNum :=
    _root_.PaperLib.PerfectGraph.ProofLemmas.StableTransversalWithPerfectRemainderColorable
      G S ⟨v, hvS⟩ hSind hperfR hShit
  -- §7: contradiction with minimality.
  exact ProofLemmas.MinimumImperfectNotCliqueNumColorable.not_colorable_cliqueNum hG hcolor

end SPGT

end PaperLib.PerfectGraph.MainTheorem
