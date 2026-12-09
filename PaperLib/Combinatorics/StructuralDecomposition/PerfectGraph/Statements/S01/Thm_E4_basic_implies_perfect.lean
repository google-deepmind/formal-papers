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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.BipartitePerfect
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.LineGraphBipartitePerfect
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.DoubleSplitPerfect
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.DoubleSplitSelfComplementary
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.IsoTransport
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S01.Thm_1_1

@[expose] public section


namespace PaperLib.PerfectGraph.MainTheorem

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Decompositions
open PaperLib.PerfectGraph.Types.BasicClasses PaperLib.PerfectGraph.Types.Replication
open PaperLib.PerfectGraph.Types.Classes PaperLib.PerfectGraph.Types.Prisms

namespace SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- **E4** — "every basic graph is perfect".  Bipartite: trivial.  Line graph of a
bipartite graph: König.  Double split: the reader.  Complements: Lovász' 1.1
(except for the double split case, which is self-complementary). -/
theorem thm_E4_basic_implies_perfect [Finite V] (G : SimpleGraph V) (hG : SPGT.IsBasic G) :
    SPGT.IsPerfect G := by
  have := Fintype.ofFinite V
  classical
  -- perfection of the complement transfers back along `Gᶜᶜ = G` by 1.1 (Lovász).
  have hcompl : ∀ K : SimpleGraph V, PaperLib.PerfectGraph.Types.Core.SPGT.IsPerfect Kᶜ →
      PaperLib.PerfectGraph.Types.Core.SPGT.IsPerfect K := by
    intro K hK
    have h := _root_.PaperLib.PerfectGraph.MainTheorem.SPGT.thm_1_1 Kᶜ hK
    simpa using h
  rcases hG with (hb | hl | hd) | (hb | hl | hd)
  -- `G` bipartite.
  · exact _root_.PaperLib.PerfectGraph.ProofLemmas.BipartitePerfect G hb
  -- `G` the line graph of a bipartite graph.
  · obtain ⟨n, H, hHbip, ⟨e⟩⟩ := hl
    exact (_root_.PaperLib.PerfectGraph.ProofLemmas.IsoTransport.isPerfect_iso e).mpr
      (_root_.PaperLib.PerfectGraph.ProofLemmas.LineGraphBipartitePerfect H hHbip)
  -- `G` a double split graph.
  · exact _root_.PaperLib.PerfectGraph.ProofLemmas.DoubleSplitPerfect G hd
  -- `Gᶜ` bipartite.
  · exact hcompl G (_root_.PaperLib.PerfectGraph.ProofLemmas.BipartitePerfect Gᶜ hb)
  -- `Gᶜ` the line graph of a bipartite graph.
  · obtain ⟨n, H, hHbip, ⟨e⟩⟩ := hl
    exact hcompl G ((_root_.PaperLib.PerfectGraph.ProofLemmas.IsoTransport.isPerfect_iso e).mpr
      (_root_.PaperLib.PerfectGraph.ProofLemmas.LineGraphBipartitePerfect H hHbip))
  -- `Gᶜ` a double split graph; then so is `Gᶜᶜ = G`, and no appeal to 1.1 is needed.
  · have hGd : PaperLib.PerfectGraph.Types.BasicClasses.SPGT.IsDoubleSplitGraph G := by
      have h := ProofLemmas.DoubleSplitSelfComplementary.isDoubleSplitGraph_compl hd
      simpa using h
    exact _root_.PaperLib.PerfectGraph.ProofLemmas.DoubleSplitPerfect G hGd

end SPGT

end PaperLib.PerfectGraph.MainTheorem
