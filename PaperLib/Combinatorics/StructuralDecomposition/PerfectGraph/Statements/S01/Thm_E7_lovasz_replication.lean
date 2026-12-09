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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.ColorClassHitsAllMaximumCliques
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.StableMaximumCliqueTransversalsImplyPerfect
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.ReplicateInduceWithoutNewIso
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.ReplicateInduceOnlyNewIso
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.ReplicateBothTwinsCliqueBounds
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.ReplicateBothTwinsUnchangedTransversal
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.IsoTransport

/-  One numbered statement of the paper per module.  The module docstring below describes the
    whole of Section 1.  This module holds `thm_E7_lovasz_replication`;
    `thm_1_2` is in `PaperLib.PerfectGraph.MainTheorem`, and the others are in the sibling
    modules of `StrongPerfectGraphTheorem/Statements/S01`. -/

/-!
# The Strong Perfect Graph Theorem — Section 1

The numbered results of Section 1 of Chudnovsky, Robertson, Seymour and Thomas,
*The Strong Perfect Graph Theorem* (June 20 2002 / revised July 19 2005,
printed pages 1–4), together with the external results that the paper's deduction of
**1.2** from **1.3** relies on, and the two external results used inside its proof of
**1.5**.

The centrepiece is `thm_1_2`: *a graph is perfect if and only if it is Berge.*

Contents, in the order printed in the paper:

* `thm_1_1` — Lovász [16]: the complement of every perfect graph is perfect;
* `thm_1_2` — **the Strong Perfect Graph Theorem**;
* `thm_1_3` — the structure theorem for Berge graphs (the contents of sections 2–24);
* `thm_1_5` — no minimum imperfect graph admits a balanced skew partition;

and the external ingredients of the proof of 1.2, printed page 4:

* `thm_E2_no_proper_2_join_in_minimum_imperfect` — Cornuéjols and Cunningham [13];
* `thm_E3_no_proper_homogeneous_pair_in_minimum_imperfect` — Chvátal and Sbihi [7];
* `thm_E4_basic_implies_perfect` — König [15], Lovász [16], and "the reader";
* `thm_E5_perfect_implies_berge`;

and the two external ingredients of the proof of 1.5, printed pages 3–4:

* `thm_E6_no_star_cutset_in_minimum_imperfect` — Chvátal [6];
* `thm_E7_lovasz_replication` — Lovász [16].

Every definition used below is imported: `Berge`, `IsPerfect`, `MinimumImperfect` from
`PaperLib.PerfectGraph.Types.Core`; `AdmitsProper2Join`, `AdmitsProperHomogeneousPair`,
`AdmitsBalancedSkewPartition`, `AdmitsStarCutset` from `PaperLib.PerfectGraph.Types.Decompositions`;
`IsBasic` from `PaperLib.PerfectGraph.Types.BasicClasses`; `replicateVertex` from
`PaperLib.PerfectGraph.Types.Replication`.  Nothing is restated here.

Ambient conventions: all graphs of the paper are finite and simple, so the vertex type
carries `[Fintype V]` (and `[DecidableEq V]`); the paper's `Ḡ` is Mathlib's `Gᶜ`.
-/

@[expose] public section

namespace PaperLib.PerfectGraph.MainTheorem

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Decompositions
open PaperLib.PerfectGraph.Types.BasicClasses PaperLib.PerfectGraph.Types.Replication
open PaperLib.PerfectGraph.Types.Classes PaperLib.PerfectGraph.Types.Prisms

namespace SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]


omit [DecidableEq V] [Fintype V] in
/-- **E7**, the replication lemma of Lovász [16]; used inside the proof of 1.5.

PAPER (printed p. 4, in the proof of claim (2) of 1.5): *"a theorem of Lovász [16] shows
that replicating a vertex of a perfect graph makes another perfect graph; so if we replace
`z` by a set `Z` of `t − s` vertices all complete to `B₁` and to each other, and with no
other neighbours in `Aᵢ ∪ B`, then the graph we make is perfect."*

`replicateVertex G v` is the graph obtained from `G` by adding one new vertex adjacent to
`v` and to all the neighbours of `v`. -/
theorem thm_E7_lovasz_replication [Finite V] (G : SimpleGraph V) (v : V) (hG : SPGT.IsPerfect G) :
    SPGT.IsPerfect (SPGT.replicateVertex G v) := by
  have := Fintype.ofFinite V
  classical
  apply PaperLib.PerfectGraph.ProofLemmas.StableMaximumCliqueTransversalsImplyPerfect
  intro X hX
  obtain ⟨x⟩ := hX
  by_cases hw : Sum.inr () ∈ X
  · by_cases hv : Sum.inl v ∈ X
    · let A : Set V := {a : V | Sum.inl a ∈ X}
      let H0 : SimpleGraph A := G.induce A
      let H : SimpleGraph X := (SPGT.replicateVertex G v).induce X
      have hchi0 : H0.chromaticNumber = (H0.cliqueNum : ℕ∞) := hG A
      have hbounds : H0.cliqueNum ≤ H.cliqueNum ∧
          H.cliqueNum ≤ H0.cliqueNum + 1 ∧
            (H.cliqueNum = H0.cliqueNum + 1 →
              ∀ Q : Finset X, H.IsClique (↑Q : Set X) →
                Q.card = H.cliqueNum →
                  (⟨Sum.inl v, hv⟩ : X) ∈ Q ∧ (⟨Sum.inr (), hw⟩ : X) ∈ Q) := by
        simpa [A, H0, H] using
          (PaperLib.PerfectGraph.ProofLemmas.ReplicateBothTwinsCliqueBounds G v X hv hw)
      have hcases : H.cliqueNum = H0.cliqueNum ∨ H.cliqueNum = H0.cliqueNum + 1 := by
        omega
      rcases hcases with hsame | hmore
      · simpa [A, H0, H] using
          (PaperLib.PerfectGraph.ProofLemmas.ReplicateBothTwinsUnchangedTransversal
            G v X hv hw hchi0 hsame)
      · refine ⟨{⟨Sum.inr (), hw⟩}, ?_, ?_⟩
        · simp
        · intro Q hQ hcard
          have htwins := hbounds.2.2 hmore Q (by simpa [H] using hQ)
            (by simpa [H] using hcard)
          exact ⟨⟨Sum.inr (), hw⟩, htwins.2, by simp⟩
    · obtain ⟨e, -, -⟩ :=
        PaperLib.PerfectGraph.ProofLemmas.ReplicateInduceOnlyNewIso G v X hw hv
      have hchi : ((SPGT.replicateVertex G v).induce X).chromaticNumber =
          (((SPGT.replicateVertex G v).induce X).cliqueNum : ℕ∞) := by
        rw [PaperLib.PerfectGraph.ProofLemmas.IsoTransport.chromaticNumber_iso e,
          PaperLib.PerfectGraph.ProofLemmas.IsoTransport.cliqueNum_iso e]
        exact hG (insert v {a : V | Sum.inl a ∈ X})
      obtain ⟨S, -, hS, hmeet⟩ :=
        PaperLib.PerfectGraph.ProofLemmas.ColorClassHitsAllMaximumCliques
          ((SPGT.replicateVertex G v).induce X) x hchi
      exact ⟨S, hS, hmeet⟩
  · obtain ⟨e, -⟩ :=
      PaperLib.PerfectGraph.ProofLemmas.ReplicateInduceWithoutNewIso G v X hw
    have hchi : ((SPGT.replicateVertex G v).induce X).chromaticNumber =
        (((SPGT.replicateVertex G v).induce X).cliqueNum : ℕ∞) := by
      rw [PaperLib.PerfectGraph.ProofLemmas.IsoTransport.chromaticNumber_iso e,
        PaperLib.PerfectGraph.ProofLemmas.IsoTransport.cliqueNum_iso e]
      exact hG {a : V | Sum.inl a ∈ X}
    obtain ⟨S, -, hS, hmeet⟩ :=
      PaperLib.PerfectGraph.ProofLemmas.ColorClassHitsAllMaximumCliques
        ((SPGT.replicateVertex G v).induce X) x hchi
    exact ⟨S, hS, hmeet⟩


end SPGT

end PaperLib.PerfectGraph.MainTheorem
