/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.IsoTransport
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.HoleBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S01.Thm_E5_perfect_implies_berge

/-!
# Minimality: every smaller Berge graph is perfect

A step of the proof of 1.5.  `MinimumImperfect G` says that `G` is a counterexample
to *"perfect iff Berge"* on as few vertices as possible, the minimality being
expressed over `SimpleGraph (Fin n)`.  Unpacking it into the form the proof actually
uses takes two steps, and both are recorded here.

* `isPerfect_of_berge_of_card_lt` quantifies over an **arbitrary** finite vertex type
  `W`, because the proof of claim (2) of 1.5 applies it to `H`, a graph on a subtype of `V ⊕ Unit`.
  This is
  exactly the transport that the `Fin n` form of `MinimumImperfect` demands, and it
  is why the proof needs `IsoTransport.exists_iso_fin`, `not_perfect_iff_berge_iso`,
  `berge_iso` and `isPerfect_iso`.
* `isPerfect_induce_of_ne_univ` is the special case for a *proper* induced subgraph
  of `G` itself; it additionally uses that `G` is Berge (from
  `IsoTransport.minimumImperfect_berge`, which uses the theorem
  `thm_E5_perfect_implies_berge`), `HoleBasics.berge_induce`, and `Fintype.card ↥X < Fintype.card V`
  for a
  proper subset `X`.

Used at §5.2 (for `H`) and at §6 (for `G|C` and `G|D`).
-/

@[expose] public section


namespace PaperLib.PerfectGraph.ProofLemmas.SmallerBergeGraphIsPerfect

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.ProofLemmas

/-- **(i)** If `G` is minimum imperfect, then every Berge graph on strictly fewer
vertices — on any finite vertex type whatsoever — is perfect. -/
theorem isPerfect_of_berge_of_card_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinimumImperfect G) {W : Type*} [Fintype W] (K : SimpleGraph W)
    (hK : Berge K) (hcard : Fintype.card W < Fintype.card V) :
    IsPerfect K := by
  by_contra hnp
  -- `K` would be a counterexample to 1.2 on fewer vertices than `G`
  have hctr : ¬ (IsPerfect K ↔ Berge K) := fun hiff => hnp (hiff.mpr hK)
  obtain ⟨H, ⟨e⟩⟩ := IsoTransport.exists_iso_fin K
  have hH : ¬ (IsPerfect H ↔ Berge H) := (IsoTransport.not_perfect_iff_berge_iso e).mp hctr
  exact absurd (hG.2 (Fintype.card W) H hH) (by omega)

/-- **(ii)** If `G` is minimum imperfect, then every *proper* induced subgraph of `G`
is perfect. -/
theorem isPerfect_induce_of_ne_univ {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinimumImperfect G) {X : Set V} (hX : X ≠ Set.univ) :
    IsPerfect (G.induce X) := by
  classical
  -- `G` is Berge, hence so is every induced subgraph
  have hBG : Berge G :=
    IsoTransport.minimumImperfect_berge hG
      (fun hp => PaperLib.PerfectGraph.MainTheorem.SPGT.thm_E5_perfect_implies_berge G hp)
  have hBX : Berge (G.induce X) := HoleBasics.berge_induce hBG X
  -- `X` is a proper subset, so `|X| < |V|`
  obtain ⟨v, hv⟩ : ∃ v : V, v ∉ X := by
    by_contra h
    push Not at h
    exact hX (Set.eq_univ_of_forall h)
  have hcard : Fintype.card ↥X < Fintype.card V := Fintype.card_subtype_lt (p := (· ∈ X)) hv
  exact isPerfect_of_berge_of_card_lt hG _ hBX hcard

end PaperLib.PerfectGraph.ProofLemmas.SmallerBergeGraphIsPerfect
