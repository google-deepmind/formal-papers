/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Tracks
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Appearances
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Knots
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.ClassLemmas
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.KnotFromDegenerateAppearance
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.StriationFromKnot

/-  Proof of the 9.6 leaf `DegenerateK4AppearanceYieldsStriation`.

PAPER (9.6, printed p. 55): *"Now we may assume that there is an appearance of `K₄` in `G` say.
By hypothesis it is degenerate, and hence there is a striation in `G`."*

The two halves of that *"hence"* are the two §9-preamble facts already established:

* *"If `L(H)` is a degenerate appearance of `K₄` in `G`, it can be viewed as a knot"* — printed
  p. 47 — is `KnotFromDegenerateAppearance.exists_knot_of_degenerate_appearance`;
* the knot so obtained has both antipaths of length `1` and both paths of odd length, which by
  `StriationFromKnot.exists_striation_of_knot` is a striation (`m = n = 2`). -/

@[expose] public section


namespace PaperLib.PerfectGraph.ProofLemmas.DegenerateK4AppearanceYieldsStriation

open PaperLib.PerfectGraph.Types.Appearances.SPGT
open PaperLib.PerfectGraph.Types.Knots.SPGT

/-- A degenerate `K₄` appearance yields a striation. -/
theorem degenerateK4AppearanceYieldsStriation
    {V : Type*} [Finite V]
    (G : SimpleGraph V)
    (hdegenerate : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K →
        DegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (happears : Appears G (⊤ : SimpleGraph (Fin 4))) :
    ∃ (m n : ℕ) (S : Fin m → Set V × Set V × Set V)
      (T : Fin n → Set V × Set V × Set V),
      IsStriation G S T := by
  classical
  have := Fintype.ofFinite V
  -- PAPER: *"there is an appearance of `K₄` in `G`"*.
  obtain ⟨n, H, K, happ⟩ := happears
  -- PAPER: *"By hypothesis it is degenerate"*.
  have hdeg : DegenerateK4Appearance H :=
    ClassLemmas.degenerateAppearance_K4_iff.mp (hdegenerate n H K happ)
  -- PAPER (§9 preamble, p. 47): *"If `L(H)` is a degenerate appearance of `K₄` in `G`, it can
  -- be viewed as a knot."*
  obtain ⟨P₁, P₂, Q₁, Q₂, hknot, hQ₁, hQ₂, hoP₁, hoP₂⟩ :=
    KnotFromDegenerateAppearance.exists_knot_of_degenerate_appearance G happ hdeg
  -- PAPER: *"and hence there is a striation in `G`"*.
  exact StriationFromKnot.exists_striation_of_knot G hknot hQ₁ hQ₂ hoP₁ hoP₂

end PaperLib.PerfectGraph.ProofLemmas.DegenerateK4AppearanceYieldsStriation
