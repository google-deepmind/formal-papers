/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.FromDegenerate
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.Striation
import Mathlib.Tactic.TypeStar

/-!
# A degenerate appearance of `K₄` gives a striation

Suppose `K₄` appears in `G` and every appearance of `K₄` in `G` is degenerate. This file shows that
`G` then has a striation. The degenerate appearance gives a knot, and the knot gives a striation. It
is a step toward showing that such a graph is a double split graph or has a decomposition.

## Main results

* `exists_striation_of_degenerate_k4`: the striation

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- If `K₄` appears in `G` and every appearance of `K₄` in `G` is degenerate, then `G` has a
striation. -/
theorem exists_striation_of_degenerate_k4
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
  obtain ⟨n, H, K, happ⟩ := happears
  have hdeg : DegenerateK4Appearance H :=
    degenerateAppearance_K4_iff.mp (hdegenerate n H K happ)
  obtain ⟨P₁, P₂, Q₁, Q₂, hknot, hQ₁, hQ₂, hoP₁, hoP₂⟩ :=
    exists_knot_of_degenerate_appearance G happ hdeg
  exact exists_striation_of_knot G hknot hQ₁ hQ₂ hoP₁ hoP₂

end PaperLib.PerfectGraph
