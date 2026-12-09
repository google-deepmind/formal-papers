/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm106Assembly
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.HyperprismEndgame
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.HyperprismSkewFromSide

/-!
# 10.6: two of the three steps of `Thm106Assembly`

`Thm106Assembly.thm_10_6_of_steps` reduces **10.6** to three `def`-wrapped steps, `Claim2`,
`SkewFromSide` and `Endgame`.  This module proves the last two, so that 10.6 follows from
`Claim2` alone (`thm_10_6_of_claim2`):

```
thm_10_6_of_steps G hG hK4 <Claim2 proof> skewFromSide endgame heven
```

`Claim2` is proved in `ProofLemmaStatements.HyperprismLocalAttachmentsOrBalancedSkew`, and the
proof of `Statements.S10.SPGT.thm_10_6` combines the two.

* `skewFromSide` is `HyperprismSkewFromSide.admitsBalancedSkewPartition_of_attachments_subset_A`
  (claim (3) of the printed proof, printed p. 62).  `SkewFromSide` additionally
  quantifies over `MaximalHyperprism G A B C`, which claim (3) does not consume: the printed
  argument uses only that the nine sets *are* a hyperprism.  The extra hypothesis is discarded.

* `endgame` is `HyperprismEndgame.thm_10_6_endgame` (the closing paragraph, printed
  p. 63), plus one extra case.  `thm_10_6_endgame` asks for
  `hne : every nonempty component of V(G) \ V(H) has a nonempty attachment set`, which
  `Endgame` does not carry, and which the paper has in force as a standing assumption from the
  sentence *"So we may assume there is no such `F`, and the same for `B`"* two sentences
  earlier.  A component with **no** attachments has, vacuously, all of them in `A`, so claim
  (3) applies to it and gives `AdmitsBalancedSkewPartition G` — the third disjunct of
  `Thm106Conclusion` — outright.  That is the `by_cases` below.

  Why `hne` is not optional: the paper's `X` is *"the union of `S₁` and all components of
  `V(G) \ V(H)` whose attachment set is a subset of `S₁`"*, and an attachment-free component
  qualifies for `S₁`, `S₂` and `S₃` at once, so `(X, Y)` would not be a partition.
-/

@[expose] public section


namespace PaperLib.PerfectGraph.ProofLemmas.Thm106Steps

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Appearances PaperLib.PerfectGraph.Types.Appearances.SPGT
open PaperLib.PerfectGraph.Types.Prisms PaperLib.PerfectGraph.Types.Prisms.SPGT
open PaperLib.PerfectGraph.Types.Decompositions PaperLib.PerfectGraph.Types.Decompositions.SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- **Step (3) of the printed proof of 10.6** (printed p. 62), in the shape the assembly
wants. -/
theorem skewFromSide [Finite V] (G : SimpleGraph V) : Thm106Assembly.SkewFromSide G := by
  classical
  have := Fintype.ofFinite V
  intro hG A B C hH _hmax F hF hFne hatt
  exact HyperprismSkewFromSide.admitsBalancedSkewPartition_of_attachments_subset_A
    hG hH hF hFne hatt

omit [DecidableEq V] in
/-- **The closing paragraph of the printed proof of 10.6** (printed p. 63), in the shape the
assembly wants.  See the module docstring for the one hypothesis that has to be recovered from
the standing assumption of the preceding paragraph. -/
theorem endgame (G : SimpleGraph V) : Thm106Assembly.Endgame G := by
  classical
  intro hG _hK4 A B C hH _hmax hloc
  by_cases hemp : ∃ F : Set V, IsComponent G (HyperprismBasics.hyperVerts A B C)ᶜ F ∧
      F.Nonempty ∧ attachments G F (HyperprismBasics.hyperVerts A B C) = ∅
  · -- *"So we may assume there is no such `F`"*: an attachment-free component has all its
    -- attachments in `A`, so claim (3) applies and gives the third disjunct.
    obtain ⟨F, hF, hFne, hFe⟩ := hemp
    exact Or.inr (Or.inr
      (HyperprismSkewFromSide.admitsBalancedSkewPartition_of_attachments_subset_A hG hH hF hFne
        (by rw [hFe]; exact Set.empty_subset _)))
  · refine HyperprismEndgame.thm_10_6_endgame hG hH ?_ hloc
    intro F hF hFne
    rw [Set.nonempty_iff_ne_empty]
    intro hcon
    exact hemp ⟨F, hF, hFne, hcon⟩

omit [DecidableEq V] in
/-- **10.6 from `Claim2` alone.**  The remaining hypothesis is the pp. 60–62 block of the
printed proof; the other two steps are supplied above. -/
theorem thm_10_6_of_claim2 (G : SimpleGraph V) (hG : Berge G) (hK4 : Thm106Assembly.NoK4 G)
    (hclaim2 : Thm106Assembly.Claim2 G)
    (heven : ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃) :
    Thm106Assembly.Thm106Conclusion G :=
  open scoped Classical in
  Thm106Assembly.thm_10_6_of_steps G hG hK4 hclaim2 (skewFromSide G) (endgame G) heven

end PaperLib.PerfectGraph.ProofLemmas.Thm106Steps
