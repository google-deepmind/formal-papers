/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.PDCode.TaitGraph.Basic

import PaperLib.Meta.Megatheorem
import PaperLib.KnotTheory.PDCode.TaitGraph.Benchmarks
import PaperLib.KnotTheory.PDCode.TaitGraph.Trace

/-!
# Reidemeister Invariance of Weighted Tait-Graph Cycle Polynomials

This module declares the canonical literature megatheorem
`PaperLib.KnotTheory.PDCode.TaitGraph.cwrPair_eq_of_reidemeisterEquiv` (Jabłonowski 2024;
Menasco 1984; Menasco–Thistlethwaite 1993) establishing Reidemeister invariance of the ordered
weighted Tait-graph polynomial sequence $CWR_k(D; w, r) = (CB_k(D; w, r), CW_k(D; w, r))$ across
non-split reduced planar alternating oriented diagram codes, derives its `@[megatheorem_corollary]`
consequences (`cbPoly_eq_of_reidemeisterEquiv`, `cwPoly_eq_of_reidemeisterEquiv`,
`wrpSet_eq_of_reidemeisterEquiv`, `writhe_eq_of_reidemeisterEquiv`, and `IsPlanarKnot`
specializations), and proves three unmarked theorems strictly under standard Lean axioms:

1. `PaperLib.KnotTheory.PDCode.TaitGraph.cwrPair_eq_of_reidemeisterEquiv_of_zero`: unconditional
   crossing-free base case (`n₁ = 0`) deduced from Kauffman–Murasugi–Thistlethwaite
   crossing-minimality.
2. `PaperLib.KnotTheory.PDCode.TaitGraph.exists_not_isReduced_cwrPair_ne`: sharpness of the
   `IsReduced` hypothesis witnessed by `OrientedPDCode.unknot true` (`CWR_2 = (0, 0)`) and
   `OrientedPDCode.positiveKink` (`CWR_2 = (0, w)`).
3. `PaperLib.KnotTheory.PDCode.TaitGraph.cwrPair_rightHandedTrefoilPDCode_ne_mirror`: chirality
   separation of the right-handed and left-handed trefoil diagrams at `k = 2`
   (`(3w, w^3) ≠ (r^3, 3r)`).

## Main declarations

* `PaperLib.KnotTheory.PDCode.TaitGraph.cwrPair_eq_of_reidemeisterEquiv` (`@[megatheorem]`).
* `PaperLib.KnotTheory.PDCode.TaitGraph.cbPoly_eq_of_reidemeisterEquiv`,
  `PaperLib.KnotTheory.PDCode.TaitGraph.cwPoly_eq_of_reidemeisterEquiv`,
  `PaperLib.KnotTheory.PDCode.TaitGraph.wrpSet_eq_of_reidemeisterEquiv`,
  `PaperLib.KnotTheory.PDCode.TaitGraph.writhe_eq_of_reidemeisterEquiv`,
  `PaperLib.KnotTheory.PDCode.TaitGraph.IsPlanarKnot.cwrPair_eq_of_reidemeisterEquiv`,
  `PaperLib.KnotTheory.PDCode.TaitGraph.IsPlanarKnot.wrpSet_eq_of_reidemeisterEquiv`
  (`@[megatheorem_corollary]`).
* `PaperLib.KnotTheory.PDCode.TaitGraph.cwrPair_eq_of_reidemeisterEquiv_of_zero`,
  `PaperLib.KnotTheory.PDCode.TaitGraph.exists_not_isReduced_cwrPair_ne`,
  `PaperLib.KnotTheory.PDCode.TaitGraph.cwrPair_rightHandedTrefoilPDCode_ne_mirror`
  (proved under standard Lean axioms).

## References

* M. Jabłonowski, *CWR sequence of invariants of alternating links and its properties*,
  J. Knot Theory Ramifications **33** (2024), no. 14, 2450052,
  DOI `10.1142/S0218216524500524`.
* W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics **175**,
  Springer-Verlag, New York, 1997, ISBN `0-387-98254-X`, DOI `10.1007/978-1-4612-0691-0`.
* W. Menasco, *Closed incompressible surfaces in alternating knot and link complements*,
  Topology **23** (1984), 37–44, DOI `10.1016/0040-9383(84)90023-5`.
* W. Menasco and M. Thistlethwaite, *The classification of alternating links*,
  Ann. of Math. (2) **138** (1993), 113–171, DOI `10.2307/2946636`.
* Michal Jablonowski, *Squarefree Matrix Formulas for the CWR Invariant of Alternating Knots and
  Links*, arXiv:2608.06372 (2026) (source licensed under CC BY 4.0).
-/

public section

open TauCeti KnotTheory KnotTheory.TaitGraph KnotTheory.TaitGraph.Oriented

namespace PaperLib.KnotTheory.PDCode.TaitGraph

/-- **Reidemeister invariance of the $CWR$ sequence on non-split reduced planar alternating
diagrams** (Jabłonowski, *J. Knot Theory Ramifications* 33 (2024), 2450052; Menasco, *Topology* 23
(1984), 37–44; Menasco–Thistlethwaite, *Ann. of Math.* (2) 138 (1993), 113–171): if two non-split,
reduced, planar, alternating oriented diagram codes `D₁` and `D₂` are Reidemeister equivalent,
then `D₁.cwrPair hAlt₁ k = D₂.cwrPair hAlt₂ k` for every `k : ℕ`. -/
megatheorem cwrPair_eq_of_reidemeisterEquiv {n₁ n₂ : ℕ}
    {D₁ : OrientedPDCode n₁} {D₂ : OrientedPDCode n₂}
    (hAlt₁ : D₁.toPDCode.IsAlternating) (hAlt₂ : D₂.toPDCode.IsAlternating)
    (hRed₁ : D₁.toPDCode.IsReduced) (hRed₂ : D₂.toPDCode.IsReduced)
    (hPlan₁ : D₁.toPDCode.IsPlanar) (hPlan₂ : D₂.toPDCode.IsPlanar)
    (hConn₁ : D₁.toPDCode.IsNonSplitDiagram) (hConn₂ : D₂.toPDCode.IsNonSplitDiagram)
    (hEq : D₁.ReidemeisterEquiv D₂) (k : ℕ) :
    D₁.cwrPair hAlt₁ k = D₂.cwrPair hAlt₂ k

/-- Reidemeister invariance of the black Tait-graph polynomial $CB_k(D; w, r)$ across non-split
reduced planar alternating oriented diagram codes. -/
@[megatheorem_corollary]
theorem cbPoly_eq_of_reidemeisterEquiv {n₁ n₂ : ℕ}
    {D₁ : OrientedPDCode n₁} {D₂ : OrientedPDCode n₂}
    (hAlt₁ : D₁.toPDCode.IsAlternating) (hAlt₂ : D₂.toPDCode.IsAlternating)
    (hRed₁ : D₁.toPDCode.IsReduced) (hRed₂ : D₂.toPDCode.IsReduced)
    (hPlan₁ : D₁.toPDCode.IsPlanar) (hPlan₂ : D₂.toPDCode.IsPlanar)
    (hConn₁ : D₁.toPDCode.IsNonSplitDiagram) (hConn₂ : D₂.toPDCode.IsNonSplitDiagram)
    (hEq : D₁.ReidemeisterEquiv D₂) (k : ℕ) :
    D₁.cbPoly hAlt₁ k = D₂.cbPoly hAlt₂ k := by
  simpa using congrArg Prod.fst
    (cwrPair_eq_of_reidemeisterEquiv hAlt₁ hAlt₂ hRed₁ hRed₂ hPlan₁ hPlan₂ hConn₁ hConn₂ hEq k)

/-- Reidemeister invariance of the white Tait-graph polynomial $CW_k(D; w, r)$ across non-split
reduced planar alternating oriented diagram codes. -/
@[megatheorem_corollary]
theorem cwPoly_eq_of_reidemeisterEquiv {n₁ n₂ : ℕ}
    {D₁ : OrientedPDCode n₁} {D₂ : OrientedPDCode n₂}
    (hAlt₁ : D₁.toPDCode.IsAlternating) (hAlt₂ : D₂.toPDCode.IsAlternating)
    (hRed₁ : D₁.toPDCode.IsReduced) (hRed₂ : D₂.toPDCode.IsReduced)
    (hPlan₁ : D₁.toPDCode.IsPlanar) (hPlan₂ : D₂.toPDCode.IsPlanar)
    (hConn₁ : D₁.toPDCode.IsNonSplitDiagram) (hConn₂ : D₂.toPDCode.IsNonSplitDiagram)
    (hEq : D₁.ReidemeisterEquiv D₂) (k : ℕ) :
    D₁.cwPoly hAlt₁ k = D₂.cwPoly hAlt₂ k := by
  simpa using congrArg Prod.snd
    (cwrPair_eq_of_reidemeisterEquiv hAlt₁ hAlt₂ hRed₁ hRed₂ hPlan₁ hPlan₂ hConn₁ hConn₂ hEq k)

/-- Reidemeister invariance of the unordered $WRP$ pair across non-split reduced planar
alternating oriented diagram codes. -/
@[megatheorem_corollary]
theorem wrpSet_eq_of_reidemeisterEquiv {n₁ n₂ : ℕ}
    {D₁ : OrientedPDCode n₁} {D₂ : OrientedPDCode n₂}
    (hAlt₁ : D₁.toPDCode.IsAlternating) (hAlt₂ : D₂.toPDCode.IsAlternating)
    (hRed₁ : D₁.toPDCode.IsReduced) (hRed₂ : D₂.toPDCode.IsReduced)
    (hPlan₁ : D₁.toPDCode.IsPlanar) (hPlan₂ : D₂.toPDCode.IsPlanar)
    (hConn₁ : D₁.toPDCode.IsNonSplitDiagram) (hConn₂ : D₂.toPDCode.IsNonSplitDiagram)
    (hEq : D₁.ReidemeisterEquiv D₂) :
    D₁.wrpSet hAlt₁ = D₂.wrpSet hAlt₂ := by
  let N := max D₁.toPDCode.faceCount D₂.toPDCode.faceCount
  have hB2 := cbPoly_eq_of_reidemeisterEquiv
    hAlt₁ hAlt₂ hRed₁ hRed₂ hPlan₁ hPlan₂ hConn₁ hConn₂ hEq 2
  have hW2 := cwPoly_eq_of_reidemeisterEquiv
    hAlt₁ hAlt₂ hRed₁ hRed₂ hPlan₁ hPlan₂ hConn₁ hConn₂ hEq 2
  have hBk : ∑ k ∈ Finset.Icc 3 N, D₁.cbPoly hAlt₁ k =
      ∑ k ∈ Finset.Icc 3 N, D₂.cbPoly hAlt₂ k :=
    Finset.sum_congr rfl fun k _ ↦ cbPoly_eq_of_reidemeisterEquiv
      hAlt₁ hAlt₂ hRed₁ hRed₂ hPlan₁ hPlan₂ hConn₁ hConn₂ hEq k
  have hWk : ∑ k ∈ Finset.Icc 3 N, D₁.cwPoly hAlt₁ k =
      ∑ k ∈ Finset.Icc 3 N, D₂.cwPoly hAlt₂ k :=
    Finset.sum_congr rfl fun k _ ↦ cwPoly_eq_of_reidemeisterEquiv
      hAlt₁ hAlt₂ hRed₁ hRed₂ hPlan₁ hPlan₂ hConn₁ hConn₂ hEq k
  rw [D₁.wrpSet_eq_of_le hAlt₁ (le_max_left D₁.toPDCode.faceCount D₂.toPDCode.faceCount),
    D₂.wrpSet_eq_of_le hAlt₂ (le_max_right D₁.toPDCode.faceCount D₂.toPDCode.faceCount),
    hB2, hW2, hBk, hWk]

/-- **Tait's writhe invariance on non-split reduced planar alternating diagrams**, deduced directly
from `cbPoly_eq_of_reidemeisterEquiv` at `k = 2` and `eval_pderiv_sub_cbPoly_two`. -/
@[megatheorem_corollary]
theorem writhe_eq_of_reidemeisterEquiv {n₁ n₂ : ℕ}
    {D₁ : OrientedPDCode n₁} {D₂ : OrientedPDCode n₂}
    (hAlt₁ : D₁.toPDCode.IsAlternating) (hAlt₂ : D₂.toPDCode.IsAlternating)
    (hRed₁ : D₁.toPDCode.IsReduced) (hRed₂ : D₂.toPDCode.IsReduced)
    (hPlan₁ : D₁.toPDCode.IsPlanar) (hPlan₂ : D₂.toPDCode.IsPlanar)
    (hConn₁ : D₁.toPDCode.IsNonSplitDiagram) (hConn₂ : D₂.toPDCode.IsNonSplitDiagram)
    (hEq : D₁.ReidemeisterEquiv D₂) :
    D₁.writhe = D₂.writhe := by
  rw [← D₁.eval_pderiv_sub_cbPoly_two hAlt₁ hRed₁,
    ← D₂.eval_pderiv_sub_cbPoly_two hAlt₂ hRed₂,
    cbPoly_eq_of_reidemeisterEquiv hAlt₁ hAlt₂ hRed₁ hRed₂ hPlan₁ hPlan₂ hConn₁ hConn₂ hEq 2]

/-- Specialization of `cwrPair_eq_of_reidemeisterEquiv` to reduced alternating planar knot
diagrams (`IsPlanarKnot`). -/
@[megatheorem_corollary]
theorem IsPlanarKnot.cwrPair_eq_of_reidemeisterEquiv {n₁ n₂ : ℕ}
    {D₁ : OrientedPDCode n₁} {D₂ : OrientedPDCode n₂}
    (hKnot₁ : D₁.IsPlanarKnot) (hAlt₁ : D₁.toPDCode.IsAlternating)
    (hAlt₂ : D₂.toPDCode.IsAlternating)
    (hRed₁ : D₁.toPDCode.IsReduced) (hRed₂ : D₂.toPDCode.IsReduced)
    (hEq : D₁.ReidemeisterEquiv D₂) (k : ℕ) :
    D₁.cwrPair hAlt₁ k = D₂.cwrPair hAlt₂ k := by
  have hKnot₂ : D₂.IsPlanarKnot := hEq.isPlanarKnot_iff.mp hKnot₁
  rcases OrientedPDCode.isPlanarKnot_iff.mp hKnot₁ with ⟨hPlan₁, hc₁⟩
  rcases OrientedPDCode.isPlanarKnot_iff.mp hKnot₂ with ⟨hPlan₂, hc₂⟩
  exact TaitGraph.cwrPair_eq_of_reidemeisterEquiv hAlt₁ hAlt₂ hRed₁ hRed₂ hPlan₁ hPlan₂
    (PDCode.IsNonSplitDiagram.of_componentCount_le_one (le_of_eq hc₁))
    (PDCode.IsNonSplitDiagram.of_componentCount_le_one (le_of_eq hc₂)) hEq k

/-- Specialization of `wrpSet_eq_of_reidemeisterEquiv` to reduced alternating planar knot
diagrams (`IsPlanarKnot`). -/
@[megatheorem_corollary]
theorem IsPlanarKnot.wrpSet_eq_of_reidemeisterEquiv {n₁ n₂ : ℕ}
    {D₁ : OrientedPDCode n₁} {D₂ : OrientedPDCode n₂}
    (hKnot₁ : D₁.IsPlanarKnot) (hAlt₁ : D₁.toPDCode.IsAlternating)
    (hAlt₂ : D₂.toPDCode.IsAlternating)
    (hRed₁ : D₁.toPDCode.IsReduced) (hRed₂ : D₂.toPDCode.IsReduced)
    (hEq : D₁.ReidemeisterEquiv D₂) :
    D₁.wrpSet hAlt₁ = D₂.wrpSet hAlt₂ := by
  have hKnot₂ : D₂.IsPlanarKnot := hEq.isPlanarKnot_iff.mp hKnot₁
  rcases OrientedPDCode.isPlanarKnot_iff.mp hKnot₁ with ⟨hPlan₁, hc₁⟩
  rcases OrientedPDCode.isPlanarKnot_iff.mp hKnot₂ with ⟨hPlan₂, hc₂⟩
  exact TaitGraph.wrpSet_eq_of_reidemeisterEquiv hAlt₁ hAlt₂ hRed₁ hRed₂ hPlan₁ hPlan₂
    (PDCode.IsNonSplitDiagram.of_componentCount_le_one (le_of_eq hc₁))
    (PDCode.IsNonSplitDiagram.of_componentCount_le_one (le_of_eq hc₂)) hEq

/-- **Unconditional crossing-free base case (`n₁ = 0`)**: proved under standard Lean axioms alone
via Kauffman–Murasugi–Thistlethwaite crossing-minimality (`Alternating.lean`), which forces
`n₂ = 0` and hence `D₁.cwrPair hAlt₁ k = (0, 0) = D₂.cwrPair hAlt₂ k`. -/
theorem cwrPair_eq_of_reidemeisterEquiv_of_zero {n₂ : ℕ}
    {D₁ : OrientedPDCode 0} {D₂ : OrientedPDCode n₂}
    (hAlt₁ : D₁.toPDCode.IsAlternating) (hAlt₂ : D₂.toPDCode.IsAlternating)
    (hRed₂ : D₂.toPDCode.IsReduced) (hPlan₂ : D₂.toPDCode.IsPlanar)
    (hConn₁ : D₁.toPDCode.IsNonSplitDiagram) (hConn₂ : D₂.toPDCode.IsNonSplitDiagram)
    (hEq : D₁.ReidemeisterEquiv D₂) (k : ℕ) :
    D₁.cwrPair hAlt₁ k = D₂.cwrPair hAlt₂ k := by
  have hn₂ : n₂ = 0 := by
    by_contra hne
    have hsp₁ : D₁.toPDCode.kauffmanSpread ≤ 4 * 0 :=
      PDCode.kauffmanSpread_le_four_mul_of_monodromyOrbit_add_le_one
        (PDCode.isNonSplitDiagram_iff.mp hConn₁)
    have hsp₂ : D₂.toPDCode.kauffmanSpread = 4 * n₂ :=
      hAlt₂.kauffmanSpread_eq_four_mul hRed₂ hPlan₂
        (hConn₂.crossinglessComponentCount_eq_zero hne) hConn₂.card_monodromyOrbit_le_one
    have heqSp := hEq.toPDCode.kauffmanSpread_eq
    omega
  subst hn₂
  rw [D₁.cwrPair_of_zero hAlt₁ k, D₂.cwrPair_of_zero hAlt₂ k]

/-- Sharpness of `IsReduced` in `cwrPair_eq_of_reidemeisterEquiv` (proved under standard Lean
axioms): `OrientedPDCode.unknot true` (`0` crossings, reduced) and `OrientedPDCode.positiveKink`
(`1` crossing, not reduced) are Reidemeister-equivalent planar non-split alternating knot
diagrams, yet their $CWR_2$ pairs `(0, 0)` and `(0, w)` are distinct. -/
theorem exists_not_isReduced_cwrPair_ne :
    ∃ (n₁ n₂ : ℕ) (D₁ : OrientedPDCode n₁) (D₂ : OrientedPDCode n₂)
      (hAlt₁ : D₁.toPDCode.IsAlternating) (hAlt₂ : D₂.toPDCode.IsAlternating),
      D₁.toPDCode.IsReduced ∧ ¬ D₂.toPDCode.IsReduced ∧
      D₁.toPDCode.IsPlanar ∧ D₂.toPDCode.IsPlanar ∧
      D₁.toPDCode.IsNonSplitDiagram ∧ D₂.toPDCode.IsNonSplitDiagram ∧
      D₁.ReidemeisterEquiv D₂ ∧
      D₁.cwrPair hAlt₁ 2 ≠ D₂.cwrPair hAlt₂ 2 := by
  let D₁ : OrientedPDCode 0 := OrientedPDCode.unknot true
  let D₂ : OrientedPDCode 1 := OrientedPDCode.positiveKink
  have hAlt₁ : D₁.toPDCode.IsAlternating := PDCode.isAlternating_of_zero _
  have hAlt₂ : D₂.toPDCode.IsAlternating := by
    rw [OrientedPDCode.toPDCode_positiveKink]; exact PDCode.isAlternating_kink
  rcases OrientedPDCode.isPlanarKnot_iff.mp
      (isPlanarKnot_unknot true) with ⟨hPlan₁, hc₁⟩
  rcases OrientedPDCode.isPlanarKnot_iff.mp
      isPlanarKnot_positiveKink with ⟨hPlan₂, hc₂⟩
  refine ⟨0, 1, D₁, D₂, hAlt₁, hAlt₂, PDCode.isReduced_of_zero _, ?_, hPlan₁, hPlan₂,
    PDCode.IsNonSplitDiagram.of_componentCount_le_one (le_of_eq hc₁),
    PDCode.IsNonSplitDiagram.of_componentCount_le_one (le_of_eq hc₂),
    OrientedPDCode.reidemeisterEquiv_positiveKink_unknot.symm, ?_⟩
  · simpa [D₂, OrientedPDCode.toPDCode_positiveKink] using PDCode.not_isReduced_kink
  · rw [D₁.cwrPair_of_zero hAlt₁ 2, OrientedPDCode.cwrPair_def]
    dsimp only [D₂]
    simp only [cbPoly_positiveKink_two, cwPoly_positiveKink_two]
    intro h
    have hw : (0 : MvPolynomial (Fin 2) ℤ) = cwrW := congrArg Prod.snd h
    rw [cwrW_def] at hw
    exact MvPolynomial.X_ne_zero 0 hw.symm

/-- Chirality separation on non-vacuous reduced planar non-split alternating knot diagrams (proved
under standard Lean axioms): `rightHandedTrefoilPDCode` and its mirror both satisfy every diagram
hypothesis of `cwrPair_eq_of_reidemeisterEquiv`, and their $CWR_2$ pairs `(3w, w^3)` and
`(r^3, 3r)` are distinct. -/
theorem cwrPair_rightHandedTrefoilPDCode_ne_mirror :
    rightHandedTrefoilPDCode.toPDCode.IsAlternating ∧
    rightHandedTrefoilPDCode.toPDCode.IsReduced ∧
    rightHandedTrefoilPDCode.toPDCode.IsPlanar ∧
    rightHandedTrefoilPDCode.toPDCode.IsNonSplitDiagram ∧
    rightHandedTrefoilPDCode.mirror.toPDCode.IsAlternating ∧
    rightHandedTrefoilPDCode.mirror.toPDCode.IsReduced ∧
    rightHandedTrefoilPDCode.mirror.toPDCode.IsPlanar ∧
    rightHandedTrefoilPDCode.mirror.toPDCode.IsNonSplitDiagram ∧
    rightHandedTrefoilPDCode.cwrPair PDCode.isAlternating_rightHandedTrefoilPDCode 2 ≠
      rightHandedTrefoilPDCode.mirror.cwrPair
        (by
          rw [OrientedPDCode.mirror_toPDCode, PDCode.isAlternating_mirror_iff]
          exact PDCode.isAlternating_rightHandedTrefoilPDCode) 2 := by
  have hConn : rightHandedTrefoilPDCode.toPDCode.IsNonSplitDiagram :=
    PDCode.IsNonSplitDiagram.of_componentCount_le_one
      (le_of_eq (OrientedPDCode.isPlanarKnot_iff.mp isPlanarKnot_rightHandedTrefoilPDCode).2)
  have hAltM : rightHandedTrefoilPDCode.mirror.toPDCode.IsAlternating := by
    rw [OrientedPDCode.mirror_toPDCode, PDCode.isAlternating_mirror_iff]
    exact PDCode.isAlternating_rightHandedTrefoilPDCode
  have hRedM : rightHandedTrefoilPDCode.mirror.toPDCode.IsReduced := by
    rw [OrientedPDCode.mirror_toPDCode, PDCode.isReduced_mirror_iff]
    exact PDCode.isReduced_rightHandedTrefoilPDCode
  have hConnM : rightHandedTrefoilPDCode.mirror.toPDCode.IsNonSplitDiagram := by
    rw [OrientedPDCode.mirror_toPDCode, PDCode.isNonSplitDiagram_mirror_iff]
    exact hConn
  refine ⟨PDCode.isAlternating_rightHandedTrefoilPDCode,
    PDCode.isReduced_rightHandedTrefoilPDCode, isPlanar_rightHandedTrefoilPDCode, hConn,
    hAltM, hRedM, isPlanar_mirror_rightHandedTrefoilPDCode, hConnM, ?_⟩
  intro h
  have h1 := congrArg Prod.fst h
  simp only [OrientedPDCode.cwrPair_fst, cbPoly_rightHandedTrefoilPDCode_two,
    cbPoly_mirror_rightHandedTrefoilPDCode_two] at h1
  have hev := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℤ)) h1
  simp [cwrW_def, cwrR_def] at hev

end PaperLib.KnotTheory.PDCode.TaitGraph
