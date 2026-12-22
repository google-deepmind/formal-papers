/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.NicholsAlgebra.ArithmeticRootSystem

import PaperLib.RepresentationTheory.NicholsAlgebra.ClassicalChambers
import PaperLib.RepresentationTheory.NicholsAlgebra.FiniteChamberArithmetic
import PaperLib.RepresentationTheory.NicholsAlgebra.RankTwoChambers
import PaperLib.RepresentationTheory.NicholsAlgebra.RankTwoSL2
import PaperLib.RepresentationTheory.NicholsAlgebra.TypeBChambers
import Mathlib.Tactic

/-!
# Heckenberger's Rank-2 Table 1 Predicate, Arithmeticity, and Reflection Closure

This module defines the explicit rank-2 Table 1 predicate `IsTable1RankTwoGDD` on `Fin 2` over a
commutative ring `K` and establishes two core structural properties over a characteristic-zero
field `K`:

1. **Backward direction** (`isArithmetic_of_isTable1RankTwoGDD`): every diagram satisfying
   `IsTable1RankTwoGDD` is arithmetic (`D.IsArithmetic`), covering classical Types 1–4, 7, Row 6,
   Row 11 (`G₂`), and all nine sporadic cyclotomic rows (Rows 8, 9, 10, 12, 13, 14, 15, 16, 17).
2. **Weyl-groupoid reflection closure** (`isTable1RankTwoGDD_of_reflMatrixWord`):
   `IsTable1RankTwoGDD` is invariant under single-vertex reflections `reflMatrix` and therefore
   pulls back along any reflection word `reflMatrixWord q w` of an arithmetic braiding `q`.

## Main results

* `PaperLib.NicholsAlgebra.IsTable1RankTwoGDD`
* `PaperLib.NicholsAlgebra.isTable1RankTwoGDD_def`
* `PaperLib.NicholsAlgebra.isTable1RankTwoGDD_of_isIso`
* `PaperLib.NicholsAlgebra.ofBraiding_reflMatrix_mkFin2_zero`
* `PaperLib.NicholsAlgebra.ofBraiding_reflMatrix_mkFin2_one`
* `PaperLib.NicholsAlgebra.isArithmetic_of_isTable1RankTwoGDD`
* `PaperLib.NicholsAlgebra.isTable1RankTwoGDD_of_reflMatrixWord`

## References

* I. Heckenberger, *Rank 2 Nichols algebras with finite arithmetic root system*,
  Algebr. Represent. Theory **11** (2008), 115–132, Theorem 4 and Table 1.
* I. Heckenberger, *Classification of arithmetic root systems*,
  Adv. Math. **220** (2009), 59–124, Table 1.
* Zhengtang Tan, Shouchuan Zhang, *Classification of quasi-affine Generalized Dynkin Diagrams
  with Rank 3 and Rank 2*, arXiv:2406.12867 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace PaperLib.NicholsAlgebra

open _root_.NicholsAlgebra _root_.NicholsAlgebra.GeneralizedDynkinDiagram

/-! ### 1. Rank-2 Table 1 predicate -/

/-- Explicit rank-2 Table 1 predicate on `Fin 2` equivalent to `IsHeckenbergerRankTwoGDD`:
Type 7 (`A₂`), Types 1–3 (`B₂` bosonic/super), Type 4 (`R₃`), Row 6, Row 11 (`G₂`), and
the nine sporadic cyclotomic rows (Rows 8, 9, 10, 12, 13, 14, 15, 16, 17). -/
def IsTable1RankTwoGDD {K : Type*} [CommRing K]
    (D : GeneralizedDynkinDiagram (Fin 2) Kˣ) : Prop :=
  (∃ q : Kˣ, q ≠ 1 ∧ (D.IsIso (mkFin2 q q⁻¹ q) ∨ D.IsIso (mkFin2 (-1) q⁻¹ q) ∨
    D.IsIso (mkFin2 (-1) q (-1)))) ∨
  (∃ q : Kˣ, (q : K) ^ 2 ≠ 1 ∧
    (D.IsIso (mkFin2 (q ^ 2) (q⁻¹ ^ 2) q) ∨ D.IsIso (mkFin2 (q⁻¹ ^ 2) (q ^ 2) (-q⁻¹)) ∨
     D.IsIso (mkFin2 (-1) (q⁻¹ ^ 2) q) ∨ D.IsIso (mkFin2 (-1) (q ^ 2) (-q⁻¹)))) ∨
  (∃ q : Kˣ, IsPrimitiveRoot (q : K) 3 ∧
    (D.IsIso (mkFin2 (-q⁻¹) (-q) q) ∨ D.IsIso (mkFin2 (-1) (-q) q))) ∨
  (∃ ξ q : Kˣ, IsPrimitiveRoot (ξ : K) 3 ∧ q ≠ 1 ∧ (q : K) ^ 3 ≠ 1 ∧
    D.IsIso (mkFin2 ξ q⁻¹ q)) ∨
  (∃ q : Kˣ, (q : K) ^ 2 ≠ 1 ∧ (q : K) ^ 3 ≠ 1 ∧
    D.IsIso (mkFin2 q (q⁻¹ ^ 3) (q ^ 3))) ∨
  (∃ q : Kˣ, IsPrimitiveRoot (q : K) 12 ∧ (D.IsIso (mkFin2 (-q⁻¹ ^ 2) (-q ^ 3) (-q ^ 2)) ∨
    D.IsIso (mkFin2 (-q⁻¹ ^ 2) q⁻¹ (-1)) ∨ D.IsIso (mkFin2 (-q ^ 2) (-q) (-1)) ∨
    D.IsIso (mkFin2 (-q ^ 3) q (-1)) ∨ D.IsIso (mkFin2 (-q ^ 3) (-q⁻¹) (-1)))) ∨
  (∃ q : Kˣ, IsPrimitiveRoot (q : K) 12 ∧ (D.IsIso (mkFin2 (-q ^ 2) q (-q ^ 2)) ∨
    D.IsIso (mkFin2 (-q ^ 2) (q ^ 3) (-1)) ∨ D.IsIso (mkFin2 (-q⁻¹) (-q ^ 3) (-1)))) ∨
  (∃ q : Kˣ, IsPrimitiveRoot (q : K) 9 ∧ (D.IsIso (mkFin2 (-q) (q⁻¹ ^ 2) (q ^ 3)) ∨
    D.IsIso (mkFin2 (q ^ 3) q⁻¹ (-1)) ∨ D.IsIso (mkFin2 (-q ^ 2) q (-1)))) ∨
  (∃ q : Kˣ, IsPrimitiveRoot (q : K) 8 ∧ (D.IsIso (mkFin2 (q ^ 2) q q⁻¹) ∨
    D.IsIso (mkFin2 (q ^ 2) (-q⁻¹) (-1)) ∨ D.IsIso (mkFin2 q (-q) (-1)))) ∨
  (∃ q : Kˣ, IsPrimitiveRoot (q : K) 24 ∧ (D.IsIso (mkFin2 (q ^ 6) (-q⁻¹) (-q⁻¹ ^ 4)) ∨
    D.IsIso (mkFin2 (q ^ 6) q q⁻¹) ∨ D.IsIso (mkFin2 (-q⁻¹ ^ 4) (q ^ 5) (-1)) ∨
    D.IsIso (mkFin2 q (q⁻¹ ^ 5) (-1)))) ∨
  (∃ q : Kˣ, IsPrimitiveRoot (q : K) 5 ∧
    (D.IsIso (mkFin2 q (q ^ 2) (-1)) ∨ D.IsIso (mkFin2 (-q⁻¹ ^ 2) (q⁻¹ ^ 2) (-1)))) ∨
  (∃ q : Kˣ, IsPrimitiveRoot (q : K) 20 ∧ (D.IsIso (mkFin2 q (q⁻¹ ^ 3) (-1)) ∨
    D.IsIso (mkFin2 (-q) (-q⁻¹ ^ 3) (-1)) ∨ D.IsIso (mkFin2 (-q⁻¹ ^ 2) (q ^ 3) (-1)) ∨
    D.IsIso (mkFin2 (-q⁻¹ ^ 2) (-q ^ 3) (-1)))) ∨
  (∃ q : Kˣ, IsPrimitiveRoot (q : K) 15 ∧ (D.IsIso (mkFin2 (-q) (-q⁻¹ ^ 3) (q ^ 5)) ∨
    D.IsIso (mkFin2 (q ^ 3) (-q ^ 4) (-q⁻¹ ^ 4)) ∨
    D.IsIso (mkFin2 (q ^ 5) (-q⁻¹ ^ 2) (-1)) ∨ D.IsIso (mkFin2 (q ^ 3) (-q ^ 2) (-1)))) ∨
  (∃ q : Kˣ, IsPrimitiveRoot (q : K) 7 ∧
    (D.IsIso (mkFin2 (-q) (-q⁻¹ ^ 3) (-1)) ∨ D.IsIso (mkFin2 (-q⁻¹ ^ 2) (-q ^ 3) (-1))))

/-- Definitional unfolding lemma for `IsTable1RankTwoGDD`. -/
theorem isTable1RankTwoGDD_def {K : Type*} [CommRing K]
    (D : GeneralizedDynkinDiagram (Fin 2) Kˣ) :
    IsTable1RankTwoGDD D =
      ((∃ q : Kˣ, q ≠ 1 ∧ (D.IsIso (mkFin2 q q⁻¹ q) ∨ D.IsIso (mkFin2 (-1) q⁻¹ q) ∨
        D.IsIso (mkFin2 (-1) q (-1)))) ∨
      (∃ q : Kˣ, (q : K) ^ 2 ≠ 1 ∧ (D.IsIso (mkFin2 (q ^ 2) (q⁻¹ ^ 2) q) ∨
        D.IsIso (mkFin2 (q⁻¹ ^ 2) (q ^ 2) (-q⁻¹)) ∨
        D.IsIso (mkFin2 (-1) (q⁻¹ ^ 2) q) ∨ D.IsIso (mkFin2 (-1) (q ^ 2) (-q⁻¹)))) ∨
      (∃ q : Kˣ, IsPrimitiveRoot (q : K) 3 ∧
        (D.IsIso (mkFin2 (-q⁻¹) (-q) q) ∨ D.IsIso (mkFin2 (-1) (-q) q))) ∨
      (∃ ξ q : Kˣ, IsPrimitiveRoot (ξ : K) 3 ∧ q ≠ 1 ∧ (q : K) ^ 3 ≠ 1 ∧
        D.IsIso (mkFin2 ξ q⁻¹ q)) ∨
      (∃ q : Kˣ, (q : K) ^ 2 ≠ 1 ∧ (q : K) ^ 3 ≠ 1 ∧
        D.IsIso (mkFin2 q (q⁻¹ ^ 3) (q ^ 3))) ∨
      (∃ q : Kˣ, IsPrimitiveRoot (q : K) 12 ∧
        (D.IsIso (mkFin2 (-q⁻¹ ^ 2) (-q ^ 3) (-q ^ 2)) ∨
          D.IsIso (mkFin2 (-q⁻¹ ^ 2) q⁻¹ (-1)) ∨ D.IsIso (mkFin2 (-q ^ 2) (-q) (-1)) ∨
          D.IsIso (mkFin2 (-q ^ 3) q (-1)) ∨ D.IsIso (mkFin2 (-q ^ 3) (-q⁻¹) (-1)))) ∨
      (∃ q : Kˣ, IsPrimitiveRoot (q : K) 12 ∧ (D.IsIso (mkFin2 (-q ^ 2) q (-q ^ 2)) ∨
        D.IsIso (mkFin2 (-q ^ 2) (q ^ 3) (-1)) ∨ D.IsIso (mkFin2 (-q⁻¹) (-q ^ 3) (-1)))) ∨
      (∃ q : Kˣ, IsPrimitiveRoot (q : K) 9 ∧ (D.IsIso (mkFin2 (-q) (q⁻¹ ^ 2) (q ^ 3)) ∨
        D.IsIso (mkFin2 (q ^ 3) q⁻¹ (-1)) ∨ D.IsIso (mkFin2 (-q ^ 2) q (-1)))) ∨
      (∃ q : Kˣ, IsPrimitiveRoot (q : K) 8 ∧ (D.IsIso (mkFin2 (q ^ 2) q q⁻¹) ∨
        D.IsIso (mkFin2 (q ^ 2) (-q⁻¹) (-1)) ∨ D.IsIso (mkFin2 q (-q) (-1)))) ∨
      (∃ q : Kˣ, IsPrimitiveRoot (q : K) 24 ∧
        (D.IsIso (mkFin2 (q ^ 6) (-q⁻¹) (-q⁻¹ ^ 4)) ∨ D.IsIso (mkFin2 (q ^ 6) q q⁻¹) ∨
          D.IsIso (mkFin2 (-q⁻¹ ^ 4) (q ^ 5) (-1)) ∨ D.IsIso (mkFin2 q (q⁻¹ ^ 5) (-1)))) ∨
      (∃ q : Kˣ, IsPrimitiveRoot (q : K) 5 ∧
        (D.IsIso (mkFin2 q (q ^ 2) (-1)) ∨ D.IsIso (mkFin2 (-q⁻¹ ^ 2) (q⁻¹ ^ 2) (-1)))) ∨
      (∃ q : Kˣ, IsPrimitiveRoot (q : K) 20 ∧ (D.IsIso (mkFin2 q (q⁻¹ ^ 3) (-1)) ∨
        D.IsIso (mkFin2 (-q) (-q⁻¹ ^ 3) (-1)) ∨ D.IsIso (mkFin2 (-q⁻¹ ^ 2) (q ^ 3) (-1)) ∨
        D.IsIso (mkFin2 (-q⁻¹ ^ 2) (-q ^ 3) (-1)))) ∨
      (∃ q : Kˣ, IsPrimitiveRoot (q : K) 15 ∧ (D.IsIso (mkFin2 (-q) (-q⁻¹ ^ 3) (q ^ 5)) ∨
        D.IsIso (mkFin2 (q ^ 3) (-q ^ 4) (-q⁻¹ ^ 4)) ∨
        D.IsIso (mkFin2 (q ^ 5) (-q⁻¹ ^ 2) (-1)) ∨ D.IsIso (mkFin2 (q ^ 3) (-q ^ 2) (-1)))) ∨
      (∃ q : Kˣ, IsPrimitiveRoot (q : K) 7 ∧ (D.IsIso (mkFin2 (-q) (-q⁻¹ ^ 3) (-1)) ∨
        D.IsIso (mkFin2 (-q⁻¹ ^ 2) (-q ^ 3) (-1))))) := by rfl

section IntroHelpers
variable {K : Type*} [CommRing K] {D : GeneralizedDynkinDiagram (Fin 2) Kˣ}
private lemma t1_type7 (h : ∃ q : Kˣ, q ≠ 1 ∧ (D.IsIso (mkFin2 q q⁻¹ q) ∨
    D.IsIso (mkFin2 (-1) q⁻¹ q) ∨ D.IsIso (mkFin2 (-1) q (-1)))) : IsTable1RankTwoGDD D :=
  Or.inl h
private lemma t1_type23 (h : ∃ q : Kˣ, (q : K) ^ 2 ≠ 1 ∧
    (D.IsIso (mkFin2 (q ^ 2) (q⁻¹ ^ 2) q) ∨ D.IsIso (mkFin2 (q⁻¹ ^ 2) (q ^ 2) (-q⁻¹)) ∨
      D.IsIso (mkFin2 (-1) (q⁻¹ ^ 2) q) ∨ D.IsIso (mkFin2 (-1) (q ^ 2) (-q⁻¹)))) :
    IsTable1RankTwoGDD D := Or.inr (Or.inl h)
private lemma t1_type4 (h : ∃ q : Kˣ, IsPrimitiveRoot (q : K) 3 ∧
    (D.IsIso (mkFin2 (-q⁻¹) (-q) q) ∨ D.IsIso (mkFin2 (-1) (-q) q))) : IsTable1RankTwoGDD D :=
  Or.inr (Or.inr (Or.inl h))
private lemma t1_row6 (h : ∃ ξ q : Kˣ, IsPrimitiveRoot (ξ : K) 3 ∧ q ≠ 1 ∧
    (q : K) ^ 3 ≠ 1 ∧ D.IsIso (mkFin2 ξ q⁻¹ q)) : IsTable1RankTwoGDD D :=
  Or.inr (Or.inr (Or.inr (Or.inl h)))
private lemma t1_row11 (h : ∃ q : Kˣ, (q : K) ^ 2 ≠ 1 ∧ (q : K) ^ 3 ≠ 1 ∧
    D.IsIso (mkFin2 q (q⁻¹ ^ 3) (q ^ 3))) : IsTable1RankTwoGDD D :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
private lemma t1_row8 (h : ∃ q : Kˣ, IsPrimitiveRoot (q : K) 12 ∧
    (D.IsIso (mkFin2 (-q⁻¹ ^ 2) (-q ^ 3) (-q ^ 2)) ∨
      D.IsIso (mkFin2 (-q⁻¹ ^ 2) q⁻¹ (-1)) ∨ D.IsIso (mkFin2 (-q ^ 2) (-q) (-1)) ∨
      D.IsIso (mkFin2 (-q ^ 3) q (-1)) ∨ D.IsIso (mkFin2 (-q ^ 3) (-q⁻¹) (-1)))) :
    IsTable1RankTwoGDD D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
private lemma t1_row9 (h : ∃ q : Kˣ, IsPrimitiveRoot (q : K) 12 ∧
    (D.IsIso (mkFin2 (-q ^ 2) q (-q ^ 2)) ∨ D.IsIso (mkFin2 (-q ^ 2) (q ^ 3) (-1)) ∨
      D.IsIso (mkFin2 (-q⁻¹) (-q ^ 3) (-1)))) : IsTable1RankTwoGDD D :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
private lemma t1_row10 (h : ∃ q : Kˣ, IsPrimitiveRoot (q : K) 9 ∧
    (D.IsIso (mkFin2 (-q) (q⁻¹ ^ 2) (q ^ 3)) ∨ D.IsIso (mkFin2 (q ^ 3) q⁻¹ (-1)) ∨
      D.IsIso (mkFin2 (-q ^ 2) q (-1)))) : IsTable1RankTwoGDD D :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
private lemma t1_row12 (h : ∃ q : Kˣ, IsPrimitiveRoot (q : K) 8 ∧
    (D.IsIso (mkFin2 (q ^ 2) q q⁻¹) ∨ D.IsIso (mkFin2 (q ^ 2) (-q⁻¹) (-1)) ∨
      D.IsIso (mkFin2 q (-q) (-1)))) : IsTable1RankTwoGDD D :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
private lemma t1_row13 (h : ∃ q : Kˣ, IsPrimitiveRoot (q : K) 24 ∧
    (D.IsIso (mkFin2 (q ^ 6) (-q⁻¹) (-q⁻¹ ^ 4)) ∨ D.IsIso (mkFin2 (q ^ 6) q q⁻¹) ∨
      D.IsIso (mkFin2 (-q⁻¹ ^ 4) (q ^ 5) (-1)) ∨ D.IsIso (mkFin2 q (q⁻¹ ^ 5) (-1)))) :
    IsTable1RankTwoGDD D :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
private lemma t1_row14 (h : ∃ q : Kˣ, IsPrimitiveRoot (q : K) 5 ∧
    (D.IsIso (mkFin2 q (q ^ 2) (-1)) ∨ D.IsIso (mkFin2 (-q⁻¹ ^ 2) (q⁻¹ ^ 2) (-1)))) :
    IsTable1RankTwoGDD D :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
private lemma t1_row15 (h : ∃ q : Kˣ, IsPrimitiveRoot (q : K) 20 ∧
    (D.IsIso (mkFin2 q (q⁻¹ ^ 3) (-1)) ∨ D.IsIso (mkFin2 (-q) (-q⁻¹ ^ 3) (-1)) ∨
      D.IsIso (mkFin2 (-q⁻¹ ^ 2) (q ^ 3) (-1)) ∨
      D.IsIso (mkFin2 (-q⁻¹ ^ 2) (-q ^ 3) (-1)))) : IsTable1RankTwoGDD D :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inl h)))))))))))
private lemma t1_row16 (h : ∃ q : Kˣ, IsPrimitiveRoot (q : K) 15 ∧
    (D.IsIso (mkFin2 (-q) (-q⁻¹ ^ 3) (q ^ 5)) ∨
      D.IsIso (mkFin2 (q ^ 3) (-q ^ 4) (-q⁻¹ ^ 4)) ∨
      D.IsIso (mkFin2 (q ^ 5) (-q⁻¹ ^ 2) (-1)) ∨ D.IsIso (mkFin2 (q ^ 3) (-q ^ 2) (-1)))) :
    IsTable1RankTwoGDD D :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inl h))))))))))))
private lemma t1_row17 (h : ∃ q : Kˣ, IsPrimitiveRoot (q : K) 7 ∧
    (D.IsIso (mkFin2 (-q) (-q⁻¹ ^ 3) (-1)) ∨ D.IsIso (mkFin2 (-q⁻¹ ^ 2) (-q ^ 3) (-1)))) :
    IsTable1RankTwoGDD D :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr h))))))))))))
end IntroHelpers

/-- `IsTable1RankTwoGDD` is invariant under diagram isomorphism. -/
theorem isTable1RankTwoGDD_of_isIso {K : Type*} [CommRing K]
    {D₁ D₂ : GeneralizedDynkinDiagram (Fin 2) Kˣ}
    (hiso : D₁.IsIso D₂) (h2 : IsTable1RankTwoGDD D₂) : IsTable1RankTwoGDD D₁ := by
  have tr : ∀ {E : GeneralizedDynkinDiagram (Fin 2) Kˣ}, D₂.IsIso E → D₁.IsIso E :=
    hiso.trans
  rcases h2 with ⟨q, hq, h⟩ | ⟨q, hq, h⟩ | ⟨q, hq, h⟩ | ⟨ξ, q, hξ, hq1, hq3, h⟩ |
    ⟨q, hq2, hq3, h⟩ | ⟨q, hq, h⟩ | ⟨q, hq, h⟩ | ⟨q, hq, h⟩ | ⟨q, hq, h⟩ |
    ⟨q, hq, h⟩ | ⟨q, hq, h⟩ | ⟨q, hq, h⟩ | ⟨q, hq, h⟩ | ⟨q, hq, h⟩
  · exact t1_type7 ⟨q, hq, h.imp tr (Or.imp tr tr)⟩
  · exact t1_type23 ⟨q, hq, h.imp tr (Or.imp tr (Or.imp tr tr))⟩
  · exact t1_type4 ⟨q, hq, h.imp tr tr⟩
  · exact t1_row6 ⟨ξ, q, hξ, hq1, hq3, tr h⟩
  · exact t1_row11 ⟨q, hq2, hq3, tr h⟩
  · exact t1_row8 ⟨q, hq, h.imp tr (Or.imp tr (Or.imp tr (Or.imp tr tr)))⟩
  · exact t1_row9 ⟨q, hq, h.imp tr (Or.imp tr tr)⟩
  · exact t1_row10 ⟨q, hq, h.imp tr (Or.imp tr tr)⟩
  · exact t1_row12 ⟨q, hq, h.imp tr (Or.imp tr tr)⟩
  · exact t1_row13 ⟨q, hq, h.imp tr (Or.imp tr (Or.imp tr tr))⟩
  · exact t1_row14 ⟨q, hq, h.imp tr tr⟩
  · exact t1_row15 ⟨q, hq, h.imp tr (Or.imp tr (Or.imp tr tr))⟩
  · exact t1_row16 ⟨q, hq, h.imp tr (Or.imp tr (Or.imp tr tr))⟩
  · exact t1_row17 ⟨q, hq, h.imp tr tr⟩

/-! ### 2. `Fin 2` reflection and isomorphism helpers -/

section Fin2Helpers

variable {K : Type*} [Field K]

private lemma fin2_eq_zero_or_one (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j <;> simp

private lemma mkFin2_isIso_swap (d₀ e d₁ : Kˣ) :
    (mkFin2 d₀ e d₁).IsIso (mkFin2 d₁ e d₀) := by
  refine isIso_iff.mpr ⟨{ equiv := Equiv.swap 0 1, vertexLabel_eq := ?_, edgeLabel_eq := ?_ }⟩
  · intro i; fin_cases i <;> simp
  · intro i j; fin_cases i <;> fin_cases j <;> simp

private lemma isIso_of_mkFin2_eq {d₀ e d₁ c₀ ce c₁ : Kˣ}
    (h0 : d₀ = c₀) (he : e = ce) (h1 : d₁ = c₁) :
    (mkFin2 d₀ e d₁).IsIso (mkFin2 c₀ ce c₁) := by
  subst h0; subst he; subst h1; exact IsIso.refl _

private lemma isIso_of_mkFin2_swap {d₀ e d₁ c₀ ce c₁ : Kˣ}
    (h0 : d₀ = c₁) (he : e = ce) (h1 : d₁ = c₀) :
    (mkFin2 d₀ e d₁).IsIso (mkFin2 c₀ ce c₁) := by
  subst h0; subst he; subst h1; exact mkFin2_isIso_swap _ _ _

/-- Reflection formula at vertex `0` for `mkFin2 d₀ e d₁` with Cartan integer `-m`. -/
theorem ofBraiding_reflMatrix_mkFin2_zero (d₀ e d₁ : Kˣ) (m : ℕ)
    (hm : braidedCartanInt (valMatrix (mkFin2 d₀ e d₁).toUpperBraiding) 0 1 = -(m : ℤ)) :
    ofBraiding (reflMatrix (mkFin2 d₀ e d₁).toUpperBraiding 0) =
      mkFin2 d₀ (d₀⁻¹ ^ (2 * m) * e⁻¹) (d₁ * d₀ ^ (m * m) * e ^ m) := by
  set q := (mkFin2 d₀ e d₁).toUpperBraiding
  have hof : ofBraiding q = mkFin2 d₀ e d₁ := ofBraiding_toUpperBraiding _
  have hc0 : braidedCartanInt (valMatrix q) 0 0 = 2 := braidedCartanInt_self _ 0
  have hc1 : braidedCartanInt (valMatrix q) 0 1 = -(m : ℤ) := hm
  change ofBraiding (reflectBraiding 0 (braidedCartanInt (valMatrix q) 0) q) = _
  refine GeneralizedDynkinDiagram.ext (funext fun i ↦ ?_) (funext₂ fun i j ↦ ?_)
  · rcases fin2_eq_zero_or_one i with rfl | rfl
    · rw [ofBraiding_reflectBraiding_vertexLabel q hc0 0, hof]
      simp
    · rw [ofBraiding_reflectBraiding_vertexLabel q hc0 1, hof]
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hc1, mkFin2_vertexLabel_zero,
        mkFin2_vertexLabel_one, mkFin2_edgeLabel_zero_one, neg_neg, neg_sq]
      rw [show ((m : ℤ) ^ 2) = ((m * m : ℕ) : ℤ) by push_cast; ring]
      rw [zpow_natCast, zpow_natCast]
  · rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
    · simp
    · rw [ofBraiding_reflectBraiding_edgeLabel_of_ne q hc0 (by decide : (0 : Fin 2) ≠ 1), hof]
      simp only [hc1, mkFin2_vertexLabel_zero, mkFin2_edgeLabel_zero_one, ↓reduceIte]
      rw [show (2 : ℤ) * (-(m : ℤ)) = -((2 * m : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast, inv_pow, mul_comm]
    · rw [edgeLabel_symm,
        ofBraiding_reflectBraiding_edgeLabel_of_ne q hc0 (by decide : (0 : Fin 2) ≠ 1), hof]
      simp only [hc1, mkFin2_vertexLabel_zero, mkFin2_edgeLabel_zero_one, ↓reduceIte,
        mkFin2_edgeLabel_one_zero]
      rw [show (2 : ℤ) * (-(m : ℤ)) = -((2 * m : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast, inv_pow, mul_comm]
    · simp

/-- Reflection formula at vertex `1` for `mkFin2 d₀ e d₁` with Cartan integer `-m`. -/
theorem ofBraiding_reflMatrix_mkFin2_one (d₀ e d₁ : Kˣ) (m : ℕ)
    (hm : braidedCartanInt (valMatrix (mkFin2 d₀ e d₁).toUpperBraiding) 1 0 = -(m : ℤ)) :
    ofBraiding (reflMatrix (mkFin2 d₀ e d₁).toUpperBraiding 1) =
      mkFin2 (d₀ * d₁ ^ (m * m) * e ^ m) (d₁⁻¹ ^ (2 * m) * e⁻¹) d₁ := by
  set q := (mkFin2 d₀ e d₁).toUpperBraiding
  have hof : ofBraiding q = mkFin2 d₀ e d₁ := ofBraiding_toUpperBraiding _
  have hc1 : braidedCartanInt (valMatrix q) 1 1 = 2 := braidedCartanInt_self _ 1
  have hc0 : braidedCartanInt (valMatrix q) 1 0 = -(m : ℤ) := hm
  change ofBraiding (reflectBraiding 1 (braidedCartanInt (valMatrix q) 1) q) = _
  refine GeneralizedDynkinDiagram.ext (funext fun i ↦ ?_) (funext₂ fun i j ↦ ?_)
  · rcases fin2_eq_zero_or_one i with rfl | rfl
    · rw [ofBraiding_reflectBraiding_vertexLabel q hc1 0, hof]
      simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, hc0, mkFin2_vertexLabel_zero,
        mkFin2_vertexLabel_one, mkFin2_edgeLabel_one_zero, neg_neg, neg_sq]
      rw [show ((m : ℤ) ^ 2) = ((m * m : ℕ) : ℤ) by push_cast; ring]
      rw [zpow_natCast, zpow_natCast]
    · rw [ofBraiding_reflectBraiding_vertexLabel q hc1 1, hof]
      simp
  · rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
    · simp
    · rw [ofBraiding_reflectBraiding_edgeLabel_of_ne q hc1 (by decide : (0 : Fin 2) ≠ 1), hof]
      simp only [hc0, mkFin2_vertexLabel_one, mkFin2_edgeLabel_zero_one, ↓reduceIte,
        show (0 : Fin 2) ≠ 1 by decide]
      rw [show (2 : ℤ) * (-(m : ℤ)) = -((2 * m : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast, inv_pow, mul_comm]
    · rw [edgeLabel_symm,
        ofBraiding_reflectBraiding_edgeLabel_of_ne q hc1 (by decide : (0 : Fin 2) ≠ 1), hof]
      simp only [hc0, mkFin2_vertexLabel_one, mkFin2_edgeLabel_zero_one, ↓reduceIte,
        show (0 : Fin 2) ≠ 1 by decide, mkFin2_edgeLabel_one_zero]
      rw [show (2 : ℤ) * (-(m : ℤ)) = -((2 * m : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast, inv_pow, mul_comm]
    · simp

private lemma adm_and_cartan_mkFin2_zero (d₀ e d₁ : Kˣ) (m : ℕ) (hd₀ : d₀ ≠ 1)
    (hz : d₀ ^ (m + 1) = 1 ∨ d₀ ^ m * e = 1)
    (hmin : ∀ s < m, d₀ ^ (s + 1) ≠ 1 ∧ d₀ ^ s * e ≠ 1) :
    IsAdmissibleAt (valMatrix (mkFin2 d₀ e d₁).toUpperBraiding) 0 1 ∧
      braidedCartanInt (valMatrix (mkFin2 d₀ e d₁).toUpperBraiding) 0 1 = -(m : ℤ) := by
  set q := (mkFin2 d₀ e d₁).toUpperBraiding
  have hof : ofBraiding q = mkFin2 d₀ e d₁ := ofBraiding_toUpperBraiding _
  have hq0 : valMatrix q 0 0 = (d₀ : K) := by
    have := congrArg (fun E ↦ E.vertexLabel 0) hof
    simpa [valMatrix_apply] using congrArg Units.val this
  have hmu : mutualBraiding (valMatrix q) 0 1 = (e : K) := by
    have := congrArg (fun E ↦ E.edgeLabel 0 1) hof
    rw [ofBraiding_edgeLabel_of_ne _ (by decide), mkFin2_edgeLabel_zero_one] at this
    simpa [mutualBraiding_valMatrix] using congrArg Units.val this
  have hne : valMatrix q 0 0 ≠ 1 := by rw [hq0]; intro h; exact hd₀ (Units.ext h)
  have hserre : ∀ s, serreFactor (valMatrix q) 0 1 s = 0 ↔
      d₀ ^ (s + 1) = 1 ∨ d₀ ^ s * e = 1 := fun s ↦ by
    rw [serreFactor_eq_zero_iff_pow_or_mul hne, hq0, hmu]
    simp only [← Units.val_pow_eq_pow_val, ← Units.val_mul, Units.val_eq_one]
  exact isAdmissibleAt_and_braidedCartanInt_of_serreFactor (by decide : (0 : Fin 2) ≠ 1)
    ((hserre m).mpr hz) (fun s hs h0 ↦ by
      rcases (hserre s).mp h0 with h1 | h2
      · exact (hmin s hs).1 h1
      · exact (hmin s hs).2 h2)

private lemma adm_and_cartan_mkFin2_one (d₀ e d₁ : Kˣ) (m : ℕ) (hd₁ : d₁ ≠ 1)
    (hz : d₁ ^ (m + 1) = 1 ∨ d₁ ^ m * e = 1)
    (hmin : ∀ s < m, d₁ ^ (s + 1) ≠ 1 ∧ d₁ ^ s * e ≠ 1) :
    IsAdmissibleAt (valMatrix (mkFin2 d₀ e d₁).toUpperBraiding) 1 0 ∧
      braidedCartanInt (valMatrix (mkFin2 d₀ e d₁).toUpperBraiding) 1 0 = -(m : ℤ) := by
  set q := (mkFin2 d₀ e d₁).toUpperBraiding
  have hof : ofBraiding q = mkFin2 d₀ e d₁ := ofBraiding_toUpperBraiding _
  have hq1 : valMatrix q 1 1 = (d₁ : K) := by
    have := congrArg (fun E ↦ E.vertexLabel 1) hof
    simpa [valMatrix_apply] using congrArg Units.val this
  have hmu : mutualBraiding (valMatrix q) 1 0 = (e : K) := by
    have := congrArg (fun E ↦ E.edgeLabel 1 0) hof
    rw [ofBraiding_edgeLabel_of_ne _ (by decide), mkFin2_edgeLabel_one_zero] at this
    simpa [mutualBraiding_valMatrix] using congrArg Units.val this
  have hne : valMatrix q 1 1 ≠ 1 := by rw [hq1]; intro h; exact hd₁ (Units.ext h)
  have hserre : ∀ s, serreFactor (valMatrix q) 1 0 s = 0 ↔
      d₁ ^ (s + 1) = 1 ∨ d₁ ^ s * e = 1 := fun s ↦ by
    rw [serreFactor_eq_zero_iff_pow_or_mul hne, hq1, hmu]
    simp only [← Units.val_pow_eq_pow_val, ← Units.val_mul, Units.val_eq_one]
  exact isAdmissibleAt_and_braidedCartanInt_of_serreFactor (by decide : (1 : Fin 2) ≠ 0)
    ((hserre m).mpr hz) (fun s hs h0 ↦ by
      rcases (hserre s).mp h0 with h1 | h2
      · exact (hmin s hs).1 h1
      · exact (hmin s hs).2 h2)

private lemma cartan_mkFin2_zero_1 (d₀ e d₁ : Kˣ) (hd₀ : d₀ ≠ 1) (he : e ≠ 1)
    (hz : d₀ ^ 2 = 1 ∨ d₀ * e = 1) :
    braidedCartanInt (valMatrix (mkFin2 d₀ e d₁).toUpperBraiding) 0 1 = -(1 : ℕ) :=
  (adm_and_cartan_mkFin2_zero d₀ e d₁ 1 hd₀ (by simpa using hz) fun s hs ↦ by
    rcases Nat.lt_one_iff.mp hs with rfl; simpa using ⟨hd₀, he⟩).2

private lemma cartan_mkFin2_one_1 (d₀ e d₁ : Kˣ) (hd₁ : d₁ ≠ 1) (he : e ≠ 1)
    (hz : d₁ ^ 2 = 1 ∨ d₁ * e = 1) :
    braidedCartanInt (valMatrix (mkFin2 d₀ e d₁).toUpperBraiding) 1 0 = -(1 : ℕ) :=
  (adm_and_cartan_mkFin2_one d₀ e d₁ 1 hd₁ (by simpa using hz) fun s hs ↦ by
    rcases Nat.lt_one_iff.mp hs with rfl; simpa using ⟨hd₁, he⟩).2

private lemma rootStringLen_submatrix_eq (q : Matrix (Fin 2) (Fin 2) Kˣ)
    (σ : Fin 2 ≃ Fin 2) (i j : Fin 2) :
    rootStringLen (valMatrix (q.submatrix σ σ)) i j =
      rootStringLen (valMatrix q) (σ i) (σ j) := by
  by_cases hij : i = j
  · subst hij; rw [rootStringLen_self, rootStringLen_self]
  · have hσ : σ i ≠ σ j := fun h ↦ hij (σ.injective h)
    have hsf : ∀ m : ℕ, serreFactor (valMatrix (q.submatrix σ σ)) i j m =
        serreFactor (valMatrix q) (σ i) (σ j) m := by
      intro m; simp [serreFactor_def, mutualBraiding_def, valMatrix_apply]
    simp only [rootStringLen]
    by_cases hex : ∃ m, serreFactor (valMatrix q) (σ i) (σ j) m = 0
    · have hex' : ∃ m, serreFactor (valMatrix (q.submatrix σ σ)) i j m = 0 := by
        simpa [hsf] using hex
      rw [dite_eq_left ⟨hij, hex'⟩, dite_eq_left ⟨hσ, hex⟩]
      classical
      exact le_antisymm
        (Nat.find_min' _ (by rw [hsf]; exact Nat.find_spec hex))
        (Nat.find_min' _ (by rw [← hsf]; exact Nat.find_spec hex'))
    · have hex' : ¬ ∃ m, serreFactor (valMatrix (q.submatrix σ σ)) i j m = 0 := by
        simpa [hsf] using hex
      rw [dite_eq_right (fun h ↦ hex' h.2), dite_eq_right (fun h ↦ hex h.2)]

private lemma ofBraiding_reflMatrix_iso {D₁ D₂ : GeneralizedDynkinDiagram (Fin 2) Kˣ}
    (hiso : D₁.IsIso D₂) (i : Fin 2) :
    ∃ j : Fin 2, (ofBraiding (reflMatrix D₁.toUpperBraiding i)).IsIso
      (ofBraiding (reflMatrix D₂.toUpperBraiding j)) := by
  rcases isIso_iff.mp hiso with ⟨e⟩
  refine ⟨e.equiv i, ?_⟩
  let M : Matrix (Fin 2) (Fin 2) Kˣ := D₂.toUpperBraiding.submatrix e.equiv e.equiv
  have htw : IsTwistEquiv D₁.toUpperBraiding M := by
    refine ofBraiding_eq_iff_isTwistEquiv.mp ?_
    rw [ofBraiding_toUpperBraiding]
    refine GeneralizedDynkinDiagram.ext (funext fun a ↦ ?_) (funext₂ fun a b ↦ ?_)
    · have h2 := congrArg (fun E ↦ E.vertexLabel (e.equiv a)) (ofBraiding_toUpperBraiding D₂)
      rw [ofBraiding_vertexLabel] at h2
      rw [ofBraiding_vertexLabel, ← e.vertexLabel_eq, ← h2]; rfl
    · by_cases hab : a = b
      · subst hab; simp
      · have hene : e.equiv a ≠ e.equiv b := fun h ↦ hab (e.equiv.injective h)
        have h2 := congrArg (fun E ↦ E.edgeLabel (e.equiv a) (e.equiv b))
          (ofBraiding_toUpperBraiding D₂)
        rw [ofBraiding_edgeLabel_of_ne _ hene] at h2
        rw [ofBraiding_edgeLabel_of_ne _ hab, ← e.edgeLabel_eq, ← h2]
        simp [M, mutualBraiding_def]
  have hof_eq : ofBraiding (reflMatrix D₁.toUpperBraiding i) = ofBraiding (reflMatrix M i) :=
    ofBraiding_eq_iff_isTwistEquiv.mpr (htw.reflMatrix i)
  have hsub : reflMatrix M i = (reflMatrix D₂.toUpperBraiding (e.equiv i)).submatrix
      e.equiv e.equiv := by
    have hci : ∀ a : Fin 2,
        braidedCartanInt (valMatrix M) i a =
          braidedCartanInt (valMatrix D₂.toUpperBraiding) (e.equiv i) (e.equiv a) := by
      intro a
      by_cases ha : i = a
      · subst ha; rw [braidedCartanInt_self, braidedCartanInt_self]
      · have hne : e.equiv i ≠ e.equiv a := fun h ↦ ha (e.equiv.injective h)
        rw [braidedCartanInt_of_ne _ ha, braidedCartanInt_of_ne _ hne,
          rootStringLen_submatrix_eq]
    ext a b
    simp [reflMatrix, reflectBraiding_apply, hci, M]
  rw [hof_eq, hsub]
  refine isIso_iff.mpr ⟨{
    equiv := e.equiv
    vertexLabel_eq := fun a ↦ by simp
    edgeLabel_eq := fun a b ↦ by
      by_cases hab : a = b
      · subst hab; simp
      · have hne : e.equiv a ≠ e.equiv b := fun h ↦ hab (e.equiv.injective h)
        simp [hab, hne, mutualBraiding_def] }⟩

private lemma isArithmetic_ofBraiding_reflMatrix {D : GeneralizedDynkinDiagram (Fin 2) Kˣ}
    (h : D.IsArithmetic) (i : Fin 2) :
    (ofBraiding (reflMatrix D.toUpperBraiding i)).IsArithmetic := by
  have hq : IsArithmeticBraiding D.toUpperBraiding := by
    rwa [← isArithmetic_ofBraiding_iff, ofBraiding_toUpperBraiding]
  exact (isArithmetic_ofBraiding_iff _).mpr (hq.reflMatrix i)

private lemma neg_one_ne_one_units [CharZero K] : (-1 : Kˣ) ≠ 1 := by
  intro h
  have hK : (-1 : K) = 1 := congrArg Units.val h
  exact two_ne_zero (by linear_combination -hK : (2 : K) = 0)

private lemma units_sq_eq_one_iff (x : Kˣ) : x ^ 2 = 1 ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro h
    have hK : (x : K) ^ 2 = 1 := by
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h
    rcases sq_eq_one_iff.mp hK with h1 | h2
    · exact Or.inl (Units.ext h1)
    · exact Or.inr (Units.ext h2)
  · rintro (rfl | rfl) <;> simp

private lemma prim3_of_pow {ζ : Kˣ} (h3 : ζ ^ 3 = 1) (h1 : ζ ≠ 1) :
    IsPrimitiveRoot (ζ : K) 3 := by
  have hpowK : (ζ : K) ^ 3 = 1 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h3
  rw [IsPrimitiveRoot.iff_orderOf]
  have hdvd : orderOf (ζ : K) ∣ 3 := orderOf_dvd_of_pow_eq_one hpowK
  have hle : orderOf (ζ : K) ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  have hpos : 0 < orderOf (ζ : K) := Nat.pos_of_dvd_of_pos hdvd (by decide)
  interval_cases hord : orderOf (ζ : K)
  · exfalso; exact h1 (Units.ext (by simpa [hord] using pow_orderOf_eq_one (ζ : K)))
  · norm_num at hdvd
  · rfl

private lemma inv_pow_eq_of_pow {q : Kˣ} {M a b : ℕ} (hpow : q ^ M = 1) (hab : a + b = M) :
    q⁻¹ ^ a = q ^ b := by
  rw [inv_pow]
  exact (eq_inv_of_mul_eq_one_left (by rw [← pow_add, add_comm, hab, hpow])).symm

private lemma adm_cartan_type2_one {d₀ q : Kˣ} (hq2 : (q : K) ^ 2 ≠ 1) :
    IsAdmissibleAt (valMatrix (mkFin2 d₀ (q⁻¹ ^ 2) q).toUpperBraiding) 1 0 ∧
      braidedCartanInt (valMatrix (mkFin2 d₀ (q⁻¹ ^ 2) q).toUpperBraiding) 1 0 = -2 := by
  have hq1 : q ≠ 1 := fun h ↦ hq2 (by simp [h])
  have hq2u : q ^ 2 ≠ 1 := fun h ↦
    hq2 (by simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h)
  exact adm_and_cartan_mkFin2_one d₀ (q⁻¹ ^ 2) q 2 hq1
    (Or.inr (by rw [inv_pow, mul_inv_cancel]))
    (fun s hs ↦ by
      interval_cases s
      · exact ⟨by simpa using hq1, by simpa [inv_pow] using inv_ne_one.mpr hq2u⟩
      · exact ⟨hq2u, fun h ↦ hq1 (inv_eq_one.mp (by rw [← h]; group))⟩)

private lemma adm_cartan_type3_one {d₀ q : Kˣ} (hq2 : (q : K) ^ 2 ≠ 1) :
    IsAdmissibleAt (valMatrix (mkFin2 d₀ (q ^ 2) (-q⁻¹)).toUpperBraiding) 1 0 ∧
      braidedCartanInt (valMatrix (mkFin2 d₀ (q ^ 2) (-q⁻¹)).toUpperBraiding) 1 0 = -2 := by
  have hqm1 : q ≠ -1 := fun h ↦ hq2 (by simp [h])
  have hq2u : q ^ 2 ≠ 1 := fun h ↦
    hq2 (by simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h)
  have hnq1 : (-q⁻¹ : Kˣ) ≠ 1 := fun h ↦ hqm1 (by
    have := congrArg (· * q) h; simpa using this.symm)
  exact adm_and_cartan_mkFin2_one d₀ (q ^ 2) (-q⁻¹) 2 hnq1
    (Or.inr (by rw [neg_sq, inv_pow, inv_mul_cancel]))
    (fun s hs ↦ by
      interval_cases s
      · exact ⟨by simpa using hnq1, by simpa using hq2u⟩
      · refine ⟨by rw [neg_sq, inv_pow]; exact inv_ne_one.mpr hq2u, fun h ↦ hqm1 ?_⟩
        have h1 : (-q : Kˣ) = 1 := by
          rw [pow_one, sq, ← mul_assoc, neg_mul, inv_mul_cancel, neg_one_mul] at h; exact h
        exact neg_eq_iff_eq_neg.mp h1)

end Fin2Helpers

/-! ### 3. Sporadic cyclotomic chamber checker -/

section SporadicChecker

private structure SporadicChamber where
  d₀ : SignedLabel
  e : SignedLabel
  d₁ : SignedLabel
  m₀ : ℕ
  m₁ : ℕ
  r₀ : ℕ
  swap₀ : Bool
  r₁ : ℕ
  swap₁ : Bool

private def checkCartanSL (M : ℕ) (d e : SignedLabel) (m : ℕ) : Bool :=
  !(d.isOne M) && SignedLabel.serreZeroB M d e m &&
  (List.range m).all (fun s ↦ !(SignedLabel.serreZeroB M d e s))

private def refl0SL (M : ℕ) (c : SporadicChamber) : SignedLabel × SignedLabel × SignedLabel :=
  let ne := SignedLabel.mul M ((c.d₀.inv M).npow M (2 * c.m₀)) (c.e.inv M)
  let nd₁ := SignedLabel.mul M (SignedLabel.mul M c.d₁ (c.d₀.npow M (c.m₀ * c.m₀)))
    (c.e.npow M c.m₀)
  (c.d₀, ne, nd₁)

private def refl1SL (M : ℕ) (c : SporadicChamber) : SignedLabel × SignedLabel × SignedLabel :=
  let nd₀ := SignedLabel.mul M (SignedLabel.mul M c.d₀ (c.d₁.npow M (c.m₁ * c.m₁)))
    (c.e.npow M c.m₁)
  let ne := SignedLabel.mul M ((c.d₁.inv M).npow M (2 * c.m₁)) (c.e.inv M)
  (nd₀, ne, c.d₁)

private def matchChamberSL (M : ℕ) (a : SignedLabel × SignedLabel × SignedLabel)
    (b : SporadicChamber) (sw : Bool) : Bool :=
  if sw then
    SignedLabel.eqb M a.1 b.d₁ && SignedLabel.eqb M a.2.1 b.e && SignedLabel.eqb M a.2.2 b.d₀
  else
    SignedLabel.eqb M a.1 b.d₀ && SignedLabel.eqb M a.2.1 b.e && SignedLabel.eqb M a.2.2 b.d₁

private def checkSporadicOrbit (M : ℕ) (chs : List SporadicChamber)
    (paths : List (List Bool)) : Bool :=
  (1 ≤ M) && (chs.length == paths.length) && (0 < chs.length) &&
  chs.all (fun c ↦
    checkCartanSL M c.d₀ c.e c.m₀ && checkCartanSL M c.d₁ c.e c.m₁ &&
    (match chs[c.r₀]? with
      | some tgt => matchChamberSL M (refl0SL M c) tgt c.swap₀ | none => false) &&
    (match chs[c.r₁]? with
      | some tgt => matchChamberSL M (refl1SL M c) tgt c.swap₁ | none => false)) &&
  (List.range chs.length).all (fun idx ↦
    match paths[idx]? with
    | none => false
    | some p =>
      let final := p.foldl (fun cur step ↦
        match chs[cur]? with | none => chs.length | some c => if step then c.r₁ else c.r₀) 0
      final == idx)

private def evalChamber {K : Type*} [CommRing K] (q : Kˣ) (c : SporadicChamber) :
    GeneralizedDynkinDiagram (Fin 2) Kˣ := mkFin2 (c.d₀.eval q) (c.e.eval q) (c.d₁.eval q)

private def sl (neg : Bool) (e : ℕ) : SignedLabel := ⟨neg, e⟩
private def row8Chambers : List SporadicChamber := [
  ⟨sl true 10, sl true 3, sl true 2, 2, 2, 1, false, 2, true⟩,
  ⟨sl true 10, sl false 11, sl true 0, 2, 1, 0, false, 3, false⟩,
  ⟨sl true 2, sl true 1, sl true 0, 2, 1, 0, true, 4, false⟩,
  ⟨sl true 3, sl false 1, sl true 0, 3, 1, 4, false, 1, false⟩,
  ⟨sl true 3, sl true 11, sl true 0, 3, 1, 3, false, 2, false⟩]
private def row8Paths : List (List Bool) := [[], [false], [true], [false, true], [true, true]]
private def row9Chambers : List SporadicChamber := [
  ⟨sl true 2, sl false 1, sl true 2, 2, 2, 1, false, 1, true⟩,
  ⟨sl true 2, sl false 3, sl true 0, 2, 1, 0, false, 2, false⟩,
  ⟨sl true 11, sl true 3, sl true 0, 3, 1, 2, false, 1, false⟩]
private def row9Paths : List (List Bool) := [[], [false], [false, true]]
private def row10Chambers : List SporadicChamber := [
  ⟨sl true 1, sl false 7, sl false 3, 2, 2, 0, false, 1, true⟩,
  ⟨sl false 3, sl false 8, sl true 0, 2, 1, 0, true, 2, false⟩,
  ⟨sl true 2, sl false 1, sl true 0, 4, 1, 2, false, 1, false⟩]
private def row10Paths : List (List Bool) := [[], [true], [true, true]]
private def row12Chambers : List SporadicChamber := [
  ⟨sl false 2, sl false 1, sl false 7, 3, 1, 1, false, 0, false⟩,
  ⟨sl false 2, sl true 7, sl true 0, 3, 1, 0, false, 2, false⟩,
  ⟨sl false 1, sl true 1, sl true 0, 3, 1, 2, false, 1, false⟩]
private def row12Paths : List (List Bool) := [[], [false], [false, true]]
private def row13Chambers : List SporadicChamber := [
  ⟨sl false 6, sl true 23, sl true 20, 3, 2, 1, false, 2, true⟩,
  ⟨sl false 6, sl false 1, sl false 23, 3, 1, 0, false, 1, false⟩,
  ⟨sl true 20, sl false 5, sl true 0, 2, 1, 0, true, 3, false⟩,
  ⟨sl false 1, sl false 19, sl true 0, 5, 1, 3, false, 2, false⟩]
private def row13Paths : List (List Bool) := [[], [false], [true], [true, true]]
private def row14Chambers : List SporadicChamber := [
  ⟨sl false 1, sl false 2, sl true 0, 3, 1, 0, false, 1, false⟩,
  ⟨sl true 3, sl false 3, sl true 0, 4, 1, 1, false, 0, false⟩]
private def row14Paths : List (List Bool) := [[], [true]]
private def row15Chambers : List SporadicChamber := [
  ⟨sl false 1, sl false 17, sl true 0, 3, 1, 0, false, 2, false⟩,
  ⟨sl true 1, sl true 17, sl true 0, 3, 1, 1, false, 3, false⟩,
  ⟨sl true 18, sl false 3, sl true 0, 4, 1, 3, false, 0, false⟩,
  ⟨sl true 18, sl true 3, sl true 0, 4, 1, 2, false, 1, false⟩]
private def row15Paths : List (List Bool) := [[], [true, false, true], [true], [true, false]]
private def row16Chambers : List SporadicChamber := [
  ⟨sl true 1, sl true 12, sl false 5, 3, 2, 0, false, 2, true⟩,
  ⟨sl false 3, sl true 4, sl true 11, 4, 1, 3, false, 1, false⟩,
  ⟨sl false 5, sl true 13, sl true 0, 2, 1, 0, true, 3, false⟩,
  ⟨sl false 3, sl true 2, sl true 0, 4, 1, 1, false, 2, false⟩]
private def row16Paths : List (List Bool) := [[], [true, true, false], [true], [true, true]]
private def row17Chambers : List SporadicChamber := [
  ⟨sl true 1, sl true 4, sl true 0, 3, 1, 0, false, 1, false⟩,
  ⟨sl true 5, sl true 3, sl true 0, 5, 1, 1, false, 0, false⟩]
private def row17Paths : List (List Bool) := [[], [true]]

private lemma check_row8 : checkSporadicOrbit 12 row8Chambers row8Paths = true := by decide
private lemma check_row9 : checkSporadicOrbit 12 row9Chambers row9Paths = true := by decide
private lemma check_row10 : checkSporadicOrbit 9 row10Chambers row10Paths = true := by decide
private lemma check_row12 : checkSporadicOrbit 8 row12Chambers row12Paths = true := by decide
private lemma check_row13 : checkSporadicOrbit 24 row13Chambers row13Paths = true := by decide
private lemma check_row14 : checkSporadicOrbit 5 row14Chambers row14Paths = true := by decide
private lemma check_row15 : checkSporadicOrbit 20 row15Chambers row15Paths = true := by decide
private lemma check_row16 : checkSporadicOrbit 15 row16Chambers row16Paths = true := by decide
private lemma check_row17 : checkSporadicOrbit 7 row17Chambers row17Paths = true := by decide

section EvalEqs

variable {K : Type*} [Field K]
private lemma eval_sl (q : Kˣ) (neg : Bool) (e : ℕ) :
    (sl neg e).eval q = (if neg then -1 else 1) * q ^ e := rfl
private lemma row8_eval_eq {q : Kˣ} (hq : IsPrimitiveRoot (q : K) 12) :
    evalChamber q row8Chambers[0] = mkFin2 (-q⁻¹ ^ 2) (-q ^ 3) (-q ^ 2) ∧
    evalChamber q row8Chambers[1] = mkFin2 (-q⁻¹ ^ 2) q⁻¹ (-1) ∧
    evalChamber q row8Chambers[2] = mkFin2 (-q ^ 2) (-q) (-1) ∧
    evalChamber q row8Chambers[3] = mkFin2 (-q ^ 3) q (-1) ∧
    evalChamber q row8Chambers[4] = mkFin2 (-q ^ 3) (-q⁻¹) (-1) := by
  have hpow : q ^ 12 = 1 := Units.ext (by simpa using hq.pow_eq_one)
  have h10 : q ^ 10 = q⁻¹ ^ 2 := (inv_pow_eq_of_pow hpow (by decide : 2 + 10 = 12)).symm
  have h11 : q ^ 11 = q⁻¹ := by
    simpa using (inv_pow_eq_of_pow hpow (by decide : 1 + 11 = 12)).symm
  simp [evalChamber, row8Chambers, eval_sl, h10, h11]
private lemma row9_eval_eq {q : Kˣ} (hq : IsPrimitiveRoot (q : K) 12) :
    evalChamber q row9Chambers[0] = mkFin2 (-q ^ 2) q (-q ^ 2) ∧
    evalChamber q row9Chambers[1] = mkFin2 (-q ^ 2) (q ^ 3) (-1) ∧
    evalChamber q row9Chambers[2] = mkFin2 (-q⁻¹) (-q ^ 3) (-1) := by
  have hpow : q ^ 12 = 1 := Units.ext (by simpa using hq.pow_eq_one)
  have h11 : q ^ 11 = q⁻¹ := by
    simpa using (inv_pow_eq_of_pow hpow (by decide : 1 + 11 = 12)).symm
  simp [evalChamber, row9Chambers, eval_sl, h11]
private lemma row10_eval_eq {q : Kˣ} (hq : IsPrimitiveRoot (q : K) 9) :
    evalChamber q row10Chambers[0] = mkFin2 (-q) (q⁻¹ ^ 2) (q ^ 3) ∧
    evalChamber q row10Chambers[1] = mkFin2 (q ^ 3) q⁻¹ (-1) ∧
    evalChamber q row10Chambers[2] = mkFin2 (-q ^ 2) q (-1) := by
  have hpow : q ^ 9 = 1 := Units.ext (by simpa using hq.pow_eq_one)
  have h7 : q ^ 7 = q⁻¹ ^ 2 := (inv_pow_eq_of_pow hpow (by decide : 2 + 7 = 9)).symm
  have h8 : q ^ 8 = q⁻¹ := by simpa using (inv_pow_eq_of_pow hpow (by decide : 1 + 8 = 9)).symm
  simp [evalChamber, row10Chambers, eval_sl, h7, h8]
private lemma row12_eval_eq {q : Kˣ} (hq : IsPrimitiveRoot (q : K) 8) :
    evalChamber q row12Chambers[0] = mkFin2 (q ^ 2) q q⁻¹ ∧
    evalChamber q row12Chambers[1] = mkFin2 (q ^ 2) (-q⁻¹) (-1) ∧
    evalChamber q row12Chambers[2] = mkFin2 q (-q) (-1) := by
  have hpow : q ^ 8 = 1 := Units.ext (by simpa using hq.pow_eq_one)
  have h7 : q ^ 7 = q⁻¹ := by simpa using (inv_pow_eq_of_pow hpow (by decide : 1 + 7 = 8)).symm
  simp [evalChamber, row12Chambers, eval_sl, h7]
private lemma row13_eval_eq {q : Kˣ} (hq : IsPrimitiveRoot (q : K) 24) :
    evalChamber q row13Chambers[0] = mkFin2 (q ^ 6) (-q⁻¹) (-q⁻¹ ^ 4) ∧
    evalChamber q row13Chambers[1] = mkFin2 (q ^ 6) q q⁻¹ ∧
    evalChamber q row13Chambers[2] = mkFin2 (-q⁻¹ ^ 4) (q ^ 5) (-1) ∧
    evalChamber q row13Chambers[3] = mkFin2 q (q⁻¹ ^ 5) (-1) := by
  have hpow : q ^ 24 = 1 := Units.ext (by simpa using hq.pow_eq_one)
  have h23 : q ^ 23 = q⁻¹ := by
    simpa using (inv_pow_eq_of_pow hpow (by decide : 1 + 23 = 24)).symm
  have h20 : q ^ 20 = q⁻¹ ^ 4 := (inv_pow_eq_of_pow hpow (by decide : 4 + 20 = 24)).symm
  have h19 : q ^ 19 = q⁻¹ ^ 5 := (inv_pow_eq_of_pow hpow (by decide : 5 + 19 = 24)).symm
  simp [evalChamber, row13Chambers, eval_sl, h23, h20, h19]
private lemma row14_eval_eq {q : Kˣ} (hq : IsPrimitiveRoot (q : K) 5) :
    evalChamber q row14Chambers[0] = mkFin2 q (q ^ 2) (-1) ∧
    evalChamber q row14Chambers[1] = mkFin2 (-q⁻¹ ^ 2) (q⁻¹ ^ 2) (-1) := by
  have hpow : q ^ 5 = 1 := Units.ext (by simpa using hq.pow_eq_one)
  have h3 : q ^ 3 = q⁻¹ ^ 2 := (inv_pow_eq_of_pow hpow (by decide : 2 + 3 = 5)).symm
  simp [evalChamber, row14Chambers, eval_sl, h3]
private lemma row15_eval_eq {q : Kˣ} (hq : IsPrimitiveRoot (q : K) 20) :
    evalChamber q row15Chambers[0] = mkFin2 q (q⁻¹ ^ 3) (-1) ∧
    evalChamber q row15Chambers[1] = mkFin2 (-q) (-q⁻¹ ^ 3) (-1) ∧
    evalChamber q row15Chambers[2] = mkFin2 (-q⁻¹ ^ 2) (q ^ 3) (-1) ∧
    evalChamber q row15Chambers[3] = mkFin2 (-q⁻¹ ^ 2) (-q ^ 3) (-1) := by
  have hpow : q ^ 20 = 1 := Units.ext (by simpa using hq.pow_eq_one)
  have h17 : q ^ 17 = q⁻¹ ^ 3 := (inv_pow_eq_of_pow hpow (by decide : 3 + 17 = 20)).symm
  have h18 : q ^ 18 = q⁻¹ ^ 2 := (inv_pow_eq_of_pow hpow (by decide : 2 + 18 = 20)).symm
  simp [evalChamber, row15Chambers, eval_sl, h17, h18]
private lemma row16_eval_eq {q : Kˣ} (hq : IsPrimitiveRoot (q : K) 15) :
    evalChamber q row16Chambers[0] = mkFin2 (-q) (-q⁻¹ ^ 3) (q ^ 5) ∧
    evalChamber q row16Chambers[1] = mkFin2 (q ^ 3) (-q ^ 4) (-q⁻¹ ^ 4) ∧
    evalChamber q row16Chambers[2] = mkFin2 (q ^ 5) (-q⁻¹ ^ 2) (-1) ∧
    evalChamber q row16Chambers[3] = mkFin2 (q ^ 3) (-q ^ 2) (-1) := by
  have hpow : q ^ 15 = 1 := Units.ext (by simpa using hq.pow_eq_one)
  have h12 : q ^ 12 = q⁻¹ ^ 3 := (inv_pow_eq_of_pow hpow (by decide : 3 + 12 = 15)).symm
  have h11 : q ^ 11 = q⁻¹ ^ 4 := (inv_pow_eq_of_pow hpow (by decide : 4 + 11 = 15)).symm
  have h13 : q ^ 13 = q⁻¹ ^ 2 := (inv_pow_eq_of_pow hpow (by decide : 2 + 13 = 15)).symm
  simp [evalChamber, row16Chambers, eval_sl, h12, h11, h13]
private lemma row17_eval_eq {q : Kˣ} (hq : IsPrimitiveRoot (q : K) 7) :
    evalChamber q row17Chambers[0] = mkFin2 (-q) (-q⁻¹ ^ 3) (-1) ∧
    evalChamber q row17Chambers[1] = mkFin2 (-q⁻¹ ^ 2) (-q ^ 3) (-1) := by
  have hpow : q ^ 7 = 1 := Units.ext (by simpa using hq.pow_eq_one)
  have h4 : q ^ 4 = q⁻¹ ^ 3 := (inv_pow_eq_of_pow hpow (by decide : 3 + 4 = 7)).symm
  have h5 : q ^ 5 = q⁻¹ ^ 2 := (inv_pow_eq_of_pow hpow (by decide : 2 + 5 = 7)).symm
  simp [evalChamber, row17Chambers, eval_sl, h4, h5]
end EvalEqs
end SporadicChecker

/-! ### 4. Backward arithmeticity and Weyl-groupoid reflection closure -/

section BackwardAndClosure

variable {K : Type*} [Field K] [CharZero K]

private def b2RootPairs : List (ℤ × ℤ) :=
  [(1, 0), (0, 1), (1, 1), (1, 2), (-1, 0), (0, -1), (-1, -1), (-1, -2)]

private def b2RootFinset : Finset (Fin 2 → ℤ) :=
  b2RootPairs.toFinset.image fun p ↦ ![p.1, p.2]

private lemma isArithmetic_type2S_and_type3S {q : Kˣ} (hq2 : (q : K) ^ 2 ≠ 1) :
    (mkFin2 (-1) (q⁻¹ ^ 2) q).IsArithmetic ∧ (mkFin2 (-1) (q ^ 2) (-q⁻¹)).IsArithmetic := by
  have hq1 : q ≠ 1 := fun h ↦ hq2 (by simp [h])
  have hqm1 : q ≠ -1 := fun h ↦ hq2 (by simp [h])
  have hq2u : q ^ 2 ≠ 1 := fun h ↦
    hq2 (by simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h)
  have hm1_ne : (-1 : Kˣ) ≠ 1 := neg_one_ne_one_units
  have hnq1 : (-q⁻¹ : Kˣ) ≠ 1 := fun h ↦ hqm1 (by
    have := congrArg (· * q) h; simpa using this.symm)
  let ch : Fin 2 → GeneralizedDynkinDiagram (Fin 2) Kˣ :=
    ![mkFin2 (-1) (q⁻¹ ^ 2) q, mkFin2 (-1) (q ^ 2) (-q⁻¹)]
  let Cmat : Fin 2 → Fin 2 → Fin 2 → ℤ := fun _ ↦ ![![2, -1], ![-2, 2]]
  let tr : Fin 2 → Fin 2 → Fin 2 := fun t i ↦ if i = 0 then 1 - t else t
  have hadm0 : ∀ i j : Fin 2, i ≠ j →
      IsAdmissibleAt (valMatrix (ch 0).toUpperBraiding) i j ∧
      braidedCartanInt (valMatrix (ch 0).toUpperBraiding) i j = Cmat 0 i j := by
    intro i j hij
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
    · exact absurd rfl hij
    · exact adm_and_cartan_mkFin2_zero (-1) (q⁻¹ ^ 2) q 1 hm1_ne (Or.inl (by simp))
        (fun s hs ↦ by
          rcases Nat.lt_one_iff.mp hs with rfl
          exact ⟨by simp [hm1_ne], by simpa [inv_pow] using inv_ne_one.mpr hq2u⟩)
    · exact adm_cartan_type2_one hq2
    · exact absurd rfl hij
  have hadm1 : ∀ i j : Fin 2, i ≠ j →
      IsAdmissibleAt (valMatrix (ch 1).toUpperBraiding) i j ∧
      braidedCartanInt (valMatrix (ch 1).toUpperBraiding) i j = Cmat 1 i j := by
    intro i j hij
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
    · exact absurd rfl hij
    · exact adm_and_cartan_mkFin2_zero (-1) (q ^ 2) (-q⁻¹) 1 hm1_ne (Or.inl (by simp))
        (fun s hs ↦ by
          rcases Nat.lt_one_iff.mp hs with rfl
          exact ⟨by simp [hm1_ne], by simpa using hq2u⟩)
    · exact adm_cartan_type3_one hq2
    · exact absurd rfl hij
  have hmain : ∀ t : Fin 2, (ch t).IsArithmetic := fun t ↦
    isArithmetic_of_finite_chamber ch Cmat tr (fun _ ↦ b2RootFinset)
      (fun s i ↦ by fin_cases s <;> fin_cases i <;> simp [ch, hm1_ne, hq1, hnq1])
      (fun s i ↦ by fin_cases s <;> fin_cases i <;> rfl)
      (fun s i j hij ↦ by
        rcases fin2_eq_zero_or_one s with rfl | rfl
        · exact hadm0 i j hij
        · exact hadm1 i j hij)
      (fun s i ↦ by
        rcases fin2_eq_zero_or_one s with rfl | rfl <;> rcases fin2_eq_zero_or_one i with rfl | rfl
        · have hcart := (hadm0 0 1 (by decide)).2
          have hrow : Cmat 0 0 = braidedCartanInt (valMatrix (ch 0).toUpperBraiding) 0 := by
            ext k; rcases fin2_eq_zero_or_one k with rfl | rfl
            · simp [Cmat, braidedCartanInt_self]
            · exact hcart.symm
          rw [hrow]; change ofBraiding (reflMatrix (ch 0).toUpperBraiding 0) = ch 1
          dsimp only [ch, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hcart ⊢
          rw [ofBraiding_reflMatrix_mkFin2_zero (-1) (q⁻¹ ^ 2) q 1 hcart]
          congr 1
          · simp [inv_pow]
          · apply Units.ext; simp; field_simp
        · have hcart := (hadm0 1 0 (by decide)).2
          have hrow : Cmat 0 1 = braidedCartanInt (valMatrix (ch 0).toUpperBraiding) 1 := by
            ext k; rcases fin2_eq_zero_or_one k with rfl | rfl
            · exact hcart.symm
            · simp [Cmat, braidedCartanInt_self]
          rw [hrow]; change ofBraiding (reflMatrix (ch 0).toUpperBraiding 1) = ch 0
          dsimp only [ch, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hcart ⊢
          rw [ofBraiding_reflMatrix_mkFin2_one (-1) (q⁻¹ ^ 2) q 2 hcart]
          congr 1 <;> group
        · have hcart := (hadm1 0 1 (by decide)).2
          have hrow : Cmat 1 0 = braidedCartanInt (valMatrix (ch 1).toUpperBraiding) 0 := by
            ext k; rcases fin2_eq_zero_or_one k with rfl | rfl
            · simp [Cmat, braidedCartanInt_self]
            · exact hcart.symm
          rw [hrow]; change ofBraiding (reflMatrix (ch 1).toUpperBraiding 0) = ch 0
          dsimp only [ch, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hcart ⊢
          rw [ofBraiding_reflMatrix_mkFin2_zero (-1) (q ^ 2) (-q⁻¹) 1 hcart]
          congr 1
          · simp [inv_pow]
          · apply Units.ext; simp; field_simp
        · have hcart := (hadm1 1 0 (by decide)).2
          have hrow : Cmat 1 1 = braidedCartanInt (valMatrix (ch 1).toUpperBraiding) 1 := by
            ext k; rcases fin2_eq_zero_or_one k with rfl | rfl
            · exact hcart.symm
            · simp [Cmat, braidedCartanInt_self]
          rw [hrow]; change ofBraiding (reflMatrix (ch 1).toUpperBraiding 1) = ch 1
          dsimp only [ch, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hcart ⊢
          rw [ofBraiding_reflMatrix_mkFin2_one (-1) (q ^ 2) (-q⁻¹) 2 hcart]
          congr 1 <;> (apply Units.ext; simp; field_simp))
      (fun _ j ↦ by
        rw [b2RootFinset, Finset.mem_image]
        fin_cases j
        · refine ⟨(1, 0), by decide, ?_⟩; ext k; fin_cases k <;> rfl
        · refine ⟨(0, 1), by decide, ?_⟩; ext k; fin_cases k <;> rfl)
      (fun t i v hv ↦ by
        rw [b2RootFinset, Finset.mem_image] at hv ⊢
        rcases hv with ⟨⟨a, b⟩, hab, rfl⟩
        have hcheck : ∀ p ∈ b2RootPairs, ∀ j : Fin 2,
            (if j = 0 then (p.2 - p.1, p.2) else (p.1, 2 * p.1 - p.2)) ∈ b2RootPairs := by
          decide
        have hmem := hcheck (a, b) (List.mem_toFinset.mp hab) i
        refine ⟨if i = 0 then (b - a, b) else (a, 2 * a - b), List.mem_toFinset.mpr hmem, ?_⟩
        ext k
        fin_cases i <;> fin_cases k <;> simp [Cmat, Fin.sum_univ_two] <;> ring) t
  exact ⟨hmain 0, hmain 1⟩

private lemma sporadicOrbit_step {q : Kˣ} {M : ℕ} {chs : List SporadicChamber}
    {paths : List (List Bool)}
    (hchk : checkSporadicOrbit M chs paths = true)
    (hq : IsPrimitiveRoot (q : K) M)
    {t : ℕ} (ht : t < chs.length) :
    let c := chs[t]
    (∃ hr0 : c.r₀ < chs.length,
      (ofBraiding (reflMatrix (evalChamber q c).toUpperBraiding 0)).IsIso
        (evalChamber q (chs[c.r₀]'hr0))) ∧
    (∃ hr1 : c.r₁ < chs.length,
      (ofBraiding (reflMatrix (evalChamber q c).toUpperBraiding 1)).IsIso
        (evalChamber q (chs[c.r₁]'hr1))) := by
  intro c
  have h1 := hchk
  simp only [checkSporadicOrbit, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h1
  have hM : 1 ≤ M := h1.1.1.1.1
  have hpow : q ^ M = 1 := Units.ext (by simpa using hq.pow_eq_one)
  have hc := h1.1.2 c (List.getElem_mem ht)
  have hcart0 :
      braidedCartanInt (valMatrix (evalChamber q c).toUpperBraiding) 0 1 = -(c.m₀ : ℤ) := by
    have hcc := hc.1.1.1
    simp only [checkCartanSL, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hcc
    refine (adm_and_cartan_mkFin2_zero _ _ _ c.m₀
      (fun h ↦ by
        have := (SignedLabel.eval_eq_one_iff_isOne hM hq c.d₀).mp h
        rw [hcc.1.1] at this; exact Bool.false_ne_true this)
      ((SignedLabel.serreZeroB_iff hM hq c.d₀ c.e c.m₀).mp hcc.1.2)
      (fun s hs ↦ by
        have hns := hcc.2 s (List.mem_range.mpr hs)
        have hfalse : ¬ SignedLabel.serreZeroB M c.d₀ c.e s = true := by simp [hns]
        rw [SignedLabel.serreZeroB_iff hM hq] at hfalse
        push Not at hfalse; exact hfalse)).2
  have hcart1 :
      braidedCartanInt (valMatrix (evalChamber q c).toUpperBraiding) 1 0 = -(c.m₁ : ℤ) := by
    have hcc := hc.1.1.2
    simp only [checkCartanSL, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hcc
    refine (adm_and_cartan_mkFin2_one _ _ _ c.m₁
      (fun h ↦ by
        have := (SignedLabel.eval_eq_one_iff_isOne hM hq c.d₁).mp h
        rw [hcc.1.1] at this; exact Bool.false_ne_true this)
      ((SignedLabel.serreZeroB_iff hM hq c.d₁ c.e c.m₁).mp hcc.1.2)
      (fun s hs ↦ by
        have hns := hcc.2 s (List.mem_range.mpr hs)
        have hfalse : ¬ SignedLabel.serreZeroB M c.d₁ c.e s = true := by simp [hns]
        rw [SignedLabel.serreZeroB_iff hM hq] at hfalse
        push Not at hfalse; exact hfalse)).2
  constructor
  · have hmt := hc.1.2
    cases hget : chs[c.r₀]? with
    | none => simp [hget] at hmt
    | some tgt =>
      rw [hget] at hmt
      obtain ⟨hr0, htgt⟩ := List.getElem?_eq_some_iff.mp hget
      refine ⟨hr0, ?_⟩
      rw [htgt, evalChamber, ofBraiding_reflMatrix_mkFin2_zero _ _ _ c.m₀ hcart0]
      have hev1 : (refl0SL M c).1.eval q = c.d₀.eval q := rfl
      have hev2 : (refl0SL M c).2.1.eval q =
          (c.d₀.eval q)⁻¹ ^ (2 * c.m₀) * (c.e.eval q)⁻¹ := by
        simp [refl0SL, SignedLabel.eval_mul_of_pow_eq_one hpow,
          SignedLabel.eval_npow_of_pow_eq_one hpow, SignedLabel.eval_inv_of_pow_eq_one hM hpow]
      have hev3 : (refl0SL M c).2.2.eval q =
          c.d₁.eval q * c.d₀.eval q ^ (c.m₀ * c.m₀) * c.e.eval q ^ c.m₀ := by
        simp [refl0SL, SignedLabel.eval_mul_of_pow_eq_one hpow,
          SignedLabel.eval_npow_of_pow_eq_one hpow]
      cases hsw : c.swap₀ <;> simp only [matchChamberSL, hsw, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, ← SignedLabel.eval_eq_iff_eqb hM hq, hev1, hev2, hev3] at hmt
      · exact isIso_of_mkFin2_eq hmt.1.1 hmt.1.2 hmt.2
      · exact isIso_of_mkFin2_swap hmt.1.1 hmt.1.2 hmt.2
  · have hmt := hc.2
    cases hget : chs[c.r₁]? with
    | none => simp [hget] at hmt
    | some tgt =>
      rw [hget] at hmt
      obtain ⟨hr1, htgt⟩ := List.getElem?_eq_some_iff.mp hget
      refine ⟨hr1, ?_⟩
      rw [htgt, evalChamber, ofBraiding_reflMatrix_mkFin2_one _ _ _ c.m₁ hcart1]
      have hev1 : (refl1SL M c).1.eval q =
          c.d₀.eval q * c.d₁.eval q ^ (c.m₁ * c.m₁) * c.e.eval q ^ c.m₁ := by
        simp [refl1SL, SignedLabel.eval_mul_of_pow_eq_one hpow,
          SignedLabel.eval_npow_of_pow_eq_one hpow]
      have hev2 : (refl1SL M c).2.1.eval q =
          (c.d₁.eval q)⁻¹ ^ (2 * c.m₁) * (c.e.eval q)⁻¹ := by
        simp [refl1SL, SignedLabel.eval_mul_of_pow_eq_one hpow,
          SignedLabel.eval_npow_of_pow_eq_one hpow, SignedLabel.eval_inv_of_pow_eq_one hM hpow]
      have hev3 : (refl1SL M c).2.2.eval q = c.d₁.eval q := rfl
      cases hsw : c.swap₁ <;> simp only [matchChamberSL, hsw, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, ← SignedLabel.eval_eq_iff_eqb hM hq, hev1, hev2, hev3] at hmt
      · exact isIso_of_mkFin2_eq hmt.1.1 hmt.1.2 hmt.2
      · exact isIso_of_mkFin2_swap hmt.1.1 hmt.1.2 hmt.2

private lemma sporadicOrbit_isArithmetic {q : Kˣ} {M : ℕ} {chs : List SporadicChamber}
    {paths : List (List Bool)}
    (hchk : checkSporadicOrbit M chs paths = true)
    (hq : IsPrimitiveRoot (q : K) M)
    (h0 : (evalChamber q (chs[0]'(by
      have h1 := hchk
      simp only [checkSporadicOrbit, Bool.and_eq_true, decide_eq_true_eq] at h1
      exact h1.1.1.2))).IsArithmetic)
    {t : ℕ} (ht : t < chs.length) :
    (evalChamber q (chs[t])).IsArithmetic := by
  have h1 := hchk
  simp only [checkSporadicOrbit, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h1
  have hlen : chs.length = paths.length := by simpa [beq_iff_eq] using h1.1.1.1.2
  have hp := h1.2 t (List.mem_range.mpr ht)
  have ht' : t < paths.length := by omega
  rw [List.getElem?_eq_getElem ht'] at hp
  simp only [beq_iff_eq] at hp
  have hfold : ∀ (p : List Bool) (cur : ℕ) (hcur : cur < chs.length),
      (evalChamber q (chs[cur])).IsArithmetic →
      let fin := p.foldl (fun c step ↦
        match chs[c]? with | none => chs.length | some ch => if step then ch.r₁ else ch.r₀) cur
      ∃ hfin : fin < chs.length, (evalChamber q (chs[fin])).IsArithmetic := by
    intro p
    induction p with
    | nil => intro cur hcur ha; exact ⟨hcur, ha⟩
    | cons step rest ih =>
      intro cur hcur ha
      simp only [List.foldl_cons, List.getElem?_eq_getElem hcur]
      obtain ⟨⟨hr0, hiso0⟩, ⟨hr1, hiso1⟩⟩ := sporadicOrbit_step hchk hq hcur
      cases step
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih _ hr0 (hiso0.isArithmetic_iff.mp (isArithmetic_ofBraiding_reflMatrix ha 0))
      · simp only [↓reduceIte]
        exact ih _ hr1 (hiso1.isArithmetic_iff.mp (isArithmetic_ofBraiding_reflMatrix ha 1))
  obtain ⟨hfin, ha⟩ := hfold (paths[t]'ht') 0 h1.1.1.2 h0
  simpa only [hp] using ha

private lemma sporadicOrbit_reflMatrix_table1 {q : Kˣ} {M : ℕ}
    {chs : List SporadicChamber} {paths : List (List Bool)}
    (hchk : checkSporadicOrbit M chs paths = true)
    (hq : IsPrimitiveRoot (q : K) M)
    (hmem : ∀ t (ht : t < chs.length), IsTable1RankTwoGDD (evalChamber q (chs[t]'ht)))
    (t : ℕ) (ht : t < chs.length) (j : Fin 2) :
    IsTable1RankTwoGDD (ofBraiding (reflMatrix (evalChamber q (chs[t]'ht)).toUpperBraiding j)) := by
  obtain ⟨⟨hr0, hiso0⟩, ⟨hr1, hiso1⟩⟩ := sporadicOrbit_step hchk hq ht
  rcases fin2_eq_zero_or_one j with rfl | rfl
  · exact isTable1RankTwoGDD_of_isIso hiso0 (hmem _ hr0)
  · exact isTable1RankTwoGDD_of_isIso hiso1 (hmem _ hr1)

omit [CharZero K] in
private lemma mkFin2_eq_simpleChainGDD {d₀ e d₁ q : Kˣ} {S : Finset (Fin 2)}
    (h0 : d₀ = (simpleChainGDD 2 q S).vertexLabel 0)
    (h1 : d₁ = (simpleChainGDD 2 q S).vertexLabel 1)
    (he : e = (simpleChainGDD 2 q S).edgeLabel 0 1) :
    mkFin2 d₀ e d₁ = simpleChainGDD 2 q S := by
  refine GeneralizedDynkinDiagram.ext (funext fun i ↦ ?_) (funext₂ fun i j ↦ ?_)
  · rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [h0, h1]
  · rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
    · simp
    · simp [he]
    · rw [mkFin2_edgeLabel_one_zero, edgeLabel_symm, he]
    · simp

private lemma isArithmetic_type7_mkFin2 {q : Kˣ} (hq : q ≠ 1) :
    (mkFin2 q q⁻¹ q).IsArithmetic ∧ (mkFin2 (-1) q⁻¹ q).IsArithmetic ∧
    (mkFin2 (-1) q (-1)).IsArithmetic := by
  have h0 : mkFin2 q q⁻¹ q = simpleChainGDD 2 q ∅ :=
    mkFin2_eq_simpleChainGDD
      (by rw [simpleChainGDD_vertexLabel_of_lt q ∅ (by decide)]; simp)
      (by rw [simpleChainGDD_vertexLabel_of_not_lt q ∅ (by decide)]; simp)
      (by rw [simpleChainGDD_edgeLabel_succ q ∅ (by decide)]; simp)
  have h1 : mkFin2 (-1) q⁻¹ q = simpleChainGDD 2 q {0} :=
    mkFin2_eq_simpleChainGDD
      (by
        rw [simpleChainGDD_vertexLabel_of_lt q {0} (by decide)]
        dsimp only
        have hne : (⟨(0 : Fin 2).val + 1, by omega⟩ : Fin 2) ∉ ({0} : Finset (Fin 2)) := by
          decide
        have hmem : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
        simp only [hmem, hne, ↓reduceIte]
        by_cases heq : q = q⁻¹
        · rcases (units_sq_eq_one_iff q).mp (by rw [sq]; exact mul_eq_one_iff_eq_inv.mpr heq) with
            rfl | rfl
          · exact absurd rfl hq
          · simp
        · simp [heq])
      (by rw [simpleChainGDD_vertexLabel_of_not_lt q {0} (by decide)]; simp)
      (by rw [simpleChainGDD_edgeLabel_succ q {0} (by decide)]; simp)
  have h2 : mkFin2 (-1) q (-1) = simpleChainGDD 2 q {1} :=
    mkFin2_eq_simpleChainGDD
      (by
        rw [simpleChainGDD_vertexLabel_of_lt q {1} (by decide)]
        dsimp only
        have hmem : (⟨(0 : Fin 2).val + 1, by omega⟩ : Fin 2) ∈ ({1} : Finset (Fin 2)) := by
          decide
        have hne : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
        simp only [hmem, hne, ↓reduceIte]
        by_cases heq : q⁻¹ = q
        · rcases (units_sq_eq_one_iff q).mp
            (by rw [sq]; exact mul_eq_one_iff_eq_inv.mpr heq.symm) with rfl | rfl
          · exact absurd rfl hq
          · simp
        · simp [heq])
      (by rw [simpleChainGDD_vertexLabel_of_not_lt q {1} (by decide)]; simp)
      (by rw [simpleChainGDD_edgeLabel_succ q {1} (by decide)]; simp)
  rw [h0, h1, h2]
  exact ⟨isArithmetic_simpleChainGDD hq ∅, isArithmetic_simpleChainGDD hq {0},
    isArithmetic_simpleChainGDD hq {1}⟩

private lemma isArithmetic_type4S {q : Kˣ} (hq : IsPrimitiveRoot (q : K) 3) :
    (mkFin2 (-1) (-q) q).IsArithmetic := by
  refine isArithmetic_typeB_prim3 (m := 2) (by decide) hq {0} (mkFin2 (-1) (-q) q) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have hk0 : k = 0 := by ext; omega
    subst hk0
    rw [mkFin2_vertexLabel_zero, simpleChainGDD_vertexLabel_of_not_lt (-q⁻¹) {0} (by omega)]
    simp
  · simp
  · intro i j hi hj
    have hi0 : i = 0 := by ext; omega
    have hj0 : j = 0 := by ext; omega
    subst hi0; subst hj0; simp
  · simp
  · intro i hi; omega

private lemma neg_pow_ne_one_of_cube {q : Kˣ} (hq3 : q ^ 3 = 1) (k : ℕ) :
    (-q ^ k : Kˣ) ≠ 1 := by
  intro h
  have h3 : (-q ^ k : Kˣ) ^ 3 = 1 := by rw [h, one_pow]
  rw [neg_pow, show (-1 : Kˣ) ^ 3 = -1 by rw [pow_succ, sq, neg_one_mul, neg_neg, one_mul],
    ← pow_mul, mul_comm k 3, pow_mul, hq3, one_pow, mul_one] at h3
  exact neg_one_ne_one_units h3

private lemma sporadic2_arith {q : Kˣ} {M : ℕ} {chs : List SporadicChamber}
    {paths : List (List Bool)} {D E₀ E₁ : GeneralizedDynkinDiagram (Fin 2) Kˣ}
    (hlen : chs.length = 2) (hchk : checkSporadicOrbit M chs paths = true)
    (hq : IsPrimitiveRoot (q : K) M)
    (ev : evalChamber q (chs[0]'(by omega)) = E₀ ∧ evalChamber q (chs[1]'(by omega)) = E₁)
    (h0 : E₀.IsArithmetic) (hi : D.IsIso E₀ ∨ D.IsIso E₁) : D.IsArithmetic := by
  have ha := fun t (ht : t < chs.length) ↦
    sporadicOrbit_isArithmetic hchk hq (by rw [ev.1]; exact h0) ht
  rcases hi with h | h <;> refine h.isArithmetic_iff.mpr ?_
  · rw [← ev.1]; exact ha 0 (by omega)
  · rw [← ev.2]; exact ha 1 (by omega)

private lemma sporadic3_arith {q : Kˣ} {M : ℕ} {chs : List SporadicChamber}
    {paths : List (List Bool)} {D E₀ E₁ E₂ : GeneralizedDynkinDiagram (Fin 2) Kˣ}
    (hlen : chs.length = 3) (hchk : checkSporadicOrbit M chs paths = true)
    (hq : IsPrimitiveRoot (q : K) M)
    (ev : evalChamber q (chs[0]'(by omega)) = E₀ ∧ evalChamber q (chs[1]'(by omega)) = E₁ ∧
      evalChamber q (chs[2]'(by omega)) = E₂)
    (h0 : E₀.IsArithmetic) (hi : D.IsIso E₀ ∨ D.IsIso E₁ ∨ D.IsIso E₂) :
    D.IsArithmetic := by
  have ha := fun t (ht : t < chs.length) ↦
    sporadicOrbit_isArithmetic hchk hq (by rw [ev.1]; exact h0) ht
  rcases hi with h | h | h <;> refine h.isArithmetic_iff.mpr ?_
  · rw [← ev.1]; exact ha 0 (by omega)
  · rw [← ev.2.1]; exact ha 1 (by omega)
  · rw [← ev.2.2]; exact ha 2 (by omega)

private lemma sporadic4_arith {q : Kˣ} {M : ℕ} {chs : List SporadicChamber}
    {paths : List (List Bool)} {D E₀ E₁ E₂ E₃ : GeneralizedDynkinDiagram (Fin 2) Kˣ}
    (hlen : chs.length = 4) (hchk : checkSporadicOrbit M chs paths = true)
    (hq : IsPrimitiveRoot (q : K) M)
    (ev : evalChamber q (chs[0]'(by omega)) = E₀ ∧ evalChamber q (chs[1]'(by omega)) = E₁ ∧
      evalChamber q (chs[2]'(by omega)) = E₂ ∧ evalChamber q (chs[3]'(by omega)) = E₃)
    (h0 : E₀.IsArithmetic)
    (hi : D.IsIso E₀ ∨ D.IsIso E₁ ∨ D.IsIso E₂ ∨ D.IsIso E₃) :
    D.IsArithmetic := by
  have ha := fun t (ht : t < chs.length) ↦
    sporadicOrbit_isArithmetic hchk hq (by rw [ev.1]; exact h0) ht
  rcases hi with h | h | h | h <;> refine h.isArithmetic_iff.mpr ?_
  · rw [← ev.1]; exact ha 0 (by omega)
  · rw [← ev.2.1]; exact ha 1 (by omega)
  · rw [← ev.2.2.1]; exact ha 2 (by omega)
  · rw [← ev.2.2.2]; exact ha 3 (by omega)

/-- Every rank-2 Table 1 diagram over a characteristic-zero field is arithmetic. -/
theorem isArithmetic_of_isTable1RankTwoGDD {D : GeneralizedDynkinDiagram (Fin 2) Kˣ}
    (h : IsTable1RankTwoGDD D) : D.IsArithmetic := by
  rcases h with ⟨q, hq, hi | hi | hi⟩ | ⟨q, hq, hi | hi | hi | hi⟩ | ⟨q, hq, hi | hi⟩ |
    ⟨ξ, q, hξ, hq1, hq3, hi⟩ | ⟨q, hq2, hq3, hi⟩ |
    ⟨q, hq, hi⟩ | ⟨q, hq, hi⟩ | ⟨q, hq, hi⟩ | ⟨q, hq, hi⟩ | ⟨q, hq, hi⟩ |
    ⟨q, hq, hi⟩ | ⟨q, hq, hi⟩ | ⟨q, hq, hi⟩ | ⟨q, hq, hi⟩
  · exact hi.isArithmetic_iff.mpr (isArithmetic_type7_mkFin2 hq).1
  · exact hi.isArithmetic_iff.mpr (isArithmetic_type7_mkFin2 hq).2.1
  · exact hi.isArithmetic_iff.mpr (isArithmetic_type7_mkFin2 hq).2.2
  · exact hi.isArithmetic_iff.mpr (isArithmetic_tableA1Type2 hq)
  · exact hi.isArithmetic_iff.mpr (isArithmetic_tableA1Type3 hq)
  · exact hi.isArithmetic_iff.mpr (isArithmetic_type2S_and_type3S hq).1
  · exact hi.isArithmetic_iff.mpr (isArithmetic_type2S_and_type3S hq).2
  · exact hi.isArithmetic_iff.mpr (isArithmetic_tableA1Type4 hq)
  · exact hi.isArithmetic_iff.mpr (isArithmetic_type4S hq)
  · exact hi.isArithmetic_iff.mpr (isArithmetic_tableA1Row6 hξ hq1 hq3)
  · exact hi.isArithmetic_iff.mpr (isArithmetic_tableA1Row11 hq2 hq3)
  · have ev := row8_eval_eq hq
    have ha := fun t (ht : t < 5) ↦ sporadicOrbit_isArithmetic check_row8 hq
      (by rw [ev.1]; exact isArithmetic_tableA1Row8 hq) ht
    rcases hi with h | h | h | h | h <;> refine h.isArithmetic_iff.mpr ?_
    · rw [← ev.1]; exact ha 0 (by decide)
    · rw [← ev.2.1]; exact ha 1 (by decide)
    · rw [← ev.2.2.1]; exact ha 2 (by decide)
    · rw [← ev.2.2.2.1]; exact ha 3 (by decide)
    · rw [← ev.2.2.2.2]; exact ha 4 (by decide)
  · exact sporadic3_arith rfl check_row9 hq (row9_eval_eq hq) (isArithmetic_tableA1Row9 hq) hi
  · exact sporadic3_arith rfl check_row10 hq (row10_eval_eq hq) (isArithmetic_tableA1Row10 hq) hi
  · exact sporadic3_arith rfl check_row12 hq (row12_eval_eq hq) (isArithmetic_tableA1Row12 hq) hi
  · exact sporadic4_arith rfl check_row13 hq (row13_eval_eq hq) (isArithmetic_tableA1Row13 hq) hi
  · exact sporadic2_arith rfl check_row14 hq (row14_eval_eq hq) (isArithmetic_tableA1Row14 hq) hi
  · exact sporadic4_arith rfl check_row15 hq (row15_eval_eq hq) (isArithmetic_tableA1Row15 hq) hi
  · exact sporadic4_arith rfl check_row16 hq (row16_eval_eq hq) (isArithmetic_tableA1Row16 hq) hi
  · exact sporadic2_arith rfl check_row17 hq (row17_eval_eq hq) (isArithmetic_tableA1Row17 hq) hi

private lemma sporadic2_refl {q : Kˣ} {M : ℕ} {chs : List SporadicChamber}
    {paths : List (List Bool)} {D E₀ E₁ : GeneralizedDynkinDiagram (Fin 2) Kˣ} {i : Fin 2}
    (hlen : chs.length = 2) (hchk : checkSporadicOrbit M chs paths = true)
    (hq : IsPrimitiveRoot (q : K) M)
    (ev : evalChamber q (chs[0]'(by omega)) = E₀ ∧ evalChamber q (chs[1]'(by omega)) = E₁)
    (hmem : ∀ E, (E.IsIso E₀ ∨ E.IsIso E₁) → IsTable1RankTwoGDD E)
    (hi : D.IsIso E₀ ∨ D.IsIso E₁) :
    IsTable1RankTwoGDD (ofBraiding (reflMatrix D.toUpperBraiding i)) := by
  have hm : ∀ t (ht : t < chs.length), IsTable1RankTwoGDD (evalChamber q (chs[t]'ht)) :=
    fun t ht ↦ by
      have ht' : t < 2 := by omega
      interval_cases t
      · exact hmem _ (Or.inl (by rw [ev.1]; exact IsIso.refl _))
      · exact hmem _ (Or.inr (by rw [ev.2]; exact IsIso.refl _))
  have hs := fun t ht j ↦ sporadicOrbit_reflMatrix_table1 hchk hq hm t ht j
  rcases hi with hi | hi <;> obtain ⟨j, hj⟩ := ofBraiding_reflMatrix_iso hi i <;>
    refine isTable1RankTwoGDD_of_isIso hj ?_
  · rw [← ev.1]; exact hs 0 (by omega) j
  · rw [← ev.2]; exact hs 1 (by omega) j

private lemma sporadic3_refl {q : Kˣ} {M : ℕ} {chs : List SporadicChamber}
    {paths : List (List Bool)} {D E₀ E₁ E₂ : GeneralizedDynkinDiagram (Fin 2) Kˣ} {i : Fin 2}
    (hlen : chs.length = 3) (hchk : checkSporadicOrbit M chs paths = true)
    (hq : IsPrimitiveRoot (q : K) M)
    (ev : evalChamber q (chs[0]'(by omega)) = E₀ ∧ evalChamber q (chs[1]'(by omega)) = E₁ ∧
      evalChamber q (chs[2]'(by omega)) = E₂)
    (hmem : ∀ E, (E.IsIso E₀ ∨ E.IsIso E₁ ∨ E.IsIso E₂) → IsTable1RankTwoGDD E)
    (hi : D.IsIso E₀ ∨ D.IsIso E₁ ∨ D.IsIso E₂) :
    IsTable1RankTwoGDD (ofBraiding (reflMatrix D.toUpperBraiding i)) := by
  have hm : ∀ t (ht : t < chs.length), IsTable1RankTwoGDD (evalChamber q (chs[t]'ht)) :=
    fun t ht ↦ by
      have ht' : t < 3 := by omega
      interval_cases t
      · exact hmem _ (Or.inl (by rw [ev.1]; exact IsIso.refl _))
      · exact hmem _ (Or.inr (Or.inl (by rw [ev.2.1]; exact IsIso.refl _)))
      · exact hmem _ (Or.inr (Or.inr (by rw [ev.2.2]; exact IsIso.refl _)))
  have hs := fun t ht j ↦ sporadicOrbit_reflMatrix_table1 hchk hq hm t ht j
  rcases hi with hi | hi | hi <;> obtain ⟨j, hj⟩ := ofBraiding_reflMatrix_iso hi i <;>
    refine isTable1RankTwoGDD_of_isIso hj ?_
  · rw [← ev.1]; exact hs 0 (by omega) j
  · rw [← ev.2.1]; exact hs 1 (by omega) j
  · rw [← ev.2.2]; exact hs 2 (by omega) j

private lemma sporadic4_refl {q : Kˣ} {M : ℕ} {chs : List SporadicChamber}
    {paths : List (List Bool)} {D E₀ E₁ E₂ E₃ : GeneralizedDynkinDiagram (Fin 2) Kˣ}
    {i : Fin 2} (hlen : chs.length = 4) (hchk : checkSporadicOrbit M chs paths = true)
    (hq : IsPrimitiveRoot (q : K) M)
    (ev : evalChamber q (chs[0]'(by omega)) = E₀ ∧ evalChamber q (chs[1]'(by omega)) = E₁ ∧
      evalChamber q (chs[2]'(by omega)) = E₂ ∧ evalChamber q (chs[3]'(by omega)) = E₃)
    (hmem : ∀ E,
      (E.IsIso E₀ ∨ E.IsIso E₁ ∨ E.IsIso E₂ ∨ E.IsIso E₃) → IsTable1RankTwoGDD E)
    (hi : D.IsIso E₀ ∨ D.IsIso E₁ ∨ D.IsIso E₂ ∨ D.IsIso E₃) :
    IsTable1RankTwoGDD (ofBraiding (reflMatrix D.toUpperBraiding i)) := by
  have hm : ∀ t (ht : t < chs.length), IsTable1RankTwoGDD (evalChamber q (chs[t]'ht)) :=
    fun t ht ↦ by
      have ht' : t < 4 := by omega
      interval_cases t
      · exact hmem _ (Or.inl (by rw [ev.1]; exact IsIso.refl _))
      · exact hmem _ (Or.inr (Or.inl (by rw [ev.2.1]; exact IsIso.refl _)))
      · exact hmem _ (Or.inr (Or.inr (Or.inl (by rw [ev.2.2.1]; exact IsIso.refl _))))
      · exact hmem _ (Or.inr (Or.inr (Or.inr (by rw [ev.2.2.2]; exact IsIso.refl _))))
  have hs := fun t ht j ↦ sporadicOrbit_reflMatrix_table1 hchk hq hm t ht j
  rcases hi with hi | hi | hi | hi <;> obtain ⟨j, hj⟩ := ofBraiding_reflMatrix_iso hi i <;>
    refine isTable1RankTwoGDD_of_isIso hj ?_
  · rw [← ev.1]; exact hs 0 (by omega) j
  · rw [← ev.2.1]; exact hs 1 (by omega) j
  · rw [← ev.2.2.1]; exact hs 2 (by omega) j
  · rw [← ev.2.2.2]; exact hs 3 (by omega) j

private lemma isTable1RankTwoGDD_reflMatrix_base {D : GeneralizedDynkinDiagram (Fin 2) Kˣ}
    (h : IsTable1RankTwoGDD D) (i : Fin 2) :
    IsTable1RankTwoGDD (ofBraiding (reflMatrix D.toUpperBraiding i)) := by
  have hm1_ne : (-1 : Kˣ) ≠ 1 := neg_one_ne_one_units
  suffices hcan : ∀ (E : GeneralizedDynkinDiagram (Fin 2) Kˣ),
      (∀ j : Fin 2, IsTable1RankTwoGDD (ofBraiding (reflMatrix E.toUpperBraiding j))) →
      D.IsIso E → IsTable1RankTwoGDD (ofBraiding (reflMatrix D.toUpperBraiding i)) by
    rcases h with ⟨q, hq, hi | hi | hi⟩ | ⟨q, hq, hi | hi | hi | hi⟩ |
      ⟨q, hq, hi | hi⟩ | ⟨ξ, q, hξ, hq1, hq3, hi⟩ | ⟨q, hq2, hq3, hi⟩ |
      ⟨q, hq, hi⟩ | ⟨q, hq, hi⟩ | ⟨q, hq, hi⟩ | ⟨q, hq, hi⟩ | ⟨q, hq, hi⟩ |
      ⟨q, hq, hi⟩ | ⟨q, hq, hi⟩ | ⟨q, hq, hi⟩ | ⟨q, hq, hi⟩
    · -- Type 7: mkFin2 q q⁻¹ q
      refine hcan _ (fun j ↦ ?_) hi
      have hc0 := cartan_mkFin2_zero_1 q q⁻¹ q hq (inv_ne_one.mpr hq) (Or.inr (by simp))
      have hc1 := cartan_mkFin2_one_1 q q⁻¹ q hq (inv_ne_one.mpr hq) (Or.inr (by simp))
      rcases fin2_eq_zero_or_one j with rfl | rfl
      · rw [ofBraiding_reflMatrix_mkFin2_zero _ _ _ 1 hc0]
        refine t1_type7 ⟨q, hq, Or.inl (isIso_of_mkFin2_eq rfl ?_ ?_)⟩ <;> group
      · rw [ofBraiding_reflMatrix_mkFin2_one _ _ _ 1 hc1]
        refine t1_type7 ⟨q, hq, Or.inl (isIso_of_mkFin2_eq ?_ ?_ rfl)⟩ <;> group
    · -- Type 7: mkFin2 (-1) q⁻¹ q
      refine hcan _ (fun j ↦ ?_) hi
      have hc0 := cartan_mkFin2_zero_1 (-1) q⁻¹ q hm1_ne (inv_ne_one.mpr hq) (Or.inl (by simp))
      have hc1 := cartan_mkFin2_one_1 (-1) q⁻¹ q hq (inv_ne_one.mpr hq) (Or.inr (by simp))
      rcases fin2_eq_zero_or_one j with rfl | rfl
      · rw [ofBraiding_reflMatrix_mkFin2_zero _ _ _ 1 hc0]
        refine t1_type7 ⟨q, hq, Or.inr (Or.inr (isIso_of_mkFin2_eq rfl (by simp) (by simp)))⟩
      · rw [ofBraiding_reflMatrix_mkFin2_one _ _ _ 1 hc1]
        refine t1_type7 ⟨q, hq, Or.inr (Or.inl (isIso_of_mkFin2_eq (by simp) (by group) rfl))⟩
    · -- Type 7: mkFin2 (-1) q (-1)
      refine hcan _ (fun j ↦ ?_) hi
      have hc0 := cartan_mkFin2_zero_1 (-1) q (-1) hm1_ne hq (Or.inl (by simp))
      have hc1 := cartan_mkFin2_one_1 (-1) q (-1) hm1_ne hq (Or.inl (by simp))
      rcases fin2_eq_zero_or_one j with rfl | rfl
      · rw [ofBraiding_reflMatrix_mkFin2_zero _ _ _ 1 hc0]
        refine t1_type7 ⟨q, hq, Or.inr (Or.inl (isIso_of_mkFin2_eq rfl (by simp) (by simp)))⟩
      · rw [ofBraiding_reflMatrix_mkFin2_one _ _ _ 1 hc1]
        refine t1_type7 ⟨q, hq, Or.inr (Or.inl (isIso_of_mkFin2_swap (by simp) (by simp) rfl))⟩
    · -- Type 2 (S=∅): mkFin2 (q^2) (q⁻¹^2) q
      refine hcan _ (fun j ↦ ?_) hi
      have hq2u : q ^ 2 ≠ 1 := fun h ↦
        hq (by simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h)
      have hc0 := cartan_mkFin2_zero_1 (q ^ 2) (q⁻¹ ^ 2) q hq2u
        (by rw [inv_pow]; exact inv_ne_one.mpr hq2u) (Or.inr (by rw [inv_pow, mul_inv_cancel]))
      have hc1 := (adm_cartan_type2_one (d₀ := q ^ 2) hq).2
      rcases fin2_eq_zero_or_one j with rfl | rfl
      · rw [ofBraiding_reflMatrix_mkFin2_zero _ _ _ 1 hc0]
        refine t1_type23 ⟨q, hq, Or.inl (isIso_of_mkFin2_eq rfl ?_ ?_)⟩ <;> group
      · rw [ofBraiding_reflMatrix_mkFin2_one _ _ _ 2 hc1]
        refine t1_type23 ⟨q, hq, Or.inl (isIso_of_mkFin2_eq ?_ ?_ rfl)⟩ <;> group
    · -- Type 3 (S=∅): mkFin2 (q⁻¹^2) (q^2) (-q⁻¹)
      refine hcan _ (fun j ↦ ?_) hi
      have hq2u : q ^ 2 ≠ 1 := fun h ↦
        hq (by simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h)
      have hc0 := cartan_mkFin2_zero_1 (q⁻¹ ^ 2) (q ^ 2) (-q⁻¹)
        (by rw [inv_pow]; exact inv_ne_one.mpr hq2u) hq2u
        (Or.inr (by rw [inv_pow, inv_mul_cancel]))
      have hc1 := (adm_cartan_type3_one (d₀ := q⁻¹ ^ 2) hq).2
      rcases fin2_eq_zero_or_one j with rfl | rfl
      · rw [ofBraiding_reflMatrix_mkFin2_zero _ _ _ 1 hc0]
        refine t1_type23 ⟨q, hq, Or.inr (Or.inl (isIso_of_mkFin2_eq rfl (by group) ?_))⟩
        apply Units.ext; simp
      · rw [ofBraiding_reflMatrix_mkFin2_one _ _ _ 2 hc1]
        refine t1_type23 ⟨q, hq, Or.inr (Or.inl (isIso_of_mkFin2_eq ?_ ?_ rfl))⟩ <;>
          (apply Units.ext; simp; field_simp)
    · -- Type 2 (S={0}): mkFin2 (-1) (q⁻¹^2) q
      refine hcan _ (fun j ↦ ?_) hi
      have hq2u : q ^ 2 ≠ 1 := fun h ↦
        hq (by simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h)
      have hc0 := cartan_mkFin2_zero_1 (-1) (q⁻¹ ^ 2) q hm1_ne
        (by rw [inv_pow]; exact inv_ne_one.mpr hq2u) (Or.inl (by simp))
      have hc1 := (adm_cartan_type2_one (d₀ := -1) hq).2
      rcases fin2_eq_zero_or_one j with rfl | rfl
      · rw [ofBraiding_reflMatrix_mkFin2_zero _ _ _ 1 hc0]
        refine t1_type23 ⟨q, hq, Or.inr (Or.inr (Or.inr (isIso_of_mkFin2_eq rfl ?_ ?_)))⟩
        · simp [inv_pow]
        · apply Units.ext; simp; field_simp
      · rw [ofBraiding_reflMatrix_mkFin2_one _ _ _ 2 hc1]
        refine t1_type23 ⟨q, hq,
          Or.inr (Or.inr (Or.inl (isIso_of_mkFin2_eq ?_ ?_ rfl)))⟩ <;> group
    · -- Type 3 (S={0}): mkFin2 (-1) (q^2) (-q⁻¹)
      refine hcan _ (fun j ↦ ?_) hi
      have hq2u : q ^ 2 ≠ 1 := fun h ↦
        hq (by simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h)
      have hc0 := cartan_mkFin2_zero_1 (-1) (q ^ 2) (-q⁻¹) hm1_ne hq2u (Or.inl (by simp))
      have hc1 := (adm_cartan_type3_one (d₀ := -1) hq).2
      rcases fin2_eq_zero_or_one j with rfl | rfl
      · rw [ofBraiding_reflMatrix_mkFin2_zero _ _ _ 1 hc0]
        refine t1_type23 ⟨q, hq, Or.inr (Or.inr (Or.inl (isIso_of_mkFin2_eq rfl ?_ ?_)))⟩
        · simp [inv_pow]
        · apply Units.ext; simp; field_simp
      · rw [ofBraiding_reflMatrix_mkFin2_one _ _ _ 2 hc1]
        refine t1_type23 ⟨q, hq, Or.inr (Or.inr (Or.inr (isIso_of_mkFin2_eq ?_ ?_ rfl)))⟩ <;>
          (apply Units.ext; simp; field_simp)
    · -- Type 4 (S=∅): mkFin2 (-q⁻¹) (-q) q
      refine hcan _ (fun j ↦ ?_) hi
      have hpow : q ^ 3 = 1 := Units.ext (by simpa using hq.pow_eq_one)
      have hq1 : q ≠ 1 := fun h ↦ hq.ne_one (by decide) (congrArg Units.val h)
      have hq2 : q ^ 2 ≠ 1 := fun h ↦ hq1 (by
        have hmul := congrArg (· * q) h; rw [← pow_succ, hpow, one_mul] at hmul; exact hmul.symm)
      have hnqinv : (-q⁻¹ : Kˣ) ≠ 1 := by
        rw [show q⁻¹ = q ^ 2 by simpa using (inv_pow_eq_of_pow hpow (by decide : 1 + 2 = 3))]
        exact neg_pow_ne_one_of_cube hpow 2
      have hqinv5 : q⁻¹ ^ 5 = q := by
        rw [inv_pow]
        exact (eq_inv_of_mul_eq_one_left (by
          rw [← pow_succ', show (5 + 1 : ℕ) = 3 * 2 by decide, pow_mul, hpow, one_pow])).symm
      have hc0 := cartan_mkFin2_zero_1 (-q⁻¹) (-q) q hnqinv
        (by simpa using neg_pow_ne_one_of_cube hpow 1) (Or.inr (by simp))
      have hc1 := (adm_and_cartan_mkFin2_one (-q⁻¹) (-q) q 2 hq1 (Or.inl hpow)
        (fun s hs ↦ by
          interval_cases s
          · exact ⟨by simpa using hq1, by simpa using neg_pow_ne_one_of_cube hpow 1⟩
          · exact ⟨hq2, by simpa [sq, mul_neg] using neg_pow_ne_one_of_cube hpow 2⟩)).2
      rcases fin2_eq_zero_or_one j with rfl | rfl
      · rw [ofBraiding_reflMatrix_mkFin2_zero _ _ _ 1 hc0]
        refine t1_type4 ⟨q, hq, Or.inl (isIso_of_mkFin2_eq rfl ?_ ?_)⟩
        · apply Units.ext; simp; field_simp
        · apply Units.ext; simp
      · rw [ofBraiding_reflMatrix_mkFin2_one _ _ _ 2 hc1]
        refine t1_type4 ⟨q, hq, Or.inl (isIso_of_mkFin2_eq ?_ ?_ rfl)⟩
        · rw [show (2 * 2 : ℕ) = 4 by decide, neg_sq, mul_assoc, ← pow_add,
            show (4 + 2 : ℕ) = 3 * 2 by decide, pow_mul, hpow, one_pow, mul_one]
        · rw [show (2 * 2 : ℕ) = 4 by decide, inv_neg, mul_neg, ← pow_succ, hqinv5]
    · -- Type 4 (S={0}): mkFin2 (-1) (-q) q
      refine hcan _ (fun j ↦ ?_) hi
      have hpow : q ^ 3 = 1 := Units.ext (by simpa using hq.pow_eq_one)
      have hq1 : q ≠ 1 := fun h ↦ hq.ne_one (by decide) (congrArg Units.val h)
      have hq2 : q ^ 2 ≠ 1 := fun h ↦ hq1 (by
        have hmul := congrArg (· * q) h; rw [← pow_succ, hpow, one_mul] at hmul; exact hmul.symm)
      have hqinv5 : q⁻¹ ^ 5 = q := by
        rw [inv_pow]
        exact (eq_inv_of_mul_eq_one_left (by
          rw [← pow_succ', show (5 + 1 : ℕ) = 3 * 2 by decide, pow_mul, hpow, one_pow])).symm
      have hc0 := cartan_mkFin2_zero_1 (-1) (-q) q hm1_ne
        (by simpa using neg_pow_ne_one_of_cube hpow 1) (Or.inl (by simp))
      have hc1 := (adm_and_cartan_mkFin2_one (-1) (-q) q 2 hq1 (Or.inl hpow)
        (fun s hs ↦ by
          interval_cases s
          · exact ⟨by simpa using hq1, by simpa using neg_pow_ne_one_of_cube hpow 1⟩
          · exact ⟨hq2, by simpa [sq, mul_neg] using neg_pow_ne_one_of_cube hpow 2⟩)).2
      rcases fin2_eq_zero_or_one j with rfl | rfl
      · rw [ofBraiding_reflMatrix_mkFin2_zero _ _ _ 1 hc0]
        have hqinv : IsPrimitiveRoot ((q⁻¹ : Kˣ) : K) 3 :=
          prim3_of_pow (by rw [inv_pow, hpow, inv_one]) (inv_ne_one.mpr hq1)
        refine t1_type4 ⟨q⁻¹, hqinv, Or.inr (isIso_of_mkFin2_eq rfl ?_ ?_)⟩
        · simp [inv_neg]
        · apply Units.ext; simp; field_simp; exact hq.pow_eq_one
      · rw [ofBraiding_reflMatrix_mkFin2_one _ _ _ 2 hc1]
        refine t1_type4 ⟨q, hq, Or.inr (isIso_of_mkFin2_eq ?_ ?_ rfl)⟩
        · rw [show (2 * 2 : ℕ) = 4 by decide, neg_sq, mul_assoc, ← pow_add,
            show (4 + 2 : ℕ) = 3 * 2 by decide, pow_mul, hpow, one_pow, mul_one]
        · rw [show (2 * 2 : ℕ) = 4 by decide, inv_neg, mul_neg, ← pow_succ, hqinv5]
    · -- Row 6: mkFin2 ξ q⁻¹ q
      refine hcan _ (fun j ↦ ?_) hi
      have hξpow : ξ ^ 3 = 1 := Units.ext (by simpa using hξ.pow_eq_one)
      have hξ1 : ξ ≠ 1 := fun h ↦ hξ.ne_one (by decide) (congrArg Units.val h)
      have hξ2 : ξ ^ 2 ≠ 1 := fun h ↦ hξ1 (by
        have hmul := congrArg (· * ξ) h
        rw [← pow_succ, hξpow, one_mul] at hmul; exact hmul.symm)
      have hq3u : q ^ 3 ≠ 1 := fun h ↦
        hq3 (by simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h)
      have hξq : ξ * q⁻¹ ≠ 1 := fun h ↦ hq3u (by
        have hqeq : q = ξ := (mul_inv_eq_one.mp h).symm; rw [hqeq, hξpow])
      have hc0 := (adm_and_cartan_mkFin2_zero ξ q⁻¹ q 2 hξ1 (Or.inl hξpow)
        (fun s hs ↦ by
          interval_cases s
          · exact ⟨by simpa using hξ1, by simpa using inv_ne_one.mpr hq1⟩
          · exact ⟨hξ2, by simpa using hξq⟩)).2
      have hc1 := cartan_mkFin2_one_1 ξ q⁻¹ q hq1 (inv_ne_one.mpr hq1) (Or.inr (by simp))
      rcases fin2_eq_zero_or_one j with rfl | rfl
      · rw [ofBraiding_reflMatrix_mkFin2_zero _ _ _ 2 hc0]
        have hq'3 : ((ξ * q⁻¹ : Kˣ) : K) ^ 3 ≠ 1 := fun h ↦ hq3u (by
          have hu : (ξ * q⁻¹) ^ 3 = 1 := Units.ext (by simpa [Units.val_pow_eq_pow_val] using h)
          rw [mul_pow, hξpow, one_mul, inv_pow, inv_eq_one] at hu; exact hu)
        have hξ4 : ξ ^ 4 = ξ := by
          rw [show (4 : ℕ) = 3 + 1 by decide, pow_add, hξpow, one_mul, pow_one]
        have hξinv4 : ξ⁻¹ ^ 4 = ξ⁻¹ := by
          rw [show (4 : ℕ) = 3 + 1 by decide, pow_add, inv_pow, hξpow, inv_one, one_mul, pow_one]
        refine t1_row6 ⟨ξ, ξ * q⁻¹, hξ, hξq, hq'3, isIso_of_mkFin2_eq rfl ?_ ?_⟩
        · rw [show (2 * 2 : ℕ) = 4 by decide, hξinv4, inv_inv, mul_inv_rev, inv_inv, mul_comm]
        · rw [show (2 * 2 : ℕ) = 4 by decide, hξ4, mul_comm q ξ]; group
      · rw [ofBraiding_reflMatrix_mkFin2_one _ _ _ 1 hc1]
        refine t1_row6 ⟨ξ, q, hξ, hq1, hq3, isIso_of_mkFin2_eq ?_ ?_ rfl⟩ <;> group
    · -- Row 11 (G₂): mkFin2 q (q⁻¹^3) (q^3)
      refine hcan _ (fun j ↦ ?_) hi
      have hq1 : q ≠ 1 := fun h ↦ hq2 (by simp [h])
      have hq2u : q ^ 2 ≠ 1 := fun h ↦
        hq2 (by simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h)
      have hq3u : q ^ 3 ≠ 1 := fun h ↦
        hq3 (by simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h)
      have hc0 := (adm_and_cartan_mkFin2_zero q (q⁻¹ ^ 3) (q ^ 3) 3 hq1
        (Or.inr (by rw [inv_pow, mul_inv_cancel]))
        (fun s hs ↦ by
          interval_cases s
          · exact ⟨by simpa using hq1, by simpa [inv_pow] using inv_ne_one.mpr hq3u⟩
          · exact ⟨hq2u, fun h ↦ hq2u (inv_eq_one.mp (by rw [← inv_pow, ← h]; group))⟩
          · exact ⟨hq3u, fun h ↦ hq1 (inv_eq_one.mp (by rw [← h]; group))⟩)).2
      have hc1 := cartan_mkFin2_one_1 q (q⁻¹ ^ 3) (q ^ 3) hq3u
        (by rw [inv_pow]; exact inv_ne_one.mpr hq3u) (Or.inr (by rw [inv_pow, mul_inv_cancel]))
      rcases fin2_eq_zero_or_one j with rfl | rfl
      · rw [ofBraiding_reflMatrix_mkFin2_zero _ _ _ 3 hc0]
        refine t1_row11 ⟨q, hq2, hq3, isIso_of_mkFin2_eq rfl ?_ ?_⟩ <;> group
      · rw [ofBraiding_reflMatrix_mkFin2_one _ _ _ 1 hc1]
        refine t1_row11 ⟨q, hq2, hq3, isIso_of_mkFin2_eq ?_ ?_ rfl⟩ <;> group
    · -- Row 8
      have ev := row8_eval_eq hq
      have hmem : ∀ t (ht : t < row8Chambers.length),
          IsTable1RankTwoGDD (evalChamber q (row8Chambers[t]'ht)) := fun t ht ↦ by
        have ht' : t < 5 := ht
        interval_cases t
        · exact t1_row8 ⟨q, hq, Or.inl (by rw [ev.1]; exact IsIso.refl _)⟩
        · exact t1_row8 ⟨q, hq, Or.inr (Or.inl (by rw [ev.2.1]; exact IsIso.refl _))⟩
        · exact t1_row8 ⟨q, hq,
            Or.inr (Or.inr (Or.inl (by rw [ev.2.2.1]; exact IsIso.refl _)))⟩
        · exact t1_row8 ⟨q, hq, Or.inr (Or.inr (Or.inr (Or.inl
            (by rw [ev.2.2.2.1]; exact IsIso.refl _))))⟩
        · exact t1_row8 ⟨q, hq, Or.inr (Or.inr (Or.inr (Or.inr
            (by rw [ev.2.2.2.2]; exact IsIso.refl _))))⟩
      have hs := fun t ht j ↦ sporadicOrbit_reflMatrix_table1 check_row8 hq hmem t ht j
      rcases hi with hi | hi | hi | hi | hi
      · exact hcan _ (fun j ↦ by rw [← ev.1]; exact hs 0 (by decide) j) hi
      · exact hcan _ (fun j ↦ by rw [← ev.2.1]; exact hs 1 (by decide) j) hi
      · exact hcan _ (fun j ↦ by rw [← ev.2.2.1]; exact hs 2 (by decide) j) hi
      · exact hcan _ (fun j ↦ by rw [← ev.2.2.2.1]; exact hs 3 (by decide) j) hi
      · exact hcan _ (fun j ↦ by rw [← ev.2.2.2.2]; exact hs 4 (by decide) j) hi
    · exact sporadic3_refl rfl check_row9 hq (row9_eval_eq hq)
        (fun _ h ↦ t1_row9 ⟨q, hq, h⟩) hi
    · exact sporadic3_refl rfl check_row10 hq (row10_eval_eq hq)
        (fun _ h ↦ t1_row10 ⟨q, hq, h⟩) hi
    · exact sporadic3_refl rfl check_row12 hq (row12_eval_eq hq)
        (fun _ h ↦ t1_row12 ⟨q, hq, h⟩) hi
    · exact sporadic4_refl rfl check_row13 hq (row13_eval_eq hq)
        (fun _ h ↦ t1_row13 ⟨q, hq, h⟩) hi
    · exact sporadic2_refl rfl check_row14 hq (row14_eval_eq hq)
        (fun _ h ↦ t1_row14 ⟨q, hq, h⟩) hi
    · exact sporadic4_refl rfl check_row15 hq (row15_eval_eq hq)
        (fun _ h ↦ t1_row15 ⟨q, hq, h⟩) hi
    · exact sporadic4_refl rfl check_row16 hq (row16_eval_eq hq)
        (fun _ h ↦ t1_row16 ⟨q, hq, h⟩) hi
    · exact sporadic2_refl rfl check_row17 hq (row17_eval_eq hq)
        (fun _ h ↦ t1_row17 ⟨q, hq, h⟩) hi
  intro E hE hiso
  obtain ⟨j, hj⟩ := ofBraiding_reflMatrix_iso hiso i
  exact isTable1RankTwoGDD_of_isIso hj (hE j)

private lemma isTable1RankTwoGDD_reflMatrix_mat {q : Matrix (Fin 2) (Fin 2) Kˣ}
    (h : IsTable1RankTwoGDD (ofBraiding q)) (i : Fin 2) :
    IsTable1RankTwoGDD (ofBraiding (reflMatrix q i)) := by
  have htw : IsTwistEquiv q (ofBraiding q).toUpperBraiding :=
    ofBraiding_eq_iff_isTwistEquiv.mp (ofBraiding_toUpperBraiding _).symm
  have hof : ofBraiding (reflMatrix q i) =
      ofBraiding (reflMatrix (ofBraiding q).toUpperBraiding i) :=
    ofBraiding_eq_iff_isTwistEquiv.mpr (htw.reflMatrix i)
  rw [hof]
  exact isTable1RankTwoGDD_reflMatrix_base h i

/-- `IsTable1RankTwoGDD` pulls back along any reflection word of an arithmetic braiding
on `Fin 2`. -/
theorem isTable1RankTwoGDD_of_reflMatrixWord {q : Matrix (Fin 2) (Fin 2) Kˣ}
    (hq : IsArithmeticBraiding q) (w : List (Fin 2))
    (hw : IsTable1RankTwoGDD (ofBraiding (reflMatrixWord q w))) :
    IsTable1RankTwoGDD (ofBraiding q) := by
  induction w generalizing q with
  | nil => simpa [reflMatrixWord_nil] using hw
  | cons i w ih =>
    rw [reflMatrixWord_cons] at hw
    have h1 : IsTable1RankTwoGDD (ofBraiding (reflMatrix q i)) :=
      ih (hq.reflMatrix i) hw
    have hadm : ∀ x : Fin 2, IsAdmissibleAt (valMatrix q) i x :=
      fun x ↦ (isArithmeticBraiding_iff.mp hq).1 [] i x
    have h2 : IsTable1RankTwoGDD (ofBraiding (reflMatrix (reflMatrix q i) i)) :=
      isTable1RankTwoGDD_reflMatrix_mat h1 i
    rwa [reflMatrix_reflMatrix_of_adm q i hadm] at h2

end BackwardAndClosure

end PaperLib.NicholsAlgebra
