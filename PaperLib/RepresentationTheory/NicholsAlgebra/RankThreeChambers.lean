module

public import PaperLib.RepresentationTheory.NicholsAlgebra.ArithmeticRootSystem

import PaperLib.RepresentationTheory.NicholsAlgebra.FiniteChamberArithmetic
import Mathlib.Tactic

/-!
# Rank-Three Table 2 Finite-Chamber Arithmeticity

This module proves unconditional arithmeticity
(`NicholsAlgebra.GeneralizedDynkinDiagram.IsArithmetic`)
under standard Lean axioms alone for all connected rank-three families and sporadic rows of
Heckenberger's Table 2 (*Adv. Math.* **220**, 2009, Table 2) realized via finite chamber orbits:

1. **Characteristic-free single-chamber parametric families**: Classical Types 1, 2, 3 (`B_3`/`C_3`,
   $18$ roots) and Classical Type 5 (`A_3`/`D_3` fork, $12$ roots) over an arbitrary field `K`.
2. **Characteristic-zero multi-chamber parametric families**: Classical Type 6 ($5$ chambers, $16$
   roots), Row 7 (`G(3)`, $4$ chambers, $26$ roots), and Row 9 (`D(2, 1; \alpha)`, $4$ chambers,
   $14$ roots).
3. **Characteristic-zero cyclotomic rows**: Classical Type 4 ($q \in R_3$, $18$ roots) and
   exceptional Rows 13 ($q \in R_3 \cup R_6$, $26$ roots), 15 ($q \in R_3$, $20$ roots), 16
   ($q \in R_3$, $20$ roots), 17 ($q \in R_3$, $22$ roots), and 18 ($\zeta \in R_9$, $26$ roots),
   certified via kernel-verified `SignedChamberSpec` tables.

## Main definitions

None (this module proves finite-chamber arithmeticity theorems for `mkChain3` and `mkCycle3`
diagrams in `NicholsAlgebra.GeneralizedDynkinDiagram` using the finite-chamber verification layer
of `PaperLib.NicholsAlgebra`).

## Main results

* `PaperLib.NicholsAlgebra.isArithmetic_tableA2Type1`,
  `PaperLib.NicholsAlgebra.isArithmetic_tableA2Type2`,
  `PaperLib.NicholsAlgebra.isArithmetic_tableA2Type3`,
  `PaperLib.NicholsAlgebra.isArithmetic_tableA2Type5`:
  characteristic-free single-chamber arithmeticity for Classical Types 1, 2, 3, and 5.
* `PaperLib.NicholsAlgebra.isArithmetic_tableA2Type6`,
  `PaperLib.NicholsAlgebra.isArithmetic_tableA2Row7`,
  `PaperLib.NicholsAlgebra.isArithmetic_tableA2Row9`:
  multi-chamber arithmeticity in characteristic zero for Classical Type 6, Row 7, and Row 9.
* `PaperLib.NicholsAlgebra.isArithmetic_tableA2Type4`,
  `PaperLib.NicholsAlgebra.isArithmetic_tableA2Row13_three`,
  `PaperLib.NicholsAlgebra.isArithmetic_tableA2Row13_six`,
  `PaperLib.NicholsAlgebra.isArithmetic_tableA2Row13`,
  `PaperLib.NicholsAlgebra.isArithmetic_tableA2Row15`,
  `PaperLib.NicholsAlgebra.isArithmetic_tableA2Row16`,
  `PaperLib.NicholsAlgebra.isArithmetic_tableA2Row17`,
  `PaperLib.NicholsAlgebra.isArithmetic_tableA2Row18`:
  kernel-verified cyclotomic arithmeticity for Classical Type 4 and Table 2 Rows 13, 15, 16, 17, 18.

## References

* I. Heckenberger, *Classification of arithmetic root systems*,
  Adv. Math. **220** (2009), 59–124, Theorem 4.9 and Table 2.
* Zhengtang Tan, Shouchuan Zhang, *Classification of quasi-affine Generalized Dynkin Diagrams
  with Rank 3 and Rank 2*, arXiv:2406.12867 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NicholsAlgebra

open _root_.NicholsAlgebra _root_.NicholsAlgebra.GeneralizedDynkinDiagram

/-! ### 1. Diagram accessors, admissibility criteria, and `List`-backed root checking -/

section ChamberHelpers

private lemma fin3_or (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma fin4_or (t : Fin 4) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by
  fin_cases t <;> simp

private lemma fin5_or (t : Fin 5) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by
  fin_cases t <;> simp

private lemma gdd_fin3_ext {G : Type*} [CommGroup G]
    {D₁ D₂ : GeneralizedDynkinDiagram (Fin 3) G}
    (hv0 : D₁.vertexLabel 0 = D₂.vertexLabel 0)
    (hv1 : D₁.vertexLabel 1 = D₂.vertexLabel 1)
    (hv2 : D₁.vertexLabel 2 = D₂.vertexLabel 2)
    (he01 : D₁.edgeLabel 0 1 = D₂.edgeLabel 0 1)
    (he12 : D₁.edgeLabel 1 2 = D₂.edgeLabel 1 2)
    (he02 : D₁.edgeLabel 0 2 = D₂.edgeLabel 0 2) :
    D₁ = D₂ := by
  ext i j
  · rcases fin3_or i with rfl | rfl | rfl <;> assumption
  · rcases fin3_or i with rfl | rfl | rfl <;> rcases fin3_or j with rfl | rfl | rfl
    · simp
    · exact he01
    · exact he02
    · rw [D₁.edgeLabel_symm 1 0, D₂.edgeLabel_symm 1 0]; exact he01
    · simp
    · exact he12
    · rw [D₁.edgeLabel_symm 2 0, D₂.edgeLabel_symm 2 0]; exact he02
    · rw [D₁.edgeLabel_symm 2 1, D₂.edgeLabel_symm 2 1]; exact he12
    · simp

private lemma mkChain3_v0 {G : Type*} [CommGroup G] (d₀ e₀₁ d₁ e₁₂ d₂ : G) :
    (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).vertexLabel 0 = d₀ := by
  have h := congrArg (fun D ↦ D.vertexLabel 0) (mkChain3_omitVertex_two d₀ e₀₁ d₁ e₁₂ d₂)
  rwa [omitVertex_vertexLabel, show (2 : Fin 3).succAbove 0 = 0 by decide,
    mkFin2_vertexLabel_zero] at h

private lemma mkChain3_v1 {G : Type*} [CommGroup G] (d₀ e₀₁ d₁ e₁₂ d₂ : G) :
    (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).vertexLabel 1 = d₁ := by
  have h := congrArg (fun D ↦ D.vertexLabel 1) (mkChain3_omitVertex_two d₀ e₀₁ d₁ e₁₂ d₂)
  rwa [omitVertex_vertexLabel, show (2 : Fin 3).succAbove 1 = 1 by decide,
    mkFin2_vertexLabel_one] at h

private lemma mkChain3_v2 {G : Type*} [CommGroup G] (d₀ e₀₁ d₁ e₁₂ d₂ : G) :
    (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).vertexLabel 2 = d₂ := by
  have h := congrArg (fun D ↦ D.vertexLabel 1) (mkChain3_omitVertex_zero d₀ e₀₁ d₁ e₁₂ d₂)
  rwa [omitVertex_vertexLabel, show (0 : Fin 3).succAbove 1 = 2 by decide,
    mkFin2_vertexLabel_one] at h

private lemma mkChain3_e01 {G : Type*} [CommGroup G] (d₀ e₀₁ d₁ e₁₂ d₂ : G) :
    (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).edgeLabel 0 1 = e₀₁ := by
  have h := congrArg (fun D ↦ D.edgeLabel 0 1) (mkChain3_omitVertex_two d₀ e₀₁ d₁ e₁₂ d₂)
  rwa [omitVertex_edgeLabel, show (2 : Fin 3).succAbove 0 = 0 by decide,
    show (2 : Fin 3).succAbove 1 = 1 by decide, mkFin2_edgeLabel_zero_one] at h

private lemma mkChain3_e10 {G : Type*} [CommGroup G] (d₀ e₀₁ d₁ e₁₂ d₂ : G) :
    (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).edgeLabel 1 0 = e₀₁ :=
  ((mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).edgeLabel_symm 1 0).trans (mkChain3_e01 d₀ e₀₁ d₁ e₁₂ d₂)

private lemma mkChain3_e12 {G : Type*} [CommGroup G] (d₀ e₀₁ d₁ e₁₂ d₂ : G) :
    (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).edgeLabel 1 2 = e₁₂ := by
  have h := congrArg (fun D ↦ D.edgeLabel 0 1) (mkChain3_omitVertex_zero d₀ e₀₁ d₁ e₁₂ d₂)
  rwa [omitVertex_edgeLabel, show (0 : Fin 3).succAbove 0 = 1 by decide,
    show (0 : Fin 3).succAbove 1 = 2 by decide, mkFin2_edgeLabel_zero_one] at h

private lemma mkChain3_e21 {G : Type*} [CommGroup G] (d₀ e₀₁ d₁ e₁₂ d₂ : G) :
    (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).edgeLabel 2 1 = e₁₂ :=
  ((mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).edgeLabel_symm 2 1).trans (mkChain3_e12 d₀ e₀₁ d₁ e₁₂ d₂)

private lemma mkChain3_e02 {G : Type*} [CommGroup G] (d₀ e₀₁ d₁ e₁₂ d₂ : G) :
    (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).edgeLabel 0 2 = 1 := by
  have h := congrArg (fun D ↦ D.edgeLabel 0 1) (mkChain3_omitVertex_one d₀ e₀₁ d₁ e₁₂ d₂)
  rwa [omitVertex_edgeLabel, show (1 : Fin 3).succAbove 0 = 0 by decide,
    show (1 : Fin 3).succAbove 1 = 2 by decide, mkFin2_edgeLabel_zero_one] at h

private lemma mkChain3_e20 {G : Type*} [CommGroup G] (d₀ e₀₁ d₁ e₁₂ d₂ : G) :
    (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).edgeLabel 2 0 = 1 :=
  ((mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).edgeLabel_symm 2 0).trans (mkChain3_e02 d₀ e₀₁ d₁ e₁₂ d₂)

private lemma mkCycle3_v0 {G : Type*} [CommGroup G] (d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : G) :
    (mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂).vertexLabel 0 = d₀ := by
  have h := congrArg (fun D ↦ D.vertexLabel 0) (mkCycle3_omitVertex_two d₀ d₁ d₂ e₀₁ e₁₂ e₀₂)
  rwa [omitVertex_vertexLabel, show (2 : Fin 3).succAbove 0 = 0 by decide,
    mkFin2_vertexLabel_zero] at h

private lemma mkCycle3_v1 {G : Type*} [CommGroup G] (d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : G) :
    (mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂).vertexLabel 1 = d₁ := by
  have h := congrArg (fun D ↦ D.vertexLabel 1) (mkCycle3_omitVertex_two d₀ d₁ d₂ e₀₁ e₁₂ e₀₂)
  rwa [omitVertex_vertexLabel, show (2 : Fin 3).succAbove 1 = 1 by decide,
    mkFin2_vertexLabel_one] at h

private lemma mkCycle3_v2 {G : Type*} [CommGroup G] (d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : G) :
    (mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂).vertexLabel 2 = d₂ := by
  have h := congrArg (fun D ↦ D.vertexLabel 1) (mkCycle3_omitVertex_zero d₀ d₁ d₂ e₀₁ e₁₂ e₀₂)
  rwa [omitVertex_vertexLabel, show (0 : Fin 3).succAbove 1 = 2 by decide,
    mkFin2_vertexLabel_one] at h

private lemma mkCycle3_e01 {G : Type*} [CommGroup G] (d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : G) :
    (mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂).edgeLabel 0 1 = e₀₁ := by
  have h := congrArg (fun D ↦ D.edgeLabel 0 1) (mkCycle3_omitVertex_two d₀ d₁ d₂ e₀₁ e₁₂ e₀₂)
  rwa [omitVertex_edgeLabel, show (2 : Fin 3).succAbove 0 = 0 by decide,
    show (2 : Fin 3).succAbove 1 = 1 by decide, mkFin2_edgeLabel_zero_one] at h

private lemma mkCycle3_e10 {G : Type*} [CommGroup G] (d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : G) :
    (mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂).edgeLabel 1 0 = e₀₁ :=
  ((mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂).edgeLabel_symm 1 0).trans (mkCycle3_e01 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂)

private lemma mkCycle3_e12 {G : Type*} [CommGroup G] (d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : G) :
    (mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂).edgeLabel 1 2 = e₁₂ := by
  have h := congrArg (fun D ↦ D.edgeLabel 0 1) (mkCycle3_omitVertex_zero d₀ d₁ d₂ e₀₁ e₁₂ e₀₂)
  rwa [omitVertex_edgeLabel, show (0 : Fin 3).succAbove 0 = 1 by decide,
    show (0 : Fin 3).succAbove 1 = 2 by decide, mkFin2_edgeLabel_zero_one] at h

private lemma mkCycle3_e21 {G : Type*} [CommGroup G] (d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : G) :
    (mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂).edgeLabel 2 1 = e₁₂ :=
  ((mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂).edgeLabel_symm 2 1).trans (mkCycle3_e12 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂)

private lemma mkCycle3_e02 {G : Type*} [CommGroup G] (d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : G) :
    (mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂).edgeLabel 0 2 = e₀₂ := by
  have h := congrArg (fun D ↦ D.edgeLabel 0 1) (mkCycle3_omitVertex_one d₀ d₁ d₂ e₀₁ e₁₂ e₀₂)
  rwa [omitVertex_edgeLabel, show (1 : Fin 3).succAbove 0 = 0 by decide,
    show (1 : Fin 3).succAbove 1 = 2 by decide, mkFin2_edgeLabel_zero_one] at h

private lemma mkCycle3_e20 {G : Type*} [CommGroup G] (d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : G) :
    (mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂).edgeLabel 2 0 = e₀₂ :=
  ((mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂).edgeLabel_symm 2 0).trans (mkCycle3_e02 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂)

private lemma adm_zero {I K : Type*} [LinearOrder I] [Field K]
    (D : GeneralizedDynkinDiagram I Kˣ) {i j : I} (hij : i ≠ j)
    (he : D.edgeLabel i j = 1) :
    IsAdmissibleAt (valMatrix D.toUpperBraiding) i j ∧
      braidedCartanInt (valMatrix D.toUpperBraiding) i j = 0 := by
  have hz : serreFactor (valMatrix D.toUpperBraiding) i j 0 = 0 := by
    rw [serreFactor_zero, mutualBraiding_valMatrix,
      mutualBraiding_toUpperBraiding_of_ne D hij, he, Units.val_one, sub_self]
  exact isAdmissibleAt_and_braidedCartanInt_of_serreFactor hij hz (fun _ hs ↦ by omega)

private lemma serre_toUpper_zero_iff {I K : Type*} [LinearOrder I] [Field K]
    (D : GeneralizedDynkinDiagram I Kˣ) {i j : I} (hij : i ≠ j) (hd : D.vertexLabel i ≠ 1)
    (m : ℕ) :
    serreFactor (valMatrix D.toUpperBraiding) i j m = 0 ↔
      D.vertexLabel i ^ (m + 1) = 1 ∨ D.vertexLabel i ^ m * D.edgeLabel i j = 1 := by
  have hqi : valMatrix D.toUpperBraiding i i ≠ 1 := by
    intro h1
    exact hd (Units.ext (by simpa [valMatrix_apply] using h1))
  rw [serreFactor_eq_zero_iff_pow_or_mul hqi m, valMatrix_apply, mutualBraiding_valMatrix,
    toUpperBraiding_apply_self, mutualBraiding_toUpperBraiding_of_ne D hij]
  simp only [← Units.val_inj, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one]

private lemma adm_neg_one {I K : Type*} [LinearOrder I] [Field K]
    (D : GeneralizedDynkinDiagram I Kˣ) {i j : I} (hij : i ≠ j)
    (hd : D.vertexLabel i ≠ 1) (he : D.edgeLabel i j ≠ 1)
    (hcond : D.vertexLabel i * D.edgeLabel i j = 1 ∨ D.vertexLabel i = -1) :
    IsAdmissibleAt (valMatrix D.toUpperBraiding) i j ∧
      braidedCartanInt (valMatrix D.toUpperBraiding) i j = -1 := by
  have hz0 : serreFactor (valMatrix D.toUpperBraiding) i j 0 ≠ 0 := by
    rw [Ne, serre_toUpper_zero_iff D hij hd 0]
    rintro (h1 | h1) <;> simp_all
  have hz1 : serreFactor (valMatrix D.toUpperBraiding) i j 1 = 0 := by
    rw [serre_toUpper_zero_iff D hij hd 1]
    rcases hcond with hmul | hneg
    · exact Or.inr (by simpa using hmul)
    · exact Or.inl (by rw [hneg]; simp)
  exact isAdmissibleAt_and_braidedCartanInt_of_serreFactor hij hz1
    (fun s hs ↦ match s with
      | 0 => hz0
      | n + 1 => absurd hs (Nat.not_lt.mpr (Nat.le_add_left 1 n)))

private lemma adm_neg_two {I K : Type*} [LinearOrder I] [Field K]
    (D : GeneralizedDynkinDiagram I Kˣ) {i j : I} (hij : i ≠ j)
    (hd2 : D.vertexLabel i ^ 2 ≠ 1)
    (hmul : D.vertexLabel i ^ 2 * D.edgeLabel i j = 1) :
    IsAdmissibleAt (valMatrix D.toUpperBraiding) i j ∧
      braidedCartanInt (valMatrix D.toUpperBraiding) i j = -2 := by
  set d := D.vertexLabel i
  set e := D.edgeLabel i j
  have hd : d ≠ 1 := fun h1 ↦ hd2 (by rw [h1, one_pow])
  have he : e ≠ 1 := fun h1 ↦ hd2 (by simpa [h1] using hmul)
  have hde : d * e ≠ 1 := fun h1 ↦ by
    apply hd
    calc
      d = d * (d * e) := by rw [h1, mul_one]
      _ = d ^ 2 * e := by rw [sq, mul_assoc]
      _ = 1 := hmul
  have hz0 : serreFactor (valMatrix D.toUpperBraiding) i j 0 ≠ 0 := by
    rw [Ne, serre_toUpper_zero_iff D hij hd 0]
    rintro (h1 | h1)
    · exact hd (by simpa using h1)
    · exact he (by simpa using h1)
  have hz1 : serreFactor (valMatrix D.toUpperBraiding) i j 1 ≠ 0 := by
    rw [Ne, serre_toUpper_zero_iff D hij hd 1]
    rintro (h1 | h1)
    · exact hd2 h1
    · exact hde (by simpa using h1)
  have hz2 : serreFactor (valMatrix D.toUpperBraiding) i j 2 = 0 := by
    rw [serre_toUpper_zero_iff D hij hd 2]
    exact Or.inr hmul
  exact isAdmissibleAt_and_braidedCartanInt_of_serreFactor hij hz2
    (fun s hs ↦ match s with
      | 0 => hz0
      | 1 => hz1
      | n + 2 => absurd hs (Nat.not_lt.mpr (Nat.le_add_left 2 n)))

private lemma adm_neg_three {I K : Type*} [LinearOrder I] [Field K]
    (D : GeneralizedDynkinDiagram I Kˣ) {i j : I} (hij : i ≠ j)
    (hd2 : D.vertexLabel i ^ 2 ≠ 1) (hd3 : D.vertexLabel i ^ 3 ≠ 1)
    (hmul : D.vertexLabel i ^ 3 * D.edgeLabel i j = 1) :
    IsAdmissibleAt (valMatrix D.toUpperBraiding) i j ∧
      braidedCartanInt (valMatrix D.toUpperBraiding) i j = -3 := by
  set d := D.vertexLabel i
  set e := D.edgeLabel i j
  have hd : d ≠ 1 := fun h1 ↦ hd2 (by rw [h1, one_pow])
  have he : e ≠ 1 := fun h1 ↦ hd3 (by simpa [h1] using hmul)
  have hde : d * e ≠ 1 := fun h1 ↦ by
    apply hd2
    calc
      d ^ 2 = d ^ 2 * (d * e) := by rw [h1, mul_one]
      _ = d ^ 3 * e := by group
      _ = 1 := hmul
  have hd2e : d ^ 2 * e ≠ 1 := fun h1 ↦ by
    apply hd
    calc
      d = d * (d ^ 2 * e) := by rw [h1, mul_one]
      _ = d ^ 3 * e := by group
      _ = 1 := hmul
  have hz0 : serreFactor (valMatrix D.toUpperBraiding) i j 0 ≠ 0 := by
    rw [Ne, serre_toUpper_zero_iff D hij hd 0]
    rintro (h1 | h1)
    · exact hd (by simpa using h1)
    · exact he (by simpa using h1)
  have hz1 : serreFactor (valMatrix D.toUpperBraiding) i j 1 ≠ 0 := by
    rw [Ne, serre_toUpper_zero_iff D hij hd 1]
    rintro (h1 | h1)
    · exact hd2 h1
    · exact hde (by simpa using h1)
  have hz2 : serreFactor (valMatrix D.toUpperBraiding) i j 2 ≠ 0 := by
    rw [Ne, serre_toUpper_zero_iff D hij hd 2]
    rintro (h1 | h1)
    · exact hd3 h1
    · exact hd2e h1
  have hz3 : serreFactor (valMatrix D.toUpperBraiding) i j 3 = 0 := by
    rw [serre_toUpper_zero_iff D hij hd 3]
    exact Or.inr hmul
  exact isAdmissibleAt_and_braidedCartanInt_of_serreFactor hij hz3
    (fun s hs ↦ match s with
      | 0 => hz0
      | 1 => hz1
      | 2 => hz2
      | n + 3 => absurd hs (Nat.not_lt.mpr (Nat.le_add_left 3 n)))

private lemma reflect_fin3_eq {G : Type*} [CommGroup G]
    (D₁ D₂ : GeneralizedDynkinDiagram (Fin 3) G) (c : Fin 3 → ℤ) (i : Fin 3) (hci : c i = 2)
    (hv0 : (if (0 : Fin 3) = i then D₁.vertexLabel i
      else D₁.vertexLabel 0 * D₁.vertexLabel i ^ (c 0 ^ 2) * (D₁.edgeLabel i 0) ^ (-c 0)) =
      D₂.vertexLabel 0)
    (hv1 : (if (1 : Fin 3) = i then D₁.vertexLabel i
      else D₁.vertexLabel 1 * D₁.vertexLabel i ^ (c 1 ^ 2) * (D₁.edgeLabel i 1) ^ (-c 1)) =
      D₂.vertexLabel 1)
    (hv2 : (if (2 : Fin 3) = i then D₁.vertexLabel i
      else D₁.vertexLabel 2 * D₁.vertexLabel i ^ (c 2 ^ 2) * (D₁.edgeLabel i 2) ^ (-c 2)) =
      D₂.vertexLabel 2)
    (he01 : (if (0 : Fin 3) = i then D₁.vertexLabel i ^ (2 * c 1) * (D₁.edgeLabel i 1)⁻¹
      else if (1 : Fin 3) = i then D₁.vertexLabel i ^ (2 * c 0) * (D₁.edgeLabel 0 i)⁻¹
      else D₁.edgeLabel 0 1 * D₁.vertexLabel i ^ (2 * c 0 * c 1) *
        (D₁.edgeLabel i 1) ^ (-c 0) * (D₁.edgeLabel i 0) ^ (-c 1)) = D₂.edgeLabel 0 1)
    (he12 : (if (1 : Fin 3) = i then D₁.vertexLabel i ^ (2 * c 2) * (D₁.edgeLabel i 2)⁻¹
      else if (2 : Fin 3) = i then D₁.vertexLabel i ^ (2 * c 1) * (D₁.edgeLabel 1 i)⁻¹
      else D₁.edgeLabel 1 2 * D₁.vertexLabel i ^ (2 * c 1 * c 2) *
        (D₁.edgeLabel i 2) ^ (-c 1) * (D₁.edgeLabel i 1) ^ (-c 2)) = D₂.edgeLabel 1 2)
    (he02 : (if (0 : Fin 3) = i then D₁.vertexLabel i ^ (2 * c 2) * (D₁.edgeLabel i 2)⁻¹
      else if (2 : Fin 3) = i then D₁.vertexLabel i ^ (2 * c 0) * (D₁.edgeLabel 0 i)⁻¹
      else D₁.edgeLabel 0 2 * D₁.vertexLabel i ^ (2 * c 0 * c 2) *
        (D₁.edgeLabel i 2) ^ (-c 0) * (D₁.edgeLabel i 0) ^ (-c 2)) = D₂.edgeLabel 0 2) :
    ofBraiding (reflectBraiding i c D₁.toUpperBraiding) = D₂ := by
  refine gdd_fin3_ext ?_ ?_ ?_ ?_ ?_ ?_ <;>
    first
    | rwa [ofBraiding_reflectBraiding_vertexLabel _ hci, ofBraiding_toUpperBraiding]
    | rwa [ofBraiding_reflectBraiding_edgeLabel_of_ne _ hci (by decide),
        ofBraiding_toUpperBraiding]

private def toVec3 (v : ℤ × ℤ × ℤ) : Fin 3 → ℤ
  | 0 => v.1
  | 1 => v.2.1
  | 2 => v.2.2

private def singleTriple : Fin 3 → ℤ × ℤ × ℤ
  | 0 => (1, 0, 0)
  | 1 => (0, 1, 0)
  | 2 => (0, 0, 1)

private lemma toVec3_singleTriple (j : Fin 3) :
    toVec3 (singleTriple j) = fun k : Fin 3 ↦ if k = j then (1 : ℤ) else 0 := by
  ext k; fin_cases j <;> fin_cases k <;> rfl

private def reflTriple (c : Fin 3 → ℤ) (i : Fin 3) (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let dot := v.1 * c 0 + v.2.1 * c 1 + v.2.2 * c 2
  match i with
  | 0 => (v.1 - dot, v.2.1, v.2.2)
  | 1 => (v.1, v.2.1 - dot, v.2.2)
  | 2 => (v.1, v.2.1, v.2.2 - dot)

private lemma toVec3_reflTriple (c : Fin 3 → ℤ) (i : Fin 3) (v : ℤ × ℤ × ℤ) :
    toVec3 (reflTriple c i v) =
      fun k : Fin 3 ↦ toVec3 v k - if k = i then ∑ a : Fin 3, toVec3 v a * c a else 0 := by
  rw [Fin.sum_univ_three]
  ext k
  fin_cases i <;> fin_cases k <;> simp [toVec3, reflTriple]

private def symmRoots (pos : List (ℤ × ℤ × ℤ)) : List (ℤ × ℤ × ℤ) :=
  pos ++ pos.map fun v ↦ (-v.1, -v.2.1, -v.2.2)

private def rootCheck3 (C : ℕ) (cartan : Fin C → Fin 3 → Fin 3 → ℤ)
    (trans : Fin C → Fin 3 → Fin C) (roots : Fin C → List (ℤ × ℤ × ℤ)) : Bool :=
  (List.finRange C).all fun t ↦
    (List.finRange 3).all fun i ↦
      (cartan t i i == 2) &&
      (roots t).contains (singleTriple i) &&
      (roots (trans t i)).all fun v ↦ (roots t).contains (reflTriple (cartan t i) i v)

private lemma isArithmetic_rank3_chambers {C : ℕ} {K : Type*} [Field K]
    (chamber : Fin C → GeneralizedDynkinDiagram (Fin 3) Kˣ)
    (cartan : Fin C → Fin 3 → Fin 3 → ℤ)
    (trans : Fin C → Fin 3 → Fin C)
    (roots : Fin C → List (ℤ × ℤ × ℤ))
    (hdiag : ∀ t i, (chamber t).vertexLabel i ≠ 1)
    (hadm : ∀ t i j, i ≠ j →
      IsAdmissibleAt (valMatrix (chamber t).toUpperBraiding) i j ∧
      braidedCartanInt (valMatrix (chamber t).toUpperBraiding) i j = cartan t i j)
    (hrefl : ∀ t i,
      ofBraiding (reflectBraiding i (cartan t i) (chamber t).toUpperBraiding) =
        chamber (trans t i))
    (hchk : rootCheck3 C cartan trans roots = true)
    (t₀ : Fin C) :
    (chamber t₀).IsArithmetic := by
  rw [rootCheck3, List.all_eq_true] at hchk
  have ht : ∀ t : Fin C, ∀ i : Fin 3,
      cartan t i i = 2 ∧
      singleTriple i ∈ roots t ∧
      ∀ v ∈ roots (trans t i), reflTriple (cartan t i) i v ∈ roots t := by
    intro t i
    have ht1 := hchk t (List.mem_finRange t)
    rw [List.all_eq_true] at ht1
    have ht2 := ht1 i (List.mem_finRange i)
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, List.all_eq_true] at ht2
    exact ⟨ht2.1.1, ht2.1.2, ht2.2⟩
  let rootSet : Fin C → Finset (Fin 3 → ℤ) := fun t ↦ (roots t).toFinset.image toVec3
  refine isArithmetic_of_finite_chamber chamber cartan trans rootSet
    hdiag (fun t i ↦ (ht t i).1) hadm hrefl ?_ ?_ t₀
  · intro t j
    rw [Finset.mem_image]
    exact ⟨singleTriple j, List.mem_toFinset.mpr (ht t j).2.1, toVec3_singleTriple j⟩
  · intro t i v hv
    rw [Finset.mem_image] at hv ⊢
    rcases hv with ⟨u, hu, rfl⟩
    refine ⟨reflTriple (cartan t i) i u,
      List.mem_toFinset.mpr ((ht t i).2.2 u (List.mem_toFinset.mp hu)), ?_⟩
    exact toVec3_reflTriple (cartan t i) i u

end ChamberHelpers

/-! ### 2. Characteristic-free single-chamber parametric families (Types 1, 2, 3, 5) -/

section ParametricCharFree

private lemma units_ne_one_of_sq_ne_one {K : Type*} [Field K] {q : Kˣ}
    (hq2 : (q : K) ^ 2 ≠ 1) : q ≠ 1 ∧ q ^ 2 ≠ 1 ∧ q⁻¹ ≠ 1 ∧ q⁻¹ ^ 2 ≠ 1 ∧ -q⁻¹ ≠ 1 := by
  have hq : q ≠ 1 := fun h ↦ hq2 (by rw [h, Units.val_one, one_pow])
  have hq2u : q ^ 2 ≠ 1 := fun h ↦ hq2 (by simpa using congrArg Units.val h)
  have hqi : q⁻¹ ≠ 1 := inv_ne_one.mpr hq
  have hqi2 : q⁻¹ ^ 2 ≠ 1 := fun h ↦ hq2u (by rw [inv_pow, inv_eq_one] at h; exact h)
  have hneg : -q⁻¹ ≠ 1 := fun h ↦ by
    apply hq2
    have hval : (q : K) = -1 := by
      have hv := congrArg Units.val h
      simp only [Units.val_neg, Units.val_inv_eq_inv_val, Units.val_one] at hv
      have hqi_val : (q : K)⁻¹ = -1 := by
        calc
          (q : K)⁻¹ = -(-(q : K)⁻¹) := by ring
          _ = -1 := by rw [hv]
      rw [← inv_inv (q : K), hqi_val, inv_neg, inv_one]
    rw [hval, neg_one_sq]
  exact ⟨hq, hq2u, hqi, hqi2, hneg⟩

private def type1Cartan (_ : Fin 1) : Fin 3 → Fin 3 → ℤ
  | 0, 0 => 2  | 0, 1 => -1 | 0, 2 => 0
  | 1, 0 => -1 | 1, 1 => 2  | 1, 2 => -2
  | 2, 0 => 0  | 2, 1 => -1 | 2, 2 => 2

private def type2Cartan (_ : Fin 1) : Fin 3 → Fin 3 → ℤ
  | 0, 0 => 2  | 0, 1 => -1 | 0, 2 => 0
  | 1, 0 => -1 | 1, 1 => 2  | 1, 2 => -1
  | 2, 0 => 0  | 2, 1 => -2 | 2, 2 => 2

private def type5Cartan (_ : Fin 1) : Fin 3 → Fin 3 → ℤ
  | 0, 0 => 2  | 0, 1 => -1 | 0, 2 => -1
  | 1, 0 => -1 | 1, 1 => 2  | 1, 2 => 0
  | 2, 0 => -1 | 2, 1 => 0  | 2, 2 => 2

private def type1Roots : Fin 1 → List (ℤ × ℤ × ℤ)
  | 0 => symmRoots
      [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (0, 1, 1),
       (0, 2, 1), (1, 1, 1), (1, 2, 1), (2, 2, 1)]

private def type2Roots : Fin 1 → List (ℤ × ℤ × ℤ)
  | 0 => symmRoots
      [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (0, 1, 1),
       (0, 1, 2), (1, 1, 1), (1, 1, 2), (1, 2, 2)]

private def type5Roots : Fin 1 → List (ℤ × ℤ × ℤ)
  | 0 => symmRoots [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1), (1, 1, 1)]

/-- Classical Type 1 (`q^2 ≠ 1`, rank 3, `B_3` Cartan matrix, $18$ real roots):
`mkChain3 q q⁻¹ q (q⁻¹ ^ 2) (q ^ 2)` is arithmetic over any field `K`. -/
theorem isArithmetic_tableA2Type1 {K : Type*} [Field K] {q : Kˣ} (hq2 : (q : K) ^ 2 ≠ 1) :
    (mkChain3 q q⁻¹ q (q⁻¹ ^ 2) (q ^ 2)).IsArithmetic := by
  obtain ⟨hq, hq2u, hqi, hqi2, _⟩ := units_ne_one_of_sq_ne_one hq2
  let D := mkChain3 q q⁻¹ q (q⁻¹ ^ 2) (q ^ 2)
  refine isArithmetic_rank3_chambers (fun _ ↦ D) type1Cartan (fun _ _ ↦ 0) type1Roots
    (fun _ i ↦ by
      rcases fin3_or i with rfl | rfl | rfl <;>
        simp only [D, mkChain3_v0, mkChain3_v1, mkChain3_v2] <;> assumption)
    (fun _ i j hij ↦ by
      rcases fin3_or i with rfl | rfl | rfl <;> rcases fin3_or j with rfl | rfl | rfl <;>
        dsimp [type1Cartan] <;>
        first
        | exact absurd rfl hij
        | exact adm_zero D hij (by simp only [D, mkChain3_e02, mkChain3_e20])
        | exact adm_neg_one D hij
            (by simp only [D, mkChain3_v0, mkChain3_v1, mkChain3_v2]; assumption)
            (by simp only [D, mkChain3_e01, mkChain3_e10, mkChain3_e21]; assumption)
            (Or.inl (by simp only [D, mkChain3_v0, mkChain3_v1, mkChain3_v2,
              mkChain3_e01, mkChain3_e10, mkChain3_e21, inv_pow, mul_inv_cancel]))
        | exact adm_neg_two D hij (by simp only [D, mkChain3_v1]; exact hq2u)
            (by simp only [D, mkChain3_v1, mkChain3_e12, inv_pow, mul_inv_cancel]))
    (fun _ i ↦ by
      rcases fin3_or i with rfl | rfl | rfl <;>
        refine reflect_fin3_eq _ _ _ _ rfl ?_ ?_ ?_ ?_ ?_ ?_ <;>
        first
        | (simp only [D, type1Cartan, mkChain3_v0, mkChain3_v1, mkChain3_v2, mkChain3_e01,
            mkChain3_e10, mkChain3_e12, mkChain3_e21, mkChain3_e02, mkChain3_e20, Fin.isValue,
            Fin.reduceEq, ↓reduceIte]; done)
        | (simp only [D, type1Cartan, mkChain3_v0, mkChain3_v1, mkChain3_v2, mkChain3_e01,
            mkChain3_e10, mkChain3_e12, mkChain3_e21, mkChain3_e02, mkChain3_e20, Fin.isValue,
            Fin.reduceEq, ↓reduceIte]; group))
    (by decide) 0

private lemma isArithmetic_c3_chain {K : Type*} [Field K] {b : Kˣ} (hb2 : (b : K) ^ 2 ≠ 1) :
    (mkChain3 (b ^ 2) (b⁻¹ ^ 2) (b ^ 2) (b⁻¹ ^ 2) b).IsArithmetic := by
  obtain ⟨hb, hb2u, _, hbi2, _⟩ := units_ne_one_of_sq_ne_one hb2
  let D := mkChain3 (b ^ 2) (b⁻¹ ^ 2) (b ^ 2) (b⁻¹ ^ 2) b
  refine isArithmetic_rank3_chambers (fun _ ↦ D) type2Cartan (fun _ _ ↦ 0) type2Roots
    (fun _ i ↦ by
      rcases fin3_or i with rfl | rfl | rfl <;>
        simp only [D, mkChain3_v0, mkChain3_v1, mkChain3_v2] <;> assumption)
    (fun _ i j hij ↦ by
      rcases fin3_or i with rfl | rfl | rfl <;> rcases fin3_or j with rfl | rfl | rfl <;>
        dsimp [type2Cartan] <;>
        first
        | exact absurd rfl hij
        | exact adm_zero D hij (by simp only [D, mkChain3_e02, mkChain3_e20])
        | exact adm_neg_one D hij
            (by simp only [D, mkChain3_v0, mkChain3_v1]; exact hb2u)
            (by simp only [D, mkChain3_e01, mkChain3_e10, mkChain3_e12]; exact hbi2)
            (Or.inl (by simp only [D, mkChain3_v0, mkChain3_v1, mkChain3_e01, mkChain3_e10,
              mkChain3_e12, inv_pow, mul_inv_cancel]))
        | exact adm_neg_two D hij (by simp only [D, mkChain3_v2]; exact hb2u)
            (by simp only [D, mkChain3_v2, mkChain3_e21, inv_pow, mul_inv_cancel]))
    (fun _ i ↦ by
      rcases fin3_or i with rfl | rfl | rfl <;>
        refine reflect_fin3_eq _ _ _ _ rfl ?_ ?_ ?_ ?_ ?_ ?_ <;>
        first
        | (simp only [D, type2Cartan, mkChain3_v0, mkChain3_v1, mkChain3_v2, mkChain3_e01,
            mkChain3_e10, mkChain3_e12, mkChain3_e21, mkChain3_e02, mkChain3_e20, Fin.isValue,
            Fin.reduceEq, ↓reduceIte]; done)
        | (simp only [D, type2Cartan, mkChain3_v0, mkChain3_v1, mkChain3_v2, mkChain3_e01,
            mkChain3_e10, mkChain3_e12, mkChain3_e21, mkChain3_e02, mkChain3_e20, Fin.isValue,
            Fin.reduceEq, ↓reduceIte]; group))
    (by decide) 0

/-- Classical Type 2 (`q^2 ≠ 1`, rank 3, `C_3` Cartan matrix, $18$ real roots):
`mkChain3 (q ^ 2) (q⁻¹ ^ 2) (q ^ 2) (q⁻¹ ^ 2) q` is arithmetic over any field `K`. -/
theorem isArithmetic_tableA2Type2 {K : Type*} [Field K] {q : Kˣ} (hq2 : (q : K) ^ 2 ≠ 1) :
    (mkChain3 (q ^ 2) (q⁻¹ ^ 2) (q ^ 2) (q⁻¹ ^ 2) q).IsArithmetic :=
  isArithmetic_c3_chain hq2

/-- Classical Type 3 (`q^2 ≠ 1`, rank 3, `C_3` Cartan matrix, $18$ real roots):
`mkChain3 (q⁻¹ ^ 2) (q ^ 2) (q⁻¹ ^ 2) (q ^ 2) (-q⁻¹)` is arithmetic over any field `K`. -/
theorem isArithmetic_tableA2Type3 {K : Type*} [Field K] {q : Kˣ} (hq2 : (q : K) ^ 2 ≠ 1) :
    (mkChain3 (q⁻¹ ^ 2) (q ^ 2) (q⁻¹ ^ 2) (q ^ 2) (-q⁻¹)).IsArithmetic := by
  let b : Kˣ := -q⁻¹
  have hb2 : (b : K) ^ 2 ≠ 1 := by
    simpa only [b, Units.val_neg, Units.val_inv_eq_inv_val, neg_sq, inv_pow, ne_eq, inv_eq_one]
      using hq2
  have h1 : b ^ 2 = q⁻¹ ^ 2 := by simp [b]
  have h2 : b⁻¹ ^ 2 = q ^ 2 := by simp [b, inv_neg]
  simpa only [h1, h2] using isArithmetic_c3_chain hb2

/-- Classical Type 5 (`q ≠ 1`, rank 3, `A_3`/`D_3` fork Cartan matrix, $12$ real roots):
`mkCycle3 q q q q⁻¹ 1 q⁻¹` is arithmetic over any field `K`. -/
theorem isArithmetic_tableA2Type5 {K : Type*} [Field K] {q : Kˣ} (hq : q ≠ 1) :
    (mkCycle3 q q q q⁻¹ 1 q⁻¹).IsArithmetic := by
  have hqi : q⁻¹ ≠ 1 := inv_ne_one.mpr hq
  let D := mkCycle3 q q q q⁻¹ 1 q⁻¹
  refine isArithmetic_rank3_chambers (fun _ ↦ D) type5Cartan (fun _ _ ↦ 0) type5Roots
    (fun _ i ↦ by
      rcases fin3_or i with rfl | rfl | rfl <;>
        simp only [D, mkCycle3_v0, mkCycle3_v1, mkCycle3_v2] <;> exact hq)
    (fun _ i j hij ↦ by
      rcases fin3_or i with rfl | rfl | rfl <;> rcases fin3_or j with rfl | rfl | rfl <;>
        dsimp [type5Cartan] <;>
        first
        | exact absurd rfl hij
        | exact adm_zero D hij (by simp only [D, mkCycle3_e12, mkCycle3_e21])
        | exact adm_neg_one D hij
            (by simp only [D, mkCycle3_v0, mkCycle3_v1, mkCycle3_v2]; exact hq)
            (by simp only [D, mkCycle3_e01, mkCycle3_e10, mkCycle3_e02, mkCycle3_e20]; exact hqi)
            (Or.inl (by simp only [D, mkCycle3_v0, mkCycle3_v1, mkCycle3_v2,
              mkCycle3_e01, mkCycle3_e10, mkCycle3_e02, mkCycle3_e20, mul_inv_cancel])))
    (fun _ i ↦ by
      rcases fin3_or i with rfl | rfl | rfl <;>
        refine reflect_fin3_eq _ _ _ _ rfl ?_ ?_ ?_ ?_ ?_ ?_ <;>
        first
        | (simp only [D, type5Cartan, mkCycle3_v0, mkCycle3_v1, mkCycle3_v2, mkCycle3_e01,
            mkCycle3_e10, mkCycle3_e12, mkCycle3_e21, mkCycle3_e02, mkCycle3_e20, Fin.isValue,
            Fin.reduceEq, ↓reduceIte]; done)
        | (simp only [D, type5Cartan, mkCycle3_v0, mkCycle3_v1, mkCycle3_v2, mkCycle3_e01,
            mkCycle3_e10, mkCycle3_e12, mkCycle3_e21, mkCycle3_e02, mkCycle3_e20, Fin.isValue,
            Fin.reduceEq, ↓reduceIte]; group))
    (by decide) 0

end ParametricCharFree

/-! ### 3. Characteristic-zero multi-chamber parametric families (Type 6, Row 7, Row 9) -/

section ParametricMultiChamber

private def type6Chamber {K : Type*} [CommRing K] (q : Kˣ) :
    Fin 5 → GeneralizedDynkinDiagram (Fin 3) Kˣ
  | 0 => mkCycle3 q (-1) (-1) q⁻¹ (q ^ 2) q⁻¹
  | 1 => mkCycle3 (-1) (-1) (q ^ 2) q (q⁻¹ ^ 2) 1
  | 2 => mkCycle3 (-1) (q ^ 2) (-1) 1 (q⁻¹ ^ 2) q
  | 3 => mkCycle3 (-1) q (q ^ 2) q⁻¹ (q⁻¹ ^ 2) 1
  | 4 => mkCycle3 (-1) (q ^ 2) q 1 (q⁻¹ ^ 2) q⁻¹

private def type6Cartan : Fin 5 → Fin 3 → Fin 3 → ℤ
  | 0, 0, 0 => 2  | 0, 0, 1 => -1 | 0, 0, 2 => -1
  | 0, 1, 0 => -1 | 0, 1, 1 => 2  | 0, 1, 2 => -1
  | 0, 2, 0 => -1 | 0, 2, 1 => -1 | 0, 2, 2 => 2
  | 1, 0, 0 => 2  | 1, 0, 1 => -1 | 1, 0, 2 => 0
  | 1, 1, 0 => -1 | 1, 1, 1 => 2  | 1, 1, 2 => -1
  | 1, 2, 0 => 0  | 1, 2, 1 => -1 | 1, 2, 2 => 2
  | 2, 0, 0 => 2  | 2, 0, 1 => 0  | 2, 0, 2 => -1
  | 2, 1, 0 => 0  | 2, 1, 1 => 2  | 2, 1, 2 => -1
  | 2, 2, 0 => -1 | 2, 2, 1 => -1 | 2, 2, 2 => 2
  | 3, 0, 0 => 2  | 3, 0, 1 => -1 | 3, 0, 2 => 0
  | 3, 1, 0 => -1 | 3, 1, 1 => 2  | 3, 1, 2 => -2
  | 3, 2, 0 => 0  | 3, 2, 1 => -1 | 3, 2, 2 => 2
  | 4, 0, 0 => 2  | 4, 0, 1 => 0  | 4, 0, 2 => -1
  | 4, 1, 0 => 0  | 4, 1, 1 => 2  | 4, 1, 2 => -1
  | 4, 2, 0 => -1 | 4, 2, 1 => -2 | 4, 2, 2 => 2

private def type6Trans : Fin 5 → Fin 3 → Fin 5
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2
  | 1, 0 => 3 | 1, 1 => 0 | 1, 2 => 1
  | 2, 0 => 4 | 2, 1 => 2 | 2, 2 => 0
  | 3, 0 => 1 | 3, 1 => 3 | 3, 2 => 3
  | 4, 0 => 2 | 4, 1 => 4 | 4, 2 => 4

private def type6Roots : Fin 5 → List (ℤ × ℤ × ℤ)
  | 0 => symmRoots [(1,0,0), (0,1,0), (0,0,1), (1,1,0), (1,0,1), (0,1,1), (1,1,1), (2,1,1)]
  | 1 => symmRoots [(1,0,0), (0,1,0), (0,0,1), (1,1,0), (0,1,1), (1,1,1), (1,2,1), (2,2,1)]
  | 2 => symmRoots [(1,0,0), (0,1,0), (0,0,1), (1,0,1), (0,1,1), (1,1,1), (1,1,2), (2,1,2)]
  | 3 => symmRoots [(1,0,0), (0,1,0), (0,0,1), (1,1,0), (0,1,1), (0,2,1), (1,1,1), (1,2,1)]
  | 4 => symmRoots [(1,0,0), (0,1,0), (0,0,1), (1,0,1), (0,1,1), (0,1,2), (1,1,1), (1,1,2)]

/-- Classical Type 6 (`q^2 ≠ 1`, rank 3, $5$ chambers, $16$ real roots per chamber):
`mkCycle3 q (-1) (-1) q⁻¹ (q ^ 2) q⁻¹` is arithmetic over any field `K` of characteristic zero. -/
theorem isArithmetic_tableA2Type6 {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq2 : (q : K) ^ 2 ≠ 1) :
    (mkCycle3 q (-1) (-1) q⁻¹ (q ^ 2) q⁻¹).IsArithmetic := by
  have hm1 : (-1 : Kˣ) ≠ 1 := by
    intro h; have hv := congrArg Units.val h; norm_num at hv
  obtain ⟨hq, hq2u, hqi, hqi2, _⟩ := units_ne_one_of_sq_ne_one hq2
  refine isArithmetic_rank3_chambers (type6Chamber q) type6Cartan type6Trans type6Roots
    (fun t i ↦ by
      rcases fin5_or t with rfl | rfl | rfl | rfl | rfl <;>
        rcases fin3_or i with rfl | rfl | rfl <;>
        simp only [type6Chamber, mkCycle3_v0, mkCycle3_v1, mkCycle3_v2] <;> assumption)
    (fun t i j hij ↦ by
      rcases fin5_or t with rfl | rfl | rfl | rfl | rfl <;>
        rcases fin3_or i with rfl | rfl | rfl <;> rcases fin3_or j with rfl | rfl | rfl <;>
        dsimp [type6Cartan] <;>
        first
        | exact absurd rfl hij
        | exact adm_zero _ hij (by simp only [type6Chamber, mkCycle3_e01, mkCycle3_e10,
            mkCycle3_e02, mkCycle3_e20])
        | exact adm_neg_one _ hij
            (by simp only [type6Chamber, mkCycle3_v0, mkCycle3_v1, mkCycle3_v2]; assumption)
            (by simp only [type6Chamber, mkCycle3_e01, mkCycle3_e10, mkCycle3_e12, mkCycle3_e21,
              mkCycle3_e02, mkCycle3_e20]; assumption)
            (by simp [type6Chamber, mkCycle3_v0, mkCycle3_v1, mkCycle3_v2,
              mkCycle3_e01, mkCycle3_e10, mkCycle3_e12, mkCycle3_e21, mkCycle3_e02, mkCycle3_e20])
        | exact adm_neg_two _ hij
            (by simp only [type6Chamber, mkCycle3_v1, mkCycle3_v2]; exact hq2u)
            (by simp [type6Chamber, mkCycle3_v1, mkCycle3_v2, mkCycle3_e12, mkCycle3_e21]))
    (fun t i ↦ by
      rcases fin5_or t with rfl | rfl | rfl | rfl | rfl <;>
        rcases fin3_or i with rfl | rfl | rfl <;>
        refine reflect_fin3_eq _ _ _ _ rfl ?_ ?_ ?_ ?_ ?_ ?_ <;>
        first
        | (simp only [type6Chamber, type6Cartan, type6Trans, mkCycle3_v0, mkCycle3_v1,
            mkCycle3_v2, mkCycle3_e01, mkCycle3_e10, mkCycle3_e12, mkCycle3_e21, mkCycle3_e02,
            mkCycle3_e20, Fin.isValue, Fin.reduceEq, ↓reduceIte]; done)
        | (simp only [type6Chamber, type6Cartan, type6Trans, mkCycle3_v0, mkCycle3_v1,
            mkCycle3_v2, mkCycle3_e01, mkCycle3_e10, mkCycle3_e12, mkCycle3_e21, mkCycle3_e02,
            mkCycle3_e20, Fin.isValue, Fin.reduceEq, ↓reduceIte]
           apply Units.ext; push_cast; field_simp))
    (by decide) 0

private def row7Chamber {K : Type*} [CommRing K] (q : Kˣ) :
    Fin 4 → GeneralizedDynkinDiagram (Fin 3) Kˣ
  | 0 => mkChain3 (-1) q⁻¹ q (q⁻¹ ^ 3) (q ^ 3)
  | 1 => mkCycle3 (-1) (-1) (q ^ 3) q (q⁻¹ ^ 3) 1
  | 2 => mkCycle3 q (-1) (-1) q⁻¹ (q ^ 3) (q⁻¹ ^ 2)
  | 3 => mkCycle3 (-q⁻¹) (q ^ 3) (-1) 1 (q⁻¹ ^ 3) (q ^ 2)

private def row7Cartan : Fin 4 → Fin 3 → Fin 3 → ℤ
  | 0, 0, 0 => 2  | 0, 0, 1 => -1 | 0, 0, 2 => 0
  | 0, 1, 0 => -1 | 0, 1, 1 => 2  | 0, 1, 2 => -3
  | 0, 2, 0 => 0  | 0, 2, 1 => -1 | 0, 2, 2 => 2
  | 1, 0, 0 => 2  | 1, 0, 1 => -1 | 1, 0, 2 => 0
  | 1, 1, 0 => -1 | 1, 1, 1 => 2  | 1, 1, 2 => -1
  | 1, 2, 0 => 0  | 1, 2, 1 => -1 | 1, 2, 2 => 2
  | 2, 0, 0 => 2  | 2, 0, 1 => -1 | 2, 0, 2 => -2
  | 2, 1, 0 => -1 | 2, 1, 1 => 2  | 2, 1, 2 => -1
  | 2, 2, 0 => -1 | 2, 2, 1 => -1 | 2, 2, 2 => 2
  | 3, 0, 0 => 2  | 3, 0, 1 => 0  | 3, 0, 2 => -2
  | 3, 1, 0 => 0  | 3, 1, 1 => 2  | 3, 1, 2 => -1
  | 3, 2, 0 => -1 | 3, 2, 1 => -1 | 3, 2, 2 => 2

private def row7Trans : Fin 4 → Fin 3 → Fin 4
  | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
  | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 1
  | 2, 0 => 2 | 2, 1 => 1 | 2, 2 => 3
  | 3, 0 => 3 | 3, 1 => 3 | 3, 2 => 2

private def row7Roots : Fin 4 → List (ℤ × ℤ × ℤ)
  | 0 => symmRoots
      [(1,0,0), (0,1,0), (0,0,1), (1,1,0), (0,1,1), (0,2,1), (0,3,1),
       (0,3,2), (1,1,1), (1,2,1), (1,3,1), (1,3,2), (1,4,2)]
  | 1 => symmRoots
      [(1,0,0), (0,1,0), (0,0,1), (1,1,0), (0,1,1), (1,1,1), (1,2,1),
       (2,2,1), (2,3,1), (2,3,2), (3,3,1), (3,3,2), (3,4,2)]
  | 2 => symmRoots
      [(1,0,0), (0,1,0), (0,0,1), (1,1,0), (1,0,1), (0,1,1), (1,1,1),
       (2,0,1), (2,1,1), (2,1,2), (3,1,1), (3,1,2), (3,2,2)]
  | 3 => symmRoots
      [(1,0,0), (0,1,0), (0,0,1), (1,0,1), (0,1,1), (1,1,1), (1,1,2),
       (2,0,1), (2,1,1), (2,1,2), (3,1,2), (3,1,3), (3,2,3)]

/-- Row 7 of Heckenberger's Table 2 (`G(3)`, `q^2 ≠ 1`, `q^3 ≠ 1`, $4$ chambers, $26$ real roots
per chamber): `mkChain3 (-1) q⁻¹ q (q⁻¹ ^ 3) (q ^ 3)` is arithmetic over any field `K` of
characteristic zero. -/
theorem isArithmetic_tableA2Row7 {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq2 : (q : K) ^ 2 ≠ 1) (hq3 : (q : K) ^ 3 ≠ 1) :
    (mkChain3 (-1) q⁻¹ q (q⁻¹ ^ 3) (q ^ 3)).IsArithmetic := by
  have hm1 : (-1 : Kˣ) ≠ 1 := by
    intro h; have hv := congrArg Units.val h; norm_num at hv
  obtain ⟨hq, hq2u, hqi, hqi2, hneg⟩ := units_ne_one_of_sq_ne_one hq2
  have hq3u : q ^ 3 ≠ 1 := fun h ↦ hq3 (by simpa using congrArg Units.val h)
  have hqi3 : q⁻¹ ^ 3 ≠ 1 := fun h ↦ hq3u (by rw [inv_pow, inv_eq_one] at h; exact h)
  refine isArithmetic_rank3_chambers (row7Chamber q) row7Cartan row7Trans row7Roots
    (fun t i ↦ by
      rcases fin4_or t with rfl | rfl | rfl | rfl <;> rcases fin3_or i with rfl | rfl | rfl <;>
        simp only [row7Chamber, mkChain3_v0, mkChain3_v1, mkChain3_v2,
          mkCycle3_v0, mkCycle3_v1, mkCycle3_v2] <;> assumption)
    (fun t i j hij ↦ by
      rcases fin4_or t with rfl | rfl | rfl | rfl <;>
        rcases fin3_or i with rfl | rfl | rfl <;> rcases fin3_or j with rfl | rfl | rfl <;>
        dsimp [row7Cartan] <;>
        first
        | exact absurd rfl hij
        | exact adm_zero _ hij (by simp only [row7Chamber, mkChain3_e02, mkChain3_e20,
            mkCycle3_e01, mkCycle3_e10, mkCycle3_e02, mkCycle3_e20])
        | exact adm_neg_one _ hij
            (by simp only [row7Chamber, mkChain3_v0, mkChain3_v1, mkChain3_v2,
              mkCycle3_v0, mkCycle3_v1, mkCycle3_v2]; assumption)
            (by simp only [row7Chamber, mkChain3_e01, mkChain3_e10, mkChain3_e21,
              mkCycle3_e01, mkCycle3_e10, mkCycle3_e12, mkCycle3_e21, mkCycle3_e20]; assumption)
            (by simp [row7Chamber, mkChain3_v0, mkChain3_v1, mkChain3_v2,
              mkChain3_e01, mkChain3_e10, mkChain3_e21, mkCycle3_v0, mkCycle3_v1, mkCycle3_v2,
              mkCycle3_e01, mkCycle3_e10, mkCycle3_e12, mkCycle3_e21, mkCycle3_e20])
        | exact adm_neg_two _ hij
            (by simp only [row7Chamber, mkCycle3_v0, neg_sq]; assumption)
            (by apply Units.ext; simp only [row7Chamber, mkCycle3_v0, mkCycle3_e02];
                push_cast; field_simp)
        | exact adm_neg_three _ hij
            (by simp only [row7Chamber, mkChain3_v1]; exact hq2u)
            (by simp only [row7Chamber, mkChain3_v1]; exact hq3u)
            (by simp [row7Chamber, mkChain3_v1, mkChain3_e12]))
    (fun t i ↦ by
      rcases fin4_or t with rfl | rfl | rfl | rfl <;> rcases fin3_or i with rfl | rfl | rfl <;>
        refine reflect_fin3_eq _ _ _ _ rfl ?_ ?_ ?_ ?_ ?_ ?_ <;>
        first
        | (simp only [row7Chamber, row7Cartan, row7Trans, mkChain3_v0, mkChain3_v1, mkChain3_v2,
            mkChain3_e01, mkChain3_e10, mkChain3_e12, mkChain3_e21, mkChain3_e02, mkChain3_e20,
            mkCycle3_v0, mkCycle3_v1, mkCycle3_v2, mkCycle3_e01, mkCycle3_e10, mkCycle3_e12,
            mkCycle3_e21, mkCycle3_e02, mkCycle3_e20, Fin.isValue, Fin.reduceEq, ↓reduceIte]
           done)
        | (simp only [row7Chamber, row7Cartan, row7Trans, mkChain3_v0, mkChain3_v1, mkChain3_v2,
            mkChain3_e01, mkChain3_e10, mkChain3_e12, mkChain3_e21, mkChain3_e02, mkChain3_e20,
            mkCycle3_v0, mkCycle3_v1, mkCycle3_v2, mkCycle3_e01, mkCycle3_e10, mkCycle3_e12,
            mkCycle3_e21, mkCycle3_e02, mkCycle3_e20, Fin.isValue, Fin.reduceEq, ↓reduceIte]
           apply Units.ext; push_cast; field_simp))
    (by decide) 0

private def row9Chamber {K : Type*} [CommRing K] (q r : Kˣ) :
    Fin 4 → GeneralizedDynkinDiagram (Fin 3) Kˣ
  | 0 => mkCycle3 (-1) (-1) (-1) q r (q * r)⁻¹
  | 1 => mkCycle3 (-1) q (q * r)⁻¹ q⁻¹ 1 (q * r)
  | 2 => mkChain3 q q⁻¹ (-1) r⁻¹ r
  | 3 => mkCycle3 (q * r)⁻¹ r (-1) 1 r⁻¹ (q * r)

private def row9Cartan : Fin 4 → Fin 3 → Fin 3 → ℤ
  | 0, 0, 0 => 2  | 0, 0, 1 => -1 | 0, 0, 2 => -1
  | 0, 1, 0 => -1 | 0, 1, 1 => 2  | 0, 1, 2 => -1
  | 0, 2, 0 => -1 | 0, 2, 1 => -1 | 0, 2, 2 => 2
  | 1, 0, 0 => 2  | 1, 0, 1 => -1 | 1, 0, 2 => -1
  | 1, 1, 0 => -1 | 1, 1, 1 => 2  | 1, 1, 2 => 0
  | 1, 2, 0 => -1 | 1, 2, 1 => 0  | 1, 2, 2 => 2
  | 2, 0, 0 => 2  | 2, 0, 1 => -1 | 2, 0, 2 => 0
  | 2, 1, 0 => -1 | 2, 1, 1 => 2  | 2, 1, 2 => -1
  | 2, 2, 0 => 0  | 2, 2, 1 => -1 | 2, 2, 2 => 2
  | 3, 0, 0 => 2  | 3, 0, 1 => 0  | 3, 0, 2 => -1
  | 3, 1, 0 => 0  | 3, 1, 1 => 2  | 3, 1, 2 => -1
  | 3, 2, 0 => -1 | 3, 2, 1 => -1 | 3, 2, 2 => 2

private def row9Trans : Fin 4 → Fin 3 → Fin 4
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1
  | 2, 0 => 2 | 2, 1 => 0 | 2, 2 => 2
  | 3, 0 => 3 | 3, 1 => 3 | 3, 2 => 0

private def row9Roots : Fin 4 → List (ℤ × ℤ × ℤ)
  | 0 => symmRoots [(1,0,0), (0,1,0), (0,0,1), (1,1,0), (0,1,1), (1,0,1), (1,1,1)]
  | 1 => symmRoots [(1,0,0), (0,1,0), (0,0,1), (1,1,0), (1,0,1), (1,1,1), (2,1,1)]
  | 2 => symmRoots [(1,0,0), (0,1,0), (0,0,1), (1,1,0), (0,1,1), (1,1,1), (1,2,1)]
  | 3 => symmRoots [(1,0,0), (0,1,0), (0,0,1), (0,1,1), (1,0,1), (1,1,1), (1,1,2)]

/-- Row 9 of Heckenberger's Table 2 (`D(2, 1; α)`, `q ≠ 1`, `r ≠ 1`, `q * r ≠ 1`, $4$ chambers,
$14$ real roots per chamber): `mkChain3 q q⁻¹ (-1) r⁻¹ r` is arithmetic over any field `K` of
characteristic zero. -/
theorem isArithmetic_tableA2Row9 {K : Type*} [Field K] [CharZero K] {q r : Kˣ}
    (hq : q ≠ 1) (hr : r ≠ 1) (hqr : q * r ≠ 1) :
    (mkChain3 q q⁻¹ (-1) r⁻¹ r).IsArithmetic := by
  have hm1 : (-1 : Kˣ) ≠ 1 := by
    intro h; have hv := congrArg Units.val h; norm_num at hv
  have hqi : q⁻¹ ≠ 1 := inv_ne_one.mpr hq
  have hri : r⁻¹ ≠ 1 := inv_ne_one.mpr hr
  have hqri : (q * r)⁻¹ ≠ 1 := inv_ne_one.mpr hqr
  refine isArithmetic_rank3_chambers (row9Chamber q r) row9Cartan row9Trans row9Roots
    (fun t i ↦ by
      rcases fin4_or t with rfl | rfl | rfl | rfl <;> rcases fin3_or i with rfl | rfl | rfl <;>
        simp only [row9Chamber, mkChain3_v0, mkChain3_v1, mkChain3_v2,
          mkCycle3_v0, mkCycle3_v1, mkCycle3_v2] <;> assumption)
    (fun t i j hij ↦ by
      rcases fin4_or t with rfl | rfl | rfl | rfl <;>
        rcases fin3_or i with rfl | rfl | rfl <;> rcases fin3_or j with rfl | rfl | rfl <;>
        dsimp [row9Cartan] <;>
        first
        | exact absurd rfl hij
        | exact adm_zero _ hij (by simp only [row9Chamber, mkChain3_e02, mkChain3_e20,
            mkCycle3_e01, mkCycle3_e10, mkCycle3_e12, mkCycle3_e21])
        | exact adm_neg_one _ hij
            (by simp only [row9Chamber, mkChain3_v0, mkChain3_v1, mkChain3_v2,
              mkCycle3_v0, mkCycle3_v1, mkCycle3_v2]; assumption)
            (by simp only [row9Chamber, mkChain3_e01, mkChain3_e10, mkChain3_e12, mkChain3_e21,
              mkCycle3_e01, mkCycle3_e10, mkCycle3_e12, mkCycle3_e21, mkCycle3_e02,
              mkCycle3_e20]; assumption)
            (by simp [row9Chamber, mkChain3_v0, mkChain3_v1, mkChain3_v2,
              mkChain3_e01, mkChain3_e10, mkChain3_e12, mkChain3_e21, mkCycle3_v0, mkCycle3_v1,
              mkCycle3_v2, mkCycle3_e01, mkCycle3_e10, mkCycle3_e12, mkCycle3_e21, mkCycle3_e02,
              mkCycle3_e20]))
    (fun t i ↦ by
      rcases fin4_or t with rfl | rfl | rfl | rfl <;> rcases fin3_or i with rfl | rfl | rfl <;>
        refine reflect_fin3_eq _ _ _ _ rfl ?_ ?_ ?_ ?_ ?_ ?_ <;>
        first
        | (simp only [row9Chamber, row9Cartan, row9Trans, mkChain3_v0, mkChain3_v1, mkChain3_v2,
            mkChain3_e01, mkChain3_e10, mkChain3_e12, mkChain3_e21, mkChain3_e02, mkChain3_e20,
            mkCycle3_v0, mkCycle3_v1, mkCycle3_v2, mkCycle3_e01, mkCycle3_e10, mkCycle3_e12,
            mkCycle3_e21, mkCycle3_e02, mkCycle3_e20, Fin.isValue, Fin.reduceEq, ↓reduceIte]
           done)
        | (simp only [row9Chamber, row9Cartan, row9Trans, mkChain3_v0, mkChain3_v1, mkChain3_v2,
            mkChain3_e01, mkChain3_e10, mkChain3_e12, mkChain3_e21, mkChain3_e02, mkChain3_e20,
            mkCycle3_v0, mkCycle3_v1, mkCycle3_v2, mkCycle3_e01, mkCycle3_e10, mkCycle3_e12,
            mkCycle3_e21, mkCycle3_e02, mkCycle3_e20, Fin.isValue, Fin.reduceEq, ↓reduceIte]
           apply Units.ext; push_cast; field_simp))
    (by decide) 2

end ParametricMultiChamber

/-! ### 4. Kernel-verified cyclotomic Table 2 rows (`SignedChamberSpec`) -/

section CyclotomicChambers

private lemma isArithmetic_of_spec_mkChain3 (C n : ℕ) (hC : 0 < C)
    {K : Type*} [Field K] [CharZero K] (spec : SignedChamberSpec)
    (hspec : spec.check 3 C n = true) {ζ : Kˣ} (hζ : IsPrimitiveRoot (ζ : K) n)
    {d₀ e₀₁ d₁ e₁₂ d₂ : Kˣ}
    (l₀ le₀₁ l₁ le₁₂ l₂ : Bool × ℕ)
    (hhead : spec.getDiag 0 0 = ⟨l₀.1, l₀.2⟩ ∧ spec.getDiag 0 1 = ⟨l₁.1, l₁.2⟩ ∧
      spec.getDiag 0 2 = ⟨l₂.1, l₂.2⟩ ∧ spec.getEdge 0 0 1 = ⟨le₀₁.1, le₀₁.2⟩ ∧
      spec.getEdge 0 1 2 = ⟨le₁₂.1, le₁₂.2⟩ ∧ spec.getEdge 0 0 2 = ⟨false, 0⟩)
    (hv0 : (if l₀.1 then (-1 : Kˣ) else 1) * ζ ^ l₀.2 = d₀)
    (hv1 : (if l₁.1 then (-1 : Kˣ) else 1) * ζ ^ l₁.2 = d₁)
    (hv2 : (if l₂.1 then (-1 : Kˣ) else 1) * ζ ^ l₂.2 = d₂)
    (he01 : (if le₀₁.1 then (-1 : Kˣ) else 1) * ζ ^ le₀₁.2 = e₀₁)
    (he12 : (if le₁₂.1 then (-1 : Kˣ) else 1) * ζ ^ le₁₂.2 = e₁₂) :
    (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).IsArithmetic := by
  have hEq : spec.toGDD 3 C ζ ⟨0, hC⟩ = mkChain3 d₀ e₀₁ d₁ e₁₂ d₂ := by
    refine gdd_fin3_ext ?_ ?_ ?_ ?_ ?_ ?_
    · rw [SignedChamberSpec.toGDD_vertexLabel]
      exact (congrArg (SignedLabel.eval ζ) hhead.1).trans
        (hv0.trans (mkChain3_v0 _ _ _ _ _).symm)
    · rw [SignedChamberSpec.toGDD_vertexLabel]
      exact (congrArg (SignedLabel.eval ζ) hhead.2.1).trans
        (hv1.trans (mkChain3_v1 _ _ _ _ _).symm)
    · rw [SignedChamberSpec.toGDD_vertexLabel]
      exact (congrArg (SignedLabel.eval ζ) hhead.2.2.1).trans
        (hv2.trans (mkChain3_v2 _ _ _ _ _).symm)
    · rw [SignedChamberSpec.toGDD_edgeLabel_of_lt _ _ _ _ _ (by decide)]
      exact (congrArg (SignedLabel.eval ζ) hhead.2.2.2.1).trans
        (he01.trans (mkChain3_e01 _ _ _ _ _).symm)
    · rw [SignedChamberSpec.toGDD_edgeLabel_of_lt _ _ _ _ _ (by decide)]
      exact (congrArg (SignedLabel.eval ζ) hhead.2.2.2.2.1).trans
        (he12.trans (mkChain3_e12 _ _ _ _ _).symm)
    · rw [SignedChamberSpec.toGDD_edgeLabel_of_lt _ _ _ _ _ (by decide)]
      exact (congrArg (SignedLabel.eval ζ) hhead.2.2.2.2.2).trans
        ((SignedLabel.eval_one ζ).trans (mkChain3_e02 _ _ _ _ _).symm)
  have harith := isArithmetic_of_signedChamberSpec 3 C n spec hspec hζ ⟨0, hC⟩
  rwa [hEq] at harith

private lemma units_pow_eq_one {n : ℕ} {K : Type*} [CommRing K] {ζ : Kˣ}
    (hζ : IsPrimitiveRoot (ζ : K) n) : ζ ^ n = 1 :=
  Units.ext (by simpa using hζ.pow_eq_one)

private lemma units_inv_sq_of_pow_three_eq_one {K : Type*} [CommRing K] {q : Kˣ}
    (h3 : q ^ 3 = 1) : q ^ 2 = q⁻¹ ∧ q⁻¹ ^ 2 = q := by
  have hq2 : q ^ 2 = q⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, h3])
  refine ⟨hq2, ?_⟩
  rw [← hq2]
  calc
    (q ^ 2) ^ 2 = q ^ 3 * q := by group
    _ = q := by rw [h3, one_mul]

private def mkEdge3 (e01 e12 e02 : SignedLabel) : List (List SignedLabel) :=
  [[⟨false, 0⟩, e01, e02], [e01, ⟨false, 0⟩, e12], [e02, e12, ⟨false, 0⟩]]

private def symmVecs (pos : List (List ℤ)) : List (List ℤ) :=
  pos ++ pos.map (List.map (-·))

private def r3Type4Spec : SignedChamberSpec where
  diagTbl := [[⟨true, 2⟩, ⟨true, 2⟩, ⟨false, 1⟩]]
  edgeTbl := [mkEdge3 ⟨true, 1⟩ ⟨true, 1⟩ ⟨false, 0⟩]
  cartanTbl := [[[2, -1, 0], [-1, 2, -1], [0, -2, 2]]]
  transTbl := [[0, 0, 0]]
  rootsTbl := [symmVecs
    [[0, 0, 1], [0, 1, 0], [0, 1, 1], [0, 1, 2], [1, 0, 0],
     [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 2, 2]]]

private def row13Roots : List (List (List ℤ)) :=
  [symmVecs
    [[0, 0, 1], [0, 1, 0], [0, 1, 1], [0, 2, 1], [1, 0, 0], [1, 1, 0], [1, 1, 1],
     [1, 2, 1], [1, 2, 2], [1, 3, 2], [2, 2, 1], [2, 3, 2], [2, 4, 3]],
   symmVecs
    [[0, 0, 1], [0, 1, 0], [0, 1, 1], [0, 2, 1], [1, 0, 0], [1, 1, 0], [1, 1, 1],
     [1, 2, 0], [1, 2, 1], [1, 3, 1], [2, 2, 1], [2, 3, 1], [2, 4, 1]]]

private def r3Row13_3Spec : SignedChamberSpec where
  diagTbl := [[⟨false, 1⟩, ⟨false, 1⟩, ⟨true, 0⟩], [⟨false, 1⟩, ⟨true, 2⟩, ⟨true, 0⟩]]
  edgeTbl := [mkEdge3 ⟨false, 2⟩ ⟨false, 1⟩ ⟨false, 0⟩, mkEdge3 ⟨false, 2⟩ ⟨false, 2⟩ ⟨false, 0⟩]
  cartanTbl := [[[2, -1, 0], [-1, 2, -2], [0, -1, 2]], [[2, -1, 0], [-2, 2, -2], [0, -1, 2]]]
  transTbl := [[0, 0, 1], [1, 1, 0]]
  rootsTbl := row13Roots

private def r3Row13_6Spec : SignedChamberSpec where
  diagTbl := [[⟨false, 1⟩, ⟨false, 1⟩, ⟨true, 0⟩], [⟨false, 1⟩, ⟨false, 2⟩, ⟨false, 3⟩]]
  edgeTbl := [mkEdge3 ⟨false, 5⟩ ⟨false, 4⟩ ⟨false, 0⟩, mkEdge3 ⟨false, 5⟩ ⟨false, 2⟩ ⟨false, 0⟩]
  cartanTbl := [[[2, -1, 0], [-1, 2, -2], [0, -1, 2]], [[2, -1, 0], [-2, 2, -2], [0, -1, 2]]]
  transTbl := [[0, 0, 1], [1, 1, 0]]
  rootsTbl := row13Roots

private def r3Row15Spec : SignedChamberSpec where
  diagTbl := [
    [⟨true, 0⟩, ⟨false, 1⟩, ⟨true, 0⟩],
    [⟨true, 0⟩, ⟨true, 2⟩, ⟨true, 0⟩],
    [⟨true, 0⟩, ⟨true, 0⟩, ⟨true, 0⟩],
    [⟨true, 0⟩, ⟨false, 1⟩, ⟨true, 0⟩],
    [⟨false, 1⟩, ⟨true, 0⟩, ⟨false, 1⟩],
  ]
  edgeTbl := [
    mkEdge3 ⟨false, 1⟩ ⟨false, 2⟩ ⟨false, 0⟩,
    mkEdge3 ⟨false, 2⟩ ⟨false, 2⟩ ⟨false, 0⟩,
    mkEdge3 ⟨false, 1⟩ ⟨false, 1⟩ ⟨false, 0⟩,
    mkEdge3 ⟨false, 2⟩ ⟨false, 1⟩ ⟨false, 0⟩,
    mkEdge3 ⟨false, 2⟩ ⟨false, 2⟩ ⟨false, 2⟩,
  ]
  cartanTbl := [
    [[2, -1, 0], [-2, 2, -1], [0, -1, 2]],
    [[2, -1, 0], [-2, 2, -2], [0, -1, 2]],
    [[2, -1, 0], [-1, 2, -1], [0, -1, 2]],
    [[2, -1, 0], [-1, 2, -2], [0, -1, 2]],
    [[2, -1, -1], [-1, 2, -1], [-1, -1, 2]],
  ]
  transTbl := [[1, 0, 2], [0, 1, 3], [3, 4, 0], [2, 3, 1], [4, 2, 4]]
  rootsTbl := [
    symmVecs [[0,0,1], [0,1,0], [0,1,1], [1,0,0], [1,1,0],
              [1,1,1], [1,2,0], [1,2,1], [2,2,1], [2,3,1]],
    symmVecs [[0,0,1], [0,1,0], [0,1,1], [0,2,1], [1,0,0],
              [1,1,0], [1,1,1], [1,2,0], [1,2,1], [1,3,1]],
    symmVecs [[0,0,1], [0,1,0], [0,1,1], [1,0,0], [1,1,0],
              [1,1,1], [1,2,1], [1,2,2], [2,2,1], [2,3,2]],
    symmVecs [[0,0,1], [0,1,0], [0,1,1], [0,2,1], [1,0,0],
              [1,1,0], [1,1,1], [1,2,1], [1,2,2], [1,3,2]],
    symmVecs [[0,0,1], [0,1,0], [0,1,1], [1,0,0], [1,0,1],
              [1,1,0], [1,1,1], [1,1,2], [2,1,1], [2,1,2]],
  ]

private def r3Row16Spec : SignedChamberSpec where
  diagTbl := [
    [⟨true, 0⟩, ⟨false, 1⟩, ⟨true, 1⟩], [⟨true, 0⟩, ⟨true, 0⟩, ⟨true, 1⟩],
    [⟨true, 0⟩, ⟨false, 1⟩, ⟨true, 0⟩], [⟨false, 1⟩, ⟨true, 0⟩, ⟨true, 0⟩],
    [⟨true, 0⟩, ⟨true, 0⟩, ⟨true, 1⟩], [⟨true, 1⟩, ⟨false, 1⟩, ⟨true, 0⟩],
    [⟨false, 1⟩, ⟨true, 0⟩, ⟨true, 1⟩], [⟨false, 1⟩, ⟨true, 1⟩, ⟨true, 0⟩],
    [⟨true, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩], [⟨false, 1⟩, ⟨true, 1⟩, ⟨true, 1⟩],
  ]
  edgeTbl := [
    mkEdge3 ⟨false, 2⟩ ⟨true, 2⟩ ⟨false, 0⟩, mkEdge3 ⟨false, 1⟩ ⟨true, 2⟩ ⟨false, 0⟩,
    mkEdge3 ⟨false, 2⟩ ⟨true, 0⟩ ⟨true, 1⟩,  mkEdge3 ⟨false, 2⟩ ⟨true, 1⟩ ⟨true, 0⟩,
    mkEdge3 ⟨false, 1⟩ ⟨false, 0⟩ ⟨true, 2⟩, mkEdge3 ⟨false, 0⟩ ⟨true, 0⟩ ⟨true, 2⟩,
    mkEdge3 ⟨false, 2⟩ ⟨false, 0⟩ ⟨true, 2⟩, mkEdge3 ⟨false, 0⟩ ⟨true, 2⟩ ⟨true, 0⟩,
    mkEdge3 ⟨false, 0⟩ ⟨true, 2⟩ ⟨true, 2⟩,  mkEdge3 ⟨false, 0⟩ ⟨true, 2⟩ ⟨true, 2⟩,
  ]
  cartanTbl := [
    [[2, -1, 0], [-1, 2, -2], [0, -1, 2]],
    [[2, -1, 0], [-1, 2, -1], [0, -1, 2]],
    [[2, -1, -1], [-1, 2, -2], [-1, -1, 2]],
    [[2, -1, -2], [-1, 2, -1], [-1, -1, 2]],
    [[2, -1, -1], [-1, 2, 0], [-1, 0, 2]],
    [[2, 0, -1], [0, 2, -2], [-1, -1, 2]],
    [[2, -1, -2], [-1, 2, 0], [-1, 0, 2]],
    [[2, 0, -2], [0, 2, -1], [-1, -1, 2]],
    [[2, 0, -1], [0, 2, -2], [-1, -1, 2]],
    [[2, 0, -2], [0, 2, -1], [-1, -1, 2]],
  ]
  transTbl := [
    [1, 2, 0], [0, 3, 1], [4, 0, 5], [6, 1, 7], [2, 6, 4],
    [5, 8, 2], [3, 4, 6], [9, 7, 3], [8, 5, 8], [7, 9, 9],
  ]
  rootsTbl := [
    symmVecs [[0,0,1], [0,1,0], [0,1,1], [0,2,1], [1,0,0],
              [1,1,0], [1,1,1], [1,2,1], [1,3,1], [1,3,2]],
    symmVecs [[0,0,1], [0,1,0], [0,1,1], [1,0,0], [1,1,0],
              [1,1,1], [1,2,1], [2,2,1], [2,3,1], [2,3,2]],
    symmVecs [[0,0,1], [0,1,0], [0,1,1], [0,2,1], [1,0,0],
              [1,0,1], [1,1,0], [1,1,1], [1,2,1], [1,2,2]],
    symmVecs [[0,0,1], [0,1,0], [0,1,1], [1,0,0], [1,0,1],
              [1,1,0], [1,1,1], [2,0,1], [2,1,1], [2,1,2]],
    symmVecs [[0,0,1], [0,1,0], [1,0,0], [1,0,1], [1,1,0],
              [1,1,1], [2,1,1], [2,2,1], [3,2,1], [3,2,2]],
    symmVecs [[0,0,1], [0,1,0], [0,1,1], [0,2,1], [1,0,0],
              [1,0,1], [1,1,1], [1,1,2], [1,2,1], [1,2,2]],
    symmVecs [[0,0,1], [0,1,0], [1,0,0], [1,0,1], [1,1,0],
              [1,1,1], [2,0,1], [2,1,1], [3,1,1], [3,1,2]],
    symmVecs [[0,0,1], [0,1,0], [0,1,1], [1,0,0], [1,0,1],
              [1,1,1], [1,1,2], [2,0,1], [2,1,1], [2,1,2]],
    symmVecs [[0,0,1], [0,1,0], [0,1,1], [0,2,1], [1,0,0],
              [1,0,1], [1,1,1], [1,2,1], [1,2,2], [1,3,2]],
    symmVecs [[0,0,1], [0,1,0], [0,1,1], [1,0,0], [1,0,1],
              [1,1,1], [2,0,1], [2,1,1], [2,1,2], [3,1,2]],
  ]

private def r3Row17Spec : SignedChamberSpec where
  diagTbl := [
    [⟨true, 0⟩, ⟨false, 1⟩, ⟨true, 0⟩], [⟨true, 0⟩, ⟨true, 0⟩, ⟨true, 0⟩],
    [⟨true, 0⟩, ⟨false, 1⟩, ⟨true, 1⟩], [⟨false, 1⟩, ⟨true, 0⟩, ⟨true, 0⟩],
    [⟨true, 0⟩, ⟨true, 0⟩, ⟨true, 0⟩], [⟨false, 1⟩, ⟨true, 0⟩, ⟨true, 0⟩],
    [⟨false, 2⟩, ⟨true, 0⟩, ⟨true, 0⟩], [⟨true, 1⟩, ⟨true, 0⟩, ⟨true, 0⟩],
    [⟨false, 2⟩, ⟨true, 0⟩, ⟨true, 0⟩],
  ]
  edgeTbl := [
    mkEdge3 ⟨false, 2⟩ ⟨true, 0⟩ ⟨false, 0⟩, mkEdge3 ⟨false, 1⟩ ⟨true, 0⟩ ⟨false, 0⟩,
    mkEdge3 ⟨false, 2⟩ ⟨true, 2⟩ ⟨true, 2⟩,  mkEdge3 ⟨false, 2⟩ ⟨true, 0⟩ ⟨true, 1⟩,
    mkEdge3 ⟨false, 1⟩ ⟨false, 0⟩ ⟨true, 1⟩, mkEdge3 ⟨false, 2⟩ ⟨false, 0⟩ ⟨true, 1⟩,
    mkEdge3 ⟨false, 0⟩ ⟨true, 0⟩ ⟨true, 2⟩,  mkEdge3 ⟨false, 1⟩ ⟨false, 0⟩ ⟨true, 2⟩,
    mkEdge3 ⟨false, 2⟩ ⟨false, 0⟩ ⟨true, 2⟩,
  ]
  cartanTbl := [
    [[2, -1, 0], [-1, 2, -2], [0, -1, 2]],
    [[2, -1, 0], [-1, 2, -1], [0, -1, 2]],
    [[2, -1, -1], [-1, 2, -2], [-1, -1, 2]],
    [[2, -1, -2], [-1, 2, -1], [-1, -1, 2]],
    [[2, -1, -1], [-1, 2, 0], [-1, 0, 2]],
    [[2, -1, -2], [-1, 2, 0], [-1, 0, 2]],
    [[2, 0, -2], [0, 2, -1], [-1, -1, 2]],
    [[2, -2, -1], [-1, 2, 0], [-1, 0, 2]],
    [[2, -2, -2], [-1, 2, 0], [-1, 0, 2]],
  ]
  transTbl := [
    [1, 2, 0], [0, 3, 1], [4, 0, 2], [5, 1, 6], [2, 5, 7],
    [3, 4, 8], [6, 6, 3], [7, 8, 4], [8, 7, 5],
  ]
  rootsTbl := [
    symmVecs [[0,0,1], [0,1,0], [0,1,1], [0,2,1], [1,0,0], [1,1,0],
              [1,1,1], [1,2,1], [1,3,1], [1,3,2], [1,4,2]],
    symmVecs [[0,0,1], [0,1,0], [0,1,1], [1,0,0], [1,1,0], [1,1,1],
              [1,2,1], [2,2,1], [2,3,1], [2,3,2], [3,4,2]],
    symmVecs [[0,0,1], [0,1,0], [0,1,1], [0,2,1], [1,0,0], [1,0,1],
              [1,1,0], [1,1,1], [1,1,2], [1,2,1], [1,2,2]],
    symmVecs [[0,0,1], [0,1,0], [0,1,1], [1,0,0], [1,0,1], [1,1,0],
              [1,1,1], [2,0,1], [2,1,1], [2,1,2], [3,1,2]],
    symmVecs [[0,0,1], [0,1,0], [1,0,0], [1,0,1], [1,1,0], [1,1,1],
              [2,1,1], [2,1,2], [2,2,1], [3,2,1], [3,2,2]],
    symmVecs [[0,0,1], [0,1,0], [1,0,0], [1,0,1], [1,1,0], [1,1,1],
              [2,0,1], [2,1,1], [2,1,2], [3,1,1], [3,1,2]],
    symmVecs [[0,0,1], [0,1,0], [0,1,1], [1,0,0], [1,0,1], [1,1,1],
              [1,1,2], [2,0,1], [2,1,1], [2,1,2], [3,1,2]],
    symmVecs [[0,0,1], [0,1,0], [1,0,0], [1,0,1], [1,1,0], [1,1,1],
              [2,1,0], [2,1,1], [2,2,1], [3,2,1], [3,2,2]],
    symmVecs [[0,0,1], [0,1,0], [1,0,0], [1,0,1], [1,1,0], [1,1,1],
              [2,0,1], [2,1,0], [2,1,1], [3,1,1], [3,1,2]],
  ]

private def r3Row18Spec : SignedChamberSpec where
  diagTbl := [[⟨false, 6⟩, ⟨false, 5⟩, ⟨false, 1⟩], [⟨false, 6⟩, ⟨false, 1⟩, ⟨false, 1⟩]]
  edgeTbl := [mkEdge3 ⟨false, 4⟩ ⟨false, 8⟩ ⟨false, 0⟩, mkEdge3 ⟨false, 8⟩ ⟨false, 8⟩ ⟨false, 0⟩]
  cartanTbl := [[[2, -2, 0], [-1, 2, -2], [0, -1, 2]], [[2, -2, 0], [-1, 2, -1], [0, -1, 2]]]
  transTbl := [[1, 0, 0], [0, 1, 1]]
  rootsTbl := [
    symmVecs [[0,0,1], [0,1,0], [0,1,1], [0,2,1], [1,0,0], [1,1,0], [1,1,1],
              [1,2,1], [2,1,0], [2,1,1], [2,2,1], [2,3,1], [2,3,2]],
    symmVecs [[0,0,1], [0,1,0], [0,1,1], [1,0,0], [1,1,0], [1,1,1], [2,1,0],
              [2,1,1], [2,2,1], [3,2,1], [4,2,1], [4,3,1], [4,3,2]],
  ]

/-- Classical Type 4 (`q ∈ R_3`, rank 3, $18$ real roots):
`mkChain3 (-q⁻¹) (-q) (-q⁻¹) (-q) q` is arithmetic over any field `K` of characteristic zero. -/
theorem isArithmetic_tableA2Type4 {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) 3) :
    (mkChain3 (-q⁻¹) (-q) (-q⁻¹) (-q) q).IsArithmetic := by
  obtain ⟨hq2, _⟩ := units_inv_sq_of_pow_three_eq_one (units_pow_eq_one hq)
  refine isArithmetic_of_spec_mkChain3 1 3 (by decide) r3Type4Spec (by decide) hq
    (true, 2) (true, 1) (true, 2) (true, 1) (false, 1) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    ?_ ?_ ?_ ?_ ?_ <;> simp [hq2]

/-- Row 13 of Heckenberger's Table 2 at order `3` (`q ∈ R_3`, $2$ chambers, $26$ real roots):
`mkChain3 q q⁻¹ q (q⁻¹ ^ 2) (-1)` is arithmetic over any field `K` of characteristic zero. -/
theorem isArithmetic_tableA2Row13_three {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) 3) :
    (mkChain3 q q⁻¹ q (q⁻¹ ^ 2) (-1)).IsArithmetic := by
  obtain ⟨hq2, hqi2⟩ := units_inv_sq_of_pow_three_eq_one (units_pow_eq_one hq)
  refine isArithmetic_of_spec_mkChain3 2 3 (by decide) r3Row13_3Spec (by decide) hq
    (false, 1) (false, 2) (false, 1) (false, 1) (true, 0) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    ?_ ?_ ?_ ?_ ?_ <;> simp [hq2, hqi2]

/-- Row 13 of Heckenberger's Table 2 at order `6` (`q ∈ R_6`, $2$ chambers, $26$ real roots):
`mkChain3 q q⁻¹ q (q⁻¹ ^ 2) (-1)` is arithmetic over any field `K` of characteristic zero. -/
theorem isArithmetic_tableA2Row13_six {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) 6) :
    (mkChain3 q q⁻¹ q (q⁻¹ ^ 2) (-1)).IsArithmetic := by
  have h6 : q ^ 6 = 1 := units_pow_eq_one hq
  have hq5 : q ^ 5 = q⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, h6])
  have hq4 : q ^ 4 = q⁻¹ ^ 2 := by
    rw [inv_pow]; exact eq_inv_of_mul_eq_one_left (by rw [← pow_add]; exact h6)
  refine isArithmetic_of_spec_mkChain3 2 6 (by decide) r3Row13_6Spec (by decide) hq
    (false, 1) (false, 5) (false, 1) (false, 4) (true, 0) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    ?_ ?_ ?_ ?_ ?_ <;> simp [hq5, hq4]

/-- Row 13 of Heckenberger's Table 2 (`q ∈ R_3 ∪ R_6`, $2$ chambers, $26$ real roots):
`mkChain3 q q⁻¹ q (q⁻¹ ^ 2) (-1)` is arithmetic over any field `K` of characteristic zero. -/
theorem isArithmetic_tableA2Row13 {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) 3 ∨ IsPrimitiveRoot (q : K) 6) :
    (mkChain3 q q⁻¹ q (q⁻¹ ^ 2) (-1)).IsArithmetic :=
  hq.elim isArithmetic_tableA2Row13_three isArithmetic_tableA2Row13_six

/-- Row 15 of Heckenberger's Table 2 (`q ∈ R_3`, $5$ chambers, $20$ real roots):
`mkChain3 (-1) (q⁻¹ ^ 2) q q⁻¹ (-1)` is arithmetic over any field `K` of characteristic zero. -/
theorem isArithmetic_tableA2Row15 {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) 3) :
    (mkChain3 (-1) (q⁻¹ ^ 2) q q⁻¹ (-1)).IsArithmetic := by
  obtain ⟨hq2, hqi2⟩ := units_inv_sq_of_pow_three_eq_one (units_pow_eq_one hq)
  refine isArithmetic_of_spec_mkChain3 5 3 (by decide) r3Row15Spec (by decide) hq
    (true, 0) (false, 1) (false, 1) (false, 2) (true, 0) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    ?_ ?_ ?_ ?_ ?_ <;> simp [hq2, hqi2]

/-- Row 16 of Heckenberger's Table 2 (`q ∈ R_3`, $10$ chambers, $20$ real roots):
`mkChain3 (-1) q⁻¹ q (-q)⁻¹ (-q)` is arithmetic over any field `K` of characteristic zero. -/
theorem isArithmetic_tableA2Row16 {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) 3) :
    (mkChain3 (-1) q⁻¹ q (-q)⁻¹ (-q)).IsArithmetic := by
  obtain ⟨hq2, _⟩ := units_inv_sq_of_pow_three_eq_one (units_pow_eq_one hq)
  refine isArithmetic_of_spec_mkChain3 10 3 (by decide) r3Row16Spec (by decide) hq
    (true, 0) (false, 2) (false, 1) (true, 2) (true, 1) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    ?_ ?_ ?_ ?_ ?_ <;> simp [hq2, inv_neg]

/-- Row 17 of Heckenberger's Table 2 (`q ∈ R_3`, $9$ chambers, $22$ real roots):
`mkChain3 (-1) q⁻¹ q (-1) (-1)` is arithmetic over any field `K` of characteristic zero. -/
theorem isArithmetic_tableA2Row17 {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) 3) :
    (mkChain3 (-1) q⁻¹ q (-1) (-1)).IsArithmetic := by
  obtain ⟨hq2, _⟩ := units_inv_sq_of_pow_three_eq_one (units_pow_eq_one hq)
  refine isArithmetic_of_spec_mkChain3 9 3 (by decide) r3Row17Spec (by decide) hq
    (true, 0) (false, 2) (false, 1) (true, 0) (true, 0) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    ?_ ?_ ?_ ?_ ?_ <;> simp [hq2]

/-- Row 18 of Heckenberger's Table 2 (`ζ ∈ R_9`, $2$ chambers, $26$ real roots):
`mkChain3 (ζ⁻¹ ^ 3) (ζ ^ 4) (ζ⁻¹ ^ 4) (ζ ^ 8) (ζ⁻¹ ^ 8)` is arithmetic over any field `K` of
characteristic zero. -/
theorem isArithmetic_tableA2Row18 {K : Type*} [Field K] [CharZero K] {ζ : Kˣ}
    (hζ : IsPrimitiveRoot (ζ : K) 9) :
    (mkChain3 (ζ⁻¹ ^ 3) (ζ ^ 4) (ζ⁻¹ ^ 4) (ζ ^ 8) (ζ⁻¹ ^ 8)).IsArithmetic := by
  have h9 : ζ ^ 9 = 1 := units_pow_eq_one hζ
  have hz6 : ζ ^ 6 = ζ⁻¹ ^ 3 := by
    rw [inv_pow]; exact eq_inv_of_mul_eq_one_left (by rw [← pow_add]; exact h9)
  have hz5 : ζ ^ 5 = ζ⁻¹ ^ 4 := by
    rw [inv_pow]; exact eq_inv_of_mul_eq_one_left (by rw [← pow_add]; exact h9)
  have hz1 : ζ⁻¹ ^ 8 = ζ := by
    rw [inv_pow]; exact (eq_inv_of_mul_eq_one_left (by rw [← pow_succ']; exact h9)).symm
  refine isArithmetic_of_spec_mkChain3 2 9 (by decide) r3Row18Spec (by decide) hζ
    (false, 6) (false, 4) (false, 5) (false, 8) (false, 1) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    ?_ ?_ ?_ ?_ ?_ <;> simp [hz6, hz5, hz1]

example :
    let u2 : ℚˣ := Units.mk0 2 (by decide)
    (mkChain3 (-1) u2⁻¹ u2 (u2⁻¹ ^ 3) (u2 ^ 3)).IsArithmetic := by
  intro u2
  exact isArithmetic_tableA2Row7 (by norm_num [u2]) (by norm_num [u2])

end CyclotomicChambers

end PaperLib.NicholsAlgebra
