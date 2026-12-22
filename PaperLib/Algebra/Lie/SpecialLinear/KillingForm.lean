/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Killing

import PaperLib.Algebra.Lie.DynkinIndex
import TauCeti.Algebra.Lie.Killing.Basic

/-!
# Nondegeneracy and the Killing Property of the Special Linear Lie Algebra

This module builds on the exact Killing-to-trace comparison and trace-form nondegeneracy in
`PaperLib.Algebra.Lie.DynkinIndex` to establish nondegeneracy of the Killing form and the
`LieAlgebra.IsKilling` property for `LieAlgebra.SpecialLinear.sl n R`, along with explicit
generator pairings and characteristic-zero / small-rank specializations.

## Main results

* `LieAlgebra.SpecialLinear.killingForm_sl_right_single`,
  `LieAlgebra.SpecialLinear.killingForm_sl_right_singleSubSingle`: pairing `x : sl n R` against a
  root matrix unit `single i j hij 1` or diagonal difference `singleSubSingle i j 1`.
* `LieAlgebra.SpecialLinear.killingForm_sl_nondegenerate_of_isUnit`,
  `LieAlgebra.SpecialLinear.ker_killingForm_sl_eq_bot_of_isUnit`,
  `LieAlgebra.SpecialLinear.isKilling_sl_of_isUnit`: over any commutative ring `R` in which `2`
  and `Fintype.card n` are units, `killingForm R (sl n R)` is nondegenerate with trivial kernel,
  and `LieAlgebra.IsKilling R (sl n R)` holds.
* `LieAlgebra.SpecialLinear.killingForm_sl_nondegenerate_of_ne_zero`,
  `LieAlgebra.SpecialLinear.ker_killingForm_sl_eq_bot_of_ne_zero`,
  `LieAlgebra.SpecialLinear.isKilling_sl_of_ne_zero`: field specializations under `(2 : K) ≠ 0`
  and `(Fintype.card n : K) ≠ 0`.
* `LieAlgebra.SpecialLinear.ker_killingForm_sl_eq_bot`,
  `LieAlgebra.SpecialLinear.isKilling_sl`,
  `LieAlgebra.SpecialLinear.killingForm_sl_nondegenerate`: characteristic-zero specializations when
  `2 ≤ Fintype.card n`.
* Concrete positive and negative witnesses (`killingForm_sl_finTwo_diag_witness`,
  `ker_killingForm_sl_finTwo_eq_bot`, `isKilling_sl_finTwo`,
  `not_isKilling_sl_finTwo_zmod2`).

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §5.1.
* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Birkhäuser, 2002, Chapter I.
* Oksana Bezushchak, Iryna Kashuba, *Derivations of Lie Algebras of Vector Fields in Infinitely
  Many Variables*, arXiv:2507.04541 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace LieAlgebra.SpecialLinear

section CommRing

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Pairing `x : sl n R` against an off-diagonal root matrix unit `single i j hij 1` under the
Killing form extracts `(2 * Fintype.card n : R) * x.1 j i`. -/
theorem killingForm_sl_right_single (x : sl n R) {i j : n} (hij : i ≠ j) :
    killingForm R (sl n R) x (single i j hij 1) = (2 * Fintype.card n : R) * x.val j i := by
  rw [killingForm_eq_smul_traceBilinForm]
  simp only [LinearMap.smul_apply, smul_eq_mul, traceBilinForm_apply, val_single,
    Matrix.trace_mul_single, MulOpposite.op_one, one_smul]

/-- Pairing `x : sl n R` against a diagonal difference `singleSubSingle i j 1` under the Killing
form extracts `(2 * Fintype.card n : R) * (x.1 i i - x.1 j j)`. -/
theorem killingForm_sl_right_singleSubSingle (x : sl n R) (i j : n) :
    killingForm R (sl n R) x (singleSubSingle i j 1) =
      (2 * Fintype.card n : R) * (x.val i i - x.val j j) := by
  rw [killingForm_eq_smul_traceBilinForm]
  simp only [LinearMap.smul_apply, smul_eq_mul, traceBilinForm_apply, val_singleSubSingle,
    Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_mul_single, MulOpposite.op_one, one_smul]

/-- **Nondegeneracy of the Killing form of `sl n R` over commutative rings**: whenever `2` and
`Fintype.card n` are units in `R`, `killingForm R (sl n R)` is nondegenerate. -/
theorem killingForm_sl_nondegenerate_of_isUnit
    (h2 : IsUnit (2 : R)) (hnR : IsUnit (Fintype.card n : R)) :
    (killingForm R (sl n R)).Nondegenerate := by
  rw [killingForm_eq_smul_traceBilinForm]
  obtain ⟨u, hu⟩ := h2.mul hnR
  have hnd := traceBilinForm_nondegenerate n R hnR
  refine ⟨fun x hx ↦ hnd.1 x fun y ↦ ?_, fun y hy ↦ hnd.2 y fun x ↦ ?_⟩
  · have hxy := hx y
    simp only [LinearMap.smul_apply, smul_eq_mul, ← hu] at hxy
    have hmul := congrArg (fun r : R ↦ (↑(u⁻¹) : R) * r) hxy
    simpa [← mul_assoc] using hmul
  · have hxy := hy x
    simp only [LinearMap.smul_apply, smul_eq_mul, ← hu] at hxy
    have hmul := congrArg (fun r : R ↦ (↑(u⁻¹) : R) * r) hxy
    simpa [← mul_assoc] using hmul

/-- Whenever `2` and `Fintype.card n` are units in `R`, the Killing form of `sl n R` has trivial
kernel. -/
theorem ker_killingForm_sl_eq_bot_of_isUnit
    (h2 : IsUnit (2 : R)) (hnR : IsUnit (Fintype.card n : R)) :
    LinearMap.ker (killingForm R (sl n R)) = ⊥ :=
  (killingForm_sl_nondegenerate_of_isUnit h2 hnR).ker_eq_bot

/-- Whenever `2` and `Fintype.card n` are units in `R`, `sl n R` is a Killing Lie algebra. -/
theorem isKilling_sl_of_isUnit
    (h2 : IsUnit (2 : R)) (hnR : IsUnit (Fintype.card n : R)) :
    LieAlgebra.IsKilling R (sl n R) :=
  (TauCeti.isKilling_iff_killingForm_nondegenerate R (sl n R)).mpr
    (killingForm_sl_nondegenerate_of_isUnit h2 hnR)

/-- Concrete non-vanishing pairing on `sl (Fin 2) R`:
`killingForm R (sl (Fin 2) R) (singleSubSingle 0 1 1) (singleSubSingle 0 1 1) = 8`. -/
theorem killingForm_sl_finTwo_diag_witness :
    killingForm R (sl (Fin 2) R)
      (singleSubSingle (0 : Fin 2) 1 1) (singleSubSingle (0 : Fin 2) 1 1) = 8 := by
  rw [killingForm_sl_right_singleSubSingle]
  simp [val_singleSubSingle]
  norm_num

end CommRing

section Field

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- Over any field `K` where `2 ≠ 0` and `(Fintype.card n : K) ≠ 0`, the Killing form of
`sl n K` is nondegenerate. -/
theorem killingForm_sl_nondegenerate_of_ne_zero
    (h2 : (2 : K) ≠ 0) (hnK : (Fintype.card n : K) ≠ 0) :
    (killingForm K (sl n K)).Nondegenerate :=
  killingForm_sl_nondegenerate_of_isUnit h2.isUnit hnK.isUnit

/-- Over any field `K` where `2 ≠ 0` and `(Fintype.card n : K) ≠ 0`, the Killing form of
`sl n K` has trivial kernel. -/
theorem ker_killingForm_sl_eq_bot_of_ne_zero
    (h2 : (2 : K) ≠ 0) (hnK : (Fintype.card n : K) ≠ 0) :
    LinearMap.ker (killingForm K (sl n K)) = ⊥ :=
  ker_killingForm_sl_eq_bot_of_isUnit h2.isUnit hnK.isUnit

/-- Over any field `K` where `2 ≠ 0` and `(Fintype.card n : K) ≠ 0`, `sl n K` is a Killing Lie
algebra. -/
theorem isKilling_sl_of_ne_zero (h2 : (2 : K) ≠ 0) (hnK : (Fintype.card n : K) ≠ 0) :
    LieAlgebra.IsKilling K (sl n K) :=
  isKilling_sl_of_isUnit h2.isUnit hnK.isUnit

end Field

section CharZero

variable {K : Type*} [Field K] [CharZero K] {n : Type*} [Fintype n] [DecidableEq n]

/-- **Nondegeneracy of the Killing form of `sl n K` in characteristic zero**: for any field `K` of
characteristic zero and `2 ≤ Fintype.card n`, the kernel of `killingForm K (sl n K)` is trivial. -/
theorem ker_killingForm_sl_eq_bot (hn : 2 ≤ Fintype.card n) :
    LinearMap.ker (killingForm K (sl n K)) = ⊥ :=
  ker_killingForm_sl_eq_bot_of_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))

/-- **`sl n K` is a Killing Lie algebra in characteristic zero**: for any field `K` of
characteristic zero and `2 ≤ Fintype.card n`, `LieAlgebra.IsKilling K (sl n K)` holds. -/
theorem isKilling_sl (hn : 2 ≤ Fintype.card n) :
    LieAlgebra.IsKilling K (sl n K) :=
  isKilling_sl_of_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))

/-- The Killing form of `sl n K` is nondegenerate over any field `K` of characteristic zero when
`2 ≤ Fintype.card n`. -/
theorem killingForm_sl_nondegenerate (hn : 2 ≤ Fintype.card n) :
    (killingForm K (sl n K)).Nondegenerate :=
  killingForm_sl_nondegenerate_of_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))

/-- Non-degenerate example for `n = Fin 2`: `LinearMap.ker (killingForm K (sl (Fin 2) K)) = ⊥`. -/
theorem ker_killingForm_sl_finTwo_eq_bot :
    LinearMap.ker (killingForm K (sl (Fin 2) K)) = ⊥ :=
  ker_killingForm_sl_eq_bot (by simp)

/-- Non-degenerate example for `n = Fin 2`: `LieAlgebra.IsKilling K (sl (Fin 2) K)` holds over
every field `K` of characteristic zero. -/
theorem isKilling_sl_finTwo :
    LieAlgebra.IsKilling K (sl (Fin 2) K) :=
  isKilling_sl (by simp)

end CharZero

section NegativeWitness

/-- **Negative boundary witness in characteristic two**: over `ZMod 2`, the Killing form of
`sl (Fin 2) (ZMod 2)` vanishes identically while `E₀₁ ≠ 0`, so `sl (Fin 2) (ZMod 2)` is not a
Killing Lie algebra. -/
theorem not_isKilling_sl_finTwo_zmod2 :
    ¬ LieAlgebra.IsKilling (ZMod 2) (sl (Fin 2) (ZMod 2)) := by
  intro hkill
  have hzero : killingForm (ZMod 2) (sl (Fin 2) (ZMod 2)) = 0 := by
    rw [killingForm_eq_smul_traceBilinForm, Fintype.card_fin]
    have hcoeff : (2 * ((2 : ℕ) : ZMod 2)) = 0 := by decide
    rw [hcoeff, zero_smul]
  let e01 : sl (Fin 2) (ZMod 2) := single (0 : Fin 2) 1 zero_ne_one 1
  have he01_ne : e01 ≠ 0 := by
    intro h0
    have hv := congrArg (fun X : sl (Fin 2) (ZMod 2) ↦ (X : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1) h0
    simp [e01, val_single] at hv
  exact he01_ne ((LieAlgebra.IsKilling.killingForm_nondegenerate (ZMod 2) _).1 e01
    (fun y ↦ by rw [hzero]; rfl))

end NegativeWitness

end LieAlgebra.SpecialLinear
