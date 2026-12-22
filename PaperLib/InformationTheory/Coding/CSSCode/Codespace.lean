/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.CSSCode.Basic
public import PaperLib.LinearAlgebra.QuantumInformation.Defs

import PaperLib.InformationTheory.Coding.CSS
import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Tactic.FinCases
import TauCeti.InformationTheory.Coding.Binary.Basic
import TauCeti.InformationTheory.Coding.EuclideanDual

/-!
# CSS Stabilizer Codespace on `QubitSpace n` and Steane `[[7, 1, 3]]` Witnesses

This module connects binary CSS check matrices (`QuantumCoding.CSSCode`) to multi-qubit Pauli
product operators and stabilizer eigenspaces on `QubitSpace n`, and constructs the concrete Steane
`[[7, 1, 3]]` CSS code together with non-commuting separation witnesses:

1. **Multi-qubit Pauli product operators (`QuantumInformation.pauliXProd`,
   `QuantumInformation.pauliZProd`)**: factored onto `Coding.stdQuditPauli` via
   `Coding.quditZModTwoEquiv`; involutive, Hermitian, pairwise commuting within each
   family, with exact commutation phase and equivalence
   `Commute (pauliXProd v) (pauliZProd w) ↔ v ⬝ᵥ w = 0`.
2. **Stabilizer codespace (`QuantumCoding.CSSCode.cssCodespace`)**: backed by
   `Coding.cssStabilizerSubspace` via `Coding.quditZModTwoEquiv`; common `+1`-eigenspace of all
   `X`- and `Z`-check operators, pairwise commutativity of all `X`- and `Z`-stabilizer operators
   under `C.Commutes`, stabilization by every element of `xStabilizerCode` / `zStabilizerCode`,
   and nontriviality (`C.cssCodespace ≠ ⊥`) via `Coding.cssStabilizerSubspace_ne_bot`.
3. **Steane `[[7, 1, 3]]` and negative witnesses**: `steaneParityCheckMatrix`, `steaneCode`,
   proofs of `steaneCode.Commutes`, `steaneCode.logicalDim = 1`, `steaneCode.zDistENat = 3`,
   `steaneCode.xDistENat = 3`, `steaneCode.cssCodespace ≠ ⊥`, weight-`4` checks, nonempty qubit
   incidences, and `exists_not_commutes`.

## Main declarations

* `QuantumInformation.pauliXProd`, `QuantumInformation.pauliXProd_def`,
  `QuantumInformation.pauliXProd_apply`, `QuantumInformation.pauliZProd`,
  `QuantumInformation.pauliZProd_def`, `QuantumInformation.pauliZProd_apply`,
  `QuantumInformation.pauliXProd_zero`, `QuantumInformation.pauliZProd_zero`,
  `QuantumInformation.pauliXProd_single`, `QuantumInformation.pauliZProd_single`,
  `QuantumInformation.pauliXProd_add`, `QuantumInformation.pauliZProd_add`,
  `QuantumInformation.pauliXProd_comp_self`, `QuantumInformation.pauliZProd_comp_self`,
  `QuantumInformation.pauliXProd_comm`, `QuantumInformation.pauliZProd_comm`,
  `QuantumInformation.isSymmetric_pauliXProd`, `QuantumInformation.isSymmetric_pauliZProd`,
  `QuantumInformation.pauliXProd_comp_pauliZProd`,
  `QuantumInformation.commute_pauliXProd_pauliZProd_iff`,
  `QuantumInformation.commutatorOp_pauliXProd_pauliZProd_eq_zero_iff`.
* `QuantumCoding.CSSCode.cssCodespace`, `QuantumCoding.CSSCode.mem_cssCodespace_iff`,
  `QuantumCoding.CSSCode.Commutes.commute_pauliXProd_pauliZProd`,
  `QuantumCoding.CSSCode.Commutes.commute_pauliXProd_pauliZProd_mem`,
  `QuantumCoding.CSSCode.pauliXProd_eq_self_of_mem_cssCodespace`,
  `QuantumCoding.CSSCode.pauliZProd_eq_self_of_mem_cssCodespace`,
  `QuantumCoding.CSSCode.Commutes.cssCodespace_ne_bot`.
* `QuantumCoding.CSSCode.steaneParityCheckMatrix`, `QuantumCoding.CSSCode.steaneCode`,
  `QuantumCoding.CSSCode.commutes_steaneCode`, `QuantumCoding.CSSCode.rank_steaneParityCheckMatrix`,
  `QuantumCoding.CSSCode.logicalDim_steaneCode`, `QuantumCoding.CSSCode.zDistENat_steaneCode`,
  `QuantumCoding.CSSCode.xDistENat_steaneCode`, `QuantumCoding.CSSCode.dist_steaneCode`,
  `QuantumCoding.CSSCode.xCheckWeight_steaneCode`, `QuantumCoding.CSSCode.zCheckWeight_steaneCode`,
  `QuantumCoding.CSSCode.xChecksOf_steaneCode_nonempty`,
  `QuantumCoding.CSSCode.zChecksOf_steaneCode_nonempty`,
  `QuantumCoding.CSSCode.cssCodespace_steaneCode_ne_bot`,
  `QuantumCoding.CSSCode.exists_not_commutes`.

## References

* Shouzhen Gu, Mehdi Soleimanifar, *Power and Limitations of Linear Programming Decoder for
  Quantum LDPC Codes*, arXiv:2508.04769 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset Matrix
open scoped InnerProductSpace

/-! ### 1. Multi-Qubit Pauli Product Operators on `QubitSpace n` -/

namespace QuantumInformation

section PauliProducts

private lemma zmodTwoEquivBool_symm_sub_eq_ite (b : Bool) (a : ZMod 2) :
    Coding.zmodTwoEquivBool (Coding.zmodTwoEquivBool.symm b - a) = if a ≠ 0 then !b else b := by
  cases b <;> revert a <;> decide

private lemma neg_one_pow_val_zmodTwo_eq_bitSpin (w : ZMod 2) (b : Bool) :
    ((-1 : ℂ) ^ (w * Coding.zmodTwoEquivBool.symm b).val) =
      ((if w ≠ 0 then bitSpin b else 1 : ℝ) : ℂ) := by
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) w with rfl | rfl <;>
    cases b <;> simp [bitSpin, ZMod.val_one]

private lemma primChar_sum_eq_prod {α : Type*} (s : Finset α) (f : α → ZMod 2)
    (ψ : AddChar (ZMod 2) ℂ) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ψ.map_zero_eq_one]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, ψ.map_add_eq_mul, ih]

private lemma primChar_zmodTwo_dot_eq_prod {n : ℕ} (w : Fin n → ZMod 2) (x : Fin n → Bool) :
    AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2)
        (w ⬝ᵥ fun i ↦ Coding.zmodTwoEquivBool.symm (x i)) =
      ((∏ i : Fin n, if w i ≠ 0 then bitSpin (x i) else 1 : ℝ) : ℂ) := by
  rw [dotProduct, primChar_sum_eq_prod, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Coding.primitiveChar_to_Complex_zmodTwo, neg_one_pow_val_zmodTwo_eq_bitSpin]

/-- Multi-qubit Pauli-`X` product operator `∏_{i : v_i ≠ 0} X_i` on `QubitSpace n` associated
with a binary vector `v : Fin n → ZMod 2`, backed by `Coding.stdQuditPauli v 0`. -/
noncomputable def pauliXProd {n : ℕ} (v : Fin n → ZMod 2) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (Coding.quditZModTwoEquiv (Fin n)).toLinearMap.comp
    ((Coding.stdQuditPauli v 0).comp
      (Coding.quditZModTwoEquiv (Fin n)).symm.toLinearMap)

/-- Coordinate evaluation of `QuantumInformation.pauliXProd`. -/
@[simp, grind =]
theorem pauliXProd_apply {n : ℕ} (v : Fin n → ZMod 2) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliXProd v ψ).ofLp x = ψ.ofLp (fun i ↦ if v i ≠ 0 then !x i else x i) := by
  rw [pauliXProd, LinearMap.comp_apply, LinearMap.comp_apply]
  change (Coding.quditZModTwoEquiv (Fin n)
    (Coding.stdQuditPauli v 0 ((Coding.quditZModTwoEquiv (Fin n)).symm ψ))).ofLp x = _
  rw [Coding.quditZModTwoEquiv_apply, Coding.stdQuditPauli_apply,
    Coding.quditZModTwoEquiv_symm_apply]
  simp [zmodTwoEquivBool_symm_sub_eq_ite]

/-- Definitional expansion of `QuantumInformation.pauliXProd`. -/
theorem pauliXProd_def {n : ℕ} (v : Fin n → ZMod 2) (ψ : QubitSpace n) :
    pauliXProd v ψ = WithLp.toLp 2 (fun x ↦ ψ.ofLp (fun i ↦ if v i ≠ 0 then !x i else x i)) := by
  ext x
  exact pauliXProd_apply v ψ x

/-- Multi-qubit Pauli-`Z` product operator `∏_{i : w_i ≠ 0} Z_i` on `QubitSpace n` associated
with a binary vector `w : Fin n → ZMod 2`, backed by `Coding.stdQuditPauli 0 w`. -/
noncomputable def pauliZProd {n : ℕ} (w : Fin n → ZMod 2) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (Coding.quditZModTwoEquiv (Fin n)).toLinearMap.comp
    ((Coding.stdQuditPauli 0 w).comp
      (Coding.quditZModTwoEquiv (Fin n)).symm.toLinearMap)

/-- Coordinate evaluation of `QuantumInformation.pauliZProd`. -/
@[simp, grind =]
theorem pauliZProd_apply {n : ℕ} (w : Fin n → ZMod 2) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliZProd w ψ).ofLp x =
      ((∏ i : Fin n, if w i ≠ 0 then bitSpin (x i) else 1 : ℝ) : ℂ) * ψ.ofLp x := by
  rw [pauliZProd, LinearMap.comp_apply, LinearMap.comp_apply]
  change (Coding.quditZModTwoEquiv (Fin n)
    (Coding.stdQuditPauli 0 w ((Coding.quditZModTwoEquiv (Fin n)).symm ψ))).ofLp x = _
  rw [Coding.quditZModTwoEquiv_apply, Coding.stdQuditPauli_apply,
    Coding.quditZModTwoEquiv_symm_apply]
  simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, Equiv.apply_symm_apply]
  rw [primChar_zmodTwo_dot_eq_prod]

/-- Definitional expansion of `QuantumInformation.pauliZProd`. -/
theorem pauliZProd_def {n : ℕ} (w : Fin n → ZMod 2) :
    pauliZProd w = diagBasisOp (fun x ↦ ∏ i : Fin n, if w i ≠ 0 then bitSpin (x i) else 1) := by
  ext ψ x
  rw [pauliZProd_apply, diagBasisOp_apply]

/-- The multi-qubit `pauliXProd` operator of `0` is the identity operator. -/
@[simp]
theorem pauliXProd_zero {n : ℕ} : pauliXProd (0 : Fin n → ZMod 2) = LinearMap.id := by
  ext ψ x
  simp

/-- The multi-qubit `pauliZProd` operator of `0` is the identity operator. -/
@[simp]
theorem pauliZProd_zero {n : ℕ} : pauliZProd (0 : Fin n → ZMod 2) = LinearMap.id := by
  ext ψ x
  simp

/-- `pauliXProd (Pi.single i 1)` equals the single-site operator `pauliXOp i`. -/
@[simp]
theorem pauliXProd_single {n : ℕ} (i : Fin n) :
    pauliXProd (Pi.single i (1 : ZMod 2)) = pauliXOp i := by
  ext ψ x
  rw [pauliXProd_apply, pauliXOp_apply, bitFlip_apply]
  refine congrArg ψ.ofLp (funext fun j ↦ ?_)
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- `pauliZProd (Pi.single i 1)` equals the single-site operator `pauliZOp i`. -/
@[simp]
theorem pauliZProd_single {n : ℕ} (i : Fin n) :
    pauliZProd (Pi.single i (1 : ZMod 2)) = pauliZOp i := by
  ext ψ x
  rw [pauliZProd_apply, pauliZOp_apply]
  have hprod : (∏ j : Fin n,
      if (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) j ≠ 0 then bitSpin (x j) else 1) =
      bitSpin (x i) := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hprod]

/-- Composition law for `pauliXProd`: `pauliXProd (u + v) = pauliXProd u ∘ₗ pauliXProd v`. -/
theorem pauliXProd_add {n : ℕ} (u v : Fin n → ZMod 2) :
    pauliXProd (u + v) = pauliXProd u ∘ₗ pauliXProd v := by
  ext ψ x
  simp only [pauliXProd_apply, LinearMap.comp_apply]
  refine congrArg ψ.ofLp (funext fun i ↦ ?_)
  simp only [Pi.add_apply]
  have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases hz2 (u i) with ha | ha <;> rcases hz2 (v i) with hb | hb <;>
    cases x i <;> simp [ha, hb, h11]

/-- Composition law for `pauliZProd`: `pauliZProd (u + v) = pauliZProd u ∘ₗ pauliZProd v`. -/
theorem pauliZProd_add {n : ℕ} (u v : Fin n → ZMod 2) :
    pauliZProd (u + v) = pauliZProd u ∘ₗ pauliZProd v := by
  ext ψ x
  simp only [pauliZProd_apply, LinearMap.comp_apply, ← mul_assoc, ← Complex.ofReal_mul,
    ← Finset.prod_mul_distrib]
  congr 2
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply]
  have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases hz2 (u i) with ha | ha <;> rcases hz2 (v i) with hb | hb <;>
    simp [ha, hb, h11, bitSpin_mul_self]

/-- Every `pauliXProd v` is an involution under composition. -/
@[simp]
theorem pauliXProd_comp_self {n : ℕ} (v : Fin n → ZMod 2) :
    pauliXProd v ∘ₗ pauliXProd v = LinearMap.id := by
  have hv : v + v = 0 := by
    ext i
    exact (by decide : ∀ a : ZMod 2, a + a = 0) (v i)
  rw [← pauliXProd_add, hv, pauliXProd_zero]

/-- Applying `pauliXProd v` twice returns the original state. -/
@[simp]
theorem pauliXProd_apply_pauliXProd {n : ℕ} (v : Fin n → ZMod 2) (ψ : QubitSpace n) :
    pauliXProd v (pauliXProd v ψ) = ψ :=
  DFunLike.congr_fun (pauliXProd_comp_self v) ψ

/-- Every `pauliZProd w` is an involution under composition. -/
@[simp]
theorem pauliZProd_comp_self {n : ℕ} (w : Fin n → ZMod 2) :
    pauliZProd w ∘ₗ pauliZProd w = LinearMap.id := by
  have hw : w + w = 0 := by
    ext i
    exact (by decide : ∀ a : ZMod 2, a + a = 0) (w i)
  rw [← pauliZProd_add, hw, pauliZProd_zero]

/-- Applying `pauliZProd w` twice returns the original state. -/
@[simp]
theorem pauliZProd_apply_pauliZProd {n : ℕ} (w : Fin n → ZMod 2) (ψ : QubitSpace n) :
    pauliZProd w (pauliZProd w ψ) = ψ :=
  DFunLike.congr_fun (pauliZProd_comp_self w) ψ

/-- All `pauliXProd` operators pairwise commute. -/
theorem pauliXProd_comm {n : ℕ} (u v : Fin n → ZMod 2) :
    Commute (pauliXProd u) (pauliXProd v) := by
  change pauliXProd u ∘ₗ pauliXProd v = pauliXProd v ∘ₗ pauliXProd u
  rw [← pauliXProd_add, ← pauliXProd_add, add_comm]

/-- All `pauliZProd` operators pairwise commute. -/
theorem pauliZProd_comm {n : ℕ} (u v : Fin n → ZMod 2) :
    Commute (pauliZProd u) (pauliZProd v) := by
  change pauliZProd u ∘ₗ pauliZProd v = pauliZProd v ∘ₗ pauliZProd u
  rw [← pauliZProd_add, ← pauliZProd_add, add_comm]

/-- Every `pauliZProd w` is symmetric (Hermitian) on `QubitSpace n`. -/
theorem isSymmetric_pauliZProd {n : ℕ} (w : Fin n → ZMod 2) : (pauliZProd w).IsSymmetric := by
  rw [pauliZProd_def]
  exact isSymmetric_diagBasisOp _

/-- Every `pauliXProd v` is symmetric (Hermitian) on `QubitSpace n`. -/
theorem isSymmetric_pauliXProd {n : ℕ} (v : Fin n → ZMod 2) : (pauliXProd v).IsSymmetric := by
  intro ψ φ
  let e : Equiv.Perm (Fin n → Bool) :=
    Function.Involutive.toPerm (fun x i ↦ if v i ≠ 0 then !x i else x i) (fun x ↦ by
      ext i
      by_cases hi : v i ≠ 0 <;> simp [hi])
  simp only [PiLp.inner_apply, pauliXProd_apply, RCLike.inner_apply]
  refine Finset.sum_equiv e (fun _ ↦ by simp) fun x _ ↦ ?_
  have hexx : (fun i ↦ if v i ≠ 0 then !e x i else e x i) = x := by
    ext i
    dsimp [e]
    by_cases hi : v i ≠ 0 <;> simp [hi]
  rw [hexx]
  rfl

/-- Exact commutation phase between `pauliXProd v` and `pauliZProd w`:
`pauliXProd v ∘ₗ pauliZProd w = (-1)^|supp(v) ∩ supp(w)| • (pauliZProd w ∘ₗ pauliXProd v)`. -/
theorem pauliXProd_comp_pauliZProd {n : ℕ} (v w : Fin n → ZMod 2) :
    pauliXProd v ∘ₗ pauliZProd w =
      ((-1 : ℂ) ^ (QuantumCoding.CSSCode.support v ∩ QuantumCoding.CSSCode.support w).card) •
        (pauliZProd w ∘ₗ pauliXProd v) := by
  let E : Coding.QuditSpace (ZMod 2) (Fin n) →ₗ[ℂ] QubitSpace n :=
    (Coding.quditZModTwoEquiv (Fin n)).toLinearMap
  let E' : QubitSpace n →ₗ[ℂ] Coding.QuditSpace (ZMod 2) (Fin n) :=
    (Coding.quditZModTwoEquiv (Fin n)).symm.toLinearMap
  have hE : E'.comp E = LinearMap.id := by
    ext u y
    simp [E, E']
  have hcomp : pauliXProd v ∘ₗ pauliZProd w =
      E.comp (((Coding.stdQuditPauli v 0).comp (Coding.stdQuditPauli 0 w)).comp E') := by
    calc pauliXProd v ∘ₗ pauliZProd w
        = E ∘ₗ (Coding.stdQuditPauli v 0 ∘ₗ (E' ∘ₗ E) ∘ₗ Coding.stdQuditPauli 0 w) ∘ₗ E' := by
            simp only [pauliXProd, pauliZProd, E, E', LinearMap.comp_assoc]
      _ = E ∘ₗ (Coding.stdQuditPauli v 0 ∘ₗ Coding.stdQuditPauli 0 w) ∘ₗ E' := by
            rw [hE, LinearMap.id_comp]
  have hcomp' : pauliZProd w ∘ₗ pauliXProd v =
      E.comp (((Coding.stdQuditPauli 0 w).comp (Coding.stdQuditPauli v 0)).comp E') := by
    calc pauliZProd w ∘ₗ pauliXProd v
        = E ∘ₗ (Coding.stdQuditPauli 0 w ∘ₗ (E' ∘ₗ E) ∘ₗ Coding.stdQuditPauli v 0) ∘ₗ E' := by
            simp only [pauliZProd, pauliXProd, E, E', LinearMap.comp_assoc]
      _ = E ∘ₗ (Coding.stdQuditPauli 0 w ∘ₗ Coding.stdQuditPauli v 0) ∘ₗ E' := by
            rw [hE, LinearMap.id_comp]
  rw [hcomp, hcomp']
  have hcomm := Coding.quditPauli_comm_quditPauli
    (AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2)) v 0 0 w
  rw [← Coding.stdQuditPauli_def, ← Coding.stdQuditPauli_def] at hcomm
  rw [hcomm, zero_dotProduct, zero_sub, LinearMap.smul_comp, LinearMap.comp_smul,
    Coding.primitiveChar_to_Complex_zmodTwo]
  congr 1
  have hneg : -(w ⬝ᵥ v) = v ⬝ᵥ w := by
    rw [dotProduct_comm]
    exact (by decide : ∀ x : ZMod 2, -x = x) (v ⬝ᵥ w)
  rw [hneg]
  by_cases h0 : v ⬝ᵥ w = 0
  · have heven : Even (QuantumCoding.CSSCode.support v ∩ QuantumCoding.CSSCode.support w).card :=
      (QuantumCoding.CSSCode.dotProduct_eq_zero_iff_even_card_inter v w).mp h0
    simp [h0, heven.neg_one_pow]
  · have h1 : v ⬝ᵥ w = 1 :=
      ((by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (v ⬝ᵥ w)).resolve_left h0
    have hodd : Odd (QuantumCoding.CSSCode.support v ∩ QuantumCoding.CSSCode.support w).card :=
      Nat.not_even_iff_odd.mp fun hev ↦ h0
        ((QuantumCoding.CSSCode.dotProduct_eq_zero_iff_even_card_inter v w).mpr hev)
    simp [h1, ZMod.val_one, hodd.neg_one_pow]

/-- `pauliXProd v` and `pauliZProd w` commute if and only if `v ⬝ᵥ w = 0` over `ZMod 2`. -/
theorem commute_pauliXProd_pauliZProd_iff {n : ℕ} (v w : Fin n → ZMod 2) :
    Commute (pauliXProd v) (pauliZProd w) ↔ v ⬝ᵥ w = 0 := by
  rw [QuantumCoding.CSSCode.dotProduct_eq_zero_iff_even_card_inter]
  change pauliXProd v ∘ₗ pauliZProd w = pauliZProd w ∘ₗ pauliXProd v ↔ _
  rw [pauliXProd_comp_pauliZProd]
  constructor
  · intro h
    let x0 : Fin n → Bool := fun _ ↦ false
    let x1 : Fin n → Bool := fun i ↦ if v i ≠ 0 then !x0 i else x0 i
    have hval := congrArg (fun op : QubitSpace n →ₗ[ℂ] QubitSpace n ↦
      (op (ket x0)).ofLp x1) h
    have hx1 : (fun i ↦ if v i ≠ 0 then !x1 i else x1 i) = x0 := by
      ext i
      by_cases hi : v i ≠ 0 <;> simp [x1, hi]
    have hprod_ne : (∏ i : Fin n, if w i ≠ 0 then bitSpin (x1 i) else (1 : ℝ)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
      by_cases hw : w i ≠ 0
      · simp [hw, bitSpin_ne_zero]
      · simp [hw]
    have hket : (ket x0).ofLp x0 = 1 := by simp [ket_apply]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, PiLp.smul_apply, smul_eq_mul,
      pauliZProd_apply, pauliXProd_apply, hx1, hket, mul_one] at hval
    have hc : (((-1 : ℂ) ^ (QuantumCoding.CSSCode.support v ∩
          QuantumCoding.CSSCode.support w).card) - 1) *
        ((∏ i : Fin n, if w i ≠ 0 then bitSpin (x1 i) else 1 : ℝ) : ℂ) = 0 := by
      rw [sub_mul, one_mul, hval, sub_self]
    rcases mul_eq_zero.mp hc with hneg | hprod0
    · have hpow1 : (-1 : ℂ) ^
          (QuantumCoding.CSSCode.support v ∩ QuantumCoding.CSSCode.support w).card = 1 :=
        sub_eq_zero.mp hneg
      exact neg_one_pow_eq_one_iff_even (by norm_num) |>.mp hpow1
    · exact absurd (Complex.ofReal_eq_zero.mp hprod0) hprod_ne
  · intro heven
    rw [heven.neg_one_pow, one_smul]

/-- Operator commutator version: `[pauliXProd v, pauliZProd w] = 0 ↔ v ⬝ᵥ w = 0`. -/
theorem commutatorOp_pauliXProd_pauliZProd_eq_zero_iff {n : ℕ} (v w : Fin n → ZMod 2) :
    commutatorOp (pauliXProd v) (pauliZProd w) = 0 ↔ v ⬝ᵥ w = 0 := by
  rw [commutatorOp_eq_zero_iff_commute, commute_pauliXProd_pauliZProd_iff]

/-- Action of `pauliXProd v` on a computational basis ket indexed by a binary vector. -/
theorem pauliXProd_ket_decide {n : ℕ} (v c : Fin n → ZMod 2) :
    pauliXProd v (ket fun i ↦ decide (c i ≠ 0)) = ket fun i ↦ decide ((c + v) i ≠ 0) := by
  ext y
  have heq : ((fun i ↦ if v i ≠ 0 then !y i else y i) = fun i ↦ decide (c i ≠ 0)) ↔
      (y = fun i ↦ decide ((c + v) i ≠ 0)) := by
    simp only [funext_iff, Pi.add_apply]
    refine forall_congr' fun i ↦ ?_
    have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases hz2 (c i) with ha | ha <;> rcases hz2 (v i) with hb | hb <;>
      cases y i <;> simp [ha, hb, h11]
  rw [pauliXProd_apply, ket_apply, ket_apply]
  split_ifs <;> simp_all

/-- Action of `pauliZProd w` on a computational basis ket indexed by a binary vector. -/
theorem pauliZProd_ket_decide {n : ℕ} (w c : Fin n → ZMod 2) :
    pauliZProd w (ket fun i ↦ decide (c i ≠ 0)) =
      (if w ⬝ᵥ c = 0 then (1 : ℂ) else -1) • ket fun i ↦ decide (c i ≠ 0) := by
  ext y
  rw [pauliZProd_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hy : y = fun i ↦ decide (c i ≠ 0)
  · subst hy
    have hprod : (∏ i : Fin n, if w i ≠ 0 then bitSpin (decide (c i ≠ 0)) else (1 : ℝ)) =
        (-1 : ℝ) ^ (QuantumCoding.CSSCode.support w ∩ QuantumCoding.CSSCode.support c).card := by
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ w i ≠ 0 ∧ c i ≠ 0) =
          QuantumCoding.CSSCode.support w ∩ QuantumCoding.CSSCode.support c := by
        ext i; simp
      have hcongr : (∏ i : Fin n, if w i ≠ 0 then bitSpin (decide (c i ≠ 0)) else (1 : ℝ)) =
          ∏ i : Fin n, if w i ≠ 0 ∧ c i ≠ 0 then (-1 : ℝ) else 1 := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
        rcases hz2 (w i) with ha | ha <;> rcases hz2 (c i) with hb | hb <;> simp [ha, hb]
      rw [hcongr, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hfilt]
    rw [hprod]
    simp only [ket_apply, ite_true, mul_one, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one, QuantumCoding.CSSCode.dotProduct_eq_zero_iff_even_card_inter]
    by_cases hev : Even (QuantumCoding.CSSCode.support w ∩ QuantumCoding.CSSCode.support c).card
    · simp [hev, hev.neg_one_pow]
    · simp [hev, (Nat.not_even_iff_odd.mp hev).neg_one_pow]
  · have hy' : y ≠ fun i ↦ !decide (c i = 0) := by simpa using hy
    simp [hy']

end PauliProducts

end QuantumInformation

/-! ### 2. Stabilizer Codespace on `QubitSpace n` -/

namespace QuantumCoding
namespace CSSCode

section Codespace

open QuantumInformation

variable {n : ℕ} {C_X C_Z : Type*}

/-- Stabilizer codespace of a CSS code `C : CSSCode (Fin n) C_X C_Z` in `QubitSpace n`, backed by
`Coding.cssStabilizerSubspace` on the `X`- and `Z`-check row spans transported along
`Coding.quditZModTwoEquiv (Fin n)`. -/
noncomputable def cssCodespace (C : CSSCode (Fin n) C_X C_Z) : Submodule ℂ (QubitSpace n) :=
  (Coding.cssStabilizerSubspace
    (Submodule.span (ZMod 2) (Set.range C.hX.row))
    (Submodule.span (ZMod 2) (Set.range C.hZ.row))).map
    (Coding.quditZModTwoEquiv (Fin n)).toLinearMap

private lemma pauliXProd_eq_self_iff_stdQuditPauli {v : Fin n → ZMod 2} {ψ : QubitSpace n} :
    pauliXProd v ψ = ψ ↔
      Coding.stdQuditPauli v 0 ((Coding.quditZModTwoEquiv (Fin n)).symm ψ) =
        (Coding.quditZModTwoEquiv (Fin n)).symm ψ := by
  have hdef : pauliXProd v ψ =
      Coding.quditZModTwoEquiv (Fin n)
        (Coding.stdQuditPauli v 0 ((Coding.quditZModTwoEquiv (Fin n)).symm ψ)) := rfl
  rw [hdef]
  exact ⟨fun h ↦ by simpa using congrArg (Coding.quditZModTwoEquiv (Fin n)).symm h,
    fun h ↦ by simpa using congrArg (Coding.quditZModTwoEquiv (Fin n)) h⟩

private lemma pauliZProd_eq_self_iff_stdQuditPauli {w : Fin n → ZMod 2} {ψ : QubitSpace n} :
    pauliZProd w ψ = ψ ↔
      Coding.stdQuditPauli 0 w ((Coding.quditZModTwoEquiv (Fin n)).symm ψ) =
        (Coding.quditZModTwoEquiv (Fin n)).symm ψ := by
  have hdef : pauliZProd w ψ =
      Coding.quditZModTwoEquiv (Fin n)
        (Coding.stdQuditPauli 0 w ((Coding.quditZModTwoEquiv (Fin n)).symm ψ)) := rfl
  rw [hdef]
  exact ⟨fun h ↦ by simpa using congrArg (Coding.quditZModTwoEquiv (Fin n)).symm h,
    fun h ↦ by simpa using congrArg (Coding.quditZModTwoEquiv (Fin n)) h⟩

/-- Membership characterization for `QuantumCoding.CSSCode.cssCodespace`. -/
@[simp, grind =]
theorem mem_cssCodespace_iff (C : CSSCode (Fin n) C_X C_Z) (ψ : QubitSpace n) :
    ψ ∈ C.cssCodespace ↔
      (∀ j : C_X, pauliXProd (C.hX.row j) ψ = ψ) ∧
      (∀ k : C_Z, pauliZProd (C.hZ.row k) ψ = ψ) := by
  have hmap : ψ ∈ C.cssCodespace ↔
      (Coding.quditZModTwoEquiv (Fin n)).symm ψ ∈ Coding.cssStabilizerSubspace
        (Submodule.span (ZMod 2) (Set.range C.hX.row))
        (Submodule.span (ZMod 2) (Set.range C.hZ.row)) := by
    constructor
    · rintro ⟨u, hu, rfl⟩
      simpa using hu
    · intro h
      exact ⟨(Coding.quditZModTwoEquiv (Fin n)).symm ψ, h, by simp⟩
  rw [hmap, Coding.mem_cssStabilizerSubspace_iff]
  constructor
  · rintro ⟨hX, hZ⟩
    refine ⟨fun j ↦ ?_, fun k ↦ ?_⟩
    · exact pauliXProd_eq_self_iff_stdQuditPauli.mpr
        (hX _ (Submodule.subset_span ⟨j, rfl⟩))
    · exact pauliZProd_eq_self_iff_stdQuditPauli.mpr
        (hZ _ (Submodule.subset_span ⟨k, rfl⟩))
  · rintro ⟨hX, hZ⟩
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · induction ha using Submodule.span_induction with
      | mem _ hj =>
        obtain ⟨j, rfl⟩ := hj
        exact pauliXProd_eq_self_iff_stdQuditPauli.mp (hX j)
      | zero => simp
      | add a₁ a₂ _ _ ih₁ ih₂ =>
        have hc := Coding.quditPauli_comp_quditPauli
          (AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2)) a₁ 0 a₂ 0
        rw [zero_dotProduct, neg_zero, AddChar.map_zero_eq_one, one_smul, add_zero] at hc
        rw [Coding.stdQuditPauli_def, ← hc, LinearMap.comp_apply,
          ← Coding.stdQuditPauli_def, ← Coding.stdQuditPauli_def, ih₂, ih₁]
      | smul c a _ ih =>
        rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) c with rfl | rfl
        · simp
        · simpa using ih
    · induction hb using Submodule.span_induction with
      | mem _ hk =>
        obtain ⟨k, rfl⟩ := hk
        exact pauliZProd_eq_self_iff_stdQuditPauli.mp (hZ k)
      | zero => simp
      | add b₁ b₂ _ _ ih₁ ih₂ =>
        have hc := Coding.quditPauli_comp_quditPauli
          (AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2)) 0 b₁ 0 b₂
        rw [dotProduct_zero, neg_zero, AddChar.map_zero_eq_one, one_smul, add_zero] at hc
        rw [Coding.stdQuditPauli_def, ← hc, LinearMap.comp_apply,
          ← Coding.stdQuditPauli_def, ← Coding.stdQuditPauli_def, ih₂, ih₁]
      | smul c b _ ih =>
        rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) c with rfl | rfl
        · simp
        · simpa using ih

/-- Under `C.Commutes`, every `X`-check operator and every `Z`-check operator pairwise commute. -/
theorem Commutes.commute_pauliXProd_pauliZProd {C : CSSCode (Fin n) C_X C_Z}
    (hC : C.Commutes) (j : C_X) (k : C_Z) :
    Commute (pauliXProd (C.hX.row j)) (pauliZProd (C.hZ.row k)) :=
  (commute_pauliXProd_pauliZProd_iff _ _).mpr (hC.dotProduct_row_eq_zero j k)

/-- Under `C.Commutes`, every `X`-stabilizer operator commutes with every `Z`-stabilizer
operator. -/
theorem Commutes.commute_pauliXProd_pauliZProd_mem [Fintype C_X] [Fintype C_Z]
    {C : CSSCode (Fin n) C_X C_Z} (hC : C.Commutes) {u w : Fin n → ZMod 2}
    (hu : u ∈ C.xStabilizerCode) (hw : w ∈ C.zStabilizerCode) :
    Commute (pauliXProd u) (pauliZProd w) := by
  rw [commute_pauliXProd_pauliZProd_iff]
  have hw_norm : w ∈ C.zNormalizerCode := hC.zStabilizerCode_le_zNormalizerCode hw
  rw [zNormalizerCode_eq_euclideanDual_xStabilizerCode, Submodule.mem_euclideanDual] at hw_norm
  exact hw_norm u hu

/-- Every `X`-stabilizer operator fixes every state in `C.cssCodespace`. -/
theorem pauliXProd_eq_self_of_mem_cssCodespace [Fintype C_X] (C : CSSCode (Fin n) C_X C_Z)
    {ψ : QubitSpace n} (hψ : ψ ∈ C.cssCodespace) {u : Fin n → ZMod 2}
    (hu : u ∈ C.xStabilizerCode) : pauliXProd u ψ = ψ := by
  classical
  rw [mem_xStabilizerCode_iff] at hu
  obtain ⟨a, rfl⟩ := hu
  have hsum : a ᵥ* C.hX = ∑ j : C_X, a j • C.hX.row j := by
    ext i
    simp [Matrix.vecMul, dotProduct]
  rw [hsum]
  have hact : ∀ s : Finset C_X, pauliXProd (∑ j ∈ s, a j • C.hX.row j) ψ = ψ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, pauliXProd_add, LinearMap.comp_apply, ih]
      have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases hz2 (a j) with hc | hc
      · simp [hc]
      · simpa [hc] using ((mem_cssCodespace_iff C ψ).mp hψ).1 j
  exact hact Finset.univ

/-- Every `Z`-stabilizer operator fixes every state in `C.cssCodespace`. -/
theorem pauliZProd_eq_self_of_mem_cssCodespace [Fintype C_Z] (C : CSSCode (Fin n) C_X C_Z)
    {ψ : QubitSpace n} (hψ : ψ ∈ C.cssCodespace) {w : Fin n → ZMod 2}
    (hw : w ∈ C.zStabilizerCode) : pauliZProd w ψ = ψ := by
  classical
  rw [mem_zStabilizerCode_iff] at hw
  obtain ⟨a, rfl⟩ := hw
  have hsum : a ᵥ* C.hZ = ∑ k : C_Z, a k • C.hZ.row k := by
    ext i
    simp [Matrix.vecMul, dotProduct]
  rw [hsum]
  have hact : ∀ s : Finset C_Z, pauliZProd (∑ k ∈ s, a k • C.hZ.row k) ψ = ψ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      rw [Finset.sum_insert hk, pauliZProd_add, LinearMap.comp_apply, ih]
      have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases hz2 (a k) with hc | hc
      · simp [hc]
      · simpa [hc] using ((mem_cssCodespace_iff C ψ).mp hψ).2 k
  exact hact Finset.univ

/-- Under `C.Commutes`, the stabilizer codespace `C.cssCodespace` is nontrivial (`≠ ⊥`), backed by
`Coding.cssStabilizerSubspace_ne_bot`. -/
theorem Commutes.cssCodespace_ne_bot [Finite C_X] {C : CSSCode (Fin n) C_X C_Z}
    (hC : C.Commutes) : C.cssCodespace ≠ ⊥ := by
  cases nonempty_fintype C_X
  have hOrth :
      Submodule.span (ZMod 2) (Set.range C.hX.row) ≤
        (Submodule.span (ZMod 2) (Set.range C.hZ.row)).euclideanDual := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_euclideanDual_span]
    rintro _ ⟨k, rfl⟩
    have hj : C.hX.row j ∈ C.xStabilizerCode :=
      C.xStabilizerCode_def ▸ C.hX.row_mem_generatedBy j
    have hk : C.hZ.row k ∈ C.zNormalizerCode := by
      rw [mem_zNormalizerCode_iff]
      ext r
      simpa [Matrix.mulVec_apply] using hC.dotProduct_row_eq_zero r k
    rw [C.zNormalizerCode_eq_euclideanDual_xStabilizerCode, Submodule.mem_euclideanDual] at hk
    rw [dotProduct_comm]
    exact hk (C.hX.row j) hj
  have hne := Coding.cssStabilizerSubspace_ne_bot hOrth
  obtain ⟨u, hu, hu0⟩ : ∃ u ∈ Coding.cssStabilizerSubspace
      (Submodule.span (ZMod 2) (Set.range C.hX.row))
      (Submodule.span (ZMod 2) (Set.range C.hZ.row)), u ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Submodule.ext fun v ↦ by
      simp only [Submodule.mem_bot]
      exact ⟨fun hv ↦ hall v hv, fun hv ↦ hv ▸ Submodule.zero_mem _⟩)
  intro hbot
  have hmem : Coding.quditZModTwoEquiv (Fin n) u ∈ C.cssCodespace :=
    Submodule.mem_map_of_mem hu
  rw [hbot, Submodule.mem_bot] at hmem
  exact hu0 ((Coding.quditZModTwoEquiv (Fin n)).injective (by simpa using hmem))

end Codespace

/-! ### 3. Concrete Steane `[[7, 1, 3]]` Witness and Non-Commuting Witness -/

section Witnesses

/-- Standard `3 × 7` binary Hamming parity-check matrix whose `(r, c)` entry is the `r`-th bit
of `c + 1`. -/
def steaneParityCheckMatrix : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  Matrix.of fun r c ↦ if Nat.testBit (c.val + 1) r.val then 1 else 0

/-- Definitional expansion of `QuantumCoding.CSSCode.steaneParityCheckMatrix`. -/
theorem steaneParityCheckMatrix_def :
    steaneParityCheckMatrix =
      Matrix.of fun (r : Fin 3) (c : Fin 7) ↦ if Nat.testBit (c.val + 1) r.val then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `steaneParityCheckMatrix`. -/
@[simp, grind =]
theorem steaneParityCheckMatrix_apply (r : Fin 3) (c : Fin 7) :
    steaneParityCheckMatrix r c = if Nat.testBit (c.val + 1) r.val then 1 else 0 := by
  rfl

/-- The Steane `[[7, 1, 3]]` CSS quantum error-correcting code built from the `[7, 4, 3]` binary
Hamming code (`hX = hZ = steaneParityCheckMatrix`). -/
def steaneCode : CSSCode (Fin 7) (Fin 3) (Fin 3) where
  hX := steaneParityCheckMatrix
  hZ := steaneParityCheckMatrix

/-- Definitional expansion of `QuantumCoding.CSSCode.steaneCode`. -/
theorem steaneCode_def :
    steaneCode = ⟨steaneParityCheckMatrix, steaneParityCheckMatrix⟩ := by
  rfl

/-- `steaneCode` satisfies CSS commutativity (`hX * hZᵀ = 0`). -/
theorem commutes_steaneCode : steaneCode.Commutes := by
  rw [commutes_def, steaneCode_def]
  ext j k
  fin_cases j <;> fin_cases k <;> decide

private theorem steaneParityCheckMatrix_col_ne_zero (c : Fin 7) :
    steaneParityCheckMatrix.col c ≠ 0 := by
  fin_cases c <;> decide

private theorem steaneParityCheckMatrix_col_injective :
    Function.Injective steaneParityCheckMatrix.col := by
  intro c₁ c₂ h
  fin_cases c₁ <;> fin_cases c₂ <;> first | rfl | exact absurd h (by decide)

/-- The rank of `steaneParityCheckMatrix` over `ZMod 2` equals `3`. -/
theorem rank_steaneParityCheckMatrix : steaneParityCheckMatrix.rank = 3 := by
  refine le_antisymm ((Matrix.rank_le_card_height steaneParityCheckMatrix).trans_eq (by simp)) ?_
  have hcol0 : steaneParityCheckMatrix *ᵥ Pi.single 0 1 = Pi.single 0 1 := by decide
  have hcol1 : steaneParityCheckMatrix *ᵥ Pi.single 1 1 = Pi.single 1 1 := by decide
  have hcol3 : steaneParityCheckMatrix *ᵥ Pi.single 3 1 = Pi.single 2 1 := by decide
  have hsurj : Function.Surjective steaneParityCheckMatrix.mulVecLin := by
    intro y
    refine ⟨y 0 • Pi.single 0 1 + y 1 • Pi.single 1 1 + y 2 • Pi.single 3 1, ?_⟩
    change steaneParityCheckMatrix *ᵥ
      (y 0 • Pi.single 0 1 + y 1 • Pi.single 1 1 + y 2 • Pi.single 3 1) = y
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hcol0, hcol1, hcol3]
    ext r
    fin_cases r <;> simp
  rw [← Matrix.finrank_span_range_col, ← Matrix.range_mulVecLin,
    LinearMap.range_eq_top.mpr hsurj, finrank_top,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- `steaneCode` encodes `logicalDim = 1` logical qubit. -/
theorem logicalDim_steaneCode : steaneCode.logicalDim = 1 := by
  rw [logicalDim_def, steaneCode_def, rank_steaneParityCheckMatrix]
  simp

private lemma steane_mulVec_eq_sum_support (v : Fin 7 → ZMod 2) :
    steaneParityCheckMatrix *ᵥ v = ∑ i ∈ support v, steaneParityCheckMatrix.col i := by
  ext r
  rw [Matrix.mulVec_apply, Finset.sum_apply, dotProduct]
  have hterm : ∀ i : Fin 7, steaneParityCheckMatrix.row r i * v i =
      if i ∈ support v then steaneParityCheckMatrix.col i r else 0 := by
    intro i
    by_cases hi : i ∈ support v
    · simp [hi, mem_support_iff_eq_one.mp hi]
    · have h0 : v i = 0 := by
        rw [mem_support_iff, not_not] at hi
        exact hi
      simp [hi, h0]
  simp_rw [hterm]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Every nonzero vector in the kernel of `steaneParityCheckMatrix` has weight at least `3`. -/
private theorem three_le_hammingNorm_of_mulVec_steane_eq_zero {v : Fin 7 → ZMod 2}
    (hv : steaneParityCheckMatrix *ᵥ v = 0) (hv0 : v ≠ 0) : 3 ≤ hammingNorm v := by
  by_contra hlt
  have hpos : 0 < (support v).card := by
    rw [card_support_eq_hammingNorm]
    exact hammingNorm_pos_iff.mpr hv0
  have hcard_lt : (support v).card < 3 := by
    rwa [card_support_eq_hammingNorm, ← not_le]
  have hsum : ∑ i ∈ support v, steaneParityCheckMatrix.col i = 0 := by
    rw [← steane_mulVec_eq_sum_support, hv]
  have hcases : (support v).card = 1 ∨ (support v).card = 2 := by omega
  rcases hcases with h1 | h2
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    rw [hi, Finset.sum_singleton] at hsum
    exact steaneParityCheckMatrix_col_ne_zero i hsum
  · obtain ⟨i, j, hij, hij_eq⟩ := Finset.card_eq_two.mp h2
    rw [hij_eq, Finset.sum_pair hij] at hsum
    have heq : steaneParityCheckMatrix.col i = steaneParityCheckMatrix.col j := by
      ext r
      have hr := congrFun hsum r
      simp only [Pi.add_apply, Pi.zero_apply] at hr
      exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ hr
    exact hij (steaneParityCheckMatrix_col_injective heq)

private theorem even_hammingNorm_of_mem_steane_zStabilizerCode {v : Fin 7 → ZMod 2}
    (hv : v ∈ steaneCode.zStabilizerCode) : Even (hammingNorm v) := by
  have hv_norm : v ∈ steaneCode.zNormalizerCode :=
    commutes_steaneCode.zStabilizerCode_le_zNormalizerCode hv
  rw [zNormalizerCode_eq_euclideanDual_xStabilizerCode, Submodule.mem_euclideanDual] at hv_norm
  have hx_eq_z : steaneCode.xStabilizerCode = steaneCode.zStabilizerCode := by
    rw [xStabilizerCode_def, zStabilizerCode_def, steaneCode_def]
  have hdot : v ⬝ᵥ v = 0 := hv_norm v (hx_eq_z ▸ hv)
  rw [dotProduct_eq_zero_iff_even_card_inter, Finset.inter_self,
    card_support_eq_hammingNorm] at hdot
  exact hdot

/-- `steaneCode` has extended `Z`-distance `zDistENat = 3`. -/
theorem zDistENat_steaneCode : steaneCode.zDistENat = 3 := by
  refine le_antisymm ?_ ?_
  · let v : Fin 7 → ZMod 2 := ofSupport {0, 1, 2}
    have hv_norm : v ∈ steaneCode.zNormalizerCode := by
      rw [mem_zNormalizerCode_iff, steaneCode_def]
      ext r
      fin_cases r <;> decide
    have hv_wt : hammingNorm v = 3 := by
      rw [← card_support_eq_hammingNorm, support_ofSupport]
      decide
    have hv_not_stab : v ∉ steaneCode.zStabilizerCode := by
      intro hv_stab
      have hev := even_hammingNorm_of_mem_steane_zStabilizerCode hv_stab
      rw [hv_wt] at hev
      exact absurd hev (by decide)
    exact (zDistENat_le_hammingNorm hv_norm hv_not_stab).trans_eq (by rw [hv_wt]; rfl)
  · rw [le_zDistENat_iff]
    intro v hv_norm hv_not_stab
    rw [mem_zNormalizerCode_iff, steaneCode_def] at hv_norm
    have hv0 : v ≠ 0 := fun h0 ↦ hv_not_stab (h0 ▸ steaneCode.zStabilizerCode.zero_mem)
    exact Nat.cast_le.mpr (three_le_hammingNorm_of_mulVec_steane_eq_zero hv_norm hv0)

/-- `steaneCode` has extended `X`-distance `xDistENat = 3`. -/
theorem xDistENat_steaneCode : steaneCode.xDistENat = 3 := by
  have hx_eq_z : steaneCode.xDistENat = steaneCode.zDistENat := by
    rw [xDistENat_def, zDistENat_def, xNormalizerCode_def, xStabilizerCode_def,
      zNormalizerCode_def, zStabilizerCode_def, steaneCode_def]
  rw [hx_eq_z, zDistENat_steaneCode]

/-- `steaneCode` has natural-number `Z`-distance `3`, `X`-distance `3`, and `dist = 3`. -/
theorem dist_steaneCode : steaneCode.zDist = 3 ∧ steaneCode.xDist = 3 ∧ steaneCode.dist = 3 := by
  have hz : steaneCode.zDist = 3 := by
    have h := zDistENat_eq_coe_zDist (C := steaneCode) (by rw [zDistENat_steaneCode]; simp)
    rw [zDistENat_steaneCode] at h
    exact (Nat.cast_inj.mp h).symm
  have hx : steaneCode.xDist = 3 := by
    have h := xDistENat_eq_coe_xDist (C := steaneCode) (by rw [xDistENat_steaneCode]; simp)
    rw [xDistENat_steaneCode] at h
    exact (Nat.cast_inj.mp h).symm
  exact ⟨hz, hx, by rw [dist_def, hx, hz, min_self]⟩

/-- Every `X`-check of `steaneCode` has weight `4`. -/
theorem xCheckWeight_steaneCode (j : Fin 3) : steaneCode.xCheckWeight j = 4 := by
  rw [xCheckWeight_def, xSupport_def, steaneCode_def]
  fin_cases j <;> decide

/-- Every `Z`-check of `steaneCode` has weight `4`. -/
theorem zCheckWeight_steaneCode (k : Fin 3) : steaneCode.zCheckWeight k = 4 := by
  rw [zCheckWeight_def, zSupport_def, steaneCode_def]
  fin_cases k <;> decide

/-- Every qubit of `steaneCode` participates in at least one `X`-check. -/
theorem xChecksOf_steaneCode_nonempty (i : Fin 7) : (steaneCode.xChecksOf i).Nonempty := by
  rw [xChecksOf_def, steaneCode_def]
  fin_cases i <;> decide

/-- Every qubit of `steaneCode` participates in at least one `Z`-check. -/
theorem zChecksOf_steaneCode_nonempty (i : Fin 7) : (steaneCode.zChecksOf i).Nonempty := by
  rw [zChecksOf_def, steaneCode_def]
  fin_cases i <;> decide

/-- `steaneCode` has a nontrivial stabilizer codespace in `QubitSpace 7`. -/
theorem cssCodespace_steaneCode_ne_bot : steaneCode.cssCodespace ≠ ⊥ :=
  commutes_steaneCode.cssCodespace_ne_bot

/-- Concrete negative separation witness: there exists a `CSSCode` that does not satisfy
`Commutes` (single-qubit `X`-check `[1]` and `Z`-check `[1]`). -/
theorem exists_not_commutes : ∃ C : CSSCode (Fin 1) (Fin 1) (Fin 1), ¬ C.Commutes := by
  refine ⟨⟨Matrix.of fun _ _ ↦ 1, Matrix.of fun _ _ ↦ 1⟩, ?_⟩
  rw [commutes_def]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply] at h00

end Witnesses

end CSSCode

end QuantumCoding
