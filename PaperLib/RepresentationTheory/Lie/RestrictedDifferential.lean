module

public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Polynomial.Basic
public import PaperLib.RepresentationTheory.Lie.RestrictedCochain
public import TauCeti.Algebra.Lie.Restricted.Basic

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Tactic.FinCases
import PaperLib.RepresentationTheory.Lie.Restricted

/-!
# Restricted Chevalley--Eilenberg Differentials and `ζ`-Compatibility

Over a commutative ring `R` of prime characteristic `p`, this module builds the polynomial scalar
extension of scalar `3`-cochains, the `ζ`-compatibility defect sum and restricted `3`-cochains
`C^3_*(L; R)`, the induced companion maps `ind₁` and `ind₂`, the low-degree restricted
Chevalley--Eilenberg differentials `d^1_* : C^1(L; R) → C^2_*(L; R)` and
`d^2_* : C^2_*(L; R) → C^3_*(L; R)`, and the restricted cochain complex identity `d^2_* ∘ d^1_* = 0`
(following Hochschild and Evans--Fuchs).

## Main declarations

* `LieAlgebra.RestrictedCohomology.polyExtend₃`,
  `LieAlgebra.RestrictedCohomology.polyExtend₃_tmul`:
  polynomial scalar extension of an alternating scalar `3`-cochain to `R[X] ⊗[R] L`.
* `LieAlgebra.RestrictedCohomology.zetaCompatSum`,
  `LieAlgebra.RestrictedCohomology.IsZetaCompatible`,
  `LieAlgebra.RestrictedCohomology.ThreeCochain`,
  `LieAlgebra.RestrictedCohomology.ThreeCochain.fst`:
  `ζ`-compatibility defect sums and restricted `3`-cochains `C^3_*(L; R)`.
* `LieAlgebra.RestrictedCohomology.ind₁`,
  `LieAlgebra.RestrictedCohomology.isPhiCompatible_ind₁`,
  `LieAlgebra.RestrictedCohomology.d₁Star`:
  induced `p`-map functional and degree-`1` restricted differential `d^1_*`.
* `LieAlgebra.RestrictedCohomology.ind₂`,
  `LieAlgebra.RestrictedCohomology.isZetaCompatible_ind₂`,
  `LieAlgebra.RestrictedCohomology.d₂Star`,
  `LieAlgebra.RestrictedCohomology.d₂Star_comp_d₁Star`:
  induced degree-`2` companion map, degree-`2` restricted differential `d^2_*`, and the complex
  identity `d^2_* ∘ d^1_* = 0`.

## References

* Tyler J. Evans, Alice Fialowski, Yong Yang, *On the cohomology of restricted Heisenberg Lie
  algebras*, arXiv:2402.14249 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct
open Polynomial (C X)

universe u v w

namespace LieAlgebra.RestrictedCohomology

/-! ### Private Arithmetic Helpers in Prime Characteristic -/

section PrimeCharHelpers

private lemma neg_one_pow_pred_prime {p : ℕ} [Fact p.Prime] (R : Type u) [CommRing R]
    [CharP R p] : (-1 : R) ^ (p - 1) = 1 :=
  (Fact.out : p.Prime).eq_two_or_odd'.elim
    (fun h2 ↦ by subst h2; exact (pow_one (-1 : R)).trans (CharTwo.neg_eq (1 : R)))
    fun hodd ↦ Even.neg_one_pow (Nat.Odd.sub_odd hodd odd_one)

private lemma neg_one_pow_prime {p : ℕ} [Fact p.Prime] (R : Type u) [CommRing R]
    [CharP R p] : (-1 : R) ^ p = -1 := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  rw [← Nat.sub_add_cancel hp, pow_succ, neg_one_pow_pred_prime (p := p) R, one_mul]

private lemma zmod_inv_val_mul_natCast {p : ℕ} [Fact p.Prime] (R : Type u) [CommRing R]
    [CharP R p] {i : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ p - 1) :
    (((i : ZMod p)⁻¹.val : ℕ) : R) * (i : R) = 1 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcop : i.Coprime p := (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ by
    have := Nat.le_of_dvd (by omega : 0 < i) hdvd; omega).symm
  have hφ := congrArg (ZMod.castHom (dvd_refl p) R)
    (show (((i : ZMod p)⁻¹.val * i : ℕ) : ZMod p) = 1 by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val,
        ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime i p).mpr hcop)])
  rw [Nat.cast_mul, map_mul, map_natCast, map_natCast, map_one] at hφ
  exact hφ

private lemma choose_pred_prime_cast {p : ℕ} [Fact p.Prime] (R : Type u) [CommRing R]
    [CharP R p] {j : ℕ} (hj : j ≤ p - 1) :
    (((p - 1).choose j : ℕ) : R) = (-1 : R) ^ j := by
  have hz : ∀ {k : ℕ}, k ≤ p - 1 → (((p - 1).choose k : ℕ) : ZMod p) = (-1 : ZMod p) ^ k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hcop : p.Coprime (k + 1) := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun hdvd ↦ by
        have := Nat.le_of_dvd (Nat.succ_pos k) hdvd; omega
      apply ((ZMod.isUnit_iff_coprime (k + 1) p).mpr hcop.symm).mul_left_inj.mp
      have hrec := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_succ_right_eq (p - 1) k)
      have h0 := congrArg (Nat.cast : ℕ → ZMod p) (by omega : (p - 1 - k) + (k + 1) = p)
      rw [ZMod.natCast_self, Nat.cast_add] at h0
      rw [Nat.cast_mul, Nat.cast_mul] at hrec
      rw [hrec, ih (by omega), eq_neg_of_add_eq_zero_left h0, pow_succ]
      ring
  simpa using congrArg (ZMod.castHom (dvd_refl p) R) (hz hj)

end PrimeCharHelpers

/-! ### Polynomial Extensions of Low-Degree Cochains -/

section PolyExtensions

variable {R : Type u} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]

private noncomputable def polyLift₂Aux (φ : ScalarTwoCochain R L) (x : L) :
    (Polynomial R ⊗[R] L) →ₗ[R] Polynomial R :=
  TensorProduct.lift
    (LinearMap.mk₂ R (fun (f : Polynomial R) (y : L) ↦ f * C (eval₂ φ x y))
      (fun _ _ _ ↦ by ring)
      (fun a f y ↦ by simp only [Polynomial.smul_eq_C_mul]; ring)
      (fun f y₁ y₂ ↦ by rw [eval₂_add_right, map_add, mul_add])
      (fun a f y ↦ by rw [eval₂_smul_right, map_mul, Polynomial.smul_eq_C_mul]; ring))

private lemma polyLift₂Aux_tmul (φ : ScalarTwoCochain R L) (x y : L) (f : Polynomial R) :
    polyLift₂Aux φ x (f ⊗ₜ[R] y) = f * C (eval₂ φ x y) := (rfl)

private noncomputable def polyLift₂ (φ : ScalarTwoCochain R L) :
    (Polynomial R ⊗[R] L) →ₗ[R] (Polynomial R ⊗[R] L) →ₗ[R] Polynomial R :=
  TensorProduct.lift
    (LinearMap.mk₂ R (fun (f : Polynomial R) (x : L) ↦
        (LinearMap.mulLeft R f).comp (polyLift₂Aux φ x))
      (fun f₁ f₂ x ↦ by
        apply TensorProduct.ext'
        intro g y
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.add_apply,
          polyLift₂Aux_tmul]
        ring)
      (fun a f x ↦ by
        apply TensorProduct.ext'
        intro g y
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply,
          polyLift₂Aux_tmul, Polynomial.smul_eq_C_mul]
        ring)
      (fun f x₁ x₂ ↦ by
        apply TensorProduct.ext'
        intro g y
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.add_apply,
          polyLift₂Aux_tmul, eval₂_add_left, map_add]
        ring)
      (fun a f x ↦ by
        apply TensorProduct.ext'
        intro g y
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply,
          polyLift₂Aux_tmul, eval₂_smul_left, map_mul, Polynomial.smul_eq_C_mul]
        ring))

private lemma polyLift₂_tmul (φ : ScalarTwoCochain R L) (f₁ f₂ : Polynomial R) (x₁ x₂ : L) :
    polyLift₂ φ (f₁ ⊗ₜ[R] x₁) (f₂ ⊗ₜ[R] x₂) = f₁ * f₂ * C (eval₂ φ x₁ x₂) := by
  simp only [polyLift₂, TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, polyLift₂Aux_tmul, mul_assoc]

private lemma polyLift₂_skew (φ : ScalarTwoCochain R L) (a b : Polynomial R ⊗[R] L) :
    polyLift₂ φ b a = -polyLift₂ φ a b := by
  induction a using TensorProduct.inductionOn with
  | tmul f₁ x₁ =>
    induction b using TensorProduct.inductionOn with
    | tmul f₂ x₂ =>
      rw [polyLift₂_tmul, polyLift₂_tmul, eval₂_skew φ x₂ x₁, map_neg]
      ring
    | add b₁ b₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]; ring
  | add a₁ a₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]; ring

private lemma cochain_three_add_left (ζ : ScalarThreeCochain R L) (x₁ x₂ y z : L) :
    ζ ![x₁ + x₂, y, z] = ζ ![x₁, y, z] + ζ ![x₂, y, z] := by
  have h := ζ.map_update_add ![x₁, y, z] 0 x₁ x₂
  have h1 : Function.update (![x₁, y, z] : Fin 3 → L) 0 (x₁ + x₂) = ![x₁ + x₂, y, z] := by
    ext k; fin_cases k <;> rfl
  have h2 : Function.update (![x₁, y, z] : Fin 3 → L) 0 x₁ = ![x₁, y, z] := by
    ext k; fin_cases k <;> rfl
  have h3 : Function.update (![x₁, y, z] : Fin 3 → L) 0 x₂ = ![x₂, y, z] := by
    ext k; fin_cases k <;> rfl
  rwa [h1, h2, h3] at h

private lemma cochain_three_smul_left (ζ : ScalarThreeCochain R L) (a : R) (x y z : L) :
    ζ ![a • x, y, z] = a * ζ ![x, y, z] := by
  have h := ζ.map_update_smul ![x, y, z] 0 a x
  have h1 : Function.update (![x, y, z] : Fin 3 → L) 0 (a • x) = ![a • x, y, z] := by
    ext k; fin_cases k <;> rfl
  have h2 : Function.update (![x, y, z] : Fin 3 → L) 0 x = ![x, y, z] := by
    ext k; fin_cases k <;> rfl
  rw [h1, h2, smul_eq_mul] at h
  exact h

private lemma cochain_three_add_mid (ζ : ScalarThreeCochain R L) (x y₁ y₂ z : L) :
    ζ ![x, y₁ + y₂, z] = ζ ![x, y₁, z] + ζ ![x, y₂, z] := by
  have h := ζ.map_update_add ![x, y₁, z] 1 y₁ y₂
  have h1 : Function.update (![x, y₁, z] : Fin 3 → L) 1 (y₁ + y₂) = ![x, y₁ + y₂, z] := by
    ext k; fin_cases k <;> rfl
  have h2 : Function.update (![x, y₁, z] : Fin 3 → L) 1 y₁ = ![x, y₁, z] := by
    ext k; fin_cases k <;> rfl
  have h3 : Function.update (![x, y₁, z] : Fin 3 → L) 1 y₂ = ![x, y₂, z] := by
    ext k; fin_cases k <;> rfl
  rwa [h1, h2, h3] at h

private lemma cochain_three_smul_mid (ζ : ScalarThreeCochain R L) (a : R) (x y z : L) :
    ζ ![x, a • y, z] = a * ζ ![x, y, z] := by
  have h := ζ.map_update_smul ![x, y, z] 1 a y
  have h1 : Function.update (![x, y, z] : Fin 3 → L) 1 (a • y) = ![x, a • y, z] := by
    ext k; fin_cases k <;> rfl
  have h2 : Function.update (![x, y, z] : Fin 3 → L) 1 y = ![x, y, z] := by
    ext k; fin_cases k <;> rfl
  rw [h1, h2, smul_eq_mul] at h
  exact h

private lemma cochain_three_add_right (ζ : ScalarThreeCochain R L) (x y z₁ z₂ : L) :
    ζ ![x, y, z₁ + z₂] = ζ ![x, y, z₁] + ζ ![x, y, z₂] := by
  have h := ζ.map_update_add ![x, y, z₁] 2 z₁ z₂
  have h1 : Function.update (![x, y, z₁] : Fin 3 → L) 2 (z₁ + z₂) = ![x, y, z₁ + z₂] := by
    ext k; fin_cases k <;> rfl
  have h2 : Function.update (![x, y, z₁] : Fin 3 → L) 2 z₁ = ![x, y, z₁] := by
    ext k; fin_cases k <;> rfl
  have h3 : Function.update (![x, y, z₁] : Fin 3 → L) 2 z₂ = ![x, y, z₂] := by
    ext k; fin_cases k <;> rfl
  rwa [h1, h2, h3] at h

private lemma cochain_three_smul_right (ζ : ScalarThreeCochain R L) (a : R) (x y z : L) :
    ζ ![x, y, a • z] = a * ζ ![x, y, z] := by
  have h := ζ.map_update_smul ![x, y, z] 2 a z
  have h1 : Function.update (![x, y, z] : Fin 3 → L) 2 (a • z) = ![x, y, a • z] := by
    ext k; fin_cases k <;> rfl
  have h2 : Function.update (![x, y, z] : Fin 3 → L) 2 z = ![x, y, z] := by
    ext k; fin_cases k <;> rfl
  rw [h1, h2, smul_eq_mul] at h
  exact h

private noncomputable def polyExtend₃Aux₁ (ζ : ScalarThreeCochain R L) (x y : L) :
    (Polynomial R ⊗[R] L) →ₗ[R] Polynomial R :=
  TensorProduct.lift
    (LinearMap.mk₂ R (fun (f : Polynomial R) (z : L) ↦ f * C (ζ ![x, y, z]))
      (fun _ _ _ ↦ by ring)
      (fun a f z ↦ by simp only [Polynomial.smul_eq_C_mul]; ring)
      (fun f z₁ z₂ ↦ by rw [cochain_three_add_right, map_add, mul_add])
      (fun a f z ↦ by rw [cochain_three_smul_right, map_mul, Polynomial.smul_eq_C_mul]; ring))

private noncomputable def polyExtend₃Aux₂ (ζ : ScalarThreeCochain R L) (x : L) :
    (Polynomial R ⊗[R] L) →ₗ[R] (Polynomial R ⊗[R] L) →ₗ[R] Polynomial R :=
  TensorProduct.lift
    (LinearMap.mk₂ R (fun (f : Polynomial R) (y : L) ↦
        (LinearMap.mulLeft R f).comp (polyExtend₃Aux₁ ζ x y))
      (fun f₁ f₂ y ↦ by
        apply TensorProduct.ext'
        intro g z
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.add_apply,
          polyExtend₃Aux₁, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
        ring)
      (fun a f y ↦ by
        apply TensorProduct.ext'
        intro g z
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply,
          polyExtend₃Aux₁, TensorProduct.lift.tmul, LinearMap.mk₂_apply, Polynomial.smul_eq_C_mul]
        ring)
      (fun f y₁ y₂ ↦ by
        apply TensorProduct.ext'
        intro g z
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.add_apply,
          polyExtend₃Aux₁, TensorProduct.lift.tmul, LinearMap.mk₂_apply, cochain_three_add_mid,
          map_add]
        ring)
      (fun a f y ↦ by
        apply TensorProduct.ext'
        intro g z
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply,
          polyExtend₃Aux₁, TensorProduct.lift.tmul, LinearMap.mk₂_apply, cochain_three_smul_mid,
          map_mul, Polynomial.smul_eq_C_mul]
        ring))

/-- Scalar extension of a `3`-cochain `ζ : ScalarThreeCochain R L` to `Polynomial R ⊗[R] L`,
sending `(f₁ ⊗ x₁, f₂ ⊗ x₂, f₃ ⊗ x₃)` to `f₁ * f₂ * f₃ * C (ζ ![x₁, x₂, x₃])`. -/
noncomputable def polyExtend₃ (ζ : ScalarThreeCochain R L) :
    (Polynomial R ⊗[R] L) →ₗ[R] (Polynomial R ⊗[R] L) →ₗ[R]
      (Polynomial R ⊗[R] L) →ₗ[R] Polynomial R :=
  TensorProduct.lift
    (LinearMap.mk₂ R (fun (f : Polynomial R) (x : L) ↦
        (LinearMap.llcomp R (Polynomial R ⊗[R] L) (Polynomial R) (Polynomial R)
          (LinearMap.mulLeft R f)).comp (polyExtend₃Aux₂ ζ x))
      (fun f₁ f₂ x ↦ by
        apply TensorProduct.ext'
        intro g y
        apply TensorProduct.ext'
        intro h z
        simp only [LinearMap.comp_apply, LinearMap.llcomp_apply, LinearMap.mulLeft_apply,
          LinearMap.add_apply, polyExtend₃Aux₂, polyExtend₃Aux₁, TensorProduct.lift.tmul,
          LinearMap.mk₂_apply]
        ring)
      (fun a f x ↦ by
        apply TensorProduct.ext'
        intro g y
        apply TensorProduct.ext'
        intro h z
        simp only [LinearMap.comp_apply, LinearMap.llcomp_apply, LinearMap.mulLeft_apply,
          LinearMap.smul_apply, polyExtend₃Aux₂, polyExtend₃Aux₁, TensorProduct.lift.tmul,
          LinearMap.mk₂_apply, Polynomial.smul_eq_C_mul]
        ring)
      (fun f x₁ x₂ ↦ by
        apply TensorProduct.ext'
        intro g y
        apply TensorProduct.ext'
        intro h z
        simp only [LinearMap.comp_apply, LinearMap.llcomp_apply, LinearMap.mulLeft_apply,
          LinearMap.add_apply, polyExtend₃Aux₂, polyExtend₃Aux₁, TensorProduct.lift.tmul,
          LinearMap.mk₂_apply, cochain_three_add_left, map_add]
        ring)
      (fun a f x ↦ by
        apply TensorProduct.ext'
        intro g y
        apply TensorProduct.ext'
        intro h z
        simp only [LinearMap.comp_apply, LinearMap.llcomp_apply, LinearMap.mulLeft_apply,
          LinearMap.smul_apply, polyExtend₃Aux₂, polyExtend₃Aux₁, TensorProduct.lift.tmul,
          LinearMap.mk₂_apply, cochain_three_smul_left, map_mul, Polynomial.smul_eq_C_mul]
        ring))

@[simp]
theorem polyExtend₃_tmul (ζ : ScalarThreeCochain R L) (f₁ f₂ f₃ : Polynomial R) (x₁ x₂ x₃ : L) :
    polyExtend₃ ζ (f₁ ⊗ₜ[R] x₁) (f₂ ⊗ₜ[R] x₂) (f₃ ⊗ₜ[R] x₃) =
      f₁ * f₂ * f₃ * C (ζ ![x₁, x₂, x₃]) := by
  simp only [polyExtend₃, polyExtend₃Aux₂, polyExtend₃Aux₁, TensorProduct.lift.tmul,
    LinearMap.mk₂_apply, LinearMap.comp_apply, LinearMap.llcomp_apply, LinearMap.mulLeft_apply]
  ring

private lemma polyExtend₃_zero (a b c : Polynomial R ⊗[R] L) :
    polyExtend₃ (0 : ScalarThreeCochain R L) a b c = 0 := by
  induction a using TensorProduct.inductionOn with
  | tmul f₁ x₁ =>
    induction b using TensorProduct.inductionOn with
    | tmul f₂ x₂ =>
      induction c using TensorProduct.inductionOn with
      | tmul f₃ x₃ => simp
      | add c₁ c₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | add b₁ b₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | add a₁ a₂ ih₁ ih₂ => simp [ih₁, ih₂]

private lemma polyExtend₃_add (ζ₁ ζ₂ : ScalarThreeCochain R L) (a b c : Polynomial R ⊗[R] L) :
    polyExtend₃ (ζ₁ + ζ₂) a b c = polyExtend₃ ζ₁ a b c + polyExtend₃ ζ₂ a b c := by
  induction a using TensorProduct.inductionOn with
  | tmul f₁ x₁ =>
    induction b using TensorProduct.inductionOn with
    | tmul f₂ x₂ =>
      induction c using TensorProduct.inductionOn with
      | tmul f₃ x₃ =>
        simp only [polyExtend₃_tmul, add_apply, map_add]
        ring
      | add c₁ c₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]; ring
    | add b₁ b₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]; ring
  | add a₁ a₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]; ring

private lemma polyExtend₃_smul (r : R) (ζ : ScalarThreeCochain R L)
    (a b c : Polynomial R ⊗[R] L) :
    polyExtend₃ (r • ζ) a b c = C r * polyExtend₃ ζ a b c := by
  induction a using TensorProduct.inductionOn with
  | tmul f₁ x₁ =>
    induction b using TensorProduct.inductionOn with
    | tmul f₂ x₂ =>
      induction c using TensorProduct.inductionOn with
      | tmul f₃ x₃ =>
        simp only [polyExtend₃_tmul, smul_apply, smul_eq_mul, map_mul]
        ring
      | add c₁ c₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, mul_add]
    | add b₁ b₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂, mul_add]
  | add a₁ a₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂, mul_add]

private lemma polyExtend₃_d₂Pos (φ : ScalarTwoCochain R L) (a b c : Polynomial R ⊗[R] L) :
    polyExtend₃ (d₂Pos R L φ) a b c =
      polyLift₂ φ ⁅a, b⁆ c - polyLift₂ φ ⁅a, c⁆ b + polyLift₂ φ ⁅b, c⁆ a := by
  induction a using TensorProduct.inductionOn with
  | tmul f₁ x₁ =>
    induction b using TensorProduct.inductionOn with
    | tmul f₂ x₂ =>
      induction c using TensorProduct.inductionOn with
      | tmul f₃ x₃ =>
        simp only [polyExtend₃_tmul, d₂Pos_apply, LieAlgebra.ExtendScalars.bracket_tmul,
          polyLift₂_tmul, map_add, map_sub]
        ring
      | add c₁ c₂ ih₁ ih₂ =>
        simp only [map_add, lie_add, LinearMap.add_apply, ih₁, ih₂]
        ring
    | add b₁ b₂ ih₁ ih₂ =>
      simp only [map_add, lie_add, add_lie, LinearMap.add_apply, ih₁, ih₂]
      ring
  | add a₁ a₂ ih₁ ih₂ =>
    simp only [map_add, add_lie, LinearMap.add_apply, ih₁, ih₂]
    ring

private noncomputable def polyDeriv : (Polynomial R ⊗[R] L) →ₗ[R] (Polynomial R ⊗[R] L) :=
  (Polynomial.derivative : Polynomial R →ₗ[R] Polynomial R).rTensor L

private lemma polyDeriv_tmul (f : Polynomial R) (x : L) :
    polyDeriv (f ⊗ₜ[R] x) = f.derivative ⊗ₜ[R] x := (rfl)

private lemma polyDeriv_lie (a b : Polynomial R ⊗[R] L) :
    polyDeriv ⁅a, b⁆ = ⁅polyDeriv a, b⁆ + ⁅a, polyDeriv b⁆ := by
  induction a using TensorProduct.inductionOn with
  | tmul f₁ x₁ =>
    induction b using TensorProduct.inductionOn with
    | tmul f₂ x₂ =>
      simp only [LieAlgebra.ExtendScalars.bracket_tmul, polyDeriv_tmul, Polynomial.derivative_mul,
        TensorProduct.add_tmul]
    | add b₁ b₂ ih₁ ih₂ =>
      simp only [lie_add, map_add, ih₁, ih₂]; abel
  | add a₁ a₂ ih₁ ih₂ =>
    simp only [add_lie, map_add, ih₁, ih₂]; abel

private lemma derivative_polyLift₂ (φ : ScalarTwoCochain R L) (a b : Polynomial R ⊗[R] L) :
    (polyLift₂ φ a b).derivative =
      polyLift₂ φ (polyDeriv a) b + polyLift₂ φ a (polyDeriv b) := by
  induction a using TensorProduct.inductionOn with
  | tmul f₁ x₁ =>
    induction b using TensorProduct.inductionOn with
    | tmul f₂ x₂ =>
      simp only [polyLift₂_tmul, polyDeriv_tmul, Polynomial.derivative_mul,
        Polynomial.derivative_C, mul_zero, add_zero]
      ring
    | add b₁ b₂ ih₁ ih₂ =>
      simp only [map_add, ih₁, ih₂]; ring
  | add a₁ a₂ ih₁ ih₂ =>
    simp only [map_add, LinearMap.add_apply, ih₁, ih₂]; ring

private noncomputable def polyEvalLin (r : R) : (Polynomial R ⊗[R] L) →ₗ[R] L :=
  (TensorProduct.lid R L).toLinearMap.comp ((Polynomial.aeval r).toLinearMap.rTensor L)

private lemma polyEvalLin_tmul (r : R) (f : Polynomial R) (x : L) :
    polyEvalLin r (f ⊗ₜ[R] x) = f.eval r • x := by
  simp [polyEvalLin]

private noncomputable def polyEvalLieHom (r : R) : (Polynomial R ⊗[R] L) →ₗ⁅R⁆ L where
  toLinearMap := polyEvalLin r
  map_lie' {a b} := by
    change polyEvalLin r ⁅a, b⁆ = ⁅polyEvalLin r a, polyEvalLin r b⁆
    induction a using TensorProduct.inductionOn with
    | tmul f₁ x₁ =>
      induction b using TensorProduct.inductionOn with
      | tmul f₂ x₂ =>
        rw [LieAlgebra.ExtendScalars.bracket_tmul, polyEvalLin_tmul, polyEvalLin_tmul,
          polyEvalLin_tmul, Polynomial.eval_mul, smul_lie, lie_smul, mul_smul]
      | add b₁ b₂ ih₁ ih₂ => simp [lie_add, map_add, ih₁, ih₂]
    | add a₁ a₂ ih₁ ih₂ => simp [add_lie, map_add, ih₁, ih₂]

private lemma polyEvalLieHom_tmul (r : R) (f : Polynomial R) (x : L) :
    polyEvalLieHom r (f ⊗ₜ[R] x) = f.eval r • x :=
  polyEvalLin_tmul r f x

private lemma eval_polyLift₂ (φ : ScalarTwoCochain R L) (r : R) (a b : Polynomial R ⊗[R] L) :
    (polyLift₂ φ a b).eval r = eval₂ φ (polyEvalLieHom r a) (polyEvalLieHom r b) := by
  induction a using TensorProduct.inductionOn with
  | tmul f₁ x₁ =>
    induction b using TensorProduct.inductionOn with
    | tmul f₂ x₂ =>
      simp only [polyLift₂_tmul, polyEvalLieHom_tmul, Polynomial.eval_mul, Polynomial.eval_C,
        eval₂_smul_left, eval₂_smul_right]
      ring
    | add b₁ b₂ ih₁ ih₂ =>
      simp only [map_add, Polynomial.eval_add, eval₂_add_right, ih₁, ih₂]
  | add a₁ a₂ ih₁ ih₂ =>
    simp only [map_add, LinearMap.add_apply, Polynomial.eval_add, eval₂_add_left, ih₁, ih₂]

private lemma coeff_polyLift₂_one_tmul (φ : ScalarTwoCochain R L) (g : L)
    (z : Polynomial R ⊗[R] L) (k : ℕ) :
    (polyLift₂ φ ((1 : Polynomial R) ⊗ₜ[R] g) z).coeff k =
      eval₂ φ g (TensorProduct.lid R L ((Polynomial.lcoeff R k).rTensor L z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul f y =>
    simp [polyLift₂_tmul, Polynomial.coeff_mul_C, eval₂_smul_right]
  | add z₁ z₂ ih₁ ih₂ =>
    simp [map_add, eval₂_add_right, ih₁, ih₂]

end PolyExtensions

/-! ### `ζ`-Compatibility and Restricted `3`-Cochains -/

section ZetaCompat

variable (p : ℕ) (R : Type u) [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]

/-- The `ζ`-compatibility defect polynomial sum for a `3`-cochain `ζ : ScalarThreeCochain R L`. -/
noncomputable def zetaCompatSum (ζ : ScalarThreeCochain R L) (g h₁ h₂ : L) : R :=
  let u : Polynomial R ⊗[R] L := (X : Polynomial R) ⊗ₜ[R] h₁ + (1 : Polynomial R) ⊗ₜ[R] h₂
  let g₀ : Polynomial R ⊗[R] L := (1 : Polynomial R) ⊗ₜ[R] g
  let h₁₀ : Polynomial R ⊗[R] L := (1 : Polynomial R) ⊗ₜ[R] h₁
  let Q : Polynomial R :=
    ∑ m ∈ Finset.range (p - 1),
      ((-1 : R) ^ m) •
        polyExtend₃ ζ (iterRightBracket g₀ u m) (iterRightBracket h₁₀ u (p - 2 - m)) u
  ∑ i ∈ Finset.Icc 1 (p - 1), (((i : ZMod p)⁻¹.val : ℕ) : R) * Q.coeff (i - 1)

/-- Explicit definition of `zetaCompatSum`. -/
theorem zetaCompatSum_def (ζ : ScalarThreeCochain R L) (g h₁ h₂ : L) :
    zetaCompatSum p R ζ g h₁ h₂ =
      let u : Polynomial R ⊗[R] L := (X : Polynomial R) ⊗ₜ[R] h₁ + (1 : Polynomial R) ⊗ₜ[R] h₂
      let g₀ : Polynomial R ⊗[R] L := (1 : Polynomial R) ⊗ₜ[R] g
      let h₁₀ : Polynomial R ⊗[R] L := (1 : Polynomial R) ⊗ₜ[R] h₁
      let Q : Polynomial R :=
        ∑ m ∈ Finset.range (p - 1),
          ((-1 : R) ^ m) •
            polyExtend₃ ζ (iterRightBracket g₀ u m) (iterRightBracket h₁₀ u (p - 2 - m)) u
      ∑ i ∈ Finset.Icc 1 (p - 1), (((i : ZMod p)⁻¹.val : ℕ) : R) * Q.coeff (i - 1) := (rfl)

@[simp]
theorem zetaCompatSum_zero (g h₁ h₂ : L) :
    zetaCompatSum p R (0 : ScalarThreeCochain R L) g h₁ h₂ = 0 := by
  rw [zetaCompatSum_def]
  simp [polyExtend₃_zero]

/-- Additivity of `zetaCompatSum` in `ζ`. -/
theorem zetaCompatSum_add (ζ₁ ζ₂ : ScalarThreeCochain R L) (g h₁ h₂ : L) :
    zetaCompatSum p R (ζ₁ + ζ₂) g h₁ h₂ =
      zetaCompatSum p R ζ₁ g h₁ h₂ + zetaCompatSum p R ζ₂ g h₁ h₂ := by
  simp only [zetaCompatSum_def, polyExtend₃_add, smul_add, Finset.sum_add_distrib,
    Polynomial.coeff_add, mul_add]

/-- Homogeneity of `zetaCompatSum` in `ζ`. -/
theorem zetaCompatSum_smul (a : R) (ζ : ScalarThreeCochain R L) (g h₁ h₂ : L) :
    zetaCompatSum p R (a • ζ) g h₁ h₂ = a * zetaCompatSum p R ζ g h₁ h₂ := by
  simp only [zetaCompatSum_def, polyExtend₃_smul, ← Polynomial.smul_eq_C_mul, smul_comm _ a,
    ← Finset.smul_sum, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Negation of `zetaCompatSum` in `ζ`. -/
theorem zetaCompatSum_neg (ζ : ScalarThreeCochain R L) (g h₁ h₂ : L) :
    zetaCompatSum p R (-ζ) g h₁ h₂ = -zetaCompatSum p R ζ g h₁ h₂ := by
  simpa using zetaCompatSum_smul p R (-1 : R) ζ g h₁ h₂

/-- Subtraction of `zetaCompatSum` in `ζ`. -/
theorem zetaCompatSum_sub (ζ₁ ζ₂ : ScalarThreeCochain R L) (g h₁ h₂ : L) :
    zetaCompatSum p R (ζ₁ - ζ₂) g h₁ h₂ =
      zetaCompatSum p R ζ₁ g h₁ h₂ - zetaCompatSum p R ζ₂ g h₁ h₂ := by
  rw [sub_eq_add_neg, zetaCompatSum_add, zetaCompatSum_neg, sub_eq_add_neg]

/-- Compatibility condition for a restricted `3`-cochain `(ζ, η)`: `η` is `R`-linear in its first
argument, `p`-homogeneous in its second argument, and satisfies
`η g (h₁ + h₂) = η g h₁ + η g h₂ - zetaCompatSum p R ζ g h₁ h₂`. -/
def IsZetaCompatible (ζ : ScalarThreeCochain R L) (η : L → L → R) : Prop :=
  (∀ g₁ g₂ h : L, η (g₁ + g₂) h = η g₁ h + η g₂ h) ∧
    (∀ (a : R) (g h : L), η (a • g) h = a * η g h) ∧
    (∀ (a : R) (g h : L), η g (a • h) = a ^ p * η g h) ∧
    (∀ g h₁ h₂ : L, η g (h₁ + h₂) = η g h₁ + η g h₂ - zetaCompatSum p R ζ g h₁ h₂)

@[simp]
theorem isZetaCompatible_iff (ζ : ScalarThreeCochain R L) (η : L → L → R) :
    IsZetaCompatible p R ζ η ↔
      (∀ g₁ g₂ h : L, η (g₁ + g₂) h = η g₁ h + η g₂ h) ∧
        (∀ (a : R) (g h : L), η (a • g) h = a * η g h) ∧
        (∀ (a : R) (g h : L), η g (a • h) = a ^ p * η g h) ∧
        (∀ g h₁ h₂ : L, η g (h₁ + h₂) = η g h₁ + η g h₂ - zetaCompatSum p R ζ g h₁ h₂) :=
  Iff.rfl

/-- A map `η : L → L → R` is `0`-compatible iff it is `R`-linear in the first slot and
Frobenius-semilinear in the second slot. -/
theorem isZetaCompatible_zero_iff [Fact p.Prime] [CharP R p] (η : L → L → R) :
    IsZetaCompatible p R (0 : ScalarThreeCochain R L) η ↔
      ∃ f : L →ₗ[R] FrobeniusHom p R L R, ∀ g h : L, f g h = η g h := by
  constructor
  · rintro ⟨hadd1, hsmul1, hsmul2, hadd2⟩
    refine ⟨{ toFun g :=
                { toFun := η g
                  map_add' := fun h₁ h₂ ↦ by simpa using hadd2 g h₁ h₂
                  map_smul' := fun a h ↦ by simpa [frobenius_def] using hsmul2 a g h }
              map_add' g₁ g₂ := by ext h; exact hadd1 g₁ g₂ h
              map_smul' a g := by ext h; exact hsmul1 a g h }, fun _ _ ↦ rfl⟩
  · rintro ⟨f, hf⟩
    refine ⟨fun g₁ g₂ h ↦ by simp [← hf], fun a g h ↦ by simp [← hf],
      fun a g h ↦ by rw [← hf, ← hf, frobeniusHom_smul_scalar],
      fun g h₁ h₂ ↦ by simp [← hf]⟩

private lemma IsZetaCompatible.add {ζ₁ ζ₂ : ScalarThreeCochain R L} {η₁ η₂ : L → L → R}
    (hη₁ : IsZetaCompatible p R ζ₁ η₁) (hη₂ : IsZetaCompatible p R ζ₂ η₂) :
    IsZetaCompatible p R (ζ₁ + ζ₂) (η₁ + η₂) := by
  refine ⟨fun g₁ g₂ h ↦ ?_, fun a g h ↦ ?_, fun a g h ↦ ?_, fun g h₁ h₂ ↦ ?_⟩
  · simp only [Pi.add_apply, hη₁.1, hη₂.1]; ring
  · simp only [Pi.add_apply, hη₁.2.1, hη₂.2.1]; ring
  · simp only [Pi.add_apply, hη₁.2.2.1, hη₂.2.2.1]; ring
  · simp only [Pi.add_apply, hη₁.2.2.2, hη₂.2.2.2, zetaCompatSum_add]; ring

private lemma IsZetaCompatible.smul (a : R) {ζ : ScalarThreeCochain R L} {η : L → L → R}
    (hη : IsZetaCompatible p R ζ η) :
    IsZetaCompatible p R (a • ζ) (a • η) := by
  refine ⟨fun g₁ g₂ h ↦ ?_, fun c g h ↦ ?_, fun c g h ↦ ?_, fun g h₁ h₂ ↦ ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, hη.1]; ring
  · simp only [Pi.smul_apply, smul_eq_mul, hη.2.1]; ring
  · simp only [Pi.smul_apply, smul_eq_mul, hη.2.2.1]; ring
  · simp only [Pi.smul_apply, smul_eq_mul, hη.2.2.2, zetaCompatSum_smul]; ring

private lemma IsZetaCompatible.neg {ζ : ScalarThreeCochain R L} {η : L → L → R}
    (hη : IsZetaCompatible p R ζ η) :
    IsZetaCompatible p R (-ζ) (-η) := by
  simpa using hη.smul p R (-1 : R)

variable (L)

/-- Restricted `3`-cochains `C^3_*(L; R)`: pairs `(ζ, η)` where `ζ` is an alternating scalar
`3`-cochain and `η : L → L → R` is `ζ`-compatible. -/
@[ext]
structure ThreeCochain where
  /-- The underlying ordinary alternating scalar `3`-cochain `ζ`. -/
  cochain : ScalarThreeCochain R L
  /-- The companion `ζ`-compatible map `η : L → L → R`. -/
  map : L → L → R
  /-- Compatibility condition relating `cochain` and `map`. -/
  compat : IsZetaCompatible p R cochain map

instance instZeroThreeCochain : Zero (ThreeCochain p R L) :=
  ⟨⟨0, 0, by simp [IsZetaCompatible]⟩⟩

instance instAddThreeCochain : Add (ThreeCochain p R L) :=
  ⟨fun x y ↦ ⟨x.cochain + y.cochain, x.map + y.map, by exact x.compat.add p R y.compat⟩⟩

instance instNegThreeCochain : Neg (ThreeCochain p R L) :=
  ⟨fun x ↦ ⟨-x.cochain, -x.map, by exact x.compat.neg p R⟩⟩

instance instSubThreeCochain : Sub (ThreeCochain p R L) :=
  ⟨fun x y ↦ ⟨x.cochain - y.cochain, x.map - y.map, by
    rw [sub_eq_add_neg, sub_eq_add_neg]; exact x.compat.add p R (y.compat.neg p R)⟩⟩

instance instSMulThreeCochain : SMul R (ThreeCochain p R L) :=
  ⟨fun a x ↦ ⟨a • x.cochain, a • x.map, by exact x.compat.smul p R a⟩⟩

instance instAddCommGroupThreeCochain : AddCommGroup (ThreeCochain p R L) where
  add_assoc a b c :=
    ThreeCochain.ext (add_assoc a.cochain b.cochain c.cochain) (add_assoc a.map b.map c.map)
  zero_add a := ThreeCochain.ext (zero_add a.cochain) (zero_add a.map)
  add_zero a := ThreeCochain.ext (add_zero a.cochain) (add_zero a.map)
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm a b := ThreeCochain.ext (add_comm a.cochain b.cochain) (add_comm a.map b.map)
  neg_add_cancel a := ThreeCochain.ext (neg_add_cancel a.cochain) (neg_add_cancel a.map)
  sub_eq_add_neg a b :=
    ThreeCochain.ext (sub_eq_add_neg a.cochain b.cochain) (sub_eq_add_neg a.map b.map)

instance instModuleThreeCochain : Module R (ThreeCochain p R L) where
  one_smul x := ThreeCochain.ext (one_smul R x.cochain) (one_smul R x.map)
  mul_smul a b x := ThreeCochain.ext (mul_smul a b x.cochain) (mul_smul a b x.map)
  smul_zero a := ThreeCochain.ext (smul_zero a) (smul_zero a)
  smul_add a x y := ThreeCochain.ext (smul_add a x.cochain y.cochain) (smul_add a x.map y.map)
  add_smul a b x := ThreeCochain.ext (add_smul a b x.cochain) (add_smul a b x.map)
  zero_smul x := ThreeCochain.ext (zero_smul R x.cochain) (zero_smul R x.map)

variable {p R L}

@[simp] theorem ThreeCochain.zero_cochain : (0 : ThreeCochain p R L).cochain = 0 := (rfl)

@[simp] theorem ThreeCochain.zero_map : (0 : ThreeCochain p R L).map = 0 := (rfl)

@[simp] theorem ThreeCochain.add_cochain (x y : ThreeCochain p R L) :
    (x + y).cochain = x.cochain + y.cochain := (rfl)

@[simp] theorem ThreeCochain.add_map (x y : ThreeCochain p R L) :
    (x + y).map = x.map + y.map := (rfl)

@[simp] theorem ThreeCochain.neg_cochain (x : ThreeCochain p R L) :
    (-x).cochain = -x.cochain := (rfl)

@[simp] theorem ThreeCochain.neg_map (x : ThreeCochain p R L) : (-x).map = -x.map := (rfl)

@[simp] theorem ThreeCochain.sub_cochain (x y : ThreeCochain p R L) :
    (x - y).cochain = x.cochain - y.cochain := (rfl)

@[simp] theorem ThreeCochain.sub_map (x y : ThreeCochain p R L) :
    (x - y).map = x.map - y.map := (rfl)

@[simp] theorem ThreeCochain.smul_cochain (a : R) (x : ThreeCochain p R L) :
    (a • x).cochain = a • x.cochain := (rfl)

@[simp] theorem ThreeCochain.smul_map (a : R) (x : ThreeCochain p R L) :
    (a • x).map = a • x.map := (rfl)

variable (p R L)

/-- Forgetful projection `C^3_*(L; R) → C^3(L; R)` sending `(ζ, η) ↦ ζ`. -/
def ThreeCochain.fst : ThreeCochain p R L →ₗ[R] ScalarThreeCochain R L where
  toFun x := x.cochain
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem ThreeCochain.fst_apply (x : ThreeCochain p R L) :
    ThreeCochain.fst p R L x = x.cochain := (rfl)

end ZetaCompat

section ZetaCompatSmallPrimes

variable (R : Type u) [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]

/-- Evaluation of `zetaCompatSum` at `p = 2`: `zetaCompatSum 2 R ζ g h₁ h₂ = ζ ![g, h₁, h₂]`. -/
theorem zetaCompatSum_two [CharP R 2] (ζ : ScalarThreeCochain R L) (g h₁ h₂ : L) :
    zetaCompatSum 2 R ζ g h₁ h₂ = ζ ![g, h₁, h₂] := by
  rw [zetaCompatSum_def]
  have hdiag : ζ ![g, h₁, h₁] = 0 :=
    ζ.map_eq_zero_of_eq ![g, h₁, h₁] (i := 1) (j := 2) rfl (by decide)
  simp [hdiag]

end ZetaCompatSmallPrimes

/-! ### Hockey-Stick Telescoping Helpers and Restricted Differentials -/

section RestrictedDifferentials

private lemma iterRightBracket_lie_leibniz {M : Type*} [LieRing M] (u x y : M) :
    ∀ a : ℕ, iterRightBracket ⁅x, y⁆ u a =
      ∑ r ∈ Finset.range (a + 1),
        (a.choose r) • ⁅iterRightBracket x u r, iterRightBracket y u (a - r)⁆
  | 0 => by simp
  | a + 1 => by
    rw [iterRightBracket_succ, iterRightBracket_lie_leibniz u x y a, sum_lie]
    have hstep : ∀ r ∈ Finset.range (a + 1),
        ⁅(a.choose r) • ⁅iterRightBracket x u r, iterRightBracket y u (a - r)⁆, u⁆ =
          (a.choose r) • ⁅iterRightBracket x u (r + 1), iterRightBracket y u (a - r)⁆ +
          (a.choose r) • ⁅iterRightBracket x u r, iterRightBracket y u (a - r + 1)⁆ := by
      intro r _
      rw [nsmul_lie, ← nsmul_add]
      congr 1
      rw [iterRightBracket_succ, iterRightBracket_succ]
      have hjac := leibniz_lie u (iterRightBracket x u r) (iterRightBracket y u (a - r))
      rw [← lie_skew u ⁅iterRightBracket x u r, iterRightBracket y u (a - r)⁆,
        ← lie_skew u (iterRightBracket x u r), ← lie_skew u (iterRightBracket y u (a - r)),
        neg_lie, lie_neg, ← neg_add] at hjac
      exact neg_injective hjac
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ'
      (fun r ↦ ((a + 1).choose r) • ⁅iterRightBracket x u r, iterRightBracket y u (a + 1 - r)⁆),
      Finset.sum_range_succ'
        (fun r ↦ (a.choose r) • ⁅iterRightBracket x u r, iterRightBracket y u (a - r + 1)⁆),
      Finset.sum_range_succ
        (fun r ↦ (a.choose r) • ⁅iterRightBracket x u (r + 1), iterRightBracket y u (a - r)⁆)]
    simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.choose_self, Nat.sub_self, one_nsmul]
    rw [Finset.sum_range_succ
      (fun r ↦ ((a + 1).choose (r + 1)) •
        ⁅iterRightBracket x u (r + 1), iterRightBracket y u (a + 1 - (r + 1))⁆)]
    simp only [Nat.choose_self, Nat.sub_self, one_nsmul]
    have hmid :
        (∑ r ∈ Finset.range a,
          (a.choose r) • ⁅iterRightBracket x u (r + 1), iterRightBracket y u (a - r)⁆) +
        (∑ r ∈ Finset.range a,
          (a.choose (r + 1)) •
            ⁅iterRightBracket x u (r + 1), iterRightBracket y u (a - (r + 1) + 1)⁆) =
        ∑ r ∈ Finset.range a,
          ((a + 1).choose (r + 1)) •
            ⁅iterRightBracket x u (r + 1), iterRightBracket y u (a + 1 - (r + 1))⁆ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [show a - (r + 1) + 1 = a - r by omega, show a + 1 - (r + 1) = a - r by omega,
        ← add_nsmul, Nat.choose_succ_succ]
    rw [← add_assoc, add_right_comm _ (⁅iterRightBracket x u (a + 1), iterRightBracket y u 0⁆),
      hmid]

private lemma polyDeriv_iterRightBracket {R : Type u} [CommRing R] {L : Type v} [LieRing L]
    [LieAlgebra R L] (g h₁ h₂ : L) :
    let u : Polynomial R ⊗[R] L := (X : Polynomial R) ⊗ₜ[R] h₁ + (1 : Polynomial R) ⊗ₜ[R] h₂
    let g₀ : Polynomial R ⊗[R] L := (1 : Polynomial R) ⊗ₜ[R] g
    let h₁₀ : Polynomial R ⊗[R] L := (1 : Polynomial R) ⊗ₜ[R] h₁
    ∀ n : ℕ, polyDeriv (iterRightBracket g₀ u n) =
      ∑ j ∈ Finset.range n,
        iterRightBracket ⁅iterRightBracket g₀ u j, h₁₀⁆ u (n - 1 - j) := by
  intro u g₀ h₁₀ n
  have hdu : polyDeriv u = h₁₀ := by
    simp [u, h₁₀, polyDeriv_tmul]
  have hdg : polyDeriv g₀ = 0 := by
    simp [g₀, polyDeriv_tmul]
  induction n with
  | zero => simp [hdg]
  | succ n ih =>
    rw [iterRightBracket_succ, polyDeriv_lie, ih, hdu, sum_lie, Finset.sum_range_succ,
      Nat.add_sub_cancel, Nat.sub_self, iterRightBracket_zero]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [show n - j = n - 1 - j + 1 by omega, iterRightBracket_succ]

private lemma hockey_stick_choose (k m : ℕ) :
    ∑ s ∈ Finset.range (m + 1), (k + s).choose s = (k + m + 1).choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show k + (m + 1) = k + m + 1 by omega, ← Nat.choose_succ_succ]

private lemma sum_choose_hockey_stick {n m : ℕ} (hm : m < n) :
    ∑ j ∈ Finset.range (m + 1), (n - 1 - j).choose (m - j) = n.choose m := by
  have href := Finset.sum_range_reflect (fun j ↦ (n - 1 - j).choose (m - j)) (m + 1)
  rw [← href]
  have hcongr :
      ∑ s ∈ Finset.range (m + 1), (n - 1 - (m + 1 - 1 - s)).choose (m - (m + 1 - 1 - s)) =
        ∑ s ∈ Finset.range (m + 1), ((n - 1 - m) + s).choose s := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_range] at hs
    rw [show m + 1 - 1 - s = m - s by omega, show n - 1 - (m - s) = (n - 1 - m) + s by omega,
      show m - (m - s) = s by omega]
  rw [hcongr, hockey_stick_choose, show n - 1 - m + m + 1 = n by omega]

private lemma iterRightBracket_add {M : Type*} [LieRing M] (g u : M) (j r : ℕ) :
    iterRightBracket (iterRightBracket g u j) u r = iterRightBracket g u (j + r) := by
  induction r with
  | zero => simp
  | succ r ih => rw [iterRightBracket_succ, ih, ← Nat.add_assoc, iterRightBracket_succ]

private lemma polyDeriv_iterRightBracket_pred_prime (p : ℕ) (R : Type u) [Fact p.Prime]
    [CommRing R] [CharP R p] {L : Type v} [LieRing L] [LieAlgebra R L] (g h₁ h₂ : L) :
    let u : Polynomial R ⊗[R] L := (X : Polynomial R) ⊗ₜ[R] h₁ + (1 : Polynomial R) ⊗ₜ[R] h₂
    let g₀ : Polynomial R ⊗[R] L := (1 : Polynomial R) ⊗ₜ[R] g
    let h₁₀ : Polynomial R ⊗[R] L := (1 : Polynomial R) ⊗ₜ[R] h₁
    polyDeriv (iterRightBracket g₀ u (p - 1)) =
      ∑ m ∈ Finset.range (p - 1),
        ((-1 : R) ^ m) • ⁅iterRightBracket g₀ u m, iterRightBracket h₁₀ u (p - 2 - m)⁆ := by
  intro u g₀ h₁₀
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set n := p - 1
  have hn : 1 ≤ n := by omega
  have h1 : polyDeriv (iterRightBracket g₀ u n) =
      ∑ j ∈ Finset.range n, ∑ r ∈ Finset.range (n - j),
        ((n - 1 - j).choose r) •
          ⁅iterRightBracket g₀ u (j + r), iterRightBracket h₁₀ u (n - 1 - j - r)⁆ := by
    rw [polyDeriv_iterRightBracket]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [iterRightBracket_lie_leibniz, show n - 1 - j + 1 = n - j by omega]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [iterRightBracket_add]
  have h2 :
      (∑ j ∈ Finset.range n, ∑ r ∈ Finset.range (n - j),
        ((n - 1 - j).choose r) •
          ⁅iterRightBracket g₀ u (j + r), iterRightBracket h₁₀ u (n - 1 - j - r)⁆) =
      ∑ j ∈ Finset.range n, ∑ m ∈ Finset.range n,
        if j ≤ m then
          ((n - 1 - j).choose (m - j)) •
            ⁅iterRightBracket g₀ u m, iterRightBracket h₁₀ u (n - 1 - m)⁆
        else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    symm
    have hsplit :
        (∑ m ∈ Finset.range n,
          if j ≤ m then
            ((n - 1 - j).choose (m - j)) •
              ⁅iterRightBracket g₀ u m, iterRightBracket h₁₀ u (n - 1 - m)⁆
          else 0) =
        (∑ m ∈ Finset.range j,
          if j ≤ m then
            ((n - 1 - j).choose (m - j)) •
              ⁅iterRightBracket g₀ u m, iterRightBracket h₁₀ u (n - 1 - m)⁆
          else 0) +
        (∑ r ∈ Finset.range (n - j),
          if j ≤ j + r then
            ((n - 1 - j).choose (j + r - j)) •
              ⁅iterRightBracket g₀ u (j + r), iterRightBracket h₁₀ u (n - 1 - (j + r))⁆
          else 0) := by
      have hrange : Finset.range n = Finset.range (j + (n - j)) := by congr 1; omega
      rw [hrange, Finset.sum_range_add]
    rw [hsplit]
    have hzero : ∑ m ∈ Finset.range j,
        (if j ≤ m then
          ((n - 1 - j).choose (m - j)) •
            ⁅iterRightBracket g₀ u m, iterRightBracket h₁₀ u (n - 1 - m)⁆
        else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      rw [Finset.mem_range] at hm
      simp [show ¬ j ≤ m by omega]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [show n - 1 - (j + r) = n - 1 - j - r by omega]
  rw [h1, h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  have hinner :
      (∑ j ∈ Finset.range n,
        if j ≤ m then
          ((n - 1 - j).choose (m - j)) •
            ⁅iterRightBracket g₀ u m, iterRightBracket h₁₀ u (n - 1 - m)⁆
        else 0) =
      (∑ j ∈ Finset.range (m + 1), (n - 1 - j).choose (m - j)) •
        ⁅iterRightBracket g₀ u m, iterRightBracket h₁₀ u (n - 1 - m)⁆ := by
    have hsplit :
        (∑ j ∈ Finset.range n,
          if j ≤ m then
            ((n - 1 - j).choose (m - j)) •
              ⁅iterRightBracket g₀ u m, iterRightBracket h₁₀ u (n - 1 - m)⁆
          else 0) =
        (∑ j ∈ Finset.range (m + 1),
          if j ≤ m then
            ((n - 1 - j).choose (m - j)) •
              ⁅iterRightBracket g₀ u m, iterRightBracket h₁₀ u (n - 1 - m)⁆
          else 0) +
        (∑ j ∈ Finset.range (n - (m + 1)),
          if m + 1 + j ≤ m then
            ((n - 1 - (m + 1 + j)).choose (m - (m + 1 + j))) •
              ⁅iterRightBracket g₀ u m, iterRightBracket h₁₀ u (n - 1 - m)⁆
          else 0) := by
      have hrange : Finset.range n = Finset.range ((m + 1) + (n - (m + 1))) := by congr 1; omega
      rw [hrange, Finset.sum_range_add]
    rw [hsplit]
    have hzero : ∑ j ∈ Finset.range (n - (m + 1)),
        (if m + 1 + j ≤ m then
          ((n - 1 - (m + 1 + j)).choose (m - (m + 1 + j))) •
            ⁅iterRightBracket g₀ u m, iterRightBracket h₁₀ u (n - 1 - m)⁆
        else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      simp [show ¬ m + 1 + j ≤ m by omega]
    rw [hzero, add_zero, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    simp [show j ≤ m by omega]
  rw [hinner, sum_choose_hockey_stick hm, ← Nat.cast_smul_eq_nsmul R,
    choose_pred_prime_cast (p := p) R (by omega : m ≤ p - 1)]
  rfl

private def rightIterCoeff {L : Type v} [LieRing L] (g h₁ h₂ : L) : ℕ → ℕ → L
  | 0, 0 => g
  | 0, _ + 1 => 0
  | m + 1, k =>
      (if 0 < k then ⁅rightIterCoeff g h₁ h₂ m (k - 1), h₁⁆ else 0) +
        (if k ≤ m then ⁅rightIterCoeff g h₁ h₂ m k, h₂⁆ else 0)

private lemma rightIterCoeff_eq_zero_of_lt {L : Type v} [LieRing L] (g h₁ h₂ : L) :
    ∀ {m k : ℕ}, m < k → rightIterCoeff g h₁ h₂ m k = 0
  | 0, 0, h => absurd h (lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | m + 1, k, h => by
    simp only [rightIterCoeff, show 0 < k by omega, show ¬ k ≤ m by omega, ↓reduceIte,
      rightIterCoeff_eq_zero_of_lt g h₁ h₂ (by omega : m < k - 1), zero_lie, add_zero]

private lemma rightIterCoeff_diag {L : Type v} [LieRing L] (g h₁ h₂ : L) :
    ∀ m : ℕ, rightIterCoeff g h₁ h₂ m m = iterRightBracket g h₁ m
  | 0 => by simp [rightIterCoeff]
  | m + 1 => by
    simp only [rightIterCoeff, Nat.succ_pos, show ¬ m + 1 ≤ m by omega, ↓reduceIte,
      Nat.add_sub_cancel, add_zero, iterRightBracket_succ, rightIterCoeff_diag g h₁ h₂ m]

private lemma iterRightBracket_poly_expand {R : Type u} [CommRing R] {L : Type v} [LieRing L]
    [LieAlgebra R L] (g h₁ h₂ : L) :
    let u : Polynomial R ⊗[R] L := (X : Polynomial R) ⊗ₜ[R] h₁ + (1 : Polynomial R) ⊗ₜ[R] h₂
    let g₀ : Polynomial R ⊗[R] L := (1 : Polynomial R) ⊗ₜ[R] g
    ∀ m : ℕ, iterRightBracket g₀ u m =
      ∑ j ∈ Finset.range (m + 1), ((X : Polynomial R) ^ j) ⊗ₜ[R] rightIterCoeff g h₁ h₂ m j := by
  intro u g₀ m
  induction m with
  | zero => simp [g₀, rightIterCoeff]
  | succ m ih =>
    rw [iterRightBracket_succ, ih, sum_lie]
    have hstep : ∀ j ∈ Finset.range (m + 1),
        ⁅((X : Polynomial R) ^ j) ⊗ₜ[R] rightIterCoeff g h₁ h₂ m j, u⁆ =
          ((X : Polynomial R) ^ (j + 1)) ⊗ₜ[R] ⁅rightIterCoeff g h₁ h₂ m j, h₁⁆ +
            ((X : Polynomial R) ^ j) ⊗ₜ[R] ⁅rightIterCoeff g h₁ h₂ m j, h₂⁆ := by
      intro j _
      simp only [u, lie_add, LieAlgebra.ExtendScalars.bracket_tmul, mul_one, pow_succ]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ'
        (fun k ↦ ((X : Polynomial R) ^ k) ⊗ₜ[R] rightIterCoeff g h₁ h₂ (m + 1) k),
      Finset.sum_range_succ'
        (fun k ↦ ((X : Polynomial R) ^ k) ⊗ₜ[R] ⁅rightIterCoeff g h₁ h₂ m k, h₂⁆),
      show ∑ k ∈ Finset.range m,
          ((X : Polynomial R) ^ (k + 1)) ⊗ₜ[R] ⁅rightIterCoeff g h₁ h₂ m (k + 1), h₂⁆ =
        ∑ k ∈ Finset.range (m + 1),
          ((X : Polynomial R) ^ (k + 1)) ⊗ₜ[R] ⁅rightIterCoeff g h₁ h₂ m (k + 1), h₂⁆ by
        rw [Finset.sum_range_succ, rightIterCoeff_eq_zero_of_lt g h₁ h₂ (Nat.lt_succ_self m),
          zero_lie, TensorProduct.tmul_zero, add_zero]]
    simp only [rightIterCoeff, lt_self_iff_false, ↓reduceIte, zero_add, Nat.zero_le,
      add_tsub_cancel_right]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    by_cases hkm : k = m
    · subst hkm
      simp [rightIterCoeff_eq_zero_of_lt g h₁ h₂ (Nat.lt_succ_self k)]
    · simp [show k + 1 ≤ m by omega, TensorProduct.tmul_add]

/-! #### Induced Maps `ind₁`, `ind₂`, and Restricted Differentials `d₁Star`, `d₂Star` -/

variable (p : ℕ) (R : Type u) [CommRing R]
  {L : Type v} [LieRing L] [LieAlgebra R L] [TauCeti.RestrictedLieAlgebra R L p]

/-- Induced `p`-map functional `ind₁ ψ g = ψ(g^[p])` for a scalar `1`-cochain `ψ`. -/
def ind₁ (ψ : ScalarOneCochain R L) (g : L) : R :=
  toDual R L ψ (TauCeti.RestrictedLieAlgebra.pMap R p g)

/-- Explicit definition of `ind₁`. -/
theorem ind₁_def (ψ : ScalarOneCochain R L) (g : L) :
    ind₁ p R ψ g = toDual R L ψ (TauCeti.RestrictedLieAlgebra.pMap R p g) := (rfl)

/-- Induced companion map `ind₂ φ g h = φ(g, h^[p]) - φ([g, h, ..., h], h)` for a scalar
`2`-cochain `φ`. -/
def ind₂ (φ : ScalarTwoCochain R L) (g h : L) : R :=
  eval₂ φ g (TauCeti.RestrictedLieAlgebra.pMap R p h) -
    eval₂ φ (iterRightBracket g h (p - 1)) h

/-- Explicit definition of `ind₂`. -/
theorem ind₂_def (φ : ScalarTwoCochain R L) (g h : L) :
    ind₂ p R φ g h =
      eval₂ φ g (TauCeti.RestrictedLieAlgebra.pMap R p h) -
        eval₂ φ (iterRightBracket g h (p - 1)) h := (rfl)

@[simp]
theorem ind₂_zero (g h : L) : ind₂ p R (0 : ScalarTwoCochain R L) g h = 0 := by
  simp [ind₂_def]

/-- Additivity of `ind₂` in `φ`. -/
theorem ind₂_add (φ₁ φ₂ : ScalarTwoCochain R L) (g h : L) :
    ind₂ p R (φ₁ + φ₂) g h = ind₂ p R φ₁ g h + ind₂ p R φ₂ g h := by
  simp only [ind₂_def, eval₂_add]; ring

/-- Homogeneity of `ind₂` in `φ`. -/
theorem ind₂_smul (a : R) (φ : ScalarTwoCochain R L) (g h : L) :
    ind₂ p R (a • φ) g h = a * ind₂ p R φ g h := by
  simp only [ind₂_def, eval₂_smul]; ring

variable [Fact p.Prime] [CharP R p]

/-- `ind₁ p R ψ` is `(d₁Pos R L ψ)`-compatible for every scalar `1`-cochain `ψ`. -/
theorem isPhiCompatible_ind₁ (ψ : ScalarOneCochain R L) :
    IsPhiCompatible p R (d₁Pos R L ψ) (ind₁ p R ψ) := by
  rw [isPhiCompatible_iff]
  refine ⟨fun a g ↦ ?_, fun g h ↦ ?_⟩
  · rw [ind₁_def, ind₁_def, TauCeti.RestrictedLieAlgebra.pMap_smul, map_smul, smul_eq_mul]
  · rw [ind₁_def, ind₁_def, ind₁_def, TauCeti.RestrictedLieAlgebra.pMap_add, map_add, map_add,
      phiCompatSum_d₁Pos]

variable (L)

/-- The degree-`1` restricted Chevalley--Eilenberg differential
`d^1_* : C^1(L; R) →ₗ[R] C^2_*(L; R)`, sending `ψ ↦ (d₁Pos ψ, ind₁ ψ)`. -/
def d₁Star : ScalarOneCochain R L →ₗ[R] TwoCochain p R L where
  toFun ψ := ⟨d₁Pos R L ψ, ind₁ p R ψ, isPhiCompatible_ind₁ p R ψ⟩
  map_add' ψ₁ ψ₂ := by
    ext x y
    · simp
    · simp [ind₁_def]
  map_smul' a ψ := by
    ext x y
    · simp
    · simp [ind₁_def]

variable {L}

@[simp]
theorem d₁Star_cochain (ψ : ScalarOneCochain R L) :
    (d₁Star p R L ψ).cochain = d₁Pos R L ψ := (rfl)

@[simp]
theorem d₁Star_map (ψ : ScalarOneCochain R L) :
    (d₁Star p R L ψ).map = ind₁ p R ψ := (rfl)

/-- `ind₂` vanishes on every exact `2`-cochain `d₁Pos R L ψ`. -/
@[simp]
theorem ind₂_d₁Pos (ψ : ScalarOneCochain R L) (g h : L) :
    ind₂ p R (d₁Pos R L ψ) g h = 0 := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have had : ((LieAlgebra.ad R L h) ^ p) g = ⁅TauCeti.RestrictedLieAlgebra.pMap R p h, g⁆ := by
    simpa [LieAlgebra.ad_apply] using
      (LinearMap.congr_fun (TauCeti.RestrictedLieAlgebra.ad_pMap (R := R) (p := p) h) g).symm
  rw [ind₂_def, eval₂_d₁Pos, eval₂_d₁Pos, ← iterRightBracket_succ, Nat.sub_add_cancel hp1,
    iterRightBracket_eq_neg_one_pow_ad_pow R g h p, neg_one_pow_prime (p := p) R, neg_one_smul,
    had, ← lie_skew g (TauCeti.RestrictedLieAlgebra.pMap R p h), sub_self]

/-- **Compatibility of `ind₂` with `d₂Pos`**: for every scalar `2`-cochain `φ`, the pair
`(d₂Pos R L φ, ind₂ p R φ)` is `ζ`-compatible. -/
theorem isZetaCompatible_ind₂ (φ : ScalarTwoCochain R L) :
    IsZetaCompatible p R (d₂Pos R L φ) (ind₂ p R φ) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  refine ⟨fun g₁ g₂ h ↦ ?_, fun a g h ↦ ?_, fun a g h ↦ ?_, fun g h₁ h₂ ↦ ?_⟩
  · simp only [ind₂_def, eval₂_add_left, iterRightBracket_add_left]; ring
  · simp only [ind₂_def, eval₂_smul_left, iterRightBracket_smul_left]; ring
  · simp only [ind₂_def, TauCeti.RestrictedLieAlgebra.pMap_smul, eval₂_smul_right,
      iterRightBracket_smul_right, eval₂_smul_left]
    rw [show a * (a ^ (p - 1) * eval₂ φ (iterRightBracket g h (p - 1)) h) =
        a ^ p * eval₂ φ (iterRightBracket g h (p - 1)) h by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp.one_lt.le]]
    ring
  · set u : Polynomial R ⊗[R] L := (X : Polynomial R) ⊗ₜ[R] h₁ + (1 : Polynomial R) ⊗ₜ[R] h₂
    set g₀ : Polynomial R ⊗[R] L := (1 : Polynomial R) ⊗ₜ[R] g
    set h₁₀ : Polynomial R ⊗[R] L := (1 : Polynomial R) ⊗ₜ[R] h₁
    set P : Polynomial R := polyLift₂ φ (iterRightBracket g₀ u (p - 1)) u
    set Q : Polynomial R :=
      ∑ m ∈ Finset.range (p - 1),
        ((-1 : R) ^ m) •
          polyExtend₃ (d₂Pos R L φ)
            (iterRightBracket g₀ u m) (iterRightBracket h₁₀ u (p - 2 - m)) u
    set Rpoly : Polynomial R := polyLift₂ φ g₀ (iterRightBracket h₁₀ u (p - 1))
    -- Step 1: P' - Rpoly = Q via telescoping + hockey-stick derivative
    have hPderiv : P.derivative =
        (∑ m ∈ Finset.range (p - 1),
          ((-1 : R) ^ m) •
            polyLift₂ φ ⁅iterRightBracket g₀ u m, iterRightBracket h₁₀ u (p - 2 - m)⁆ u) +
          polyLift₂ φ (iterRightBracket g₀ u (p - 1)) h₁₀ := by
      have hdu : polyDeriv u = h₁₀ := by simp [u, h₁₀, polyDeriv_tmul]
      rw [show P.derivative = polyLift₂ φ (polyDeriv (iterRightBracket g₀ u (p - 1))) u +
          polyLift₂ φ (iterRightBracket g₀ u (p - 1)) (polyDeriv u) from
        derivative_polyLift₂ φ _ _, hdu, polyDeriv_iterRightBracket_pred_prime p R g h₁ h₂,
        map_sum, LinearMap.sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [map_smul, u, g₀, h₁₀]
    have hQeq : Q = P.derivative - Rpoly := by
      set T : ℕ → Polynomial R :=
        fun k ↦ polyLift₂ φ (iterRightBracket g₀ u k) (iterRightBracket h₁₀ u (p - 1 - k))
      have hQexpand : Q =
          (∑ m ∈ Finset.range (p - 1),
            ((-1 : R) ^ m) •
              polyLift₂ φ ⁅iterRightBracket g₀ u m, iterRightBracket h₁₀ u (p - 2 - m)⁆ u) +
          (∑ m ∈ Finset.range (p - 1),
            (((-1 : R) ^ (m + 1)) • T (m + 1) - ((-1 : R) ^ m) • T m)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_range] at hm
        rw [polyExtend₃_d₂Pos, smul_add, smul_sub]
        have h2 : iterRightBracket g₀ u (m + 1) = ⁅iterRightBracket g₀ u m, u⁆ :=
          iterRightBracket_succ g₀ u m
        have h3 : iterRightBracket h₁₀ u (p - 1 - m) = ⁅iterRightBracket h₁₀ u (p - 2 - m), u⁆ := by
          rw [show p - 1 - m = p - 2 - m + 1 by omega, iterRightBracket_succ]
        have h4 : p - 1 - (m + 1) = p - 2 - m := by omega
        have hskew :
            polyLift₂ φ ⁅iterRightBracket h₁₀ u (p - 2 - m), u⁆ (iterRightBracket g₀ u m) =
              -T m := by
          rw [← h3, polyLift₂_skew]
        have hmid :
            polyLift₂ φ ⁅iterRightBracket g₀ u m, u⁆ (iterRightBracket h₁₀ u (p - 2 - m)) =
              T (m + 1) := by
          rw [← h2, ← h4]
        rw [hmid, hskew, smul_neg, pow_succ', neg_one_mul, neg_smul]
        abel
      have htele :
          ∑ m ∈ Finset.range (p - 1),
            (((-1 : R) ^ (m + 1)) • T (m + 1) - ((-1 : R) ^ m) • T m) =
          T (p - 1) - T 0 := by
        rw [Finset.sum_range_sub (fun k ↦ ((-1 : R) ^ k) • T k) (p - 1),
          neg_one_pow_pred_prime (p := p) R, pow_zero, one_smul, one_smul]
      rw [hQexpand, htele, hPderiv]
      have hTp : T (p - 1) = polyLift₂ φ (iterRightBracket g₀ u (p - 1)) h₁₀ := by
        simp [T]
      have hT0 : T 0 = Rpoly := by
        simp [T, Rpoly]
      rw [hTp, hT0]
      abel
    -- Step 2: Coefficient of Rpoly at k is eval₂ φ g (jacobsonCoeff h₁ h₂ (p - 1) k)
    have hRcoeff : ∀ k : ℕ,
        Rpoly.coeff k = eval₂ φ g (TauCeti.LieAlgebra.jacobsonCoeff h₁ h₂ (p - 1) k) := by
      intro k
      have hrad : iterRightBracket h₁₀ u (p - 1) =
          ((LieAlgebra.ad (Polynomial R) (Polynomial R ⊗[R] L) u) ^ (p - 1)) h₁₀ := by
        rw [iterRightBracket_eq_neg_one_pow_ad_pow (Polynomial R) h₁₀ u (p - 1)]
        have h1 : (-1 : Polynomial R) ^ (p - 1) = 1 := by
          rw [← map_one C, ← map_neg C, ← map_pow C, neg_one_pow_pred_prime (p := p) R, map_one]
        rw [h1, one_smul]
      rw [show Rpoly = polyLift₂ φ g₀ (iterRightBracket h₁₀ u (p - 1)) from rfl, hrad,
        coeff_polyLift₂_one_tmul, LieAlgebra.lid_rTensor_lcoeff_ad_pow]
    -- Step 3: Degree bound and boundary coefficients of P
    have hPexpand : P =
        ∑ j ∈ Finset.range p,
          ((X : Polynomial R) ^ (j + 1) * C (eval₂ φ (rightIterCoeff g h₁ h₂ (p - 1) j) h₁) +
            (X : Polynomial R) ^ j * C (eval₂ φ (rightIterCoeff g h₁ h₂ (p - 1) j) h₂)) := by
      have hp_eq : p - 1 + 1 = p := by omega
      change polyLift₂ φ (iterRightBracket g₀ u (p - 1)) u = _
      rw [iterRightBracket_poly_expand, hp_eq, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [u, map_add, polyLift₂_tmul, pow_succ, mul_one]
    have hPcoeff_gt : ∀ k > p, P.coeff k = 0 := by
      intro k hk
      rw [hPexpand, Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_range] at hj
      simp [Polynomial.coeff_X_pow, show ¬ k = j + 1 by omega, show ¬ k = j by omega]
    have hPcoeff_p : P.coeff p = eval₂ φ (iterRightBracket g h₁ (p - 1)) h₁ := by
      rw [hPexpand, Polynomial.finsetSum_coeff,
        Finset.sum_eq_single (p - 1)]
      · simp [Nat.sub_add_cancel hp.one_lt.le, show ¬ p = p - 1 by omega,
          rightIterCoeff_diag g h₁ h₂ (p - 1)]
      · intro j hj hne
        rw [Finset.mem_range] at hj
        simp [Polynomial.coeff_X_pow, show ¬ p = j + 1 by omega, show ¬ p = j by omega]
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    have hPcoeff_0 : P.coeff 0 = eval₂ φ (iterRightBracket g h₂ (p - 1)) h₂ := by
      rw [Polynomial.coeff_zero_eq_eval_zero,
        show P = polyLift₂ φ (iterRightBracket g₀ u (p - 1)) u from rfl,
        eval_polyLift₂, map_iterRightBracket]
      have hu0 : polyEvalLieHom (0 : R) u = h₂ := by
        simp [u, map_add, polyEvalLieHom_tmul]
      have hg0 : polyEvalLieHom (0 : R) g₀ = g := by
        simp [g₀, polyEvalLieHom_tmul]
      rw [hu0, hg0]
    have hPeval_1 : P.eval 1 = eval₂ φ (iterRightBracket g (h₁ + h₂) (p - 1)) (h₁ + h₂) := by
      rw [show P = polyLift₂ φ (iterRightBracket g₀ u (p - 1)) u from rfl,
        eval_polyLift₂, map_iterRightBracket]
      have hu1 : polyEvalLieHom (1 : R) u = h₁ + h₂ := by
        simp [u, map_add, polyEvalLieHom_tmul]
      have hg1 : polyEvalLieHom (1 : R) g₀ = g := by
        simp [g₀, polyEvalLieHom_tmul]
      rw [hu1, hg1]
    -- Step 4: Match each i ∈ Icc 1 (p - 1) term in zetaCompatSum
    have hzeta_eq :
        zetaCompatSum p R (d₂Pos R L φ) g h₁ h₂ =
          (∑ i ∈ Finset.Icc 1 (p - 1), P.coeff i) -
            eval₂ φ g (TauCeti.LieAlgebra.jacobson p h₁ h₂) := by
      rw [zetaCompatSum_def]
      change ∑ i ∈ Finset.Icc 1 (p - 1), (((i : ZMod p)⁻¹.val : ℕ) : R) * Q.coeff (i - 1) = _
      have hjac_Icc : TauCeti.LieAlgebra.jacobson p h₁ h₂ =
          ∑ i ∈ Finset.Icc 1 (p - 1),
            ((i : ZMod p)⁻¹.val) • TauCeti.LieAlgebra.jacobsonCoeff h₁ h₂ (p - 1) (i - 1) := by
        rw [TauCeti.LieAlgebra.jacobson_def,
          show Finset.Icc 1 (p - 1) = Finset.Ico 1 p by ext; simp; omega,
          Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Nat.add_comm 1 j, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have hsum_eval : eval₂ φ g (TauCeti.LieAlgebra.jacobson p h₁ h₂) =
          ∑ i ∈ Finset.Icc 1 (p - 1),
            (((i : ZMod p)⁻¹.val : ℕ) : R) *
              eval₂ φ g (TauCeti.LieAlgebra.jacobsonCoeff h₁ h₂ (p - 1) (i - 1)) := by
        rw [hjac_Icc]
        simp only [eval₂_def, map_sum, map_nsmul, nsmul_eq_mul]
      rw [hsum_eval, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [hQeq, Polynomial.coeff_sub, mul_sub, Polynomial.coeff_derivative,
        Nat.sub_add_cancel hi.1, show ((i - 1 : ℕ) : R) + 1 = (i : R) by
          rw [← Nat.cast_succ, show (i - 1).succ = i by omega],
        mul_left_comm, zmod_inv_val_mul_natCast (p := p) R hi.1 hi.2, mul_one, hRcoeff (i - 1)]
    -- Step 5: Evaluate P(1) = P.coeff 0 + P.coeff p + ∑_{i=1}^{p-1} P.coeff i and finish
    have hPsum : P.eval 1 = P.coeff 0 + P.coeff p + ∑ i ∈ Finset.Icc 1 (p - 1), P.coeff i := by
      rw [Polynomial.eval_eq_sum_range'
        (Nat.lt_succ_iff.mpr (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hPcoeff_gt))]
      simp only [one_pow, mul_one]
      rw [Finset.sum_range_succ]
      have hrange : ∑ i ∈ Finset.range p, P.coeff i =
          (∑ k ∈ Finset.range (p - 1), P.coeff (k + 1)) + P.coeff 0 := by
        conv_lhs => rw [(Nat.sub_add_cancel hp.one_lt.le).symm]
        exact Finset.sum_range_succ' P.coeff (p - 1)
      have hIcc : ∑ i ∈ Finset.Icc 1 (p - 1), P.coeff i =
          ∑ k ∈ Finset.range (p - 1), P.coeff (k + 1) := by
        rw [show Finset.Icc 1 (p - 1) = Finset.Ico 1 p by ext; simp; omega,
          Finset.sum_Ico_eq_sum_range]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_comm]
      rw [hrange, hIcc]
      ring
    rw [ind₂_def, ind₂_def, ind₂_def, TauCeti.RestrictedLieAlgebra.pMap_add, eval₂_add_right,
      eval₂_add_right, hzeta_eq, ← hPeval_1, hPsum, hPcoeff_0, hPcoeff_p]
    ring

variable (L)

/-- The degree-`2` restricted Chevalley--Eilenberg differential
`d^2_* : C^2_*(L; R) →ₗ[R] C^3_*(L; R)`, sending `(φ, ω) ↦ (d₂Pos φ, ind₂ φ)`. -/
def d₂Star : TwoCochain p R L →ₗ[R] ThreeCochain p R L where
  toFun x := ⟨d₂Pos R L x.cochain, ind₂ p R x.cochain, isZetaCompatible_ind₂ p R x.cochain⟩
  map_add' x y := by
    ext v
    · simp
    · simp [ind₂_add]
  map_smul' a x := by
    ext v
    · simp
    · simp [ind₂_smul]

variable {L}

@[simp]
theorem d₂Star_cochain (x : TwoCochain p R L) :
    (d₂Star p R L x).cochain = d₂Pos R L x.cochain := (rfl)

@[simp]
theorem d₂Star_map (x : TwoCochain p R L) :
    (d₂Star p R L x).map = ind₂ p R x.cochain := (rfl)

@[simp]
theorem d₂Star_d₁Star (ψ : ScalarOneCochain R L) :
    d₂Star p R L (d₁Star p R L ψ) = 0 := by
  ext v
  · simp
  · simp

variable (L)

/-- **Restricted cochain complex identity**: `d^2_* ∘ d^1_* = 0`. -/
theorem d₂Star_comp_d₁Star :
    (d₂Star p R L).comp (d₁Star p R L) = 0 :=
  LinearMap.ext (d₂Star_d₁Star p R)

end RestrictedDifferentials

end LieAlgebra.RestrictedCohomology
