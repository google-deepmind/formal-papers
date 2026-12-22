/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.NonAssociative.Zinbiel.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower

import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Left Powers, Factorial Right Multiplications, and Scalar Extension of Zinbiel Algebras

Left-iterated element powers `z^{[n]}`, their universal divided-power and factorial
right-multiplication laws over arbitrary Zinbiel rings and semirings (forcing `R_z^p = 0` in
characteristic `p`), and scalar extension `Ω ⊗[R] Z` along any commutative `R`-algebra `Ω`,
including compatibility with product submodules, the left-power filtration, and the derived series,
together with faithfully flat descent of nilpotency and solvability over field extensions.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `Zinbiel.leftElemPow`: one-indexed left-iterated element powers `z^{[n]}`.
- `Zinbiel.BaseChange`, `Zinbiel.BaseChange.toTensor`, `Zinbiel.BaseChange.ofTensor`,
  `Zinbiel.BaseChange.tmul`, `Zinbiel.BaseChange.mulBilin`: scalar extension `Ω ⊗[R] Z` as a
  Zinbiel `Ω`-algebra and its pure-tensor constructors.
- `Zinbiel.BaseChange.includeHom`: canonical non-unital `R`-algebra inclusion
  `Z →ₙₐ[R] BaseChange Ω R Z`.
- `Zinbiel.baseChangeSubmodule`: extended `Ω`-submodule `Ω I ⊆ BaseChange Ω R Z` associated to an
  `R`-submodule `I ⊆ Z`.

## Main results

- `Zinbiel.leftElemPow_mul_self`, `Zinbiel.leftElemPow_mul_leftElemPow`: universal right
  multiplication and divided-power multiplication laws for left-iterated powers.
- `Zinbiel.symmPow_eq_factorial_nsmul_leftElemPow`, `Zinbiel.iterate_mul_right_eq_factorial_nsmul`,
  `Zinbiel.mulRight_pow_apply`, `Zinbiel.iterate_mul_right_eq_zero_of_nsmul_eq_zero`,
  `Zinbiel.mulRight_pow_eq_zero_of_charP`: factorial formulas for symmetrized powers and
  right-multiplication iterates, and characteristic-`p` vanishing `R_z^p = 0`.
- `Zinbiel.mulSubmodule_baseChangeSubmodule`, `Zinbiel.leftPower_baseChange`,
  `Zinbiel.derivedSeries_baseChange`: compatibility of scalar extension with submodule products,
  the left-power filtration, and the derived series.
- `Zinbiel.baseChangeSubmodule_eq_bot_iff`, `Zinbiel.isNilpotent_baseChange_iff`,
  `Zinbiel.isSolvable_baseChange_iff`: faithfully flat vanishing, nilpotency, and solvability
  descent along nontrivial commutative algebras over a field.

## References

* J.-L. Loday, *Cup-product for Leibniz cohomology and dual Leibniz algebras*,
  *Mathematica Scandinavica* **77** (1995), no. 2, 189–196, Section 1.
* [M. F. Atiyah and I. G. Macdonald, *Introduction to commutative algebra*][atiyah-macdonald]
  (1969), Addison-Wesley Publishing Co., Reading, Mass.-London-Don Mills, Ont, ix+128, Ch. 2–3,
  MR242802.
* [N. Jacobson, *Basic algebra. II*][jacobson1989] (1989), W. H. Freeman and Company, New York,
  xviii+686, Ch. 3 and Ch. 4, ISBN 0-7167-1933-9, MR1009787.
* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Elements of Mathematics,
  xxiii+709, Ch. III, §§1 and 4, ISBN 3-540-64243-9, Zbl 0904.00001.
* David A. Towers, *Zinbiel algebras are nilpotent*, arXiv:2202.12026 (2022) (source licensed
  under CC BY 4.0).

## Tags

Zinbiel algebra, dual Leibniz algebra, divided powers, scalar extension, base change, descent
-/

public section

open scoped TensorProduct

namespace Zinbiel

/-! ### 1. Left-iterated element powers and factorial right-multiplication laws -/

section LeftElemPow

/-- One-indexed left-iterated powers `z^{[n]}` (`leftElemPow z 0 = 0`, `leftElemPow z 1 = z`,
`leftElemPow z (n + 2) = z * leftElemPow z (n + 1)`). -/
@[expose]
def leftElemPow {Z : Type*} [Zero Z] [Mul Z] (z : Z) : ℕ → Z
  | 0 => 0
  | 1 => z
  | n + 2 => z * leftElemPow z (n + 1)

/-- Explicit recursor equation for `leftElemPow z`. -/
theorem leftElemPow_def {Z : Type*} [Zero Z] [Mul Z] (z : Z) :
    leftElemPow z = Nat.rec 0 (fun n ih ↦ if n = 0 then z else z * ih) := by
  ext n
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases n with _ | n
    · rfl
    · change z * leftElemPow z (n + 1) = if n + 1 = 0 then z else z * _
      simp [ih]

/-- Zeroth left-iterated power vanishes: `z^{[0]} = 0`. -/
@[simp, grind =] theorem leftElemPow_zero {Z : Type*} [Zero Z] [Mul Z] (z : Z) :
    leftElemPow z 0 = 0 := rfl

/-- First left-iterated power is the element itself: `z^{[1]} = z`. -/
@[simp, grind =] theorem leftElemPow_one {Z : Type*} [Zero Z] [Mul Z] (z : Z) :
    leftElemPow z 1 = z := rfl

/-- Recursive step `z^{[n + 1]} = z * z^{[n]}` for `n ≥ 1`. -/
theorem leftElemPow_succ {Z : Type*} [Zero Z] [Mul Z] (z : Z) {n : ℕ} (hn : 1 ≤ n) :
    leftElemPow z (n + 1) = z * leftElemPow z n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

end LeftElemPow

section NsmulMul
variable {Z : Type*} [NonUnitalNonAssocSemiring Z]

private theorem mul_nsmul_right (x y : Z) (n : ℕ) : x * (n • y) = n • (x * y) :=
  map_nsmul (AddMonoidHom.mulLeft x) n y

private theorem nsmul_mul_left (x y : Z) (n : ℕ) : (n • x) * y = n • (x * y) :=
  map_nsmul (AddMonoidHom.mulRight y) n x

end NsmulMul

section LeftPowIdentities
variable {Z : Type*} [NonUnitalNonAssocSemiring Z] [IsZinbiel Z]

/-- Right-multiplication law for left-iterated powers: `z^{[n]} * z = n • z^{[n + 1]}` for
`n ≥ 1`. -/
theorem leftElemPow_mul_self (z : Z) {n : ℕ} (hn : 1 ≤ n) :
    leftElemPow z n * z = n • leftElemPow z (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero => simp [leftElemPow_succ z le_rfl]
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, leftElemPow_succ z (by omega),
      IsZinbiel.mul_zinbiel, ih, mul_nsmul_right, ← leftElemPow_succ z (by omega : 1 ≤ m + 1),
      ← leftElemPow_succ z (by omega : 1 ≤ m + 2), ← succ_nsmul]

/-- Universal divided-power law `z^{[m]} * z^{[n]} = choose (m + n - 1) (m - 1) • z^{[m + n]}`
for all `m, n ≥ 1`. -/
theorem leftElemPow_mul_leftElemPow (z : Z) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    leftElemPow z m * leftElemPow z n =
      Nat.choose (m + n - 1) (m - 1) • leftElemPow z (m + n) := by
  suffices h : ∀ s m n : ℕ, m + n = s → 1 ≤ m → 1 ≤ n →
      leftElemPow z m * leftElemPow z n =
        Nat.choose (m + n - 1) (m - 1) • leftElemPow z (m + n) from
    h (m + n) m n rfl hm hn
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rintro (_ | _ | k) n hsum hm hn
    · omega
    · simp [leftElemPow_succ z hn, Nat.add_comm 1 n]
    · have hk1 : k + 1 + n < s := by omega
      have ih₁ := ih (k + 1 + n) hk1 (k + 1) n rfl (by omega) hn
      have ih₂ := ih (n + (k + 1)) (by omega) n (k + 1) rfl hn (by omega)
      have hsymm : Nat.choose (n + (k + 1) - 1) (n - 1) = Nat.choose (k + n) (k + 1) := by
        rw [show n + (k + 1) - 1 = k + n by omega, ← Nat.choose_symm (by omega : n - 1 ≤ k + n)]
        congr 1
        omega
      rw [hsymm, show n + (k + 1) = k + 1 + n by omega] at ih₂
      rw [leftElemPow_succ z (by omega : 1 ≤ k + 1), IsZinbiel.mul_zinbiel, ih₁, ih₂,
        show k + 1 - 1 = k by omega, show k + 1 + n - 1 = k + n by omega, mul_nsmul_right,
        mul_nsmul_right, ← add_nsmul, ← leftElemPow_succ z (by omega : 1 ≤ k + 1 + n),
        ← Nat.choose_succ_succ (k + n) k,
        show k + 1 + 1 + n - 1 = (k + n) + 1 by omega,
        show k + 1 + 1 - 1 = k + 1 by omega,
        show k + 1 + 1 + n = k + 1 + n + 1 by omega]

/-- Positive symmetrized powers equal factorial multiples of left-iterated powers:
`z^{\circ n} = n! • z^{[n]}` for `n ≥ 1`. -/
theorem symmPow_eq_factorial_nsmul_leftElemPow (z : Z) {n : ℕ} (hn : 1 ≤ n) :
    symmPow z n = n.factorial • leftElemPow z n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, symmPow_succ z (by omega), ih, symmMul_def,
      mul_nsmul_right, nsmul_mul_left, leftElemPow_mul_self z (by omega),
      ← leftElemPow_succ z (by omega : 1 ≤ m + 1), ← mul_nsmul', ← add_nsmul,
      show (m + 1).factorial + (m + 1).factorial * (m + 1) = (m + 2) * (m + 1).factorial by ring,
      ← Nat.factorial_succ (m + 1)]

/-- The `n`-th iterate of right multiplication by `z` satisfies `R_z^n(x) = n! • (x * z^{[n]})`
for `n ≥ 1`. -/
theorem iterate_mul_right_eq_factorial_nsmul (x z : Z) {n : ℕ} (hn : 1 ≤ n) :
    ((fun u ↦ u * z)^[n]) x = n.factorial • (x * leftElemPow z n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, Function.iterate_succ_apply', ih, nsmul_mul_left,
      IsZinbiel.mul_zinbiel, leftElemPow_mul_self z (by omega),
      ← leftElemPow_succ z (by omega : 1 ≤ m + 1), mul_nsmul_right, ← succ_nsmul,
      ← mul_nsmul', mul_comm (m + 1).factorial (m + 2), ← Nat.factorial_succ (m + 1)]

/-- Characteristic-free right-multiplication annihilation: if `p ≥ 1` satisfies `p • u = 0` for
all `u : Z`, then the `p`-th iterate of right multiplication by any `z : Z` vanishes. -/
theorem iterate_mul_right_eq_zero_of_nsmul_eq_zero {p : ℕ} (hp : 1 ≤ p)
    (hann : ∀ u : Z, p • u = 0) (x z : Z) :
    ((fun u ↦ u * z)^[p]) x = 0 := by
  rw [iterate_mul_right_eq_factorial_nsmul x z hp]
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hp le_rfl
  rw [hk, mul_comm, mul_nsmul', hann, nsmul_zero]

end LeftPowIdentities

section MulRightPowIter
variable (R : Type*) {Z : Type*} [Semiring R] [NonUnitalNonAssocSemiring Z]
  [Module R Z] [IsScalarTower R Z Z]

private theorem mulRight_pow_apply_eq_iterate (z : Z) (n : ℕ) (x : Z) :
    (mulRight R z ^ n) x = ((fun u ↦ u * z)^[n]) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, Function.iterate_succ_apply', ih, mulRight_apply]

end MulRightPowIter

section MulRightPow
variable (R : Type*) {Z : Type*} [Semiring R] [NonUnitalNonAssocSemiring Z] [IsZinbiel Z]
  [Module R Z] [IsScalarTower R Z Z]

/-- Factorial formula for powers of the `R`-linear right-multiplication operator `mulRight R z`:
`(mulRight R z ^ n) x = n! • (x * leftElemPow z n)` for `n ≥ 1`. -/
theorem mulRight_pow_apply (x z : Z) {n : ℕ} (hn : 1 ≤ n) :
    (mulRight R z ^ n) x = n.factorial • (x * leftElemPow z n) := by
  rw [mulRight_pow_apply_eq_iterate, iterate_mul_right_eq_factorial_nsmul x z hn]

/-- Over a base ring of positive characteristic `p ≥ 1`, every right-multiplication
endomorphism satisfies `mulRight R z ^ p = 0`. -/
theorem mulRight_pow_eq_zero_of_charP (p : ℕ) [CharP R p] (hp : 1 ≤ p) (z : Z) :
    mulRight R z ^ p = 0 := by
  have hann : ∀ u : Z, p • u = 0 := fun u ↦ by
    rw [← Nat.cast_smul_eq_nsmul R p u, CharP.cast_eq_zero, zero_smul]
  ext x
  rw [LinearMap.zero_apply, mulRight_pow_apply_eq_iterate,
    iterate_mul_right_eq_zero_of_nsmul_eq_zero hp hann x z]

end MulRightPow

/-! ### 2. Scalar extension `BaseChange Ω R Z` and algebra structure -/

/-- Type synonym for the scalar extension `Ω ⊗[R] Z` of an `R`-module or non-associative
`R`-algebra `Z` along a commutative `R`-algebra `Ω`, avoiding orphan `Mul` instances on
`TensorProduct`. -/
@[expose]
def BaseChange (Ω R Z : Type*) [CommRing R] [CommRing Ω] [Algebra R Ω] [AddCommGroup Z]
    [Module R Z] : Type _ :=
  TensorProduct R Ω Z

namespace BaseChange

section Module
variable {Ω R Z : Type*} [CommRing R] [CommRing Ω] [Algebra R Ω] [AddCommGroup Z] [Module R Z]

/-- Additive commutative group structure on `BaseChange Ω R Z` inherited from `Ω ⊗[R] Z`. -/
instance instAddCommGroup : AddCommGroup (BaseChange Ω R Z) :=
  inferInstanceAs (AddCommGroup (TensorProduct R Ω Z))

/-- Inhabited instance on `BaseChange Ω R Z`. -/
instance instInhabited : Inhabited (BaseChange Ω R Z) := ⟨0⟩

/-- `Ω`-module structure on `BaseChange Ω R Z` inherited from `Ω ⊗[R] Z`. -/
instance instModuleOmega : Module Ω (BaseChange Ω R Z) :=
  inferInstanceAs (Module Ω (TensorProduct R Ω Z))

/-- `R`-module structure on `BaseChange Ω R Z` inherited from `Ω ⊗[R] Z`. -/
instance instModuleR : Module R (BaseChange Ω R Z) :=
  inferInstanceAs (Module R (TensorProduct R Ω Z))

/-- Scalar tower compatibility between `R` and `Ω` on `BaseChange Ω R Z`. -/
instance instIsScalarTowerROmega : IsScalarTower R Ω (BaseChange Ω R Z) :=
  inferInstanceAs (IsScalarTower R Ω (TensorProduct R Ω Z))

/-- Canonical `Ω`-linear equivalence `BaseChange Ω R Z ≃ₗ[Ω] (Ω ⊗[R] Z)`. -/
@[expose]
def toTensor : BaseChange Ω R Z ≃ₗ[Ω] (Ω ⊗[R] Z) :=
  LinearEquiv.refl Ω (Ω ⊗[R] Z)

/-- Canonical `Ω`-linear equivalence `(Ω ⊗[R] Z) ≃ₗ[Ω] BaseChange Ω R Z`. -/
@[expose]
def ofTensor : (Ω ⊗[R] Z) ≃ₗ[Ω] BaseChange Ω R Z :=
  LinearEquiv.refl Ω (Ω ⊗[R] Z)

/-- The inverse of `toTensor` is `ofTensor`. -/
@[simp, grind =] theorem toTensor_symm :
    (toTensor : BaseChange Ω R Z ≃ₗ[Ω] (Ω ⊗[R] Z)).symm = ofTensor := rfl

/-- The inverse of `ofTensor` is `toTensor`. -/
@[simp, grind =] theorem ofTensor_symm :
    (ofTensor : (Ω ⊗[R] Z) ≃ₗ[Ω] BaseChange Ω R Z).symm = toTensor := rfl

/-- `toTensor` is a left inverse to `ofTensor`. -/
@[simp, grind =] theorem toTensor_ofTensor (w : Ω ⊗[R] Z) :
    toTensor (ofTensor w) = w := rfl

/-- `ofTensor` is a left inverse to `toTensor`. -/
@[simp, grind =] theorem ofTensor_toTensor (z : BaseChange Ω R Z) :
    ofTensor (toTensor z) = z := rfl

end Module

/-- Pure tensor `ω ⊗ z` inside `BaseChange Ω R Z`. -/
@[expose]
def tmul (R : Type*) {Ω Z : Type*} [CommRing R] [CommRing Ω] [Algebra R Ω] [AddCommGroup Z]
    [Module R Z] (ω : Ω) (z : Z) : BaseChange Ω R Z :=
  ofTensor (ω ⊗ₜ[R] z)

section TmulLemmas
variable {Ω R Z : Type*} [CommRing R] [CommRing Ω] [Algebra R Ω] [AddCommGroup Z] [Module R Z]

/-- Definitional unfolding of `BaseChange.tmul` via `BaseChange.ofTensor`. -/
theorem tmul_def (ω : Ω) (z : Z) : tmul R ω z = ofTensor (ω ⊗ₜ[R] z) := rfl

/-- `toTensor` maps `tmul R ω z` to `ω ⊗ₜ[R] z`. -/
@[simp, grind =] theorem toTensor_tmul (ω : Ω) (z : Z) :
    toTensor (tmul R ω z) = ω ⊗ₜ[R] z := rfl

/-- `ofTensor` maps `ω ⊗ₜ[R] z` to `tmul R ω z`. -/
@[simp, grind =] theorem ofTensor_tmul (ω : Ω) (z : Z) :
    ofTensor (ω ⊗ₜ[R] z) = tmul R ω z := rfl

/-- Pure tensors vanish when the left scalar factor is zero. -/
@[simp, grind =] theorem zero_tmul (z : Z) : tmul R (0 : Ω) z = 0 :=
  congrArg ofTensor (TensorProduct.zero_tmul Ω z)

/-- Pure tensors vanish when the right algebra factor is zero. -/
@[simp, grind =] theorem tmul_zero (ω : Ω) : tmul R ω (0 : Z) = 0 :=
  congrArg ofTensor (TensorProduct.tmul_zero Z ω)

/-- Right-distributivity of `tmul` over addition in `Ω`. -/
theorem add_tmul (ω₁ ω₂ : Ω) (z : Z) :
    tmul R (ω₁ + ω₂) z = tmul R ω₁ z + tmul R ω₂ z :=
  congrArg ofTensor (TensorProduct.add_tmul ω₁ ω₂ z)

/-- Left-distributivity of `tmul` over addition in `Z`. -/
theorem tmul_add (ω : Ω) (x y : Z) :
    tmul R ω (x + y) = tmul R ω x + tmul R ω y :=
  congrArg ofTensor (TensorProduct.tmul_add ω x y)

/-- Pure tensors respect negation in the left factor. -/
@[simp, grind =] theorem neg_tmul (ω : Ω) (z : Z) : tmul R (-ω) z = -tmul R ω z :=
  congrArg ofTensor (TensorProduct.neg_tmul ω z)

/-- Pure tensors respect negation in the right factor. -/
@[simp, grind =] theorem tmul_neg (ω : Ω) (z : Z) : tmul R ω (-z) = -tmul R ω z :=
  congrArg ofTensor (TensorProduct.tmul_neg ω z)

/-- `Ω`-scalar multiplication on a pure tensor acts on the left factor. -/
@[simp, grind =] theorem smul_tmul (c ω : Ω) (z : Z) :
    c • tmul R ω z = tmul R (c * ω) z := rfl

/-- `R`-bilinearity of `tmul` across the `Algebra R Ω` structure map. -/
theorem tmul_smul (ω : Ω) (r : R) (z : Z) :
    tmul R ω (r • z) = tmul R (algebraMap R Ω r * ω) z := by
  change ofTensor (ω ⊗ₜ[R] (r • z)) = ofTensor ((algebraMap R Ω r * ω) ⊗ₜ[R] z)
  rw [← TensorProduct.smul_tmul, Algebra.smul_def]

/-- Induction principle for `BaseChange Ω R Z` by pure tensors `tmul R ω z` and addition. -/
theorem induction_on {motive : BaseChange Ω R Z → Prop}
    (z : BaseChange Ω R Z)
    (tmul : ∀ ω : Ω, ∀ x : Z, motive (tmul R ω x))
    (add : ∀ a b, motive a → motive b → motive (a + b)) : motive z :=
  TensorProduct.inductionOn (motive := fun w ↦ motive (ofTensor w)) (toTensor z)
    (fun ω x ↦ tmul ω x) (fun a b ha hb ↦ add (ofTensor a) (ofTensor b) ha hb)

end TmulLemmas

section Ring
variable {Ω R Z : Type*} [CommRing R] [CommRing Ω] [Algebra R Ω] [NonUnitalNonAssocRing Z]
  [Module R Z] [IsScalarTower R Z Z] [SMulCommClass R Z Z]

/-- The `Ω`-bilinear multiplication map on `Ω ⊗[R] Z` sending
`(ω₁ ⊗ₜ x, ω₂ ⊗ₜ y)` to `(ω₁ * ω₂) ⊗ₜ (x * y)`. -/
@[expose]
def mulBilin : (Ω ⊗[R] Z) →ₗ[Ω] (Ω ⊗[R] Z) →ₗ[Ω] (Ω ⊗[R] Z) :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun ω₁ ↦
        { toFun := fun x ↦
            TensorProduct.AlgebraTensorModule.lift
              { toFun := fun ω₂ ↦
                  { toFun := fun y ↦ (ω₁ * ω₂) ⊗ₜ[R] (x * y)
                    map_add' := fun y₁ y₂ ↦ by rw [mul_add, TensorProduct.tmul_add]
                    map_smul' := fun r y ↦ by
                      simp only [RingHom.id_apply, mul_smul_comm, TensorProduct.tmul_smul] }
                map_add' := fun ω₂ ω₂' ↦ LinearMap.ext fun y ↦ by
                  simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, mul_add,
                    TensorProduct.add_tmul]
                map_smul' := fun c ω₂ ↦ LinearMap.ext fun y ↦ by
                  simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
                    RingHom.id_apply, smul_eq_mul, mul_left_comm ω₁ c ω₂,
                    TensorProduct.smul_tmul'] }
          map_add' := fun x₁ x₂ ↦ TensorProduct.AlgebraTensorModule.ext fun ω₂ y ↦ by
            simp only [TensorProduct.AlgebraTensorModule.lift_tmul, LinearMap.coe_mk,
              AddHom.coe_mk, LinearMap.add_apply, add_mul, TensorProduct.tmul_add]
          map_smul' := fun r x ↦ TensorProduct.AlgebraTensorModule.ext fun ω₂ y ↦ by
            simp only [TensorProduct.AlgebraTensorModule.lift_tmul, LinearMap.coe_mk,
              AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply, smul_mul_assoc,
              TensorProduct.tmul_smul, TensorProduct.smul_tmul'] }
      map_add' := fun ω₁ ω₁' ↦ LinearMap.ext fun x ↦
        TensorProduct.AlgebraTensorModule.ext fun ω₂ y ↦ by
          simp only [TensorProduct.AlgebraTensorModule.lift_tmul, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.add_apply, add_mul, TensorProduct.add_tmul]
      map_smul' := fun c ω₁ ↦ LinearMap.ext fun x ↦
        TensorProduct.AlgebraTensorModule.ext fun ω₂ y ↦ by
          simp only [TensorProduct.AlgebraTensorModule.lift_tmul, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc,
            TensorProduct.smul_tmul'] }

/-- Evaluation of `mulBilin` on pure tensors. -/
theorem mulBilin_tmul (ω₁ ω₂ : Ω) (x y : Z) :
    mulBilin (R := R) (ω₁ ⊗ₜ[R] x) (ω₂ ⊗ₜ[R] y) = (ω₁ * ω₂) ⊗ₜ[R] (x * y) := rfl

/-- Non-unital non-associative ring structure on `BaseChange Ω R Z` with multiplication
`tmul R ω₁ x * tmul R ω₂ y = tmul R (ω₁ * ω₂) (x * y)`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (BaseChange Ω R Z) where
  __ := instAddCommGroup
  mul a b := ofTensor (mulBilin (toTensor a) (toTensor b))
  left_distrib a b c := map_add (mulBilin (toTensor a)) (toTensor b) (toTensor c)
  right_distrib a b c := by
    change ofTensor (mulBilin (toTensor a + toTensor b) (toTensor c)) = _
    rw [map_add, LinearMap.add_apply]
    rfl
  zero_mul a := by
    change ofTensor (mulBilin 0 (toTensor a)) = 0
    rw [map_zero, LinearMap.zero_apply]
    rfl
  mul_zero a := map_zero (mulBilin (toTensor a))

/-- Multiplication of pure tensors in `BaseChange Ω R Z`. -/
@[simp, grind =] theorem tmul_mul_tmul (ω₁ ω₂ : Ω) (x y : Z) :
    tmul R ω₁ x * tmul R ω₂ y = tmul R (ω₁ * ω₂) (x * y) := rfl

/-- Left `Ω`-scalar compatibility for multiplication on `BaseChange Ω R Z`. -/
instance instIsScalarTowerOmega :
    IsScalarTower Ω (BaseChange Ω R Z) (BaseChange Ω R Z) :=
  ⟨fun c a b ↦ by
    change ofTensor (mulBilin (c • toTensor a) (toTensor b)) =
      c • ofTensor (mulBilin (toTensor a) (toTensor b))
    rw [map_smul, LinearMap.smul_apply]
    rfl⟩

/-- Right `Ω`-scalar compatibility for multiplication on `BaseChange Ω R Z`. -/
instance instSMulCommClassOmega :
    SMulCommClass Ω (BaseChange Ω R Z) (BaseChange Ω R Z) :=
  ⟨fun c a b ↦ by
    change c • ofTensor (mulBilin (toTensor a) (toTensor b)) =
      ofTensor (mulBilin (toTensor a) (c • toTensor b))
    rw [map_smul]
    rfl⟩

/-- Left `R`-scalar compatibility for multiplication on `BaseChange Ω R Z`. -/
instance instIsScalarTowerR :
    IsScalarTower R (BaseChange Ω R Z) (BaseChange Ω R Z) :=
  ⟨fun r a b ↦ by
    change (r • a) * b = r • (a * b)
    rw [← algebraMap_smul Ω r a, smul_mul_assoc, algebraMap_smul]⟩

/-- Right `R`-scalar compatibility for multiplication on `BaseChange Ω R Z`. -/
instance instSMulCommClassR :
    SMulCommClass R (BaseChange Ω R Z) (BaseChange Ω R Z) :=
  ⟨fun r a b ↦ by
    change r • (a * b) = a * (r • b)
    rw [← algebraMap_smul Ω r (a * b), ← mul_smul_comm (algebraMap R Ω r) a b, algebraMap_smul]⟩

/-- Scalar extension of a Zinbiel `R`-algebra along any commutative `R`-algebra `Ω` satisfies the
Zinbiel identity. -/
instance instIsZinbiel [IsZinbiel Z] : IsZinbiel (BaseChange Ω R Z) where
  mul_zinbiel a b c := by
    induction a using induction_on with
    | add a₁ a₂ ha₁ ha₂ =>
      simp only [add_mul] at ha₁ ha₂ ⊢
      rw [ha₁, ha₂]
      abel
    | tmul ω₁ x =>
      induction b using induction_on with
      | add b₁ b₂ hb₁ hb₂ =>
        simp only [add_mul, mul_add] at hb₁ hb₂ ⊢
        rw [hb₁, hb₂]
        abel
      | tmul ω₂ y =>
        induction c using induction_on with
        | add c₁ c₂ hc₁ hc₂ =>
          simp only [add_mul, mul_add] at hc₁ hc₂ ⊢
          rw [hc₁, hc₂]
          abel
        | tmul ω₃ z =>
          simp only [tmul_mul_tmul, IsZinbiel.mul_zinbiel, tmul_add, mul_assoc]
          rw [mul_comm ω₃ ω₂]

/-- Scalar extension of a Zinbiel `R`-algebra along a commutative `R`-algebra `Ω` is a
`ZinbielRing`. -/
instance instZinbielRing [IsZinbiel Z] : ZinbielRing (BaseChange Ω R Z) :=
  ZinbielRing.ofIsZinbiel

end Ring

/-- Canonical non-unital `R`-algebra inclusion `Z →ₙₐ[R] BaseChange Ω R Z`, `x ↦ tmul R 1 x`. -/
@[expose]
def includeHom (Ω R Z : Type*) [CommRing R] [CommRing Ω] [Algebra R Ω] [NonUnitalNonAssocRing Z]
    [Module R Z] [IsScalarTower R Z Z] [SMulCommClass R Z Z] :
    Z →ₙₐ[R] BaseChange Ω R Z where
  toFun x := tmul R 1 x
  map_zero' := tmul_zero 1
  map_add' x y := tmul_add 1 x y
  map_smul' r x := by
    change ofTensor ((1 : Ω) ⊗ₜ[R] (r • x)) = r • ofTensor ((1 : Ω) ⊗ₜ[R] x)
    rw [TensorProduct.tmul_smul]
    rfl
  map_mul' x y := by
    change tmul R 1 (x * y) = tmul R 1 x * tmul R 1 y
    rw [tmul_mul_tmul, one_mul]

/-- Evaluation of `includeHom` as `tmul R 1 x`. -/
@[simp, grind =] theorem includeHom_apply {Ω R Z : Type*} [CommRing R] [CommRing Ω] [Algebra R Ω]
    [NonUnitalNonAssocRing Z] [Module R Z] [IsScalarTower R Z Z] [SMulCommClass R Z Z] (x : Z) :
    includeHom Ω R Z x = tmul R 1 x := rfl

end BaseChange

/-! ### 3. Extended submodules, filtration compatibility, and descent -/

section ExtendedSubmodule
variable (Ω : Type*) {R Z : Type*} [CommRing R] [CommRing Ω] [Algebra R Ω] [AddCommGroup Z]
  [Module R Z]

/-- The `Ω`-submodule `Ω I ⊆ BaseChange Ω R Z` spanned by `{tmul R 1 x | x ∈ I}`. -/
@[expose]
def baseChangeSubmodule (I : Submodule R Z) : Submodule Ω (BaseChange Ω R Z) :=
  Submodule.span Ω (Set.range fun x : I ↦ BaseChange.tmul R (1 : Ω) x.val)

/-- Definitional unfolding of `baseChangeSubmodule Ω I` as an `Ω`-span. -/
theorem baseChangeSubmodule_def (I : Submodule R Z) :
    baseChangeSubmodule Ω I =
      Submodule.span Ω (Set.range fun x : I ↦ BaseChange.tmul R (1 : Ω) x.val) := rfl

variable {Ω} in
/-- Membership of pure tensors `tmul R ω x` (`x ∈ I`) in `baseChangeSubmodule Ω I`. -/
theorem tmul_mem_baseChangeSubmodule {I : Submodule R Z} (ω : Ω) {x : Z} (hx : x ∈ I) :
    BaseChange.tmul R ω x ∈ baseChangeSubmodule Ω I := by
  have h1 : BaseChange.tmul R (1 : Ω) x ∈ baseChangeSubmodule Ω I :=
    Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
  rw [← mul_one ω, ← BaseChange.smul_tmul]
  exact Submodule.smul_mem _ ω h1

/-- Equivalent description of `baseChangeSubmodule Ω I` as the `Ω`-span of all pure tensors
`tmul R ω x` with `ω : Ω` and `x ∈ I`. -/
theorem baseChangeSubmodule_eq_span_tmul (I : Submodule R Z) :
    baseChangeSubmodule Ω I =
      Submodule.span Ω {z : BaseChange Ω R Z | ∃ ω : Ω, ∃ x ∈ I, z = BaseChange.tmul R ω x} := by
  apply le_antisymm
  · rw [baseChangeSubmodule_def, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact Submodule.subset_span ⟨1, x.val, x.property, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨ω, x, hx, rfl⟩
    exact tmul_mem_baseChangeSubmodule ω hx

variable {Ω} in
/-- `baseChangeSubmodule Ω I` is contained in `K` iff `tmul R 1 x ∈ K` for all `x ∈ I`. -/
theorem baseChangeSubmodule_le_iff {I : Submodule R Z} {K : Submodule Ω (BaseChange Ω R Z)} :
    baseChangeSubmodule Ω I ≤ K ↔ ∀ x ∈ I, BaseChange.tmul R (1 : Ω) x ∈ K := by
  rw [baseChangeSubmodule_def, Submodule.span_le]
  exact ⟨fun h x hx ↦ h ⟨⟨x, hx⟩, rfl⟩, fun h _ ⟨x, hx⟩ ↦ hx ▸ h x.val x.property⟩

variable {Ω} in
/-- Monotonicity of `baseChangeSubmodule Ω` with respect to inclusion of `R`-submodules. -/
@[gcongr, mono] theorem baseChangeSubmodule_mono {I J : Submodule R Z} (h : I ≤ J) :
    baseChangeSubmodule Ω I ≤ baseChangeSubmodule Ω J :=
  baseChangeSubmodule_le_iff.mpr fun _ hx ↦ tmul_mem_baseChangeSubmodule 1 (h hx)

/-- Scalar extension preserves the bottom submodule. -/
@[simp, grind =] theorem baseChangeSubmodule_bot :
    baseChangeSubmodule Ω (⊥ : Submodule R Z) = ⊥ :=
  le_bot_iff.mp <| baseChangeSubmodule_le_iff.mpr fun x hx ↦ by
    rw [(Submodule.mem_bot R).mp hx, BaseChange.tmul_zero]
    exact Submodule.zero_mem _

/-- Scalar extension preserves the top submodule. -/
@[simp, grind =] theorem baseChangeSubmodule_top :
    baseChangeSubmodule Ω (⊤ : Submodule R Z) = ⊤ :=
  eq_top_iff.mpr fun z _ ↦ by
    induction z using BaseChange.induction_on with
    | tmul ω x => exact tmul_mem_baseChangeSubmodule ω Submodule.mem_top
    | add a b ha hb => exact Submodule.add_mem _ (ha Submodule.mem_top) (hb Submodule.mem_top)

end ExtendedSubmodule

section FiltrationCompatibility
variable (Ω : Type*) {R Z : Type*} [CommRing R] [CommRing Ω] [Algebra R Ω]
  [NonUnitalNonAssocRing Z] [Module R Z] [IsScalarTower R Z Z] [SMulCommClass R Z Z]

/-- Description of `baseChangeSubmodule Ω I` as the `Ω`-span of `includeHom Ω R Z '' I`. -/
theorem baseChangeSubmodule_eq_span_includeHom (I : Submodule R Z) :
    baseChangeSubmodule Ω I =
      Submodule.span Ω (Set.range fun x : I ↦ BaseChange.includeHom Ω R Z x.val) := rfl

variable {Ω} in
/-- For every `x ∈ I`, `includeHom Ω R Z x` belongs to `baseChangeSubmodule Ω I`. -/
theorem includeHom_mem_baseChangeSubmodule {I : Submodule R Z} {x : Z} (hx : x ∈ I) :
    BaseChange.includeHom Ω R Z x ∈ baseChangeSubmodule Ω I :=
  tmul_mem_baseChangeSubmodule 1 hx

/-- Product submodules commute with scalar extension:
`(Ω I) * (Ω J) = Ω (I * J)`. -/
theorem mulSubmodule_baseChangeSubmodule (I J : Submodule R Z) :
    NonAssocAlgebra.mulSubmodule Ω (baseChangeSubmodule Ω I) (baseChangeSubmodule Ω J) =
      baseChangeSubmodule Ω (NonAssocAlgebra.mulSubmodule R I J) := by
  apply le_antisymm
  · rw [NonAssocAlgebra.mulSubmodule_le_iff]
    intro u hu v hv
    have hvMem : ∀ x ∈ I, BaseChange.tmul R (1 : Ω) x * v ∈
        baseChangeSubmodule Ω (NonAssocAlgebra.mulSubmodule R I J) := by
      intro x hx
      have hle : baseChangeSubmodule Ω J ≤
          (baseChangeSubmodule Ω (NonAssocAlgebra.mulSubmodule R I J)).comap
            (LinearMap.mulLeft Ω (BaseChange.tmul R (1 : Ω) x)) := by
        rw [baseChangeSubmodule_le_iff]
        intro y hy
        change BaseChange.tmul R (1 : Ω) x * BaseChange.tmul R (1 : Ω) y ∈
          baseChangeSubmodule Ω (NonAssocAlgebra.mulSubmodule R I J)
        rw [BaseChange.tmul_mul_tmul, one_mul]
        exact tmul_mem_baseChangeSubmodule 1 (NonAssocAlgebra.mul_mem_mulSubmodule hx hy)
      exact hle hv
    have hle : baseChangeSubmodule Ω I ≤
        (baseChangeSubmodule Ω (NonAssocAlgebra.mulSubmodule R I J)).comap
          (LinearMap.mulRight Ω v) := by
      rw [baseChangeSubmodule_le_iff]
      intro x hx
      exact hvMem x hx
    exact hle hu
  · rw [baseChangeSubmodule_le_iff]
    intro z hz
    have hle : NonAssocAlgebra.mulSubmodule R I J ≤
        ((NonAssocAlgebra.mulSubmodule Ω
          (baseChangeSubmodule Ω I) (baseChangeSubmodule Ω J)).restrictScalars R).comap
          (BaseChange.includeHom Ω R Z : Z →ₗ[R] BaseChange Ω R Z) := by
      rw [NonAssocAlgebra.mulSubmodule_le_iff]
      intro x hx y hy
      change BaseChange.includeHom Ω R Z (x * y) ∈
        NonAssocAlgebra.mulSubmodule Ω (baseChangeSubmodule Ω I) (baseChangeSubmodule Ω J)
      rw [map_mul]
      exact NonAssocAlgebra.mul_mem_mulSubmodule
        (includeHom_mem_baseChangeSubmodule hx) (includeHom_mem_baseChangeSubmodule hy)
    exact hle hz

/-- Left-power filtration commutes with scalar extension:
`γ_k(Ω ⊗_R Z) = Ω γ_k(Z)`. -/
theorem leftPower_baseChange (k : ℕ) :
    leftPower Ω (BaseChange Ω R Z) k = baseChangeSubmodule Ω (leftPower R Z k) := by
  induction k with
  | zero => rw [leftPower_zero, leftPower_zero, baseChangeSubmodule_top]
  | succ k ih =>
    rw [leftPower_succ, leftPower_succ, ih,
      ← baseChangeSubmodule_top (Ω := Ω) (R := R) (Z := Z),
      mulSubmodule_baseChangeSubmodule]

/-- Derived series commutes with scalar extension:
`(Ω ⊗_R Z)^{(k)} = Ω Z^{(k)}`. -/
theorem derivedSeries_baseChange (k : ℕ) :
    NonAssocAlgebra.derivedSeries Ω (BaseChange Ω R Z) k =
      baseChangeSubmodule Ω (NonAssocAlgebra.derivedSeries R Z k) := by
  induction k with
  | zero =>
    rw [NonAssocAlgebra.derivedSeries_zero, NonAssocAlgebra.derivedSeries_zero,
      baseChangeSubmodule_top]
  | succ k ih =>
    rw [NonAssocAlgebra.derivedSeries_succ, NonAssocAlgebra.derivedSeries_succ, ih,
      mulSubmodule_baseChangeSubmodule]

end FiltrationCompatibility

section Descent
variable (Ω : Type*) {F Z : Type*} [Field F] [CommRing Ω] [Algebra F Ω] [Nontrivial Ω]
  [NonUnitalNonAssocRing Z] [Module F Z] [IsScalarTower F Z Z] [SMulCommClass F Z Z]

/-- Faithfully flat vanishing descent for extended subspaces over a field extension or
nontrivial commutative `F`-algebra `Ω`: `Ω I = ⊥ ↔ I = ⊥`. -/
theorem baseChangeSubmodule_eq_bot_iff (I : Submodule F Z) :
    baseChangeSubmodule Ω I = ⊥ ↔ I = ⊥ := by
  refine ⟨fun hbot ↦ (Submodule.eq_bot_iff I).mpr fun x hx ↦ ?_, fun h ↦ by
    rw [h, baseChangeSubmodule_bot]⟩
  have hnot : (1 : Ω) ∉ (⊥ : Submodule F Ω) := by
    simpa only [Submodule.mem_bot] using (one_ne_zero (α := Ω))
  obtain ⟨φ, -, hφ⟩ :=
    LinearMap.exists_extend_of_notMem (0 : (⊥ : Submodule F Ω) →ₗ[F] F) hnot (1 : F)
  let retract : BaseChange Ω F Z →ₗ[F] Z :=
    (TensorProduct.lid F Z).toLinearMap.comp
      ((φ.rTensor Z).comp (BaseChange.toTensor.toLinearMap.restrictScalars F))
  have hmem : BaseChange.tmul F (1 : Ω) x ∈ baseChangeSubmodule Ω I :=
    tmul_mem_baseChangeSubmodule 1 hx
  rw [hbot, Submodule.mem_bot] at hmem
  have hretract := congrArg retract hmem
  simp only [retract, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_toLinearMap, BaseChange.toTensor_tmul, LinearMap.rTensor_tmul,
    TensorProduct.lid_tmul, hφ, one_smul, map_zero] at hretract
  exact hretract

/-- Over a field `F`, nilpotency of a Zinbiel `F`-algebra descends along any nontrivial
commutative `F`-algebra `Ω`. -/
theorem isNilpotent_baseChange_iff [IsZinbiel Z] :
    NonAssocAlgebra.IsNilpotent Ω (BaseChange Ω F Z) ↔ NonAssocAlgebra.IsNilpotent F Z := by
  rw [isNilpotent_iff_exists_leftPower_eq_bot, isNilpotent_iff_exists_leftPower_eq_bot]
  refine exists_congr fun n ↦ ?_
  rw [leftPower_baseChange, baseChangeSubmodule_eq_bot_iff]

/-- Over a field `F`, solvability of any non-associative `F`-algebra descends along any
nontrivial commutative `F`-algebra `Ω`. -/
theorem isSolvable_baseChange_iff :
    NonAssocAlgebra.IsSolvable Ω (BaseChange Ω F Z) ↔ NonAssocAlgebra.IsSolvable F Z := by
  rw [NonAssocAlgebra.isSolvable_iff, NonAssocAlgebra.isSolvable_iff]
  refine exists_congr fun m ↦ ?_
  rw [derivedSeries_baseChange, baseChangeSubmodule_eq_bot_iff]

end Descent

end Zinbiel
