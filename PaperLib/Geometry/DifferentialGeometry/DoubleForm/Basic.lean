module

public import Mathlib.LinearAlgebra.ExteriorPower.Pairing
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Algebraic Theory of Bi-Forms and Double Forms

An `(r, s)`-bi-form between `R`-modules `V` and `W` is an element of `(⋀[R]^r V) ⊗[R] (⋀[R]^s W)`,
and an `(r, s)`-double form on `V` is an `(r, s)`-bi-form on `V` and `V`. Over an arbitrary
commutative ring `R` (without finite-dimensionality or inner-product assumptions), this module
develops the bigraded exterior product `BiForm.wedge`, iterated wedge powers `BiForm.wedgePow`,
factor transposition `BiForm.swap` and `DoubleForm.transpose`, symmetric `(r, r)`-double forms
(`DoubleForm.IsCurvatureStructure`, `DoubleForm.curvatureStructures`, `DoubleForm.symmetrize`), and
characteristic-free dual pairings (`BiForm.pairingDual`, `BiForm.pairingRight`).

## Main declarations

* `DifferentialGeometry.BiForm`, `DifferentialGeometry.DoubleForm`: `(r, s)`-bi-forms and
  `(r, s)`-double forms over a commutative ring `R`.
* `DifferentialGeometry.BiForm.ofEq`: degree-transport linear equivalence along `r₁ = r₂` and
  `s₁ = s₂`.
* `DifferentialGeometry.BiForm.one`, `DifferentialGeometry.BiForm.wedge`,
  `DifferentialGeometry.BiForm.wedgePow`: unit `(0, 0)`-bi-form, graded-commutative associative
  wedge product, and iterated wedge powers.
* `DifferentialGeometry.BiForm.swap`, `DifferentialGeometry.DoubleForm.transpose`: factor-swapping
  linear equivalences.
* `DifferentialGeometry.DoubleForm.IsCurvatureStructure`,
  `DifferentialGeometry.DoubleForm.curvatureStructures`,
  `DifferentialGeometry.DoubleForm.symmetrize`: curvature structures, their `R`-submodule, and
  symmetrization.
* `DifferentialGeometry.BiForm.pairingDual`, `DifferentialGeometry.BiForm.pairingRight`:
  characteristic-free dual pairings.

## References

* Brian Klatt, *A Generalization of Thorpe's Inequality*, arXiv:2106.13848 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped TensorProduct
open exteriorPower

namespace DifferentialGeometry

/-- An `(r, s)`-bi-form between `R`-modules `V` and `W`, realized as
`(⋀[R]^r V) ⊗[R] (⋀[R]^s W)`. -/
abbrev BiForm (R V W : Type*) [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (r s : ℕ) : Type _ :=
  (⋀[R]^r V) ⊗[R] (⋀[R]^s W)

/-- An `(r, s)`-double form on an `R`-module `V`, realized as `BiForm R V V r s`. -/
abbrev DoubleForm (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]
    (r s : ℕ) : Type _ :=
  BiForm R V V r s

section Algebraic

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

namespace BiForm

/-- Degree-transport linear equivalence `BiForm R V W r₁ s₁ ≃ₗ[R] BiForm R V W r₂ s₂` along
equalities `hr : r₁ = r₂` and `hs : s₁ = s₂`. -/
def ofEq {r₁ r₂ s₁ s₂ : ℕ} (hr : r₁ = r₂) (hs : s₁ = s₂) :
    BiForm R V W r₁ s₁ ≃ₗ[R] BiForm R V W r₂ s₂ :=
  TensorProduct.congr
    (LinearEquiv.ofEq (⋀[R]^r₁ V) (⋀[R]^r₂ V) (congrArg (fun k ↦ ⋀[R]^k V) hr))
    (LinearEquiv.ofEq (⋀[R]^s₁ W) (⋀[R]^s₂ W) (congrArg (fun k ↦ ⋀[R]^k W) hs))

/-- Definitional unfolding of `BiForm.ofEq`. -/
theorem ofEq_def {r₁ r₂ s₁ s₂ : ℕ} (hr : r₁ = r₂) (hs : s₁ = s₂) :
    (ofEq hr hs : BiForm R V W r₁ s₁ ≃ₗ[R] BiForm R V W r₂ s₂) =
      TensorProduct.congr
        (LinearEquiv.ofEq (⋀[R]^r₁ V) (⋀[R]^r₂ V) (congrArg (fun k ↦ ⋀[R]^k V) hr))
        (LinearEquiv.ofEq (⋀[R]^s₁ W) (⋀[R]^s₂ W) (congrArg (fun k ↦ ⋀[R]^k W) hs)) := by rfl

@[simp]
theorem ofEq_refl {r s : ℕ} (hr : r = r) (hs : s = s) (T : BiForm R V W r s) :
    ofEq hr hs T = T := by
  induction T using TensorProduct.inductionOn with
  | tmul x y => simp [ofEq_def]
  | add T₁ T₂ h₁ h₂ => rw [LinearEquiv.map_add, h₁, h₂]

@[simp, grind =]
theorem ofEq_tmul {r₁ r₂ s₁ s₂ : ℕ} (hr : r₁ = r₂) (hs : s₁ = s₂)
    (x : ⋀[R]^r₁ V) (y : ⋀[R]^s₁ W) :
    ofEq hr hs (x ⊗ₜ[R] y) =
      LinearEquiv.ofEq (⋀[R]^r₁ V) (⋀[R]^r₂ V) (congrArg (fun k ↦ ⋀[R]^k V) hr) x ⊗ₜ[R]
        LinearEquiv.ofEq (⋀[R]^s₁ W) (⋀[R]^s₂ W) (congrArg (fun k ↦ ⋀[R]^k W) hs) y := by rfl

/-- Action of `BiForm.ofEq` on a pure tensor of `exteriorPower.ιMulti` wedges. -/
theorem ofEq_ιMulti_tmul {r₁ r₂ s₁ s₂ : ℕ} (hr : r₁ = r₂) (hs : s₁ = s₂)
    (u : Fin r₁ → V) (w : Fin s₁ → W) :
    ofEq hr hs (ιMulti R r₁ u ⊗ₜ[R] ιMulti R s₁ w) =
      ιMulti R r₂ (u ∘ Fin.cast hr.symm) ⊗ₜ[R] ιMulti R s₂ (w ∘ Fin.cast hs.symm) := by
  subst hr hs; rfl

/-- Composition of two `BiForm.ofEq` degree transports. -/
theorem ofEq_trans {r₁ r₂ r₃ s₁ s₂ s₃ : ℕ} (hr₁ : r₁ = r₂) (hs₁ : s₁ = s₂)
    (hr₂ : r₂ = r₃) (hs₂ : s₂ = s₃) :
    ((ofEq hr₁ hs₁).trans (ofEq hr₂ hs₂) : BiForm R V W r₁ s₁ ≃ₗ[R] BiForm R V W r₃ s₃) =
      ofEq (hr₁.trans hr₂) (hs₁.trans hs₂) := by
  subst hr₁ hr₂ hs₁ hs₂; ext T; simp

@[simp]
theorem ofEq_ofEq {r₁ r₂ r₃ s₁ s₂ s₃ : ℕ} (hr₁ : r₁ = r₂) (hs₁ : s₁ = s₂)
    (hr₂ : r₂ = r₃) (hs₂ : s₂ = s₃) (T : BiForm R V W r₁ s₁) :
    ofEq hr₂ hs₂ (ofEq hr₁ hs₁ T) = ofEq (hr₁.trans hr₂) (hs₁.trans hs₂) T := by
  subst hr₁ hr₂ hs₁ hs₂; simp

/-- The inverse of `BiForm.ofEq` reverses the degree equalities. -/
theorem ofEq_symm {r₁ r₂ s₁ s₂ : ℕ} (hr : r₁ = r₂) (hs : s₁ = s₂) :
    ((ofEq hr hs).symm : BiForm R V W r₂ s₂ ≃ₗ[R] BiForm R V W r₁ s₁) =
      ofEq hr.symm hs.symm := by
  subst hr hs; ext T; rw [LinearEquiv.symm_apply_eq]; simp

variable (R V W) in
/-- The unit `(0, 0)`-bi-form `(zeroEquiv R V).symm 1 ⊗ₜ[R] (zeroEquiv R W).symm 1`. -/
def one : BiForm R V W 0 0 :=
  (zeroEquiv R V).symm 1 ⊗ₜ[R] (zeroEquiv R W).symm 1

/-- Definitional unfolding of `BiForm.one`. -/
theorem one_def : one R V W = (zeroEquiv R V).symm 1 ⊗ₜ[R] (zeroEquiv R W).symm 1 := by rfl

/-- Expression of `BiForm.one` as a pure tensor of degree-zero `exteriorPower.ιMulti` terms. -/
theorem one_eq_ιMulti_zero :
    one R V W = ιMulti R 0 (0 : Fin 0 → V) ⊗ₜ[R] ιMulti R 0 (0 : Fin 0 → W) := by
  rw [one_def, zeroEquiv_symm_apply, zeroEquiv_symm_apply, one_smul, one_smul]
  congr 2 <;> exact Subsingleton.elim _ _

/-- Expression of `BiForm.one` using arbitrary degree-zero families of vectors. -/
theorem one_eq_ιMulti (u : Fin 0 → V) (w : Fin 0 → W) :
    one R V W = ιMulti R 0 u ⊗ₜ[R] ιMulti R 0 w := by
  rw [one_eq_ιMulti_zero]; congr 2 <;> exact Subsingleton.elim _ _

variable (R V W) in
/-- The bigraded exterior product `BiForm.wedge` on bi-forms, sending `(x₁ ⊗ₜ y₁) (x₂ ⊗ₜ y₂)` to
`(x₁ ∧ x₂) ⊗ₜ (y₁ ∧ y₂)`. -/
def wedge (r₁ s₁ r₂ s₂ : ℕ) :
    BiForm R V W r₁ s₁ →ₗ[R] BiForm R V W r₂ s₂ →ₗ[R] BiForm R V W (r₁ + r₂) (s₁ + s₂) :=
  TensorProduct.map₂ (exteriorPower.wedge R V r₁ r₂) (exteriorPower.wedge R W s₁ s₂)

/-- Definitional unfolding of `BiForm.wedge`. -/
theorem wedge_def (r₁ s₁ r₂ s₂ : ℕ) :
    wedge R V W r₁ s₁ r₂ s₂ =
      TensorProduct.map₂ (exteriorPower.wedge R V r₁ r₂) (exteriorPower.wedge R W s₁ s₂) := by rfl

@[simp, grind =]
theorem wedge_tmul {r₁ s₁ r₂ s₂ : ℕ} (x₁ : ⋀[R]^r₁ V) (y₁ : ⋀[R]^s₁ W)
    (x₂ : ⋀[R]^r₂ V) (y₂ : ⋀[R]^s₂ W) :
    wedge R V W r₁ s₁ r₂ s₂ (x₁ ⊗ₜ[R] y₁) (x₂ ⊗ₜ[R] y₂) =
      exteriorPower.wedge R V r₁ r₂ x₁ x₂ ⊗ₜ[R]
        exteriorPower.wedge R W s₁ s₂ y₁ y₂ := by rfl

private theorem coe_exterior_one_mul {M : Type*} [AddCommGroup M] [Module R M] {k : ℕ}
    (x : ⋀[R]^k M) :
    ((exteriorPower.wedge R M 0 k ((zeroEquiv R M).symm 1) x : ⋀[R]^(0 + k) M) :
        ExteriorAlgebra R M) = x := by
  have h1 : ((zeroEquiv R M).symm 1 : ExteriorAlgebra R M) = 1 := by
    rw [zeroEquiv_symm_apply, one_smul]; simp
  rw [coe_wedge, h1, one_mul]

private theorem coe_exterior_mul_one {M : Type*} [AddCommGroup M] [Module R M] {k : ℕ}
    (x : ⋀[R]^k M) :
    ((exteriorPower.wedge R M k 0 x ((zeroEquiv R M).symm 1) : ⋀[R]^(k + 0) M) :
        ExteriorAlgebra R M) = x := by
  have h1 : ((zeroEquiv R M).symm 1 : ExteriorAlgebra R M) = 1 := by
    rw [zeroEquiv_symm_apply, one_smul]; simp
  rw [coe_wedge, h1, mul_one]

/-- Left unit law for `BiForm.wedge` with `BiForm.one`. -/
theorem wedge_one_left {r s : ℕ} (T : BiForm R V W r s) :
    ofEq (Nat.zero_add r) (Nat.zero_add s) (wedge R V W 0 0 r s (one R V W) T) = T := by
  induction T using TensorProduct.inductionOn with
  | tmul x y =>
    rw [one_def, wedge_tmul, ofEq_tmul]
    congr 1 <;> exact Subtype.ext (by simpa using coe_exterior_one_mul _)
  | add T₁ T₂ h₁ h₂ => rw [map_add, LinearEquiv.map_add, h₁, h₂]

/-- Right unit law for `BiForm.wedge` with `BiForm.one`. -/
theorem wedge_one_right {r s : ℕ} (T : BiForm R V W r s) :
    wedge R V W r s 0 0 T (one R V W) = T := by
  induction T using TensorProduct.inductionOn with
  | tmul x y =>
    rw [one_def, wedge_tmul]; congr 1 <;> exact Subtype.ext (coe_exterior_mul_one _)
  | add T₁ T₂ h₁ h₂ => rw [map_add, LinearMap.add_apply, h₁, h₂]

/-- Associativity of `BiForm.wedge` up to degree transport `Nat.add_assoc`. -/
theorem wedge_assoc {r₁ s₁ r₂ s₂ r₃ s₃ : ℕ} (T₁ : BiForm R V W r₁ s₁)
    (T₂ : BiForm R V W r₂ s₂) (T₃ : BiForm R V W r₃ s₃) :
    ofEq (Nat.add_assoc r₁ r₂ r₃) (Nat.add_assoc s₁ s₂ s₃)
        (wedge R V W (r₁ + r₂) (s₁ + s₂) r₃ s₃ (wedge R V W r₁ s₁ r₂ s₂ T₁ T₂) T₃) =
      wedge R V W r₁ s₁ (r₂ + r₃) (s₂ + s₃) T₁ (wedge R V W r₂ s₂ r₃ s₃ T₂ T₃) := by
  induction T₁ using TensorProduct.inductionOn with
  | add T₁ T₁' h₁ h₁' => simp only [map_add, LinearMap.add_apply, h₁, h₁']
  | tmul x₁ y₁ =>
    induction T₂ using TensorProduct.inductionOn with
    | add T₂ T₂' h₂ h₂' => simp only [map_add, LinearMap.add_apply, h₂, h₂']
    | tmul x₂ y₂ =>
      induction T₃ using TensorProduct.inductionOn with
      | add T₃ T₃' h₃ h₃' => simp only [map_add, h₃, h₃']
      | tmul x₃ y₃ =>
        rw [wedge_tmul, wedge_tmul, wedge_tmul, wedge_tmul, ofEq_tmul]
        congr 1 <;> exact Subtype.ext (by simp [mul_assoc])

/-- Transporting the left factor of `BiForm.wedge` along `BiForm.ofEq`. -/
theorem wedge_ofEq_left {r₁ r₁' s₁ s₁' r₂ s₂ : ℕ} (hr : r₁ = r₁') (hs : s₁ = s₁')
    (T₁ : BiForm R V W r₁ s₁) (T₂ : BiForm R V W r₂ s₂) :
    wedge R V W r₁' s₁' r₂ s₂ (ofEq hr hs T₁) T₂ =
      ofEq (by omega) (by omega) (wedge R V W r₁ s₁ r₂ s₂ T₁ T₂) := by
  subst hr hs; simp

/-- Transporting the right factor of `BiForm.wedge` along `BiForm.ofEq`. -/
theorem wedge_ofEq_right {r₁ s₁ r₂ r₂' s₂ s₂' : ℕ} (hr : r₂ = r₂') (hs : s₂ = s₂')
    (T₁ : BiForm R V W r₁ s₁) (T₂ : BiForm R V W r₂ s₂) :
    wedge R V W r₁ s₁ r₂' s₂' T₁ (ofEq hr hs T₂) =
      ofEq (by omega) (by omega) (wedge R V W r₁ s₁ r₂ s₂ T₁ T₂) := by
  subst hr hs; simp

private theorem exterior_mul_anticomm {M : Type*} [AddCommGroup M] [Module R M] {k l : ℕ}
    (x : ⋀[R]^k M) (y : ⋀[R]^l M) :
    (x : ExteriorAlgebra R M) * y = (-1 : ℤ) ^ (k * l) • ((y : ExteriorAlgebra R M) * x) := by
  have hx : x ∈ Submodule.span R (Set.range (ιMulti R k)) := by rw [ιMulti_span]; trivial
  have hy : y ∈ Submodule.span R (Set.range (ιMulti R l)) := by rw [ιMulti_span]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx_mem =>
    obtain ⟨u, rfl⟩ := hx_mem
    induction hy using Submodule.span_induction with
    | mem y hy_mem =>
      obtain ⟨v, rfl⟩ := hy_mem
      simp only [ιMulti_apply_coe]
      rw [ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm, mul_comm k l]; simp [Units.smul_def]
    | zero => simp
    | add y₁ y₂ _ _ hy₁ hy₂ => simp only [Submodule.coe_add, mul_add, add_mul, smul_add, hy₁, hy₂]
    | smul c y _ hy => simp only [SetLike.val_smul, mul_smul_comm, smul_mul_assoc, smul_comm c, hy]
  | zero => simp
  | add x₁ x₂ _ _ hx₁ hx₂ => simp only [Submodule.coe_add, add_mul, mul_add, smul_add, hx₁, hx₂]
  | smul c x _ hx => simp only [SetLike.val_smul, smul_mul_assoc, mul_smul_comm, smul_comm c, hx]

/-- Graded commutativity of `BiForm.wedge`: swapping factors of bidegrees `(r₁, s₁)` and
`(r₂, s₂)` introduces the Koszul sign `(-1 : ℤ) ^ (r₁ * r₂ + s₁ * s₂)`. -/
theorem wedge_comm {r₁ s₁ r₂ s₂ : ℕ} (T₁ : BiForm R V W r₁ s₁) (T₂ : BiForm R V W r₂ s₂) :
    ofEq (Nat.add_comm r₁ r₂) (Nat.add_comm s₁ s₂) (wedge R V W r₁ s₁ r₂ s₂ T₁ T₂) =
      (-1 : ℤ) ^ (r₁ * r₂ + s₁ * s₂) • wedge R V W r₂ s₂ r₁ s₁ T₂ T₁ := by
  induction T₁ using TensorProduct.inductionOn with
  | add T₁ T₁' h₁ h₁' =>
    rw [map_add, LinearMap.add_apply, LinearEquiv.map_add, h₁, h₁', map_add, smul_add]
  | tmul x₁ y₁ =>
    induction T₂ using TensorProduct.inductionOn with
    | add T₂ T₂' h₂ h₂' =>
      rw [map_add, LinearEquiv.map_add, h₂, h₂', map_add, LinearMap.add_apply, smul_add]
    | tmul x₂ y₂ =>
      have hx : LinearEquiv.ofEq (⋀[R]^(r₁ + r₂) V) (⋀[R]^(r₂ + r₁) V)
          (congrArg (fun k ↦ ⋀[R]^k V) (Nat.add_comm r₁ r₂))
          (exteriorPower.wedge R V r₁ r₂ x₁ x₂) =
          (-1 : ℤ) ^ (r₁ * r₂) • exteriorPower.wedge R V r₂ r₁ x₂ x₁ :=
        Subtype.ext (by simpa [coe_wedge, SetLike.val_smul_of_tower] using
          exterior_mul_anticomm x₁ x₂)
      have hy : LinearEquiv.ofEq (⋀[R]^(s₁ + s₂) W) (⋀[R]^(s₂ + s₁) W)
          (congrArg (fun k ↦ ⋀[R]^k W) (Nat.add_comm s₁ s₂))
          (exteriorPower.wedge R W s₁ s₂ y₁ y₂) =
          (-1 : ℤ) ^ (s₁ * s₂) • exteriorPower.wedge R W s₂ s₁ y₂ y₁ :=
        Subtype.ext (by simpa [coe_wedge, SetLike.val_smul_of_tower] using
          exterior_mul_anticomm y₁ y₂)
      rw [wedge_tmul, wedge_tmul, ofEq_tmul, hx, hy]
      simp only [← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one,
        TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, ← pow_add,
        add_comm (s₁ * s₂) (r₁ * r₂)]

/-- Commutativity of `BiForm.wedge` when `r₁ * r₂ + s₁ * s₂` is even. -/
theorem wedge_comm_of_even {r₁ s₁ r₂ s₂ : ℕ} (h : Even (r₁ * r₂ + s₁ * s₂))
    (T₁ : BiForm R V W r₁ s₁) (T₂ : BiForm R V W r₂ s₂) :
    ofEq (Nat.add_comm r₁ r₂) (Nat.add_comm s₁ s₂) (wedge R V W r₁ s₁ r₂ s₂ T₁ T₂) =
      wedge R V W r₂ s₂ r₁ s₁ T₂ T₁ := by
  rw [wedge_comm, h.neg_one_pow, one_smul]

/-- The `p`-th exterior power `T^p` of an `(r, s)`-bi-form `T` by iterated `BiForm.wedge`. -/
def wedgePow {r s : ℕ} (T : BiForm R V W r s) : (p : ℕ) → BiForm R V W (r * p) (s * p)
  | 0 => one R V W
  | p + 1 => wedge R V W (r * p) (s * p) r s (wedgePow T p) T

@[simp]
theorem wedgePow_zero {r s : ℕ} (T : BiForm R V W r s) : wedgePow T 0 = one R V W := by rfl

/-- Recursive step unfolding `BiForm.wedgePow T (p + 1)`. -/
theorem wedgePow_succ {r s : ℕ} (T : BiForm R V W r s) (p : ℕ) :
    wedgePow T (p + 1) = wedge R V W (r * p) (s * p) r s (wedgePow T p) T := by rfl

/-- The `1`-st wedge power of a bi-form equals itself after degree transport. -/
theorem wedgePow_one {r s : ℕ} (T : BiForm R V W r s) :
    ofEq (Nat.mul_one r) (Nat.mul_one s) (wedgePow T 1) = T := by
  rw [wedgePow_succ, wedgePow_zero]; exact wedge_one_left T

/-- Multiplicativity of `BiForm.wedgePow` in the exponent `p + q`. -/
theorem wedgePow_add {r s : ℕ} (T : BiForm R V W r s) (p q : ℕ) :
    ofEq (Nat.mul_add r p q) (Nat.mul_add s p q) (wedgePow T (p + q)) =
      wedge R V W (r * p) (s * p) (r * q) (s * q) (wedgePow T p) (wedgePow T q) := by
  induction q with
  | zero =>
    change ofEq rfl rfl (wedgePow T p) =
      wedge R V W (r * p) (s * p) 0 0 (wedgePow T p) (one R V W)
    rw [wedge_one_right, ofEq_refl]
  | succ q ih =>
    change ofEq (Nat.mul_add r p (q + 1)) (Nat.mul_add s p (q + 1))
        (wedge R V W (r * (p + q)) (s * (p + q)) r s (wedgePow T (p + q)) T) =
      wedge R V W (r * p) (s * p) (r * q + r) (s * q + s) (wedgePow T p)
        (wedge R V W (r * q) (s * q) r s (wedgePow T q) T)
    have hstep : wedgePow T (p + q) = ofEq (Nat.mul_add r p q).symm (Nat.mul_add s p q).symm
        (wedge R V W (r * p) (s * p) (r * q) (s * q) (wedgePow T p) (wedgePow T q)) := by
      rw [← ih]; simp
    rw [hstep, wedge_ofEq_left, ofEq_ofEq, ← wedge_assoc]

variable (R V W) in
/-- Swapping the two exterior-power factors, `BiForm R V W r s ≃ₗ[R] BiForm R W V s r`. -/
def swap (r s : ℕ) : BiForm R V W r s ≃ₗ[R] BiForm R W V s r :=
  TensorProduct.comm R (⋀[R]^r V) (⋀[R]^s W)

/-- Definitional unfolding of `BiForm.swap`. -/
theorem swap_def (r s : ℕ) :
    swap R V W r s = TensorProduct.comm R (⋀[R]^r V) (⋀[R]^s W) := by rfl

@[simp, grind =]
theorem swap_tmul {r s : ℕ} (x : ⋀[R]^r V) (y : ⋀[R]^s W) :
    swap R V W r s (x ⊗ₜ[R] y) = y ⊗ₜ[R] x := by rfl

@[simp]
theorem swap_swap {r s : ℕ} (T : BiForm R V W r s) :
    swap R W V s r (swap R V W r s T) = T := by
  induction T using TensorProduct.inductionOn with
  | tmul x y => simp
  | add T₁ T₂ h₁ h₂ => rw [LinearEquiv.map_add, LinearEquiv.map_add, h₁, h₂]

@[simp]
theorem swap_one : swap R V W 0 0 (one R V W) = one R W V := by
  rw [one_def, one_def, swap_tmul]

/-- `BiForm.swap` commutes with degree transport `BiForm.ofEq`. -/
theorem swap_ofEq {r₁ r₂ s₁ s₂ : ℕ} (hr : r₁ = r₂) (hs : s₁ = s₂) (T : BiForm R V W r₁ s₁) :
    swap R V W r₂ s₂ (ofEq hr hs T) = ofEq hs hr (swap R V W r₁ s₁ T) := by
  subst hr hs; simp

/-- `BiForm.swap` distributes over `BiForm.wedge`. -/
theorem swap_wedge {r₁ s₁ r₂ s₂ : ℕ} (T₁ : BiForm R V W r₁ s₁) (T₂ : BiForm R V W r₂ s₂) :
    swap R V W (r₁ + r₂) (s₁ + s₂) (wedge R V W r₁ s₁ r₂ s₂ T₁ T₂) =
      wedge R W V s₁ r₁ s₂ r₂ (swap R V W r₁ s₁ T₁) (swap R V W r₂ s₂ T₂) := by
  induction T₁ using TensorProduct.inductionOn with
  | add T₁ T₁' h₁ h₁' =>
    rw [map_add, LinearMap.add_apply, LinearEquiv.map_add, LinearEquiv.map_add, map_add,
      LinearMap.add_apply, h₁, h₁']
  | tmul x₁ y₁ =>
    induction T₂ using TensorProduct.inductionOn with
    | add T₂ T₂' h₂ h₂' => rw [map_add, LinearEquiv.map_add, h₂, h₂', LinearEquiv.map_add, map_add]
    | tmul x₂ y₂ => simp

/-- `BiForm.swap` commutes with `BiForm.wedgePow`. -/
theorem swap_wedgePow {r s : ℕ} (T : BiForm R V W r s) (p : ℕ) :
    swap R V W (r * p) (s * p) (wedgePow T p) = wedgePow (swap R V W r s T) p := by
  induction p with
  | zero => simp
  | succ p ih =>
    change swap R V W (r * p + r) (s * p + s)
        (wedge R V W (r * p) (s * p) r s (wedgePow T p) T) = _
    rw [swap_wedge, ih]; rfl

variable (R V W) in
/-- Pairing between `(r, s)`-bi-forms on `Module.Dual R V` and `Module.Dual R W` and
`(r, s)`-bi-forms on `V` and `W`, induced by `exteriorPower.pairingDual`. -/
def pairingDual (r s : ℕ) :
    BiForm R (Module.Dual R V) (Module.Dual R W) r s →ₗ[R] Module.Dual R (BiForm R V W r s) :=
  (TensorProduct.map₂ (_root_.exteriorPower.pairingDual R V r)
    (_root_.exteriorPower.pairingDual R W s)).compr₂ (TensorProduct.lid R R).toLinearMap

/-- Definitional unfolding of `BiForm.pairingDual`. -/
theorem pairingDual_def (r s : ℕ) :
    pairingDual R V W r s =
      (TensorProduct.map₂ (_root_.exteriorPower.pairingDual R V r)
        (_root_.exteriorPower.pairingDual R W s)).compr₂
          (TensorProduct.lid R R).toLinearMap := by rfl

@[simp, grind =]
theorem pairingDual_tmul {r s : ℕ} (φ : ⋀[R]^r (Module.Dual R V))
    (ψ : ⋀[R]^s (Module.Dual R W)) (x : ⋀[R]^r V) (y : ⋀[R]^s W) :
    pairingDual R V W r s (φ ⊗ₜ[R] ψ) (x ⊗ₜ[R] y) =
      _root_.exteriorPower.pairingDual R V r φ x *
        _root_.exteriorPower.pairingDual R W s ψ y := by
  simp [pairingDual_def]

/-- Evaluation of `BiForm.pairingDual` on pure tensors of `exteriorPower.ιMulti` wedges. -/
theorem pairingDual_ιMulti_tmul {r s : ℕ} (f : Fin r → Module.Dual R V)
    (g : Fin s → Module.Dual R W) (u : Fin r → V) (w : Fin s → W) :
    pairingDual R V W r s (ιMulti R r f ⊗ₜ[R] ιMulti R s g) (ιMulti R r u ⊗ₜ[R] ιMulti R s w) =
      (Matrix.of fun i j ↦ f j (u i)).det * (Matrix.of fun i j ↦ g j (w i)).det := by
  rw [pairingDual_tmul, pairingDual_ιMulti_ιMulti, pairingDual_ιMulti_ιMulti]

variable (R V W) in
/-- Right pairing of an `(r, s)`-bi-form `T : BiForm R V W r s` with an element of
`⋀[R]^s (Module.Dual R W)`, returning an element of `⋀[R]^r V`. -/
def pairingRight (r s : ℕ) :
    BiForm R V W r s →ₗ[R] ⋀[R]^s (Module.Dual R W) →ₗ[R] ⋀[R]^r V :=
  ((LinearMap.llcomp R (BiForm R V W r s) ((⋀[R]^r V) ⊗[R] R) (⋀[R]^r V)
      (TensorProduct.rid R (⋀[R]^r V)).toLinearMap).comp
    ((TensorProduct.mapBilinear (RingHom.id R) (⋀[R]^r V) (⋀[R]^s W) (⋀[R]^r V) R
        LinearMap.id).comp (_root_.exteriorPower.pairingDual R W s))).flip

/-- Definitional unfolding of `BiForm.pairingRight` on pure tensors. -/
theorem pairingRight_def (r s : ℕ) (x : ⋀[R]^r V) (y : ⋀[R]^s W) :
    pairingRight R V W r s (x ⊗ₜ[R] y) =
      ((LinearMap.lsmul R (⋀[R]^r V)).flip x).comp
        ((_root_.exteriorPower.pairingDual R W s).flip y) := by
  ext ψ; simp [pairingRight]

@[simp, grind =]
theorem pairingRight_tmul {r s : ℕ} (x : ⋀[R]^r V) (y : ⋀[R]^s W)
    (ψ : ⋀[R]^s (Module.Dual R W)) :
    pairingRight R V W r s (x ⊗ₜ[R] y) ψ = _root_.exteriorPower.pairingDual R W s ψ y • x := by
  simp [pairingRight]

/-- Action of `BiForm.pairingRight` on pure tensors of `exteriorPower.ιMulti` wedges. -/
theorem pairingRight_ιMulti_tmul {r s : ℕ} (u : Fin r → V) (w : Fin s → W)
    (g : Fin s → Module.Dual R W) :
    pairingRight R V W r s (ιMulti R r u ⊗ₜ[R] ιMulti R s w) (ιMulti R s g) =
      (Matrix.of fun i j ↦ g j (w i)).det • ιMulti R r u := by
  rw [pairingRight_tmul, pairingDual_ιMulti_ιMulti]

/-- Compatibility between `BiForm.pairingDual` and `BiForm.pairingRight`. -/
theorem pairingDual_tmul_eq_pairingDual_pairingRight {r s : ℕ}
    (φ : ⋀[R]^r (Module.Dual R V)) (ψ : ⋀[R]^s (Module.Dual R W)) (T : BiForm R V W r s) :
    pairingDual R V W r s (φ ⊗ₜ[R] ψ) T =
      _root_.exteriorPower.pairingDual R V r φ (pairingRight R V W r s T ψ) := by
  induction T using TensorProduct.inductionOn with
  | tmul x y => rw [pairingDual_tmul, pairingRight_tmul, map_smul, smul_eq_mul, mul_comm]
  | add T₁ T₂ h₁ h₂ => rw [map_add, map_add, LinearMap.add_apply, map_add, h₁, h₂]

end BiForm

end Algebraic

/-! ### Double forms, transpose, and curvature structures -/

section DoubleFormSection

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

namespace DoubleForm

variable (R V) in
/-- Transposition of an `(r, s)`-double form, swapping its two exterior-power factors. -/
abbrev transpose (r s : ℕ) : DoubleForm R V r s ≃ₗ[R] DoubleForm R V s r := BiForm.swap R V V r s

/-- Definitional unfolding of `DoubleForm.transpose`. -/
theorem transpose_def (r s : ℕ) : transpose R V r s = BiForm.swap R V V r s := by rfl

/-- Action of `DoubleForm.transpose` on a pure tensor. -/
theorem transpose_tmul {r s : ℕ} (x : ⋀[R]^r V) (y : ⋀[R]^s V) :
    transpose R V r s (x ⊗ₜ[R] y) = y ⊗ₜ[R] x := by rfl

/-- Transposing a double form twice recovers the original double form. -/
theorem transpose_transpose {r s : ℕ} (T : DoubleForm R V r s) :
    transpose R V s r (transpose R V r s T) = T := BiForm.swap_swap T

/-- `DoubleForm.transpose` distributes over `BiForm.wedge`. -/
theorem transpose_wedge {r₁ s₁ r₂ s₂ : ℕ} (T₁ : DoubleForm R V r₁ s₁)
    (T₂ : DoubleForm R V r₂ s₂) :
    transpose R V (r₁ + r₂) (s₁ + s₂) (BiForm.wedge R V V r₁ s₁ r₂ s₂ T₁ T₂) =
      BiForm.wedge R V V s₁ r₁ s₂ r₂ (transpose R V r₁ s₁ T₁) (transpose R V r₂ s₂ T₂) :=
  BiForm.swap_wedge T₁ T₂

/-- `DoubleForm.transpose` commutes with `BiForm.wedgePow`. -/
theorem transpose_wedgePow {r s : ℕ} (T : DoubleForm R V r s) (p : ℕ) :
    transpose R V (r * p) (s * p) (BiForm.wedgePow T p) =
      BiForm.wedgePow (transpose R V r s T) p := BiForm.swap_wedgePow T p

/-- An `(r, r)`-double form `T` is a **curvature structure** if it equals its transpose. -/
def IsCurvatureStructure {r : ℕ} (T : DoubleForm R V r r) : Prop := transpose R V r r T = T

/-- Definitional unfolding of `DoubleForm.IsCurvatureStructure`. -/
theorem isCurvatureStructure_def {r : ℕ} (T : DoubleForm R V r r) :
    IsCurvatureStructure T = (transpose R V r r T = T) := by rfl

@[grind =]
theorem isCurvatureStructure_iff {r : ℕ} (T : DoubleForm R V r r) :
    T.IsCurvatureStructure ↔ transpose R V r r T = T := by rw [isCurvatureStructure_def]

@[simp]
theorem isCurvatureStructure_zero {r : ℕ} : IsCurvatureStructure (0 : DoubleForm R V r r) := by
  simp [IsCurvatureStructure]

@[simp]
theorem isCurvatureStructure_one : IsCurvatureStructure (BiForm.one R V V) := by
  rw [IsCurvatureStructure, transpose_def, BiForm.swap_one]

/-- Curvature structures are closed under addition. -/
theorem IsCurvatureStructure.add {r : ℕ} {T₁ T₂ : DoubleForm R V r r}
    (h₁ : T₁.IsCurvatureStructure) (h₂ : T₂.IsCurvatureStructure) :
    (T₁ + T₂).IsCurvatureStructure := by rw [isCurvatureStructure_iff, map_add, h₁, h₂]

/-- Curvature structures are closed under negation. -/
theorem IsCurvatureStructure.neg {r : ℕ} {T : DoubleForm R V r r}
    (h : T.IsCurvatureStructure) : (-T).IsCurvatureStructure := by
  rw [isCurvatureStructure_iff, ← neg_one_smul R T, map_smul, h]

/-- Curvature structures are closed under subtraction. -/
theorem IsCurvatureStructure.sub {r : ℕ} {T₁ T₂ : DoubleForm R V r r}
    (h₁ : T₁.IsCurvatureStructure) (h₂ : T₂.IsCurvatureStructure) :
    (T₁ - T₂).IsCurvatureStructure := by rw [isCurvatureStructure_iff, map_sub, h₁, h₂]

/-- Curvature structures are closed under scalar multiplication. -/
theorem IsCurvatureStructure.smul {r : ℕ} (c : R) {T : DoubleForm R V r r}
    (h : T.IsCurvatureStructure) : (c • T).IsCurvatureStructure := by
  rw [isCurvatureStructure_iff, map_smul, h]

/-- Curvature structures are closed under `BiForm.wedge`. -/
theorem IsCurvatureStructure.wedge {r₁ r₂ : ℕ} {T₁ : DoubleForm R V r₁ r₁}
    {T₂ : DoubleForm R V r₂ r₂} (h₁ : T₁.IsCurvatureStructure) (h₂ : T₂.IsCurvatureStructure) :
    IsCurvatureStructure (BiForm.wedge R V V r₁ r₁ r₂ r₂ T₁ T₂) := by
  rw [isCurvatureStructure_iff, transpose_wedge, h₁, h₂]

/-- Curvature structures are closed under `BiForm.wedgePow`. -/
theorem IsCurvatureStructure.wedgePow {r : ℕ} {T : DoubleForm R V r r}
    (h : T.IsCurvatureStructure) (p : ℕ) :
    IsCurvatureStructure (BiForm.wedgePow T p) := by
  rw [isCurvatureStructure_iff, transpose_wedgePow, h]

variable (R V) in
/-- The `R`-submodule of `(r, r)`-curvature structures on `V`. -/
def curvatureStructures (r : ℕ) : Submodule R (DoubleForm R V r r) where
  carrier := {T | T.IsCurvatureStructure}
  zero_mem' := isCurvatureStructure_zero
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ h := h.smul c

@[simp, grind =]
theorem mem_curvatureStructures_iff {r : ℕ} (T : DoubleForm R V r r) :
    T ∈ curvatureStructures R V r ↔ T.IsCurvatureStructure := by
  change T ∈ {U : DoubleForm R V r r | U.IsCurvatureStructure} ↔ _; simp

/-- Symmetrization `T + transpose T` of an `(r, r)`-double form. -/
def symmetrize {r : ℕ} (T : DoubleForm R V r r) : DoubleForm R V r r := T + transpose R V r r T

/-- Definitional unfolding of `DoubleForm.symmetrize`. -/
theorem symmetrize_def {r : ℕ} (T : DoubleForm R V r r) :
    T.symmetrize = T + transpose R V r r T := by rfl

@[simp]
theorem symmetrize_isCurvatureStructure {r : ℕ} (T : DoubleForm R V r r) :
    T.symmetrize.IsCurvatureStructure := by
  rw [isCurvatureStructure_iff, symmetrize_def, map_add, transpose_transpose, add_comm]

end DoubleForm

end DoubleFormSection

end DifferentialGeometry
