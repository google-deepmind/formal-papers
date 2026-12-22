/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import TauCeti.Algebra.QuadraticAlgebra.DualNumber

import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Sobrero's Biharmonic Algebra

This module constructs Sobrero's biharmonic algebra `Complex.BiharmonicAlgebra`, defined as the
commutative complex quadratic algebra `QuadraticAlgebra ℂ 1 (2 * Complex.I)` generated over `ℂ` by
`e₁ = 1` and `e₂` satisfying `e₂ ^ 2 = 1 + 2i e₂`. Because `(e₂ - i)^2 = 0`, the nilpotent
element `ρ = e₁ ^ 2 + e₂ ^ 2 = 2 e₁ + 2i e₂` satisfies `ρ ^ 2 = 0` and gives an explicit `ℂ`-algebra
isomorphism `Complex.BiharmonicAlgebra.algEquivDualNumber : BiharmonicAlgebra ≃ₐ[ℂ] DualNumber ℂ`.

The algebra carries the `L²` norm transported from `WithLp 2 (ℂ × ℂ)` along `(re, im)`, which
makes `BiharmonicAlgebra` a complete finite-dimensional `ℂ`- and `ℝ`-normed space with continuous
submultiplicative-up-to-constant multiplication (`‖a * b‖ ≤ 3 * ‖a‖ * ‖b‖`), though not a normed
ring because `‖e₂‖ = 1` while `‖e₂ ^ 2‖ = √5 > 1`. It also defines the `4` real coordinate
projections `comp1`..`comp4`, totalized ring inversion `Inv`, and the isometric embedding
`ofPlane : ℂ →ₗᵢ[ℝ] BiharmonicAlgebra` of the biharmonic plane `ℝ e₁ ⊕ ℝ e₂`.

## Main declarations

* `Complex.BiharmonicAlgebra`, `Complex.BiharmonicAlgebra.mk`, `Complex.BiharmonicAlgebra.re`,
  `Complex.BiharmonicAlgebra.im`, `Complex.BiharmonicAlgebra.linearEquivLp`,
  `Complex.BiharmonicAlgebra.linearIsometryEquivLp`, `Complex.BiharmonicAlgebra.uniformEquivLp`,
  `Complex.BiharmonicAlgebra.norm_mul_le`.
* `Complex.BiharmonicAlgebra.e₁`, `Complex.BiharmonicAlgebra.e₂`, `Complex.BiharmonicAlgebra.ρ`,
  `Complex.BiharmonicAlgebra.e₁_def`, `Complex.BiharmonicAlgebra.e₂_def`,
  `Complex.BiharmonicAlgebra.ρ_def`, `Complex.BiharmonicAlgebra.e₂_sq`,
  `Complex.BiharmonicAlgebra.e₂_eq_sub_ρ`, `Complex.BiharmonicAlgebra.ρ_eq_sq_add_sq`,
  `Complex.BiharmonicAlgebra.ρ_sq`, `Complex.BiharmonicAlgebra.e₂_mul_ρ`,
  `Complex.BiharmonicAlgebra.ρ_mul_e₂`, `Complex.BiharmonicAlgebra.one_lt_norm_e₂_sq`.
* `Complex.BiharmonicAlgebra.dualFst`, `Complex.BiharmonicAlgebra.dualSnd`,
  `Complex.BiharmonicAlgebra.dualFstCLM`, `Complex.BiharmonicAlgebra.dualSndCLM`,
  `Complex.BiharmonicAlgebra.algEquivDualNumber`, `Complex.BiharmonicAlgebra.isUnit_iff`,
  `Complex.BiharmonicAlgebra.isZeroDivisor_iff`, `Complex.BiharmonicAlgebra.instInv`,
  `Complex.BiharmonicAlgebra.mul_inv_cancel`.
* `Complex.BiharmonicAlgebra.comp1`, `Complex.BiharmonicAlgebra.comp2`,
  `Complex.BiharmonicAlgebra.comp3`, `Complex.BiharmonicAlgebra.comp4`,
  `Complex.BiharmonicAlgebra.biharmonicPoint`, `Complex.BiharmonicAlgebra.ofPlane`,
  `Complex.BiharmonicAlgebra.biharmonicPlane`, `Complex.BiharmonicAlgebra.ofPlane_sub_inv_eq`.

## References

* L. Sobrero, *Theorie der ebenen Elastizität unter Benutzung eines Systems hyperkomplexer
  Zahlen*, Hamburger Math. Einzelschriften **17** (1934).
* S. V. Gryshchuk, S. A. Plaksa, *A hypercomplex method for solving piecewise continuous
  biharmonic problem in domains with corner points*, arXiv:2504.17351 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Complex DualNumber

namespace Complex

/-- Sobrero's biharmonic algebra `ℂ[e₂]/(e₂² - 2i e₂ - 1)`, realized as the commutative
quadratic algebra `QuadraticAlgebra ℂ 1 (2 * Complex.I)`. -/
def BiharmonicAlgebra : Type := QuadraticAlgebra ℂ 1 (2 * Complex.I)

namespace BiharmonicAlgebra

noncomputable section

/-! ### Algebraic Instances and Coordinate API -/

instance : Inhabited BiharmonicAlgebra :=
  inferInstanceAs (Inhabited (QuadraticAlgebra ℂ 1 (2 * Complex.I)))

instance : Nontrivial BiharmonicAlgebra :=
  inferInstanceAs (Nontrivial (QuadraticAlgebra ℂ 1 (2 * Complex.I)))

instance : CommRing BiharmonicAlgebra :=
  inferInstanceAs (CommRing (QuadraticAlgebra ℂ 1 (2 * Complex.I)))

instance : Algebra ℂ BiharmonicAlgebra :=
  inferInstanceAs (Algebra ℂ (QuadraticAlgebra ℂ 1 (2 * Complex.I)))

instance : Algebra ℝ BiharmonicAlgebra :=
  inferInstanceAs (Algebra ℝ (QuadraticAlgebra ℂ 1 (2 * Complex.I)))

instance : IsScalarTower ℝ ℂ BiharmonicAlgebra :=
  inferInstanceAs (IsScalarTower ℝ ℂ (QuadraticAlgebra ℂ 1 (2 * Complex.I)))

instance : CharZero BiharmonicAlgebra :=
  inferInstanceAs (CharZero (QuadraticAlgebra ℂ 1 (2 * Complex.I)))

instance : Module.Finite ℂ BiharmonicAlgebra :=
  inferInstanceAs (Module.Finite ℂ (QuadraticAlgebra ℂ 1 (2 * Complex.I)))

instance : Module.Finite ℝ BiharmonicAlgebra :=
  Module.Finite.trans ℂ BiharmonicAlgebra

/-- Construct an element of `BiharmonicAlgebra` from its `e₁`- and `e₂`-coordinates in `ℂ`. -/
def mk (z₁ z₂ : ℂ) : BiharmonicAlgebra := QuadraticAlgebra.mk z₁ z₂

/-- The `e₁`-coordinate in `ℂ` of an element of `BiharmonicAlgebra`. -/
def re (a : BiharmonicAlgebra) : ℂ := QuadraticAlgebra.re a

/-- The `e₂`-coordinate in `ℂ` of an element of `BiharmonicAlgebra`. -/
def im (a : BiharmonicAlgebra) : ℂ := QuadraticAlgebra.im a

@[simp, grind =] theorem re_mk (z₁ z₂ : ℂ) : (mk z₁ z₂).re = z₁ := rfl

@[simp, grind =] theorem im_mk (z₁ z₂ : ℂ) : (mk z₁ z₂).im = z₂ := rfl

@[simp] theorem eta (a : BiharmonicAlgebra) : mk a.re a.im = a := QuadraticAlgebra.mk_eta a

/-- Two elements of `BiharmonicAlgebra` are equal iff their `e₁`- and `e₂`-coordinates agree. -/
@[ext]
theorem ext {a b : BiharmonicAlgebra} (hre : a.re = b.re) (him : a.im = b.im) : a = b :=
  QuadraticAlgebra.ext hre him

@[simp] theorem re_zero : (0 : BiharmonicAlgebra).re = 0 := rfl

@[simp] theorem im_zero : (0 : BiharmonicAlgebra).im = 0 := rfl

@[simp] theorem re_one : (1 : BiharmonicAlgebra).re = 1 := rfl

@[simp] theorem im_one : (1 : BiharmonicAlgebra).im = 0 := rfl

@[simp] theorem re_add (a b : BiharmonicAlgebra) : (a + b).re = a.re + b.re := rfl

@[simp] theorem im_add (a b : BiharmonicAlgebra) : (a + b).im = a.im + b.im := rfl

@[simp] theorem re_neg (a : BiharmonicAlgebra) : (-a).re = -a.re := rfl

@[simp] theorem im_neg (a : BiharmonicAlgebra) : (-a).im = -a.im := rfl

@[simp] theorem re_sub (a b : BiharmonicAlgebra) : (a - b).re = a.re - b.re := rfl

@[simp] theorem im_sub (a b : BiharmonicAlgebra) : (a - b).im = a.im - b.im := rfl

@[simp] theorem re_smul (c : ℂ) (a : BiharmonicAlgebra) : (c • a).re = c * a.re := rfl

@[simp] theorem im_smul (c : ℂ) (a : BiharmonicAlgebra) : (c • a).im = c * a.im := rfl

@[simp] theorem re_real_smul (r : ℝ) (a : BiharmonicAlgebra) :
    (r • a).re = (r : ℂ) * a.re := by
  rw [← algebraMap_smul ℂ r a, re_smul, Complex.coe_algebraMap]

@[simp] theorem im_real_smul (r : ℝ) (a : BiharmonicAlgebra) :
    (r • a).im = (r : ℂ) * a.im := by
  rw [← algebraMap_smul ℂ r a, im_smul, Complex.coe_algebraMap]

@[simp] theorem re_algebraMap (c : ℂ) : (algebraMap ℂ BiharmonicAlgebra c).re = c := rfl

@[simp] theorem im_algebraMap (c : ℂ) : (algebraMap ℂ BiharmonicAlgebra c).im = 0 := rfl

@[simp]
theorem re_mul (a b : BiharmonicAlgebra) :
    (a * b).re = a.re * b.re + a.im * b.im := by
  let a' : QuadraticAlgebra ℂ 1 (2 * Complex.I) := a
  let b' : QuadraticAlgebra ℂ 1 (2 * Complex.I) := b
  change QuadraticAlgebra.re (a' * b') = _
  rw [QuadraticAlgebra.re_mul]
  change a.re * b.re + 1 * a.im * b.im = _
  ring

@[simp]
theorem im_mul (a b : BiharmonicAlgebra) :
    (a * b).im = a.re * b.im + a.im * b.re + (2 * Complex.I) * a.im * b.im := by
  let a' : QuadraticAlgebra ℂ 1 (2 * Complex.I) := a
  let b' : QuadraticAlgebra ℂ 1 (2 * Complex.I) := b
  change QuadraticAlgebra.im (a' * b') = _
  rw [QuadraticAlgebra.im_mul]
  rfl

/-- Canonical equivalence between `BiharmonicAlgebra` and `ℂ × ℂ`. -/
@[simps apply symm_apply]
def equivProd : BiharmonicAlgebra ≃ ℂ × ℂ where
  toFun a := (a.re, a.im)
  invFun p := mk p.1 p.2

/-- Canonical `ℂ`-linear equivalence between `BiharmonicAlgebra` and `WithLp 2 (ℂ × ℂ)`. -/
@[simps apply symm_apply]
def linearEquivLp : BiharmonicAlgebra ≃ₗ[ℂ] WithLp 2 (ℂ × ℂ) where
  toFun a := WithLp.toLp 2 (a.re, a.im)
  invFun p := mk p.fst p.snd
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-! ### `L²` Norm, Completeness, and Continuity of Multiplication -/

instance : NormedAddCommGroup BiharmonicAlgebra :=
  NormedAddCommGroup.induced BiharmonicAlgebra (WithLp 2 (ℂ × ℂ))
    linearEquivLp linearEquivLp.injective

instance : NormedSpace ℂ BiharmonicAlgebra :=
  NormedSpace.induced ℂ BiharmonicAlgebra (WithLp 2 (ℂ × ℂ)) linearEquivLp

instance : NormedSpace ℝ BiharmonicAlgebra :=
  NormedSpace.induced ℝ BiharmonicAlgebra (WithLp 2 (ℂ × ℂ)) (linearEquivLp.restrictScalars ℝ)

/-- The `L²` norm on `BiharmonicAlgebra` is induced from `WithLp 2 (ℂ × ℂ)`. -/
theorem norm_def (a : BiharmonicAlgebra) : ‖a‖ = ‖WithLp.toLp 2 (a.re, a.im)‖ := rfl

/-- The squared norm on `BiharmonicAlgebra` equals `‖a.re‖ ^ 2 + ‖a.im‖ ^ 2`. -/
theorem norm_sq_eq (a : BiharmonicAlgebra) : ‖a‖ ^ 2 = ‖a.re‖ ^ 2 + ‖a.im‖ ^ 2 := by
  rw [norm_def, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]

/-- The norm on `BiharmonicAlgebra` equals `√(‖a.re‖ ^ 2 + ‖a.im‖ ^ 2)`. -/
theorem norm_eq_sqrt (a : BiharmonicAlgebra) : ‖a‖ = √(‖a.re‖ ^ 2 + ‖a.im‖ ^ 2) := by
  rw [norm_def, WithLp.prod_norm_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]

theorem norm_re_le (a : BiharmonicAlgebra) : ‖a.re‖ ≤ ‖a‖ := by
  simpa only [norm_def, WithLp.toLp_fst] using
    WithLp.norm_fst_le (x := WithLp.toLp 2 (a.re, a.im))

theorem norm_im_le (a : BiharmonicAlgebra) : ‖a.im‖ ≤ ‖a‖ := by
  simpa only [norm_def, WithLp.toLp_snd] using
    WithLp.norm_snd_le (x := WithLp.toLp 2 (a.re, a.im))

/-- Canonical `ℂ`-linear isometric equivalence `BiharmonicAlgebra ≃ₗᵢ[ℂ] WithLp 2 (ℂ × ℂ)`. -/
def linearIsometryEquivLp : BiharmonicAlgebra ≃ₗᵢ[ℂ] WithLp 2 (ℂ × ℂ) where
  __ := linearEquivLp
  norm_map' _ := rfl

@[simp]
theorem linearIsometryEquivLp_apply (a : BiharmonicAlgebra) :
    linearIsometryEquivLp a = WithLp.toLp 2 (a.re, a.im) := rfl

@[simp]
theorem linearIsometryEquivLp_symm_apply (p : WithLp 2 (ℂ × ℂ)) :
    linearIsometryEquivLp.symm p = mk p.fst p.snd := rfl

/-- Canonical uniform equivalence `BiharmonicAlgebra ≃ᵤ WithLp 2 (ℂ × ℂ)`. -/
def uniformEquivLp : BiharmonicAlgebra ≃ᵤ WithLp 2 (ℂ × ℂ) where
  toEquiv := linearIsometryEquivLp.toEquiv
  uniformContinuous_toFun := linearIsometryEquivLp.isometry.uniformContinuous
  uniformContinuous_invFun := linearIsometryEquivLp.symm.isometry.uniformContinuous

@[simp]
theorem uniformEquivLp_apply (a : BiharmonicAlgebra) :
    uniformEquivLp a = WithLp.toLp 2 (a.re, a.im) := rfl

@[simp]
theorem uniformEquivLp_symm_apply (p : WithLp 2 (ℂ × ℂ)) :
    uniformEquivLp.symm p = mk p.fst p.snd := rfl

instance : CompleteSpace BiharmonicAlgebra :=
  (completeSpace_congr (e := uniformEquivLp.toEquiv)
    uniformEquivLp.isUniformEmbedding).mpr inferInstance

/-- Multiplication in `BiharmonicAlgebra` satisfies `‖a * b‖ ≤ 3 * ‖a‖ * ‖b‖`. -/
theorem norm_mul_le (a b : BiharmonicAlgebra) : ‖a * b‖ ≤ 3 * ‖a‖ * ‖b‖ := by
  have hsq : ‖a * b‖ ^ 2 ≤ (3 * ‖a‖ * ‖b‖) ^ 2 := by
    set x₁ := ‖a.re‖
    set x₂ := ‖a.im‖
    set y₁ := ‖b.re‖
    set y₂ := ‖b.im‖
    have hre1 : ‖(a * b).re‖ ≤ x₁ * y₁ + x₂ * y₂ := by
      rw [re_mul]
      exact (norm_add_le _ _).trans (by simp [x₁, x₂, y₁, y₂])
    have him1 : ‖(a * b).im‖ ≤ x₁ * y₂ + x₂ * (y₁ + 2 * y₂) := by
      rw [im_mul]
      calc ‖a.re * b.im + a.im * b.re + 2 * I * a.im * b.im‖
          ≤ ‖a.re * b.im + a.im * b.re‖ + ‖2 * I * a.im * b.im‖ := norm_add_le _ _
        _ ≤ (x₁ * y₂ + x₂ * y₁) + 2 * x₂ * y₂ := by
          gcongr
          · exact (norm_add_le _ _).trans (by simp [x₁, x₂, y₁, y₂])
          · simp [x₂, y₂, mul_assoc]
        _ = x₁ * y₂ + x₂ * (y₁ + 2 * y₂) := by ring
    have hre_sq : ‖(a * b).re‖ ^ 2 ≤ (x₁ * y₁ + x₂ * y₂) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hre1 2
    have him_sq : ‖(a * b).im‖ ^ 2 ≤ (x₁ * y₂ + x₂ * (y₁ + 2 * y₂)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) him1 2
    have hcs1 : (x₁ * y₁ + x₂ * y₂) ^ 2 ≤ (x₁ ^ 2 + x₂ ^ 2) * (y₁ ^ 2 + y₂ ^ 2) := by
      nlinarith [sq_nonneg (x₁ * y₂ - x₂ * y₁)]
    have hcs2 : (x₁ * y₂ + x₂ * (y₁ + 2 * y₂)) ^ 2 ≤
        (x₁ ^ 2 + x₂ ^ 2) * (y₂ ^ 2 + (y₁ + 2 * y₂) ^ 2) := by
      nlinarith [sq_nonneg (x₁ * (y₁ + 2 * y₂) - x₂ * y₂)]
    have hy_quad : y₂ ^ 2 + (y₁ + 2 * y₂) ^ 2 ≤ 7 * (y₁ ^ 2 + y₂ ^ 2) := by
      nlinarith [sq_nonneg (2 * y₁ - y₂), sq_nonneg y₁, sq_nonneg y₂]
    have hcs2' : (x₁ * y₂ + x₂ * (y₁ + 2 * y₂)) ^ 2 ≤
        7 * ((x₁ ^ 2 + x₂ ^ 2) * (y₁ ^ 2 + y₂ ^ 2)) :=
      hcs2.trans (by
        have hx_nn : 0 ≤ x₁ ^ 2 + x₂ ^ 2 := by positivity
        nlinarith)
    rw [norm_sq_eq, mul_pow, mul_pow, norm_sq_eq a, norm_sq_eq b]
    change ‖(a * b).re‖ ^ 2 + ‖(a * b).im‖ ^ 2 ≤ 3 ^ 2 * (x₁ ^ 2 + x₂ ^ 2) * (y₁ ^ 2 + y₂ ^ 2)
    nlinarith [mul_nonneg (add_nonneg (sq_nonneg x₁) (sq_nonneg x₂))
      (add_nonneg (sq_nonneg y₁) (sq_nonneg y₂))]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

instance : ContinuousMul BiharmonicAlgebra := by
  have hbil : IsBoundedBilinearMap ℝ (fun p : BiharmonicAlgebra × BiharmonicAlgebra ↦ p.1 * p.2) :=
    { add_left := add_mul
      smul_left := smul_mul_assoc
      add_right := mul_add
      smul_right := mul_smul_comm
      bound := ⟨3, zero_lt_three, fun x y ↦ by
        simpa only [mul_assoc] using norm_mul_le x y⟩ }
  exact ⟨hbil.continuous⟩

/-! ### Canonical Basis Elements `e₁`, `e₂` and the Nilpotent `ρ` -/

/-- The multiplicative identity `e₁ = 1` of `BiharmonicAlgebra`. -/
def e₁ : BiharmonicAlgebra := 1

/-- The canonical imaginary-plane generator `e₂ = ω` of `BiharmonicAlgebra`, satisfying
`e₂ ^ 2 = e₁ + 2i e₂`. -/
def e₂ : BiharmonicAlgebra := QuadraticAlgebra.omega

/-- The canonical nonzero nilpotent element `ρ = e₁ ^ 2 + e₂ ^ 2 = 2 • e₁ + 2i • e₂`. -/
def ρ : BiharmonicAlgebra := (2 : ℂ) • e₁ + (2 * Complex.I) • e₂

theorem e₁_def : e₁ = 1 := rfl

theorem e₂_def : e₂ = QuadraticAlgebra.omega := rfl

theorem ρ_def : ρ = (2 : ℂ) • e₁ + (2 * Complex.I) • e₂ := rfl

@[simp] theorem re_e₁ : e₁.re = 1 := rfl

@[simp] theorem im_e₁ : e₁.im = 0 := rfl

@[simp] theorem re_e₂ : e₂.re = 0 := rfl

@[simp] theorem im_e₂ : e₂.im = 1 := rfl

@[simp] theorem re_ρ : ρ.re = 2 := by simp [ρ_def]

@[simp] theorem im_ρ : ρ.im = 2 * Complex.I := by simp [ρ_def]

@[simp] theorem e₁_mul_e₁ : e₁ * e₁ = e₁ := one_mul e₁

@[simp] theorem e₁_mul_e₂ : e₁ * e₂ = e₂ := one_mul e₂

@[simp] theorem e₂_mul_e₁ : e₂ * e₁ = e₂ := mul_one e₂

/-- Multiplication relation `e₂ * e₂ = e₁ + (2 * Complex.I) • e₂`. -/
@[simp]
theorem e₂_mul_e₂ : e₂ * e₂ = e₁ + (2 * Complex.I) • e₂ := by
  ext <;> simp

/-- Quadratic defining relation `e₂ ^ 2 = e₁ + (2 * Complex.I) • e₂`. -/
theorem e₂_sq : e₂ ^ 2 = e₁ + (2 * Complex.I) • e₂ := by
  rw [sq, e₂_mul_e₂]

/-- `e₁` has unit norm. -/
@[simp]
theorem norm_e₁ : ‖e₁‖ = 1 := by
  rw [norm_eq_sqrt]; simp

/-- `e₂` has unit norm. -/
@[simp]
theorem norm_e₂ : ‖e₂‖ = 1 := by
  rw [norm_eq_sqrt]; simp

/-- `‖e₂ ^ 2‖ = √5 > 1`, so `BiharmonicAlgebra` is not a normed ring under the `L²` norm. -/
theorem one_lt_norm_e₂_sq : 1 < ‖e₂ ^ 2‖ := by
  have hsq : ‖e₂ ^ 2‖ = √5 := by
    rw [norm_eq_sqrt, e₂_sq]
    simp only [re_add, re_e₁, re_smul, re_e₂, mul_zero, add_zero, norm_one, one_pow,
      im_add, im_e₁, im_smul, im_e₂, mul_one, zero_add, norm_mul, Complex.norm_ofNat,
      norm_I]
    norm_num
  rw [hsq]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-- `ρ` is nonzero (`ρ.re = 2 ≠ 0`). -/
theorem ρ_ne_zero : ρ ≠ 0 := fun h ↦ by
  have hre : ρ.re = (0 : BiharmonicAlgebra).re := congrArg re h
  simp at hre

/-- `ρ` equals `e₁ ^ 2 + e₂ ^ 2`. -/
theorem ρ_eq_sq_add_sq : ρ = e₁ ^ 2 + e₂ ^ 2 := by
  rw [ρ_def, e₂_sq, e₁_def, one_pow, two_smul]
  abel

/-- `ρ * ρ = 0`. -/
theorem ρ_mul_ρ : ρ * ρ = 0 := by
  ext
  · simp only [re_mul, re_ρ, im_ρ, re_zero]
    calc 2 * 2 + 2 * I * (2 * I) = 4 + 4 * I ^ 2 := by ring
      _ = 0 := by simp [I_sq]
  · simp only [im_mul, re_ρ, im_ρ, im_zero]
    calc 2 * (2 * I) + 2 * I * 2 + 2 * I * (2 * I) * (2 * I)
        = 8 * I + 8 * I * I ^ 2 := by ring
      _ = 0 := by simp [I_sq]

/-- `ρ ^ 2 = 0`. -/
@[simp]
theorem ρ_sq : ρ ^ 2 = 0 := by
  rw [sq, ρ_mul_ρ]

/-- `e₂ * ρ = Complex.I • ρ`. -/
theorem e₂_mul_ρ : e₂ * ρ = Complex.I • ρ := by
  ext
  · simp only [re_mul, re_e₂, im_e₂, re_ρ, im_ρ, re_smul]; ring
  · simp only [im_mul, re_e₂, im_e₂, re_ρ, im_ρ, im_smul]
    calc 0 * (2 * I) + 1 * 2 + 2 * I * 1 * (2 * I) = 2 + 4 * I ^ 2 := by ring
      _ = 2 * I ^ 2 := by rw [I_sq]; ring
      _ = I * (2 * I) := by ring

/-- `ρ * e₂ = Complex.I • ρ`. -/
theorem ρ_mul_e₂ : ρ * e₂ = Complex.I • ρ := by
  rw [mul_comm, e₂_mul_ρ]

/-- `‖ρ‖ = √8`. -/
theorem norm_ρ : ‖ρ‖ = √8 := by
  rw [norm_eq_sqrt, re_ρ, im_ρ]
  simp only [Complex.norm_ofNat, norm_mul, norm_I, mul_one]
  norm_num

/-! ### Dual-Number Splitting and Algebra Equivalence -/

/-- The scalar dual-number coordinate `a.re + Complex.I * a.im` of `a : BiharmonicAlgebra`. -/
def dualFst (a : BiharmonicAlgebra) : ℂ := a.re + Complex.I * a.im

/-- The nilpotent `ρ`-coordinate `-(Complex.I / 2) * a.im` of `a : BiharmonicAlgebra`. -/
def dualSnd (a : BiharmonicAlgebra) : ℂ := -(Complex.I / 2) * a.im

theorem dualFst_def (a : BiharmonicAlgebra) : dualFst a = a.re + Complex.I * a.im := rfl

theorem dualSnd_def (a : BiharmonicAlgebra) : dualSnd a = -(Complex.I / 2) * a.im := rfl

@[simp] theorem dualFst_mk (z₁ z₂ : ℂ) : dualFst (mk z₁ z₂) = z₁ + Complex.I * z₂ := rfl

@[simp] theorem dualSnd_mk (z₁ z₂ : ℂ) : dualSnd (mk z₁ z₂) = -(Complex.I / 2) * z₂ := rfl

@[simp] theorem dualFst_zero : dualFst 0 = 0 := by simp [dualFst_def]

@[simp] theorem dualSnd_zero : dualSnd 0 = 0 := by simp [dualSnd_def]

@[simp] theorem dualFst_one : dualFst 1 = 1 := by simp [dualFst_def]

@[simp] theorem dualSnd_one : dualSnd 1 = 0 := by simp [dualSnd_def]

@[simp] theorem dualFst_e₁ : dualFst e₁ = 1 := dualFst_one

@[simp] theorem dualSnd_e₁ : dualSnd e₁ = 0 := dualSnd_one

@[simp] theorem dualFst_e₂ : dualFst e₂ = Complex.I := by simp [dualFst_def]

@[simp] theorem dualSnd_e₂ : dualSnd e₂ = -(Complex.I / 2) := by simp [dualSnd_def]

@[simp] theorem dualFst_ρ : dualFst ρ = 0 := by
  rw [dualFst_def, re_ρ, im_ρ]
  calc (2 : ℂ) + I * (2 * I) = 2 + 2 * I ^ 2 := by ring
    _ = 0 := by simp [I_sq]

@[simp] theorem dualSnd_ρ : dualSnd ρ = 1 := by
  rw [dualSnd_def, im_ρ]
  calc -(I / 2) * (2 * I) = -(I * I) := by ring
    _ = 1 := by simp

@[simp]
theorem dualFst_add (a b : BiharmonicAlgebra) : dualFst (a + b) = dualFst a + dualFst b := by
  simp only [dualFst_def, re_add, im_add]; ring

@[simp]
theorem dualSnd_add (a b : BiharmonicAlgebra) : dualSnd (a + b) = dualSnd a + dualSnd b := by
  simp only [dualSnd_def, im_add]; ring

@[simp]
theorem dualFst_neg (a : BiharmonicAlgebra) : dualFst (-a) = -dualFst a := by
  simp only [dualFst_def, re_neg, im_neg]; ring

@[simp]
theorem dualSnd_neg (a : BiharmonicAlgebra) : dualSnd (-a) = -dualSnd a := by
  simp only [dualSnd_def, im_neg]; ring

@[simp]
theorem dualFst_sub (a b : BiharmonicAlgebra) : dualFst (a - b) = dualFst a - dualFst b := by
  simp only [dualFst_def, re_sub, im_sub]; ring

@[simp]
theorem dualSnd_sub (a b : BiharmonicAlgebra) : dualSnd (a - b) = dualSnd a - dualSnd b := by
  simp only [dualSnd_def, im_sub]; ring

@[simp]
theorem dualFst_smul (c : ℂ) (a : BiharmonicAlgebra) : dualFst (c • a) = c * dualFst a := by
  simp only [dualFst_def, re_smul, im_smul]; ring

@[simp]
theorem dualSnd_smul (c : ℂ) (a : BiharmonicAlgebra) : dualSnd (c • a) = c * dualSnd a := by
  simp only [dualSnd_def, im_smul]; ring

@[simp]
theorem dualFst_real_smul (r : ℝ) (a : BiharmonicAlgebra) :
    dualFst (r • a) = (r : ℂ) * dualFst a := by
  rw [← algebraMap_smul ℂ r a, dualFst_smul, Complex.coe_algebraMap]

@[simp]
theorem dualSnd_real_smul (r : ℝ) (a : BiharmonicAlgebra) :
    dualSnd (r • a) = (r : ℂ) * dualSnd a := by
  rw [← algebraMap_smul ℂ r a, dualSnd_smul, Complex.coe_algebraMap]

@[simp]
theorem dualFst_mul (a b : BiharmonicAlgebra) : dualFst (a * b) = dualFst a * dualFst b := by
  simp only [dualFst_def, re_mul, im_mul]
  calc (a.re * b.re + a.im * b.im) + I * (a.re * b.im + a.im * b.re + 2 * I * a.im * b.im)
      = a.re * b.re + a.im * b.im + I * a.re * b.im + I * a.im * b.re +
          2 * (I * I) * a.im * b.im := by ring
    _ = a.re * b.re - a.im * b.im + I * a.re * b.im + I * a.im * b.re := by
          rw [I_mul_I]; ring
    _ = (a.re + I * a.im) * (b.re + I * b.im) := by
          calc a.re * b.re - a.im * b.im + I * a.re * b.im + I * a.im * b.re
              = a.re * b.re + I * I * a.im * b.im + I * a.re * b.im + I * a.im * b.re := by
                  rw [I_mul_I]; ring
            _ = (a.re + I * a.im) * (b.re + I * b.im) := by ring

@[simp]
theorem dualSnd_mul (a b : BiharmonicAlgebra) :
    dualSnd (a * b) = dualFst a * dualSnd b + dualSnd a * dualFst b := by
  simp only [dualFst_def, dualSnd_def, im_mul]
  calc -(I / 2) * (a.re * b.im + a.im * b.re + 2 * I * a.im * b.im)
      = -(I / 2) * a.re * b.im - (I / 2) * a.im * b.re - (I * I) * a.im * b.im := by ring
    _ = -(I / 2) * a.re * b.im - (I / 2) * a.im * b.re + a.im * b.im := by
          rw [I_mul_I]; ring
    _ = (a.re + I * a.im) * (-(I / 2) * b.im) + -(I / 2) * a.im * (b.re + I * b.im) := by
          calc -(I / 2) * a.re * b.im - (I / 2) * a.im * b.re + a.im * b.im
              = -(I / 2) * a.re * b.im - (I / 2) * a.im * b.re - (I * I) * a.im * b.im := by
                  rw [I_mul_I]; ring
            _ = _ := by ring

/-- `dualFst` as a `ℂ`-linear map. -/
@[simps]
def dualFstLM : BiharmonicAlgebra →ₗ[ℂ] ℂ where
  toFun := dualFst
  map_add' := dualFst_add
  map_smul' := dualFst_smul

/-- `dualSnd` as a `ℂ`-linear map. -/
@[simps]
def dualSndLM : BiharmonicAlgebra →ₗ[ℂ] ℂ where
  toFun := dualSnd
  map_add' := dualSnd_add
  map_smul' := dualSnd_smul

/-- `dualFst` as a continuous `ℂ`-linear map. -/
def dualFstCLM : BiharmonicAlgebra →L[ℂ] ℂ :=
  dualFstLM.mkContinuous 2 fun a ↦ by
    change ‖dualFst a‖ ≤ 2 * ‖a‖
    rw [dualFst_def]
    calc ‖a.re + I * a.im‖ ≤ ‖a.re‖ + ‖I * a.im‖ := norm_add_le _ _
      _ = ‖a.re‖ + ‖a.im‖ := by simp
      _ ≤ ‖a‖ + ‖a‖ := add_le_add (norm_re_le a) (norm_im_le a)
      _ = 2 * ‖a‖ := by ring

/-- `dualSnd` as a continuous `ℂ`-linear map. -/
def dualSndCLM : BiharmonicAlgebra →L[ℂ] ℂ :=
  dualSndLM.mkContinuous 1 fun a ↦ by
    change ‖dualSnd a‖ ≤ 1 * ‖a‖
    rw [dualSnd_def, one_mul, norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat]
    calc (1 / 2 : ℝ) * ‖a.im‖ ≤ 1 * ‖a.im‖ := by nlinarith [norm_nonneg a.im]
      _ = ‖a.im‖ := one_mul _
      _ ≤ ‖a‖ := norm_im_le a

@[simp] theorem dualFstCLM_apply (a : BiharmonicAlgebra) : dualFstCLM a = dualFst a := rfl

@[simp] theorem dualSndCLM_apply (a : BiharmonicAlgebra) : dualSndCLM a = dualSnd a := rfl

@[continuity, fun_prop]
theorem continuous_dualFst : Continuous dualFst := dualFstCLM.continuous

@[continuity, fun_prop]
theorem continuous_dualSnd : Continuous dualSnd := dualSndCLM.continuous

/-- Every element of `BiharmonicAlgebra` decomposes uniquely in the dual basis `(e₁, ρ)`. -/
theorem eq_add_smul_ρ (a : BiharmonicAlgebra) : a = dualFst a • e₁ + dualSnd a • ρ := by
  ext
  · simp only [re_add, re_smul, re_e₁, mul_one, re_ρ, dualFst_def, dualSnd_def]
    ring
  · simp only [im_add, im_smul, im_e₁, mul_zero, zero_add, im_ρ, dualFst_def, dualSnd_def]
    calc a.im = -(I * I) * a.im := by rw [I_mul_I]; ring
      _ = -(I / 2) * a.im * (2 * I) := by ring

/-- Two elements of `BiharmonicAlgebra` are equal iff their `dualFst` and `dualSnd` match. -/
theorem ext_dual {a b : BiharmonicAlgebra} (h₁ : dualFst a = dualFst b)
    (h₂ : dualSnd a = dualSnd b) : a = b := by
  rw [eq_add_smul_ρ a, eq_add_smul_ρ b, h₁, h₂]

/-- Multiplication by `ρ` extracts the scalar dual-number coordinate: `a * ρ = dualFst a • ρ`. -/
@[simp]
theorem mul_ρ (a : BiharmonicAlgebra) : a * ρ = dualFst a • ρ := by
  apply ext_dual <;> simp

/-- `ρ * a = dualFst a • ρ`. -/
@[simp]
theorem ρ_mul (a : BiharmonicAlgebra) : ρ * a = dualFst a • ρ := by
  rw [mul_comm, mul_ρ]

/-- Decomposition of `e₂` in the basis `(e₁, ρ)`: `e₂ = I • e₁ - (I / 2) • ρ`. -/
theorem e₂_eq_sub_ρ : e₂ = Complex.I • e₁ - (Complex.I / 2) • ρ := by
  apply ext_dual <;> simp [sub_eq_add_neg]

/-- `dualFst` as a unital `ℂ`-algebra homomorphism `BiharmonicAlgebra →ₐ[ℂ] ℂ`. -/
def dualFstAlgHom : BiharmonicAlgebra →ₐ[ℂ] ℂ where
  toFun := dualFst
  map_one' := dualFst_one
  map_mul' := dualFst_mul
  map_zero' := dualFst_zero
  map_add' := dualFst_add
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one]

/-- The canonical `ℂ`-algebra isomorphism `BiharmonicAlgebra ≃ₐ[ℂ] DualNumber ℂ` sending
`a` to `(dualFst a) + (dualSnd a) • ε` (built from
`QuadraticAlgebra.algEquivDualNumberOfDoubleRoot`). -/
def algEquivDualNumber : BiharmonicAlgebra ≃ₐ[ℂ] DualNumber ℂ :=
  let scaleDualEquiv : DualNumber ℂ ≃ₐ[ℂ] DualNumber ℂ :=
    AlgEquiv.ofAlgHom
      (DualNumber.lift ⟨(Algebra.ofId ℂ _, (-(I / 2) • (ε : DualNumber ℂ))),
        by ext <;> simp, fun _ ↦ Commute.all _ _⟩)
      (DualNumber.lift ⟨(Algebra.ofId ℂ _, ((2 * I) • (ε : DualNumber ℂ))),
        by ext <;> simp, fun _ ↦ Commute.all _ _⟩)
      (DualNumber.algHom_ext (by
        simp only [AlgHom.coe_comp, Function.comp_apply, DualNumber.lift_apply_eps,
          map_smul, AlgHom.coe_id, id_eq, smul_smul]
        have h : (2 * I) * -(I / 2) = (1 : ℂ) := by
          calc (2 * I) * -(I / 2) = -(I * I) := by ring
            _ = 1 := by simp
        rw [h, one_smul]))
      (DualNumber.algHom_ext (by
        simp only [AlgHom.coe_comp, Function.comp_apply, DualNumber.lift_apply_eps,
          map_smul, AlgHom.coe_id, id_eq, smul_smul]
        have h : -(I / 2) * (2 * I) = (1 : ℂ) := by
          calc -(I / 2) * (2 * I) = -(I * I) := by ring
            _ = 1 := by simp
        rw [h, one_smul]))
  let e : QuadraticAlgebra ℂ 1 (2 * I) ≃ₐ[ℂ] DualNumber ℂ :=
    (QuadraticAlgebra.algEquivDualNumberOfDoubleRoot (R := ℂ) (a := 1) (b := 2 * I) I
      (by simp) rfl).trans scaleDualEquiv
  { toFun := fun a ↦ e a
    invFun := fun x ↦ e.symm x
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_mul' := e.map_mul
    map_add' := e.map_add
    map_smul' := e.map_smul' }

@[simp]
theorem algEquivDualNumber_e₁ : algEquivDualNumber e₁ = 1 := map_one _

@[simp]
theorem algEquivDualNumber_ρ : algEquivDualNumber ρ = ε := by
  let e₀ : QuadraticAlgebra ℂ 1 (2 * I) ≃ₐ[ℂ] DualNumber ℂ :=
    QuadraticAlgebra.algEquivDualNumberOfDoubleRoot (R := ℂ) (a := 1) (b := 2 * I) I
      (by simp) rfl
  let ρ' : QuadraticAlgebra ℂ 1 (2 * I) := ρ
  have hre : ρ'.re = 2 := re_ρ
  have him : ρ'.im = 2 * I := im_ρ
  have hρ₀ : e₀ ρ' = (2 * I) • (ε : DualNumber ℂ) := by
    ext
    · rw [QuadraticAlgebra.fst_algEquivDualNumberOfDoubleRoot, hre, him]
      calc (2 : ℂ) + I * (2 * I) = 2 + 2 * I ^ 2 := by ring
        _ = 0 := by simp [I_sq]
      simp
    · rw [QuadraticAlgebra.snd_algEquivDualNumberOfDoubleRoot, him]
      simp
  change DualNumber.lift
    ⟨(Algebra.ofId ℂ _, (-(I / 2) • (ε : DualNumber ℂ))),
      by ext <;> simp, fun _ ↦ Commute.all _ _⟩
    (e₀ ρ') = ε
  rw [hρ₀, map_smul, DualNumber.lift_apply_eps, smul_smul]
  have h : (2 * I) * -(I / 2) = (1 : ℂ) := by
    calc (2 * I) * -(I / 2) = -(I * I) := by ring
      _ = 1 := by simp
  rw [h, one_smul]

theorem algEquivDualNumber_apply (a : BiharmonicAlgebra) :
    algEquivDualNumber a = dualFst a • (1 : DualNumber ℂ) + dualSnd a • ε := by
  conv_lhs => rw [eq_add_smul_ρ a]
  rw [map_add, map_smul, map_smul, algEquivDualNumber_e₁, algEquivDualNumber_ρ]

@[simp]
theorem algEquivDualNumber_e₂ :
    algEquivDualNumber e₂ = Complex.I • (1 : DualNumber ℂ) - (Complex.I / 2) • ε := by
  rw [algEquivDualNumber_apply, dualFst_e₂, dualSnd_e₂, sub_eq_add_neg, ← neg_smul]

@[simp]
theorem fst_algEquivDualNumber (a : BiharmonicAlgebra) :
    (algEquivDualNumber a).fst = dualFst a := by
  rw [algEquivDualNumber_apply]
  simp

@[simp]
theorem snd_algEquivDualNumber (a : BiharmonicAlgebra) :
    (algEquivDualNumber a).snd = dualSnd a := by
  rw [algEquivDualNumber_apply]
  simp

@[simp]
theorem algEquivDualNumber_symm_apply (x : DualNumber ℂ) :
    algEquivDualNumber.symm x = x.fst • e₁ + x.snd • ρ := by
  apply ext_dual
  · rw [← fst_algEquivDualNumber, AlgEquiv.apply_symm_apply, dualFst_add, dualFst_smul,
      dualFst_e₁, dualFst_smul, dualFst_ρ, mul_one, mul_zero, add_zero]
  · rw [← snd_algEquivDualNumber, AlgEquiv.apply_symm_apply, dualSnd_add, dualSnd_smul,
      dualSnd_e₁, dualSnd_smul, dualSnd_ρ, mul_zero, mul_one, zero_add]

/-! ### Units and Totalized Inversion -/

/-- An element `a : BiharmonicAlgebra` is a unit iff `dualFst a ≠ 0`. -/
theorem isUnit_iff {a : BiharmonicAlgebra} : IsUnit a ↔ dualFst a ≠ 0 := by
  constructor
  · rintro ⟨u, hu⟩
    have h1 : dualFst (u : BiharmonicAlgebra) * dualFst (u⁻¹ : BiharmonicAlgebraˣ) = 1 := by
      rw [← dualFst_mul, Units.mul_inv, dualFst_one]
    rw [hu] at h1
    exact left_ne_zero_of_mul_eq_one h1
  · intro hne
    refine ⟨⟨a, (dualFst a)⁻¹ • e₁ - (dualSnd a / (dualFst a) ^ 2) • ρ, ?_, ?_⟩, rfl⟩
    · apply ext_dual
      · simp [hne]
      · simp only [dualSnd_mul, dualFst_sub, dualFst_smul, dualFst_e₁, dualFst_ρ,
          mul_one, mul_zero, sub_zero, dualSnd_sub, dualSnd_smul, dualSnd_e₁, dualSnd_ρ,
          zero_sub, dualSnd_one]
        field_simp [hne]
        ring
    · apply ext_dual
      · simp [hne]
      · simp only [dualSnd_mul, dualFst_sub, dualFst_smul, dualFst_e₁, dualFst_ρ,
          mul_one, mul_zero, sub_zero, dualSnd_sub, dualSnd_smul, dualSnd_e₁, dualSnd_ρ,
          zero_sub, dualSnd_one]
        field_simp [hne]
        ring

/-- Totalized inverse on `BiharmonicAlgebra`, returning `0` on the nilpotent ideal
`dualFst a = 0`. -/
instance instInv : Inv BiharmonicAlgebra where
  inv a := if dualFst a = 0 then 0 else (dualFst a)⁻¹ • e₁ - (dualSnd a / (dualFst a) ^ 2) • ρ

theorem inv_def (a : BiharmonicAlgebra) :
    a⁻¹ = if dualFst a = 0 then 0
      else (dualFst a)⁻¹ • e₁ - (dualSnd a / (dualFst a) ^ 2) • ρ :=
  rfl

@[simp]
theorem inv_zero : (0 : BiharmonicAlgebra)⁻¹ = 0 := by
  simp [inv_def]

theorem inv_of_dualFst_eq_zero {a : BiharmonicAlgebra} (ha : dualFst a = 0) : a⁻¹ = 0 := by
  simp [inv_def, ha]

theorem inv_eq_of_dualFst_ne_zero {a : BiharmonicAlgebra} (ha : dualFst a ≠ 0) :
    a⁻¹ = (dualFst a)⁻¹ • e₁ - (dualSnd a / (dualFst a) ^ 2) • ρ := by
  simp [inv_def, ha]

/-- Totalized formula for `a⁻¹` valid for all `a : BiharmonicAlgebra` (matching `0⁻¹ = 0` in
`ℂ`). -/
theorem inv_eq_add_smul_ρ (a : BiharmonicAlgebra) :
    a⁻¹ = (dualFst a)⁻¹ • e₁ - (dualSnd a / (dualFst a) ^ 2) • ρ := by
  by_cases ha : dualFst a = 0
  · simp [inv_of_dualFst_eq_zero ha, ha]
  · exact inv_eq_of_dualFst_ne_zero ha

@[simp]
theorem dualFst_inv (a : BiharmonicAlgebra) : dualFst a⁻¹ = (dualFst a)⁻¹ := by
  rw [inv_eq_add_smul_ρ]; simp

@[simp]
theorem dualSnd_inv (a : BiharmonicAlgebra) : dualSnd a⁻¹ = -(dualSnd a / (dualFst a) ^ 2) := by
  rw [inv_eq_add_smul_ρ]; simp

theorem mul_inv_cancel {a : BiharmonicAlgebra} (ha : dualFst a ≠ 0) : a * a⁻¹ = 1 := by
  apply ext_dual
  · simp [ha]
  · simp only [dualSnd_mul, dualFst_inv, dualSnd_inv, dualSnd_one]
    field_simp [ha]
    ring

theorem inv_mul_cancel {a : BiharmonicAlgebra} (ha : dualFst a ≠ 0) : a⁻¹ * a = 1 := by
  rw [mul_comm, mul_inv_cancel ha]

/-- Zero-divisor characterization: `a ≠ 0` is a zero divisor iff `dualFst a = 0`
(equivalently `a ∈ ℂ • ρ \ {0}`). -/
theorem isZeroDivisor_iff (a : BiharmonicAlgebra) :
    (a ≠ 0 ∧ ∃ b ≠ 0, a * b = 0) ↔ a ≠ 0 ∧ dualFst a = 0 := by
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨b, hb, hab⟩
    by_contra hne
    have h0 : b = 0 := by
      calc b = a⁻¹ * (a * b) := by rw [← mul_assoc, inv_mul_cancel hne, one_mul]
        _ = 0 := by rw [hab, mul_zero]
    exact hb h0
  · intro h0
    have hρ : ρ ≠ 0 := by
      intro h
      have hs := congrArg dualSnd h
      simp at hs
    refine ⟨ρ, hρ, ?_⟩
    conv_lhs => rw [eq_add_smul_ρ a, h0, zero_smul, zero_add]
    rw [smul_mul_assoc, ← sq, ρ_sq, smul_zero]

theorem continuousAt_inv {a : BiharmonicAlgebra} (ha : dualFst a ≠ 0) :
    ContinuousAt Inv.inv a := by
  have hfun : (Inv.inv : BiharmonicAlgebra → BiharmonicAlgebra) =
      fun x ↦ (dualFst x)⁻¹ • e₁ - (dualSnd x / (dualFst x) ^ 2) • ρ :=
    funext inv_eq_add_smul_ρ
  rw [hfun]
  have h1 : ContinuousAt (fun x : BiharmonicAlgebra ↦ (dualFst x)⁻¹) a :=
    (continuousAt_inv₀ ha).comp continuous_dualFst.continuousAt
  have h2 : ContinuousAt (fun x : BiharmonicAlgebra ↦ dualSnd x / (dualFst x) ^ 2) a :=
    continuous_dualSnd.continuousAt.div (continuous_dualFst.continuousAt.pow 2)
      (pow_ne_zero 2 ha)
  exact (h1.smul continuousAt_const).sub (h2.smul continuousAt_const)

theorem continuousOn_inv :
    ContinuousOn Inv.inv {a : BiharmonicAlgebra | dualFst a ≠ 0} :=
  fun _ ha ↦ (continuousAt_inv ha).continuousWithinAt

/-! ### Four Real Components and the Biharmonic Plane -/

/-- First real component `(a.re).re` (coefficient of `e₁`). -/
def comp1 (a : BiharmonicAlgebra) : ℝ := a.re.re

/-- Second real component `(a.re).im` (coefficient of `i e₁`). -/
def comp2 (a : BiharmonicAlgebra) : ℝ := a.re.im

/-- Third real component `(a.im).re` (coefficient of `e₂`). -/
def comp3 (a : BiharmonicAlgebra) : ℝ := a.im.re

/-- Fourth real component `(a.im).im` (coefficient of `i e₂`). -/
def comp4 (a : BiharmonicAlgebra) : ℝ := a.im.im

theorem comp1_def (a : BiharmonicAlgebra) : comp1 a = a.re.re := rfl

theorem comp2_def (a : BiharmonicAlgebra) : comp2 a = a.re.im := rfl

theorem comp3_def (a : BiharmonicAlgebra) : comp3 a = a.im.re := rfl

theorem comp4_def (a : BiharmonicAlgebra) : comp4 a = a.im.im := rfl

/-- `comp1` as an `ℝ`-linear functional `BiharmonicAlgebra →ₗ[ℝ] ℝ`. -/
@[simps]
def comp1LM : BiharmonicAlgebra →ₗ[ℝ] ℝ where
  toFun := comp1
  map_add' _ _ := rfl
  map_smul' r a := by simp [comp1_def]

/-- `comp2` as an `ℝ`-linear functional `BiharmonicAlgebra →ₗ[ℝ] ℝ`. -/
@[simps]
def comp2LM : BiharmonicAlgebra →ₗ[ℝ] ℝ where
  toFun := comp2
  map_add' _ _ := rfl
  map_smul' r a := by simp [comp2_def]

/-- `comp3` as an `ℝ`-linear functional `BiharmonicAlgebra →ₗ[ℝ] ℝ`. -/
@[simps]
def comp3LM : BiharmonicAlgebra →ₗ[ℝ] ℝ where
  toFun := comp3
  map_add' _ _ := rfl
  map_smul' r a := by simp [comp3_def]

/-- `comp4` as an `ℝ`-linear functional `BiharmonicAlgebra →ₗ[ℝ] ℝ`. -/
@[simps]
def comp4LM : BiharmonicAlgebra →ₗ[ℝ] ℝ where
  toFun := comp4
  map_add' _ _ := rfl
  map_smul' r a := by simp [comp4_def]

/-- `comp1` as a continuous `ℝ`-linear functional `BiharmonicAlgebra →L[ℝ] ℝ`. -/
def comp1CLM : BiharmonicAlgebra →L[ℝ] ℝ :=
  comp1LM.mkContinuous 1 fun a ↦ by
    change |comp1 a| ≤ 1 * ‖a‖
    rw [one_mul, comp1_def]
    exact (Complex.abs_re_le_norm a.re).trans (norm_re_le a)

/-- `comp2` as a continuous `ℝ`-linear functional `BiharmonicAlgebra →L[ℝ] ℝ`. -/
def comp2CLM : BiharmonicAlgebra →L[ℝ] ℝ :=
  comp2LM.mkContinuous 1 fun a ↦ by
    change |comp2 a| ≤ 1 * ‖a‖
    rw [one_mul, comp2_def]
    exact (Complex.abs_im_le_norm a.re).trans (norm_re_le a)

/-- `comp3` as a continuous `ℝ`-linear functional `BiharmonicAlgebra →L[ℝ] ℝ`. -/
def comp3CLM : BiharmonicAlgebra →L[ℝ] ℝ :=
  comp3LM.mkContinuous 1 fun a ↦ by
    change |comp3 a| ≤ 1 * ‖a‖
    rw [one_mul, comp3_def]
    exact (Complex.abs_re_le_norm a.im).trans (norm_im_le a)

/-- `comp4` as a continuous `ℝ`-linear functional `BiharmonicAlgebra →L[ℝ] ℝ`. -/
def comp4CLM : BiharmonicAlgebra →L[ℝ] ℝ :=
  comp4LM.mkContinuous 1 fun a ↦ by
    change |comp4 a| ≤ 1 * ‖a‖
    rw [one_mul, comp4_def]
    exact (Complex.abs_im_le_norm a.im).trans (norm_im_le a)

@[simp] theorem comp1CLM_apply (a : BiharmonicAlgebra) : comp1CLM a = comp1 a := rfl

@[simp] theorem comp2CLM_apply (a : BiharmonicAlgebra) : comp2CLM a = comp2 a := rfl

@[simp] theorem comp3CLM_apply (a : BiharmonicAlgebra) : comp3CLM a = comp3 a := rfl

@[simp] theorem comp4CLM_apply (a : BiharmonicAlgebra) : comp4CLM a = comp4 a := rfl

/-- Decomposition of `a : BiharmonicAlgebra` in the real basis `(e₁, i e₁, e₂, i e₂)`. -/
theorem eq_sum_comp (a : BiharmonicAlgebra) :
    a = comp1 a • e₁ + comp2 a • (Complex.I • e₁) + comp3 a • e₂ +
      comp4 a • (Complex.I • e₂) := by
  ext
  · apply Complex.ext <;> simp [comp1_def, comp2_def]
  · apply Complex.ext <;> simp [comp3_def, comp4_def]

theorem comp1_eq_dualFst_add_dualSnd (a : BiharmonicAlgebra) :
    comp1 a = (dualFst a).re + 2 * (dualSnd a).re := by
  simp only [comp1_def, dualFst_def, dualSnd_def, Complex.add_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im]
  ring

theorem comp2_eq_dualFst_add_dualSnd (a : BiharmonicAlgebra) :
    comp2 a = (dualFst a).im + 2 * (dualSnd a).im := by
  simp only [comp2_def, dualFst_def, dualSnd_def, Complex.add_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im]
  ring

theorem comp3_eq_dualSnd (a : BiharmonicAlgebra) :
    comp3 a = -2 * (dualSnd a).im := by
  simp only [comp3_def, dualSnd_def, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.I_re, Complex.I_im]
  ring

theorem comp4_eq_dualSnd (a : BiharmonicAlgebra) :
    comp4 a = 2 * (dualSnd a).re := by
  simp only [comp4_def, dualSnd_def, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.I_re, Complex.I_im]
  ring

@[simp] theorem comp1_mul_e₂ (a : BiharmonicAlgebra) : comp1 (a * e₂) = comp3 a := by
  simp [comp1_def, comp3_def]

@[simp] theorem comp2_mul_e₂ (a : BiharmonicAlgebra) : comp2 (a * e₂) = comp4 a := by
  simp [comp2_def, comp4_def]

@[simp] theorem comp3_mul_e₂ (a : BiharmonicAlgebra) :
    comp3 (a * e₂) = comp1 a - 2 * comp4 a := by
  simp [comp3_def, comp1_def, comp4_def]; ring

@[simp] theorem comp4_mul_e₂ (a : BiharmonicAlgebra) :
    comp4 (a * e₂) = comp2 a + 2 * comp3 a := by
  simp [comp4_def, comp2_def, comp3_def]

theorem comp1_mul_ρ (a : BiharmonicAlgebra) :
    comp1 (a * ρ) = 2 * (dualFst a).re := by
  rw [mul_ρ, comp1_eq_dualFst_add_dualSnd]; simp

theorem comp2_mul_ρ (a : BiharmonicAlgebra) :
    comp2 (a * ρ) = 2 * (dualFst a).im := by
  rw [mul_ρ, comp2_eq_dualFst_add_dualSnd]; simp

theorem comp3_mul_ρ (a : BiharmonicAlgebra) :
    comp3 (a * ρ) = -2 * (dualFst a).im := by
  rw [mul_ρ, comp3_eq_dualSnd]; simp

theorem comp4_mul_ρ (a : BiharmonicAlgebra) :
    comp4 (a * ρ) = 2 * (dualFst a).re := by
  rw [mul_ρ, comp4_eq_dualSnd]; simp

/-- Point `x • e₁ + y • e₂` in the biharmonic plane `ℝ e₁ ⊕ ℝ e₂`. -/
def biharmonicPoint (x y : ℝ) : BiharmonicAlgebra := x • e₁ + y • e₂

theorem biharmonicPoint_def (x y : ℝ) : biharmonicPoint x y = x • e₁ + y • e₂ := rfl

@[simp] theorem re_biharmonicPoint (x y : ℝ) : (biharmonicPoint x y).re = (x : ℂ) := by
  simp [biharmonicPoint_def]

@[simp] theorem im_biharmonicPoint (x y : ℝ) : (biharmonicPoint x y).im = (y : ℂ) := by
  simp [biharmonicPoint_def]

/-- Isometric `ℝ`-linear embedding `ℂ →ₗᵢ[ℝ] BiharmonicAlgebra` onto the biharmonic plane
`ℝ e₁ ⊕ ℝ e₂`, sending `x + i y` to `x • e₁ + y • e₂`. -/
def ofPlane : ℂ →ₗᵢ[ℝ] BiharmonicAlgebra where
  toFun z := z.re • e₁ + z.im • e₂
  map_add' z w := by ext <;> simp
  map_smul' r z := by ext <;> simp
  norm_map' z := by
    change ‖z.re • e₁ + z.im • e₂‖ = ‖z‖
    rw [norm_eq_sqrt]
    simp only [re_add, re_real_smul, re_e₁, mul_one, re_e₂, mul_zero, add_zero, Complex.norm_real,
      im_add, im_real_smul, im_e₁, im_e₂, zero_add, Real.norm_eq_abs, sq_abs]
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg z)]

theorem ofPlane_def (z : ℂ) : ofPlane z = z.re • e₁ + z.im • e₂ := rfl

theorem ofPlane_apply (z : ℂ) : ofPlane z = biharmonicPoint z.re z.im := rfl

@[simp] theorem ofPlane_one : ofPlane 1 = e₁ := by simp [ofPlane_def]

@[simp] theorem ofPlane_I : ofPlane Complex.I = e₂ := by simp [ofPlane_def]

theorem biharmonicPoint_eq_ofPlane (x y : ℝ) :
    biharmonicPoint x y = ofPlane (x + y * Complex.I) := by
  ext <;> simp [biharmonicPoint_def, ofPlane_def]

@[simp] theorem re_ofPlane (z : ℂ) : (ofPlane z).re = (z.re : ℂ) := by simp [ofPlane_def]

@[simp] theorem im_ofPlane (z : ℂ) : (ofPlane z).im = (z.im : ℂ) := by simp [ofPlane_def]

theorem norm_ofPlane (z : ℂ) : ‖ofPlane z‖ = ‖z‖ := ofPlane.norm_map z

theorem ofPlane_injective : Function.Injective ofPlane := ofPlane.injective

theorem ofPlane_inj {z w : ℂ} : ofPlane z = ofPlane w ↔ z = w :=
  ofPlane_injective.eq_iff

@[simp]
theorem dualFst_ofPlane (z : ℂ) : dualFst (ofPlane z) = z := by
  rw [dualFst_def, re_ofPlane, im_ofPlane, mul_comm I, Complex.re_add_im]

@[simp]
theorem dualSnd_ofPlane (z : ℂ) : dualSnd (ofPlane z) = -(Complex.I / 2) * (z.im : ℂ) := by
  rw [dualSnd_def, im_ofPlane]

@[simp] theorem comp1_ofPlane (z : ℂ) : comp1 (ofPlane z) = z.re := by simp [comp1_def]

@[simp] theorem comp2_ofPlane (z : ℂ) : comp2 (ofPlane z) = 0 := by simp [comp2_def]

@[simp] theorem comp3_ofPlane (z : ℂ) : comp3 (ofPlane z) = z.im := by simp [comp3_def]

@[simp] theorem comp4_ofPlane (z : ℂ) : comp4 (ofPlane z) = 0 := by simp [comp4_def]

/-- The biharmonic plane `ℝ e₁ ⊕ ℝ e₂` inside `BiharmonicAlgebra`. -/
def biharmonicPlane : Submodule ℝ BiharmonicAlgebra :=
  LinearMap.range ofPlane.toLinearMap

theorem mem_biharmonicPlane_iff {a : BiharmonicAlgebra} :
    a ∈ biharmonicPlane ↔ ∃ z : ℂ, ofPlane z = a := Iff.rfl

theorem e₂_sq_not_mem_biharmonicPlane : e₂ ^ 2 ∉ biharmonicPlane := by
  rintro ⟨z, hz⟩
  have him : (ofPlane z).im = (e₂ ^ 2).im := congrArg QuadraticAlgebra.im hz
  rw [im_ofPlane, e₂_sq, im_add, im_e₁, im_smul, im_e₂, mul_one, zero_add] at him
  have h2 := congrArg Complex.im him
  simp at h2

/-- An element `ofPlane z` of the biharmonic plane is a unit iff `z ≠ 0`. -/
theorem isUnit_ofPlane_iff (z : ℂ) : IsUnit (ofPlane z) ↔ z ≠ 0 := by
  rw [isUnit_iff, dualFst_ofPlane]

/-- Formula for the inverse of a biharmonic-plane element `ofPlane z`. -/
theorem inv_ofPlane (z : ℂ) :
    (ofPlane z)⁻¹ = z⁻¹ • e₁ + ((Complex.I / 2) * (z.im : ℂ) / z ^ 2) • ρ := by
  rw [inv_eq_add_smul_ρ, dualFst_ofPlane, dualSnd_ofPlane, sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

/-- Explicit inverse of a difference `ofPlane w - ofPlane z` in the biharmonic plane. -/
theorem ofPlane_sub_inv_eq (w z : ℂ) :
    (ofPlane w - ofPlane z)⁻¹ =
      (w - z)⁻¹ • e₁ + ((Complex.I / 2) * ((w.im - z.im : ℝ) : ℂ) / (w - z) ^ 2) • ρ := by
  rw [← map_sub, inv_ofPlane, Complex.sub_im]

/-- Norm bound `‖(ofPlane w)⁻¹‖ ≤ 3 / ‖w‖` for `w ≠ 0`. -/
theorem norm_ofPlane_inv_le (w : ℂ) : ‖(ofPlane w)⁻¹‖ ≤ 3 / ‖w‖ := by
  by_cases hw : w = 0
  · simp [hw]
  have h1 : ‖w⁻¹ • e₁‖ = ‖w‖⁻¹ := by
    rw [norm_smul, norm_e₁, mul_one, norm_inv]
  have him : ‖(w.im : ℂ)‖ ≤ ‖w‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Complex.abs_im_le_norm w
  have h2 : ‖((Complex.I / 2) * (w.im : ℂ) / w ^ 2) • ρ‖ ≤ 2 * ‖w‖⁻¹ := by
    rw [norm_smul, norm_ρ, norm_div, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat,
      norm_pow]
    have hρ : √8 ≤ 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    calc ((1 / 2) * ‖(w.im : ℂ)‖ / ‖w‖ ^ 2) * √8
        ≤ ((1 / 2) * ‖w‖ / ‖w‖ ^ 2) * 4 := by gcongr
      _ = 2 * ‖w‖⁻¹ := by field_simp [hwpos.ne']; norm_num
  rw [inv_ofPlane]
  calc ‖w⁻¹ • e₁ + ((I / 2) * (w.im : ℂ) / w ^ 2) • ρ‖
      ≤ ‖w⁻¹ • e₁‖ + ‖((I / 2) * (w.im : ℂ) / w ^ 2) • ρ‖ := norm_add_le _ _
    _ ≤ ‖w‖⁻¹ + 2 * ‖w‖⁻¹ := add_le_add h1.le h2
    _ = 3 / ‖w‖ := by ring

end

end BiharmonicAlgebra

end Complex
