/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjJ.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjJ.Outer

import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Conjugacy Classification in `SL(2, ℝ)` and `PSL(2, ℝ)`

This module establishes the conjugacy-class classification of elements in `SL(2, ℝ)` and
`PSL(2, ℝ)`, together with canonical elliptic, hyperbolic, and lower-triangular parabolic model
one-parameter families, trace characterizations, bridges to `GL(2, ℝ)` and `PSL(2, ℝ)` predicates,
parameter and sign uniqueness, and orientation-reversing coordinate-reflection identities.

## Main definitions

* `Matrix.SpecialLinearGroup.ellipticModel`, `Matrix.SpecialLinearGroup.hyperbolicModel`,
  `Matrix.SpecialLinearGroup.parabolicLowerModel`: canonical model families in `SL(2, ℝ)`.
* `Matrix.SpecialLinearGroup.IsDegenerateSL2`, `Matrix.SpecialLinearGroup.IsEllipticSL2`,
  `Matrix.SpecialLinearGroup.IsHyperbolicSL2`, `Matrix.SpecialLinearGroup.IsParabolicSL2`:
  the four mutually exclusive and exhaustive conjugacy regimes in `SL(2, ℝ)`.
* `Matrix.SpecialLinearGroup.swapConj`, `Matrix.ProjectiveSpecialLinearGroup.swapConj`:
  involutive antidiagonal conjugation automorphisms of `SL(2, ℝ)` and `PSL(2, ℝ)`.

## Main results

* `Matrix.SpecialLinearGroup.isEllipticSL2_iff_exists_isConj_ellipticModel`,
  `Matrix.SpecialLinearGroup.not_isConj_ellipticModel_neg_ellipticModel`,
  `Matrix.SpecialLinearGroup.isConj_ellipticModel_iff`:
  elliptic normal form and uniqueness.
* `Matrix.SpecialLinearGroup.isHyperbolicSL2_iff_exists_isConj_hyperbolicModel`,
  `Matrix.SpecialLinearGroup.not_isConj_hyperbolicModel_neg_hyperbolicModel`,
  `Matrix.SpecialLinearGroup.isConj_hyperbolicModel_iff`:
  hyperbolic normal form and uniqueness.
* `Matrix.SpecialLinearGroup.isParabolicSL2_iff_isConj_parabolicLowerModel`:
  four-class parabolic decomposition in `SL(2, ℝ)`.
* `Matrix.ProjectiveSpecialLinearGroup.isConj_ellipticModel_iff`,
  `Matrix.ProjectiveSpecialLinearGroup.isConj_hyperbolicModel_iff`,
  `Matrix.ProjectiveSpecialLinearGroup.isParabolic_iff_isConj_parabolicLowerModel`,
  `Matrix.ProjectiveSpecialLinearGroup.not_isConj_parabolicLowerModel_one_neg_one`:
  projective conjugacy uniqueness and two-class parabolic splitting in `PSL(2, ℝ)`.
* `Matrix.SpecialLinearGroup.conjJ_ellipticModel`,
  `Matrix.SpecialLinearGroup.conjJ_hyperbolicModel`,
  `Matrix.SpecialLinearGroup.conjJ_parabolicLowerModel`:
  orientation-reversing conjugation by `diag(-1, 1)`.

## References

* Alan F. Beardon, *The Geometry of Discrete Groups*, Springer-Verlag New York, 1983,
  doi:10.1007/978-1-4612-1146-4.
* Serge Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics, Springer New York, 2002,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* Matthias Blau, Donald Ray Youmans, *$\mathrm{SL}(2,\mathbb{R})$ Gauge Theory, Hyperbolic
  Geometry and Virasoro Coadjoint Orbits*, arXiv:2410.01302 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Matrix
open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

private lemma ext_fin_two {A B : SL(2, ℝ)} (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    assumption

@[simp] private lemma mul_apply_00 (A B : SL(2, ℝ)) :
    (A * B : SL(2, ℝ)) 0 0 = A 0 0 * B 0 0 + A 0 1 * B 1 0 := by
  change ((A : Matrix (Fin 2) (Fin 2) ℝ) * B) 0 0 = _
  simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] private lemma mul_apply_01 (A B : SL(2, ℝ)) :
    (A * B : SL(2, ℝ)) 0 1 = A 0 0 * B 0 1 + A 0 1 * B 1 1 := by
  change ((A : Matrix (Fin 2) (Fin 2) ℝ) * B) 0 1 = _
  simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] private lemma mul_apply_10 (A B : SL(2, ℝ)) :
    (A * B : SL(2, ℝ)) 1 0 = A 1 0 * B 0 0 + A 1 1 * B 1 0 := by
  change ((A : Matrix (Fin 2) (Fin 2) ℝ) * B) 1 0 = _
  simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] private lemma mul_apply_11 (A B : SL(2, ℝ)) :
    (A * B : SL(2, ℝ)) 1 1 = A 1 0 * B 0 1 + A 1 1 * B 1 1 := by
  change ((A : Matrix (Fin 2) (Fin 2) ℝ) * B) 1 1 = _
  simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] private lemma neg_apply_sl2 (A : SL(2, ℝ)) (i j : Fin 2) :
    (-A : SL(2, ℝ)) i j = -(A i j) := rfl

private lemma trace_coe_eq (A : SL(2, ℝ)) :
    (A : Matrix (Fin 2) (Fin 2) ℝ).trace = A 0 0 + A 1 1 :=
  Matrix.trace_fin_two _

private def mkSL2 (a b c d : ℝ) (h : a * d - b * c = 1) : SL(2, ℝ) :=
  ⟨Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d, by
    rw [Matrix.det_fin_two]; exact h⟩

@[simp] private lemma mkSL2_00 (a b c d : ℝ) (h : a * d - b * c = 1) :
    mkSL2 a b c d h 0 0 = a := rfl

@[simp] private lemma mkSL2_01 (a b c d : ℝ) (h : a * d - b * c = 1) :
    mkSL2 a b c d h 0 1 = b := rfl

@[simp] private lemma mkSL2_10 (a b c d : ℝ) (h : a * d - b * c = 1) :
    mkSL2 a b c d h 1 0 = c := rfl

@[simp] private lemma mkSL2_11 (a b c d : ℝ) (h : a * d - b * c = 1) :
    mkSL2 a b c d h 1 1 = d := rfl

/-! ### 1. Canonical model elements in `SL(2, ℝ)` -/

/-- Canonical elliptic model element in `SL(2, ℝ)` with angle `π α`, representing
`[[cos(π α), -sin(π α)], [sin(π α), cos(π α)]]`. -/
noncomputable def ellipticModel (α : ℝ) : SL(2, ℝ) :=
  rotation (-(Real.pi * α))

/-- Definition of `ellipticModel` in terms of `Matrix.SpecialLinearGroup.rotation`. -/
theorem ellipticModel_def (α : ℝ) : ellipticModel α = rotation (-(Real.pi * α)) := by rfl

@[simp] theorem ellipticModel_apply_zero_zero (α : ℝ) :
    ellipticModel α 0 0 = Real.cos (Real.pi * α) := by simp [ellipticModel]

@[simp] theorem ellipticModel_apply_zero_one (α : ℝ) :
    ellipticModel α 0 1 = -Real.sin (Real.pi * α) := by simp [ellipticModel]

@[simp] theorem ellipticModel_apply_one_zero (α : ℝ) :
    ellipticModel α 1 0 = Real.sin (Real.pi * α) := by simp [ellipticModel]

@[simp] theorem ellipticModel_apply_one_one (α : ℝ) :
    ellipticModel α 1 1 = Real.cos (Real.pi * α) := by simp [ellipticModel]

/-- Trace of `ellipticModel α`. -/
@[simp] theorem trace_ellipticModel (α : ℝ) :
    (ellipticModel α : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 * Real.cos (Real.pi * α) := by
  rw [trace_coe_eq]; simp [two_mul]

/-- Group homomorphism law `ellipticModel (α + β) = ellipticModel α * ellipticModel β`. -/
theorem ellipticModel_add (α β : ℝ) :
    ellipticModel (α + β) = ellipticModel α * ellipticModel β := by
  rw [ellipticModel_def, ellipticModel_def, ellipticModel_def, ← rotation_add]
  congr 1; ring

@[simp] theorem ellipticModel_zero : ellipticModel 0 = 1 := by simp [ellipticModel]

@[simp] theorem ellipticModel_inv (α : ℝ) : (ellipticModel α)⁻¹ = ellipticModel (-α) := by
  simp [ellipticModel]

@[simp] theorem ellipticModel_one : ellipticModel 1 = -1 := by
  refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp

@[simp] theorem ellipticModel_natCast (n : ℕ) :
    ellipticModel (n : ℝ) = (-1 : SL(2, ℝ)) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => push_cast; rw [ellipticModel_add, ih, ellipticModel_one, pow_succ]

/-- Shifting the elliptic parameter by `n : ℕ` multiplies by `(-1) ^ n`. -/
theorem ellipticModel_add_natCast (α : ℝ) (n : ℕ) :
    ellipticModel (α + n) = (-1 : SL(2, ℝ)) ^ n * ellipticModel α := by
  rw [add_comm, ellipticModel_add, ellipticModel_natCast]

/-- Reflection identity `ellipticModel (1 - α) = -ellipticModel (-α)`. -/
theorem ellipticModel_one_sub (α : ℝ) : ellipticModel (1 - α) = -ellipticModel (-α) := by
  have h : (1 : ℝ) - α = -α + (1 : ℕ) := by push_cast; ring
  rw [h, ellipticModel_add_natCast, pow_one, neg_one_mul]

/-- Canonical hyperbolic model element `diag(exp(-π ℓ), exp(π ℓ))` in `SL(2, ℝ)`. -/
noncomputable def hyperbolicModel (ℓ : ℝ) : SL(2, ℝ) :=
  diag2 (Real.exp (-(Real.pi * ℓ))) (Real.exp_ne_zero _)

/-- Definition of `hyperbolicModel` in terms of `Matrix.SpecialLinearGroup.diag2`. -/
theorem hyperbolicModel_def (ℓ : ℝ) :
    hyperbolicModel ℓ = diag2 (Real.exp (-(Real.pi * ℓ))) (Real.exp_ne_zero _) := by rfl

@[simp] theorem hyperbolicModel_apply_zero_zero (ℓ : ℝ) :
    hyperbolicModel ℓ 0 0 = Real.exp (-(Real.pi * ℓ)) := by simp [hyperbolicModel, diag2_coe']

@[simp] theorem hyperbolicModel_apply_zero_one (ℓ : ℝ) :
    hyperbolicModel ℓ 0 1 = 0 := by simp [hyperbolicModel, diag2_coe']

@[simp] theorem hyperbolicModel_apply_one_zero (ℓ : ℝ) :
    hyperbolicModel ℓ 1 0 = 0 := by simp [hyperbolicModel, diag2_coe']

@[simp] theorem hyperbolicModel_apply_one_one (ℓ : ℝ) :
    hyperbolicModel ℓ 1 1 = Real.exp (Real.pi * ℓ) := by
  simp [hyperbolicModel, diag2_coe', Real.exp_neg]

/-- Trace of `hyperbolicModel ℓ`. -/
@[simp] theorem trace_hyperbolicModel (ℓ : ℝ) :
    (hyperbolicModel ℓ : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 * Real.cosh (Real.pi * ℓ) := by
  rw [trace_coe_eq]; simp [Real.cosh_eq]; ring

/-- Group homomorphism law
`hyperbolicModel (ℓ₁ + ℓ₂) = hyperbolicModel ℓ₁ * hyperbolicModel ℓ₂`. -/
theorem hyperbolicModel_add (ℓ₁ ℓ₂ : ℝ) :
    hyperbolicModel (ℓ₁ + ℓ₂) = hyperbolicModel ℓ₁ * hyperbolicModel ℓ₂ := by
  refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp [← Real.exp_add] <;> ring_nf

@[simp] theorem hyperbolicModel_zero : hyperbolicModel 0 = 1 := by
  refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp

@[simp] theorem hyperbolicModel_inv (ℓ : ℝ) : (hyperbolicModel ℓ)⁻¹ = hyperbolicModel (-ℓ) :=
  inv_eq_of_mul_eq_one_right (by rw [← hyperbolicModel_add, add_neg_cancel, hyperbolicModel_zero])

private lemma hyperbolicModel_pow_nat (ℓ : ℝ) (n : ℕ) :
    hyperbolicModel ℓ ^ n = hyperbolicModel (n * ℓ) := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← hyperbolicModel_add]; congr 1; push_cast; ring

/-- Fractional-parameter `n`-th power identity for `hyperbolicModel` (`n ≠ 0`). -/
theorem hyperbolicModel_pow (ℓ : ℝ) {n : ℕ} (hn : n ≠ 0) :
    hyperbolicModel (ℓ / n) ^ n = hyperbolicModel ℓ := by
  rw [hyperbolicModel_pow_nat, mul_div_cancel₀ ℓ (Nat.cast_ne_zero.mpr hn)]

/-- Canonical lower-triangular parabolic model element `[[1, 0], [s, 1]]` in `SL(2, ℝ)`. -/
def parabolicLowerModel (s : ℝ) : SL(2, ℝ) :=
  transvection (one_ne_zero : (1 : Fin 2) ≠ 0) s

/-- Definition of `parabolicLowerModel` as a lower-left transvection in `SL(2, ℝ)`. -/
theorem parabolicLowerModel_def (s : ℝ) :
    parabolicLowerModel s = transvection (one_ne_zero : (1 : Fin 2) ≠ 0) s := by rfl

@[simp] theorem parabolicLowerModel_apply_zero_zero (s : ℝ) :
    parabolicLowerModel s 0 0 = 1 := by simp [parabolicLowerModel, transvection_coe]

@[simp] theorem parabolicLowerModel_apply_zero_one (s : ℝ) :
    parabolicLowerModel s 0 1 = 0 := by simp [parabolicLowerModel, transvection_coe]

@[simp] theorem parabolicLowerModel_apply_one_zero (s : ℝ) :
    parabolicLowerModel s 1 0 = s := by simp [parabolicLowerModel, transvection_coe]

@[simp] theorem parabolicLowerModel_apply_one_one (s : ℝ) :
    parabolicLowerModel s 1 1 = 1 := by simp [parabolicLowerModel, transvection_coe]

/-- Trace of `parabolicLowerModel s`. -/
@[simp] theorem trace_parabolicLowerModel (s : ℝ) :
    (parabolicLowerModel s : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by
  rw [trace_coe_eq]; norm_num

/-- Group homomorphism law
`parabolicLowerModel (s₁ + s₂) = parabolicLowerModel s₁ * parabolicLowerModel s₂`. -/
theorem parabolicLowerModel_add (s₁ s₂ : ℝ) :
    parabolicLowerModel (s₁ + s₂) = parabolicLowerModel s₁ * parabolicLowerModel s₂ :=
  transvection_add _ s₁ s₂

@[simp] theorem parabolicLowerModel_zero : parabolicLowerModel 0 = 1 :=
  transvection_coeff_zero _

@[simp] theorem parabolicLowerModel_inv (s : ℝ) :
    (parabolicLowerModel s)⁻¹ = parabolicLowerModel (-s) :=
  transvection_inv _ s

private lemma parabolicLowerModel_pow_nat (s : ℝ) (n : ℕ) :
    parabolicLowerModel s ^ n = parabolicLowerModel (n * s) := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← parabolicLowerModel_add]; congr 1; push_cast; ring

/-- Fractional-parameter `n`-th power identity for `parabolicLowerModel` (`(n : ℝ) ≠ 0`). -/
theorem parabolicLowerModel_pow (s : ℝ) {n : ℕ} (hn : (n : ℝ) ≠ 0) :
    parabolicLowerModel (s / n) ^ n = parabolicLowerModel s := by
  rw [parabolicLowerModel_pow_nat, mul_div_cancel₀ s hn]

/-- Positive parabolic rescaling: for `t > 0`, `parabolicLowerModel t` is conjugate in `SL(2, ℝ)`
to `parabolicLowerModel 1` via `diag(√t, 1 / √t)`. -/
theorem isConj_parabolicLowerModel_one_of_pos {t : ℝ} (ht : 0 < t) :
    IsConj (parabolicLowerModel t) (parabolicLowerModel 1) := by
  have hsq : Real.sqrt t ≠ 0 := Real.sqrt_ne_zero'.mpr ht
  refine isConj_iff.mpr ⟨mkSL2 (Real.sqrt t) 0 0 (Real.sqrt t)⁻¹ (by field_simp [hsq]; ring), ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp
  field_simp [hsq]; linarith [Real.sq_sqrt ht.le]

/-- Negative parabolic rescaling: for `t < 0`, `parabolicLowerModel t` is conjugate in `SL(2, ℝ)`
to `parabolicLowerModel (-1)` via `diag(√(-t), 1 / √(-t))`. -/
theorem isConj_parabolicLowerModel_neg_one_of_neg {t : ℝ} (ht : t < 0) :
    IsConj (parabolicLowerModel t) (parabolicLowerModel (-1)) := by
  have hnt : 0 < -t := neg_pos.mpr ht
  have hsq : Real.sqrt (-t) ≠ 0 := Real.sqrt_ne_zero'.mpr hnt
  refine isConj_iff.mpr
    ⟨mkSL2 (Real.sqrt (-t)) 0 0 (Real.sqrt (-t))⁻¹ (by field_simp [hsq]; ring), ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp
  field_simp [hsq]; linarith [Real.sq_sqrt hnt.le]

/-- Orientation-reversing coordinate reflection `conjJ` inverts the elliptic rotation angle. -/
@[simp] theorem conjJ_ellipticModel (α : ℝ) : conjJ (ellipticModel α) = ellipticModel (-α) := by
  refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp

/-- Orientation-reversing coordinate reflection `conjJ` fixes diagonal hyperbolic models. -/
@[simp] theorem conjJ_hyperbolicModel (ℓ : ℝ) :
    conjJ (hyperbolicModel ℓ) = hyperbolicModel ℓ := by
  refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp

/-- Orientation-reversing coordinate reflection `conjJ` negates the parabolic shear parameter. -/
@[simp] theorem conjJ_parabolicLowerModel (s : ℝ) :
    conjJ (parabolicLowerModel s) = parabolicLowerModel (-s) := by
  refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp

/-- Conjugating `ellipticModel α` by `P = diag(-1, 1)` on `2 × 2` matrices gives
`ellipticModel (-α)`. -/
theorem diagonal_neg_one_one_mul_ellipticModel_mul (α : ℝ) :
    Matrix.diagonal ![-1, (1 : ℝ)] * (ellipticModel α : Matrix (Fin 2) (Fin 2) ℝ) *
        Matrix.diagonal ![-1, (1 : ℝ)] =
      (ellipticModel (-α) : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Fin.zero_eta, Fin.mk_one, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Conjugating `hyperbolicModel ℓ` by `P = diag(-1, 1)` on `2 × 2` matrices fixes it. -/
theorem diagonal_neg_one_one_mul_hyperbolicModel_mul (ℓ : ℝ) :
    Matrix.diagonal ![-1, (1 : ℝ)] * (hyperbolicModel ℓ : Matrix (Fin 2) (Fin 2) ℝ) *
        Matrix.diagonal ![-1, (1 : ℝ)] =
      (hyperbolicModel ℓ : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Fin.zero_eta, Fin.mk_one, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Conjugating `parabolicLowerModel s` by `P = diag(-1, 1)` on `2 × 2` matrices negates `s`. -/
theorem diagonal_neg_one_one_mul_parabolicLowerModel_mul (s : ℝ) :
    Matrix.diagonal ![-1, (1 : ℝ)] * (parabolicLowerModel s : Matrix (Fin 2) (Fin 2) ℝ) *
        Matrix.diagonal ![-1, (1 : ℝ)] =
      (parabolicLowerModel (-s) : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Fin.zero_eta, Fin.mk_one, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Involutive group automorphism of `SL(2, ℝ)` given by conjugation by the antidiagonal
reflection `[[0, 1], [1, 0]]`, sending `[[a, b], [c, d]]` to `[[d, c], [b, a]]`. -/
def swapConj : SL(2, ℝ) ≃* SL(2, ℝ) where
  toFun g := ⟨Matrix.of fun i j ↦ match i, j with
    | 0, 0 => g 1 1 | 0, 1 => g 1 0 | 1, 0 => g 0 1 | 1, 1 => g 0 0, by
    rw [Matrix.det_fin_two]; dsimp; linear_combination fin_two_mul_sub_mul_eq_one g⟩
  invFun g := ⟨Matrix.of fun i j ↦ match i, j with
    | 0, 0 => g 1 1 | 0, 1 => g 1 0 | 1, 0 => g 0 1 | 1, 1 => g 0 0, by
    rw [Matrix.det_fin_two]; dsimp; linear_combination fin_two_mul_sub_mul_eq_one g⟩
  left_inv g := by refine ext_fin_two ?_ ?_ ?_ ?_ <;> rfl
  right_inv g := by refine ext_fin_two ?_ ?_ ?_ ?_ <;> rfl
  map_mul' g h := by
    apply Subtype.ext
    change _ = (Matrix.of _ : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.of _
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

@[simp] theorem swapConj_apply_zero_zero (g : SL(2, ℝ)) : swapConj g 0 0 = g 1 1 := by rfl

@[simp] theorem swapConj_apply_zero_one (g : SL(2, ℝ)) : swapConj g 0 1 = g 1 0 := by rfl

@[simp] theorem swapConj_apply_one_zero (g : SL(2, ℝ)) : swapConj g 1 0 = g 0 1 := by rfl

@[simp] theorem swapConj_apply_one_one (g : SL(2, ℝ)) : swapConj g 1 1 = g 0 0 := by rfl

/-- `swapConj` is equal to its own inverse automorphism. -/
theorem swapConj_symm_eq : swapConj.symm = swapConj := by rfl

/-- Applying `swapConj` twice is the identity on `SL(2, ℝ)`. -/
@[simp] theorem swapConj_swapConj (g : SL(2, ℝ)) : swapConj (swapConj g) = g :=
  swapConj.left_inv g

/-- Antidiagonal conjugation commutes with negation in `SL(2, ℝ)`. -/
@[simp] theorem swapConj_neg (g : SL(2, ℝ)) : swapConj (-g) = -swapConj g := by
  refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp

/-- Antidiagonal conjugation preserves matrix trace on `SL(2, ℝ)`. -/
@[simp] theorem trace_swapConj (g : SL(2, ℝ)) :
    (swapConj g : Matrix (Fin 2) (Fin 2) ℝ).trace = (g : Matrix (Fin 2) (Fin 2) ℝ).trace := by
  rw [trace_coe_eq, trace_coe_eq]; simp [add_comm]

/-- Antidiagonal conjugation inverts the elliptic rotation angle. -/
@[simp] theorem swapConj_ellipticModel (α : ℝ) :
    swapConj (ellipticModel α) = ellipticModel (-α) := by
  refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp

/-- Antidiagonal conjugation inverts the hyperbolic dilation parameter. -/
@[simp] theorem swapConj_hyperbolicModel (ℓ : ℝ) :
    swapConj (hyperbolicModel ℓ) = hyperbolicModel (-ℓ) := by
  refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp

/-- Antidiagonal conjugation sends `parabolicLowerModel s` to the upper-triangular transvection
`[[1, s], [0, 1]]`. -/
@[simp] theorem swapConj_parabolicLowerModel (s : ℝ) :
    swapConj (parabolicLowerModel s) = transvection (zero_ne_one : (0 : Fin 2) ≠ 1) s := by
  refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp [transvection_coe]

/-! ### 2. Four disjoint conjugacy regimes in `SL(2, ℝ)` -/

/-- Degenerate (central) elements `±1` in `SL(2, ℝ)`. -/
def IsDegenerateSL2 (g : SL(2, ℝ)) : Prop := g = 1 ∨ g = -1

/-- Elliptic elements in `SL(2, ℝ)`, characterized by `|tr(g)| < 2`. -/
def IsEllipticSL2 (g : SL(2, ℝ)) : Prop := |(g : Matrix (Fin 2) (Fin 2) ℝ).trace| < 2

/-- Hyperbolic elements in `SL(2, ℝ)`, characterized by `2 < |tr(g)|`. -/
def IsHyperbolicSL2 (g : SL(2, ℝ)) : Prop := 2 < |(g : Matrix (Fin 2) (Fin 2) ℝ).trace|

/-- Parabolic elements in `SL(2, ℝ)`, characterized by `|tr(g)| = 2` with `g ≠ ±1`. -/
def IsParabolicSL2 (g : SL(2, ℝ)) : Prop :=
  |(g : Matrix (Fin 2) (Fin 2) ℝ).trace| = 2 ∧ g ≠ 1 ∧ g ≠ -1

theorem isDegenerateSL2_def : IsDegenerateSL2 = fun g : SL(2, ℝ) ↦ g = 1 ∨ g = -1 := by rfl

theorem isEllipticSL2_def :
    IsEllipticSL2 = fun g : SL(2, ℝ) ↦ |(g : Matrix (Fin 2) (Fin 2) ℝ).trace| < 2 := by rfl

theorem isHyperbolicSL2_def :
    IsHyperbolicSL2 = fun g : SL(2, ℝ) ↦ 2 < |(g : Matrix (Fin 2) (Fin 2) ℝ).trace| := by rfl

theorem isParabolicSL2_def :
    IsParabolicSL2 =
      fun g : SL(2, ℝ) ↦ |(g : Matrix (Fin 2) (Fin 2) ℝ).trace| = 2 ∧ g ≠ 1 ∧ g ≠ -1 := by rfl

@[simp] theorem isDegenerateSL2_iff (g : SL(2, ℝ)) :
    IsDegenerateSL2 g ↔ g = 1 ∨ g = -1 := by rfl

@[simp] theorem isEllipticSL2_iff (g : SL(2, ℝ)) :
    IsEllipticSL2 g ↔ |(g : Matrix (Fin 2) (Fin 2) ℝ).trace| < 2 := by rfl

@[simp] theorem isHyperbolicSL2_iff (g : SL(2, ℝ)) :
    IsHyperbolicSL2 g ↔ 2 < |(g : Matrix (Fin 2) (Fin 2) ℝ).trace| := by rfl

@[simp] theorem isParabolicSL2_iff (g : SL(2, ℝ)) :
    IsParabolicSL2 g ↔ |(g : Matrix (Fin 2) (Fin 2) ℝ).trace| = 2 ∧ g ≠ 1 ∧ g ≠ -1 := by rfl

private lemma trace_eq_of_isConj {g h : SL(2, ℝ)} (hc : IsConj g h) :
    (g : Matrix (Fin 2) (Fin 2) ℝ).trace = (h : Matrix (Fin 2) (Fin 2) ℝ).trace := by
  obtain ⟨S, rfl⟩ := isConj_iff.mp hc
  rw [trace_coe_eq, trace_coe_eq]
  simp only [mul_apply_00, mul_apply_01, mul_apply_10, mul_apply_11,
    inv_apply_zero_zero, inv_apply_zero_one, inv_apply_one_zero, inv_apply_one_one]
  linear_combination -(g 0 0 + g 1 1) * fin_two_mul_sub_mul_eq_one S

private lemma isConj_neg_one_left {g : SL(2, ℝ)} : IsConj g (-1) ↔ g = -1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ IsConj.refl _⟩
  obtain ⟨S, hS⟩ := isConj_iff.mp h.symm
  simpa using hS.symm

/-- `IsDegenerateSL2` is invariant under conjugacy in `SL(2, ℝ)`. -/
theorem isDegenerateSL2_iff_of_isConj {g h : SL(2, ℝ)} (hc : IsConj g h) :
    IsDegenerateSL2 g ↔ IsDegenerateSL2 h := by
  simp only [isDegenerateSL2_iff]
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl)
    · exact Or.inl (isConj_one_left.mp hc.symm)
    · exact Or.inr (isConj_neg_one_left.mp hc.symm)
  · rintro (rfl | rfl)
    · exact Or.inl (isConj_one_left.mp hc)
    · exact Or.inr (isConj_neg_one_left.mp hc)

/-- `IsEllipticSL2` is invariant under conjugacy in `SL(2, ℝ)`. -/
theorem isEllipticSL2_iff_of_isConj {g h : SL(2, ℝ)} (hc : IsConj g h) :
    IsEllipticSL2 g ↔ IsEllipticSL2 h := by simp [trace_eq_of_isConj hc]

/-- `IsHyperbolicSL2` is invariant under conjugacy in `SL(2, ℝ)`. -/
theorem isHyperbolicSL2_iff_of_isConj {g h : SL(2, ℝ)} (hc : IsConj g h) :
    IsHyperbolicSL2 g ↔ IsHyperbolicSL2 h := by simp [trace_eq_of_isConj hc]

/-- `IsParabolicSL2` is invariant under conjugacy in `SL(2, ℝ)`. -/
theorem isParabolicSL2_iff_of_isConj {g h : SL(2, ℝ)} (hc : IsConj g h) :
    IsParabolicSL2 g ↔ IsParabolicSL2 h := by
  have h1 : g = 1 ↔ h = 1 :=
    ⟨fun hg ↦ isConj_one_left.mp (hg ▸ hc.symm), fun hh ↦ isConj_one_left.mp (hh ▸ hc)⟩
  have h2 : g = -1 ↔ h = -1 :=
    ⟨fun hg ↦ isConj_neg_one_left.mp (hg ▸ hc.symm), fun hh ↦ isConj_neg_one_left.mp (hh ▸ hc)⟩
  simp [trace_eq_of_isConj hc, h1, h2]

/-- `IsDegenerateSL2` is invariant under negation. -/
theorem isDegenerateSL2_neg_iff (g : SL(2, ℝ)) :
    IsDegenerateSL2 (-g) ↔ IsDegenerateSL2 g := by
  simp only [isDegenerateSL2_iff, neg_eq_iff_eq_neg, neg_neg, or_comm]

/-- `IsEllipticSL2` is invariant under negation. -/
theorem isEllipticSL2_neg_iff (g : SL(2, ℝ)) : IsEllipticSL2 (-g) ↔ IsEllipticSL2 g := by simp

/-- `IsHyperbolicSL2` is invariant under negation. -/
theorem isHyperbolicSL2_neg_iff (g : SL(2, ℝ)) : IsHyperbolicSL2 (-g) ↔ IsHyperbolicSL2 g := by
  simp

/-- `IsParabolicSL2` is invariant under negation. -/
theorem isParabolicSL2_neg_iff (g : SL(2, ℝ)) : IsParabolicSL2 (-g) ↔ IsParabolicSL2 g := by
  simp only [isParabolicSL2_iff, coe_neg, trace_neg, abs_neg, ne_eq, neg_eq_iff_eq_neg, neg_neg]
  tauto

/-- A degenerate element `±1` of `SL(2, ℝ)` is not elliptic. -/
theorem IsDegenerateSL2.not_isEllipticSL2 {g : SL(2, ℝ)} (hg : IsDegenerateSL2 g) :
    ¬ IsEllipticSL2 g := by
  rcases hg with rfl | rfl <;> norm_num [IsEllipticSL2, Matrix.trace_fin_two]

/-- A degenerate element `±1` of `SL(2, ℝ)` is not hyperbolic. -/
theorem IsDegenerateSL2.not_isHyperbolicSL2 {g : SL(2, ℝ)} (hg : IsDegenerateSL2 g) :
    ¬ IsHyperbolicSL2 g := by
  rcases hg with rfl | rfl <;> norm_num [IsHyperbolicSL2, Matrix.trace_fin_two]

/-- A degenerate element `±1` of `SL(2, ℝ)` is not parabolic. -/
theorem IsDegenerateSL2.not_isParabolicSL2 {g : SL(2, ℝ)} (hg : IsDegenerateSL2 g) :
    ¬ IsParabolicSL2 g := by rcases hg with rfl | rfl <;> simp

/-- An elliptic element of `SL(2, ℝ)` is not hyperbolic. -/
theorem IsEllipticSL2.not_isHyperbolicSL2 {g : SL(2, ℝ)} (hg : IsEllipticSL2 g) :
    ¬ IsHyperbolicSL2 g := fun hh ↦ (lt_trans hg hh).false

/-- An elliptic element of `SL(2, ℝ)` is not parabolic. -/
theorem IsEllipticSL2.not_isParabolicSL2 {g : SL(2, ℝ)} (hg : IsEllipticSL2 g) :
    ¬ IsParabolicSL2 g := fun hp ↦ ne_of_lt hg hp.1

/-- A hyperbolic element of `SL(2, ℝ)` is not parabolic. -/
theorem IsHyperbolicSL2.not_isParabolicSL2 {g : SL(2, ℝ)} (hg : IsHyperbolicSL2 g) :
    ¬ IsParabolicSL2 g := fun hp ↦ (ne_of_gt hg) hp.1

/-- Exhaustiveness of the four conjugacy regimes in `SL(2, ℝ)`. -/
theorem isDegenerateSL2_or_isEllipticSL2_or_isHyperbolicSL2_or_isParabolicSL2 (g : SL(2, ℝ)) :
    IsDegenerateSL2 g ∨ IsEllipticSL2 g ∨ IsHyperbolicSL2 g ∨ IsParabolicSL2 g := by
  rcases lt_trichotomy |(g : Matrix (Fin 2) (Fin 2) ℝ).trace| 2 with hlt | heq | hgt
  · exact Or.inr (Or.inl hlt)
  · by_cases h1 : g = 1 ∨ g = -1
    · exact Or.inl h1
    · push Not at h1; exact Or.inr (Or.inr (Or.inr ⟨heq, h1.1, h1.2⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

private lemma mapGL_real_val (g : SL(2, ℝ)) :
    (mapGL ℝ g : Matrix (Fin 2) (Fin 2) ℝ) = (g : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; simp [mapGL_coe_matrix]

/-- Bridge from `IsEllipticSL2` to `Matrix.GeneralLinearGroup.IsElliptic` via `mapGL ℝ`. -/
theorem isEllipticSL2_iff_mapGL_isElliptic (g : SL(2, ℝ)) :
    IsEllipticSL2 g ↔ (mapGL ℝ g).IsElliptic := by
  rw [GeneralLinearGroup.IsElliptic, mapGL_real_val,
    Matrix.isElliptic_iff_abs_trace_lt_two g.property,
    isEllipticSL2_iff]

/-- Bridge from `IsHyperbolicSL2` to `Matrix.GeneralLinearGroup.IsHyperbolic` via `mapGL ℝ`. -/
theorem isHyperbolicSL2_iff_mapGL_isHyperbolic (g : SL(2, ℝ)) :
    IsHyperbolicSL2 g ↔ (mapGL ℝ g).IsHyperbolic := by
  rw [GeneralLinearGroup.IsHyperbolic, mapGL_real_val,
    Matrix.isHyperbolic_iff_two_lt_abs_trace g.property, isHyperbolicSL2_iff]

/-- Bridge from `IsParabolicSL2` to `Matrix.GeneralLinearGroup.IsParabolic` via `mapGL ℝ`. -/
theorem isParabolicSL2_iff_mapGL_isParabolic (g : SL(2, ℝ)) :
    IsParabolicSL2 g ↔ (mapGL ℝ g).IsParabolic := by
  rw [GeneralLinearGroup.IsParabolic, mapGL_real_val, Matrix.IsParabolic, Matrix.discr_fin_two,
    g.det_coe, isParabolicSL2_iff]
  have hscalar :
      (g : Matrix (Fin 2) (Fin 2) ℝ) ∈ Set.range (Matrix.scalar (Fin 2)) ↔ g = 1 ∨ g = -1 := by
    refine ⟨?_, ?_⟩
    · rintro ⟨r, hr⟩
      have hdet := g.det_coe
      rw [← hr, Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_two] at hdet
      rcases mul_self_eq_one_iff.mp hdet with rfl | rfl
      · exact Or.inl (Subtype.ext (by rw [← hr]; simp))
      · refine Or.inr (Subtype.ext ?_)
        ext i j; fin_cases i <;> fin_cases j <;> simp [← hr]
    · rintro (rfl | rfl)
      · exact ⟨1, by simp⟩
      · refine ⟨-1, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp
  have htr :
      (g : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 - 4 * 1 = 0 ↔
        |(g : Matrix (Fin 2) (Fin 2) ℝ).trace| = 2 := by
    rw [mul_one, sub_eq_zero, show (4 : ℝ) = 2 ^ 2 by norm_num, sq_eq_sq_iff_abs_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hscalar, htr]; tauto

/-- Bridge from `IsParabolicSL2` to `Matrix.ProjectiveSpecialLinearGroup.IsParabolic`. -/
theorem isParabolicSL2_iff_psl_isParabolic (g : SL(2, ℝ)) :
    IsParabolicSL2 g ↔ ProjectiveSpecialLinearGroup.IsParabolic (g : PSL(2, ℝ)) := by
  rw [ProjectiveSpecialLinearGroup.isParabolic_mk_iff, isParabolicSL2_iff_mapGL_isParabolic]
  rfl

/-! ### 3. Complete conjugacy classification and uniqueness in `SL(2, ℝ)` -/

private lemma conj_ellipticModel_apply_10 (S : SL(2, ℝ)) (α : ℝ) :
    (S * ellipticModel α * S⁻¹) 1 0 = Real.sin (Real.pi * α) * (S 1 0 ^ 2 + S 1 1 ^ 2) := by
  simp only [mul_apply_10, mul_apply_11, ellipticModel_apply_zero_zero,
    ellipticModel_apply_zero_one, ellipticModel_apply_one_zero, ellipticModel_apply_one_one,
    inv_apply_zero_zero, inv_apply_one_zero]
  ring

private lemma row_one_sq_pos (S : SL(2, ℝ)) : 0 < S 1 0 ^ 2 + S 1 1 ^ 2 := by
  by_contra! hle
  have h10 : S 1 0 = 0 := by nlinarith [sq_nonneg (S 1 0), sq_nonneg (S 1 1)]
  have h11 : S 1 1 = 0 := by nlinarith [sq_nonneg (S 1 0), sq_nonneg (S 1 1)]
  have hdet := fin_two_mul_sub_mul_eq_one S
  rw [h10, h11] at hdet; norm_num at hdet

private lemma col_one_sq_pos (S : SL(2, ℝ)) : 0 < S 0 1 ^ 2 + S 1 1 ^ 2 := by
  by_contra! hle
  have h01 : S 0 1 = 0 := by nlinarith [sq_nonneg (S 0 1), sq_nonneg (S 1 1)]
  have h11 : S 1 1 = 0 := by nlinarith [sq_nonneg (S 0 1), sq_nonneg (S 1 1)]
  have hdet := fin_two_mul_sub_mul_eq_one S
  rw [h01, h11] at hdet; norm_num at hdet

private lemma sin_pi_mul_pos {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < Real.sin (Real.pi * α) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα.1) (by nlinarith [Real.pi_pos, hα.2])

/-- Positive- and negative-sign elliptic models on `Set.Ioo 0 1` are never conjugate in
`SL(2, ℝ)`. -/
theorem not_isConj_ellipticModel_neg_ellipticModel {α β : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ IsConj (ellipticModel α) (-ellipticModel β) := by
  intro hc
  obtain ⟨S, hS⟩ := isConj_iff.mp hc
  have h10 : (S * ellipticModel α * S⁻¹) 1 0 = (-ellipticModel β : SL(2, ℝ)) 1 0 := by rw [hS]
  rw [conj_ellipticModel_apply_10, neg_apply_sl2, ellipticModel_apply_one_zero] at h10
  linarith [mul_pos (sin_pi_mul_pos hα) (row_one_sq_pos S), sin_pi_mul_pos hβ]

/-- Two elliptic models `ellipticModel α` and `ellipticModel β` with `α, β ∈ (0, 1)` are
conjugate in `SL(2, ℝ)` if and only if `α = β`. -/
theorem isConj_ellipticModel_iff {α β : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    IsConj (ellipticModel α) (ellipticModel β) ↔ α = β := by
  refine ⟨fun hc ↦ ?_, fun h ↦ h ▸ IsConj.refl _⟩
  have htr := trace_eq_of_isConj hc
  rw [trace_ellipticModel, trace_ellipticModel] at htr
  have hpiα : Real.pi * α ∈ Set.Icc 0 Real.pi :=
    ⟨by nlinarith [Real.pi_pos, hα.1], by nlinarith [Real.pi_pos, hα.2]⟩
  have hpiβ : Real.pi * β ∈ Set.Icc 0 Real.pi :=
    ⟨by nlinarith [Real.pi_pos, hβ.1], by nlinarith [Real.pi_pos, hβ.2]⟩
  exact mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos hpiα hpiβ (by linarith))

private lemma exists_isConj_ellipticModel_of_c_pos {g : SL(2, ℝ)} (hg : IsEllipticSL2 g)
    (hc : 0 < g 1 0) : ∃ α ∈ Set.Ioo (0 : ℝ) 1, IsConj g (ellipticModel α) := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := fin_two_mul_sub_mul_eq_one g
  have htr_abs : |g 0 0 + g 1 1| < 2 := by simpa [IsEllipticSL2, trace_coe_eq] using hg
  obtain ⟨htr_lo, htr_hi⟩ := abs_lt.mp htr_abs
  set t : ℝ := (g 0 0 + g 1 1) / 2 with ht_def
  have ht_lo : -1 < t := by linarith [ht_def]
  have ht_hi : t < 1 := by linarith [ht_def]
  set α : ℝ := Real.arccos t / Real.pi
  have hα_mem : α ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (Real.arccos_pos.mpr ht_hi) Real.pi_pos,
      (div_lt_one Real.pi_pos).mpr (Real.arccos_lt_pi.mpr ht_lo)⟩
  have hcos : Real.cos (Real.pi * α) = t := by
    rw [mul_div_cancel₀ _ Real.pi_ne_zero]; exact Real.cos_arccos ht_lo.le ht_hi.le
  have hsin_pos : 0 < Real.sin (Real.pi * α) := sin_pi_mul_pos hα_mem
  have hsin_ne : Real.sin (Real.pi * α) ≠ 0 := hsin_pos.ne'
  have hc_ne : g 1 0 ≠ 0 := hc.ne'
  set x : ℝ := Real.sqrt (g 1 0 / Real.sin (Real.pi * α))
  have hx_ne : x ≠ 0 := (Real.sqrt_pos.mpr (div_pos hc hsin_pos)).ne'
  have hx_sq : x ^ 2 = g 1 0 / Real.sin (Real.pi * α) :=
    Real.sq_sqrt (div_pos hc hsin_pos).le
  have hx_mul : x ^ 2 * Real.sin (Real.pi * α) = g 1 0 := by
    rw [hx_sq, div_mul_cancel₀ _ hsin_ne]
  have hdetS : x * x⁻¹ - (x * (g 1 1 - g 0 0) / (2 * g 1 0)) * 0 = 1 := by
    rw [mul_zero, sub_zero, mul_inv_cancel₀ hx_ne]
  refine ⟨α, hα_mem, isConj_iff.mpr ⟨mkSL2 x (x * (g 1 1 - g 0 0) / (2 * g 1 0)) 0 x⁻¹ hdetS, ?_⟩⟩
  rw [mul_inv_eq_iff_eq_mul]
  have htrig := Real.cos_sq_add_sin_sq (Real.pi * α)
  refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp [hcos]
  · field_simp [hc_ne]; linarith [ht_def]
  · field_simp [hc_ne, hx_ne, hsin_ne]
    rw [hx_sq]
    field_simp [hsin_ne]
    have hsin_sq : Real.sin (Real.pi * α) ^ 2 = 1 - t ^ 2 := by
      linear_combination htrig - (Real.cos (Real.pi * α) + t) * hcos
    rw [hsin_sq, ht_def]
    linear_combination -2 * hdet
  · field_simp [hx_ne, hsin_ne]; exact hx_mul.symm
  · field_simp [hc_ne, hx_ne, hsin_ne]
    linear_combination -(g 1 1 - g 0 0) * hx_mul - 2 * g 1 0 * ht_def

private lemma isEllipticSL2_ellipticModel {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsEllipticSL2 (ellipticModel α) := by
  rw [isEllipticSL2_iff, trace_ellipticModel, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsin : 0 < Real.sin (Real.pi * α) := sin_pi_mul_pos hα
  have hsq : |Real.cos (Real.pi * α)| ^ 2 < 1 := by
    rw [sq_abs]; nlinarith [Real.cos_sq_add_sin_sq (Real.pi * α), sq_pos_of_pos hsin]
  nlinarith [abs_nonneg (Real.cos (Real.pi * α))]

/-- Elliptic conjugacy classification in `SL(2, ℝ)`: `g` is elliptic if and only if it is
conjugate in `SL(2, ℝ)` to `ellipticModel α` or `-ellipticModel α` for some `α ∈ (0, 1)`. -/
theorem isEllipticSL2_iff_exists_isConj_ellipticModel (g : SL(2, ℝ)) :
    IsEllipticSL2 g ↔
      ∃ α ∈ Set.Ioo (0 : ℝ) 1, IsConj g (ellipticModel α) ∨ IsConj g (-ellipticModel α) := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · have htr_abs : |g 0 0 + g 1 1| < 2 := by simpa [IsEllipticSL2, trace_coe_eq] using hg
    have hdet := fin_two_mul_sub_mul_eq_one g
    have hc_ne : g 1 0 ≠ 0 := by
      intro hc0; rw [hc0] at hdet
      obtain ⟨h1, h2⟩ := abs_lt.mp htr_abs
      nlinarith [sq_nonneg (g 0 0 - g 1 1)]
    rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
    · obtain ⟨α, hα, hconj⟩ := exists_isConj_ellipticModel_of_c_pos
        ((isEllipticSL2_neg_iff g).mpr hg) (by simp [hc_neg])
      obtain ⟨S, hS⟩ := isConj_iff.mp hconj
      exact ⟨α, hα, Or.inr (isConj_iff.mpr ⟨S, by simp [← hS]⟩)⟩
    · obtain ⟨α, hα, hconj⟩ := exists_isConj_ellipticModel_of_c_pos hg hc_pos
      exact ⟨α, hα, Or.inl hconj⟩
  · rintro ⟨α, hα, hc | hc⟩
    · exact (isEllipticSL2_iff_of_isConj hc).mpr (isEllipticSL2_ellipticModel hα)
    · exact (isEllipticSL2_iff_of_isConj hc).mpr
        ((isEllipticSL2_neg_iff _).mpr (isEllipticSL2_ellipticModel hα))

/-- Positive-trace and negative-trace hyperbolic models are never conjugate in `SL(2, ℝ)`. -/
theorem not_isConj_hyperbolicModel_neg_hyperbolicModel (ℓ₁ ℓ₂ : ℝ) :
    ¬ IsConj (hyperbolicModel ℓ₁) (-hyperbolicModel ℓ₂) := by
  intro hc
  have htr := trace_eq_of_isConj hc
  rw [trace_hyperbolicModel, coe_neg, trace_neg, trace_hyperbolicModel] at htr
  have hc1 : 0 < Real.cosh (Real.pi * ℓ₁) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (Real.pi * ℓ₁), Real.exp_pos (-(Real.pi * ℓ₁))]
  have hc2 : 0 < Real.cosh (Real.pi * ℓ₂) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (Real.pi * ℓ₂), Real.exp_pos (-(Real.pi * ℓ₂))]
  linarith

/-- Two hyperbolic models `hyperbolicModel ℓ₁` and `hyperbolicModel ℓ₂` with `ℓ₁, ℓ₂ > 0` are
conjugate in `SL(2, ℝ)` if and only if `ℓ₁ = ℓ₂`. -/
theorem isConj_hyperbolicModel_iff {ℓ₁ ℓ₂ : ℝ} (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) :
    IsConj (hyperbolicModel ℓ₁) (hyperbolicModel ℓ₂) ↔ ℓ₁ = ℓ₂ := by
  refine ⟨fun hc ↦ ?_, fun h ↦ h ▸ IsConj.refl _⟩
  have htr := trace_eq_of_isConj hc
  rw [trace_hyperbolicModel, trace_hyperbolicModel] at htr
  have hm₁ : Real.pi * ℓ₁ ∈ Set.Ici (0 : ℝ) := (mul_pos Real.pi_pos h₁).le
  have hm₂ : Real.pi * ℓ₂ ∈ Set.Ici (0 : ℝ) := (mul_pos Real.pi_pos h₂).le
  exact mul_left_cancel₀ Real.pi_ne_zero (Real.cosh_injOn hm₁ hm₂ (by linarith))

private lemma exists_isConj_hyperbolicModel_of_two_lt_trace {g : SL(2, ℝ)}
    (htr : 2 < (g : Matrix (Fin 2) (Fin 2) ℝ).trace) :
    ∃ ℓ > (0 : ℝ), IsConj g (hyperbolicModel ℓ) := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := fin_two_mul_sub_mul_eq_one g
  have had : 2 < g 0 0 + g 1 1 := by simpa [trace_coe_eq] using htr
  have hdisc_pos : 0 < (g 0 0 + g 1 1) ^ 2 - 4 := by nlinarith
  set s : ℝ := Real.sqrt ((g 0 0 + g 1 1) ^ 2 - 4)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc_pos
  have hs_sq : s ^ 2 = (g 0 0 + g 1 1) ^ 2 - 4 := Real.sq_sqrt hdisc_pos.le
  set lp : ℝ := (g 0 0 + g 1 1 + s) / 2 with hlp_def
  set lm : ℝ := (g 0 0 + g 1 1 - s) / 2 with hlm_def
  have hlp_gt : 1 < lp := by linarith [hlp_def]
  have hprod : lm * lp = 1 := by nlinarith [hlp_def, hlm_def, hs_sq]
  have hsum : lm + lp = g 0 0 + g 1 1 := by linarith [hlp_def, hlm_def]
  have hdiff_ne : lm - lp ≠ 0 := by linarith [hlp_def, hlm_def]
  have hdiff'_ne : lp - lm ≠ 0 := by linarith [hlp_def, hlm_def]
  set ℓ : ℝ := Real.log lp / Real.pi
  have hℓ_pos : 0 < ℓ := div_pos (Real.log_pos hlp_gt) Real.pi_pos
  have hexp_p : Real.exp (Real.pi * ℓ) = lp := by
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.exp_log (by linarith)]
  have hexp_m : Real.exp (-(Real.pi * ℓ)) = lm := by
    rw [Real.exp_neg, hexp_p]; exact (eq_inv_of_mul_eq_one_left hprod).symm
  suffices hU : ∃ U : SL(2, ℝ), g * U = U * hyperbolicModel ℓ by
    obtain ⟨U, hU⟩ := hU
    refine ⟨ℓ, hℓ_pos, isConj_iff.mpr ⟨U⁻¹, ?_⟩⟩
    rw [inv_inv, mul_assoc, hU, inv_mul_cancel_left]
  by_cases hc0 : g 1 0 = 0
  · have hchar : (g 0 0 - lm) * (g 0 0 - lp) = 0 := by
      have had1 : g 0 0 * g 1 1 = 1 := by
        linarith [hdet, show g 0 1 * g 1 0 = 0 by rw [hc0, mul_zero]]
      linear_combination -g 0 0 * hsum - had1 + hprod
    rcases mul_eq_zero.mp hchar with halm | halp
    · have ha : g 0 0 = lm := sub_eq_zero.mp halm
      have hd : g 1 1 = lp := by linarith [hsum]
      refine ⟨mkSL2 1 (g 0 1 / (lp - lm)) 0 1 (by ring), ?_⟩
      refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp [hexp_m, hexp_p, hc0, ha, hd]
      field_simp [hdiff'_ne]; ring
    · have ha : g 0 0 = lp := sub_eq_zero.mp halp
      have hd : g 1 1 = lm := by linarith [hsum]
      refine ⟨mkSL2 (g 0 1 / (lm - lp)) (-1) 1 0 (by ring), ?_⟩
      refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp [hexp_m, hexp_p, hc0, ha, hd]
      field_simp [hdiff_ne]; ring
  · refine ⟨mkSL2 ((lm - g 1 1) / (g 1 0 * (lm - lp))) (lp - g 1 1) (1 / (lm - lp)) (g 1 0)
      (by field_simp [hc0, hdiff_ne]; ring), ?_⟩
    refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp [hexp_m, hexp_p]
    · field_simp [hc0, hdiff_ne]; nlinarith [hdet, hprod, hsum]
    · nlinarith [hdet, hprod, hsum]
    · field_simp [hc0, hdiff_ne]; ring
    · ring

/-- Hyperbolic conjugacy classification in `SL(2, ℝ)`: `g` is hyperbolic if and only if it is
conjugate in `SL(2, ℝ)` to `hyperbolicModel ℓ` or `-hyperbolicModel ℓ` for some `ℓ > 0`. -/
theorem isHyperbolicSL2_iff_exists_isConj_hyperbolicModel (g : SL(2, ℝ)) :
    IsHyperbolicSL2 g ↔
      ∃ ℓ > (0 : ℝ), IsConj g (hyperbolicModel ℓ) ∨ IsConj g (-hyperbolicModel ℓ) := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · rw [isHyperbolicSL2_iff, lt_abs] at hg
    rcases hg with hpos | hneg
    · obtain ⟨ℓ, hℓ, hc⟩ := exists_isConj_hyperbolicModel_of_two_lt_trace hpos
      exact ⟨ℓ, hℓ, Or.inl hc⟩
    · obtain ⟨ℓ, hℓ, hc⟩ := exists_isConj_hyperbolicModel_of_two_lt_trace
        (g := -g) (by simpa using hneg)
      obtain ⟨S, hS⟩ := isConj_iff.mp hc
      exact ⟨ℓ, hℓ, Or.inr (isConj_iff.mpr ⟨S, by simp [← hS]⟩)⟩
  · rintro ⟨ℓ, hℓ, hc | hc⟩
    · rw [isHyperbolicSL2_iff_of_isConj hc, isHyperbolicSL2_iff, trace_hyperbolicModel]
      have hcosh := Real.one_lt_cosh.mpr (mul_ne_zero Real.pi_ne_zero hℓ.ne')
      rw [abs_of_pos (by linarith)]; linarith
    · rw [isHyperbolicSL2_iff_of_isConj hc, isHyperbolicSL2_neg_iff, isHyperbolicSL2_iff,
        trace_hyperbolicModel]
      have hcosh := Real.one_lt_cosh.mpr (mul_ne_zero Real.pi_ne_zero hℓ.ne')
      rw [abs_of_pos (by linarith)]; linarith

private lemma exists_isConj_parabolicLowerModel_of_trace_eq_two {g : SL(2, ℝ)}
    (htr : (g : Matrix (Fin 2) (Fin 2) ℝ).trace = 2) (hne : g ≠ 1) :
    IsConj g (parabolicLowerModel 1) ∨ IsConj g (parabolicLowerModel (-1)) := by
  suffices hex : ∃ t : ℝ, t ≠ 0 ∧ IsConj g (parabolicLowerModel t) by
    obtain ⟨t, ht0, hconj⟩ := hex
    rcases lt_or_gt_of_ne ht0 with hneg | hpos
    · exact Or.inr (hconj.trans (isConj_parabolicLowerModel_neg_one_of_neg hneg))
    · exact Or.inl (hconj.trans (isConj_parabolicLowerModel_one_of_pos hpos))
  have hdet := fin_two_mul_sub_mul_eq_one g
  have had : g 0 0 + g 1 1 = 2 := by simpa [trace_coe_eq] using htr
  have hbc : g 0 1 * g 1 0 = -(g 0 0 - 1) ^ 2 := by linear_combination g 0 0 * had - hdet
  by_cases hc0 : g 1 0 = 0
  · have ha1 : g 0 0 = 1 := by
      have : -(g 0 0 - 1) ^ 2 = 0 := by rw [← hbc, hc0, mul_zero]
      nlinarith
    have hd1 : g 1 1 = 1 := by linarith
    have hb0 : g 0 1 ≠ 0 := fun hb ↦ hne (ext_fin_two ha1 hb hc0 hd1)
    refine ⟨-g 0 1, neg_ne_zero.mpr hb0,
      isConj_iff.mpr ⟨mkSL2 0 (-1) 1 0 (by ring), ?_⟩⟩
    rw [mul_inv_eq_iff_eq_mul]
    refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp [ha1, hd1, hc0]
  · suffices hU : ∃ U : SL(2, ℝ), g * U = U * parabolicLowerModel (g 1 0) by
      obtain ⟨U, hgU⟩ := hU
      refine ⟨g 1 0, hc0, isConj_iff.mpr ⟨U⁻¹, ?_⟩⟩
      rw [inv_inv, mul_assoc, hgU, inv_mul_cancel_left]
    refine ⟨mkSL2 1 ((g 0 0 - 1) / g 1 0) 0 1 (by ring), ?_⟩
    refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp
    · field_simp [hc0]; ring
    · field_simp [hc0]; linear_combination hbc
    · field_simp [hc0]; linear_combination had

private lemma isParabolicSL2_parabolicLowerModel_of_ne_zero {s : ℝ} (hs : s ≠ 0) :
    IsParabolicSL2 (parabolicLowerModel s) := by
  refine ⟨by simp, fun h1 ↦ ?_, fun hm1 ↦ ?_⟩
  · have h10 : parabolicLowerModel s 1 0 = (1 : SL(2, ℝ)) 1 0 := by rw [h1]
    simp [hs] at h10
  · have h00 : parabolicLowerModel s 0 0 = (-1 : SL(2, ℝ)) 0 0 := by rw [hm1]
    norm_num at h00

/-- Parabolic conjugacy classification in `SL(2, ℝ)`: `g` is parabolic if and only if it belongs
to one of the four conjugacy classes represented by `±parabolicLowerModel 1` and
`±parabolicLowerModel (-1)`. -/
theorem isParabolicSL2_iff_isConj_parabolicLowerModel (g : SL(2, ℝ)) :
    IsParabolicSL2 g ↔
      IsConj g (parabolicLowerModel 1) ∨
        IsConj g (-parabolicLowerModel 1) ∨
        IsConj g (parabolicLowerModel (-1)) ∨
        IsConj g (-parabolicLowerModel (-1)) := by
  refine ⟨fun ⟨htr, h1, hm1⟩ ↦ ?_, ?_⟩
  · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).mp htr with hpos | hneg
    · rcases exists_isConj_parabolicLowerModel_of_trace_eq_two hpos h1 with hc | hc
      · exact Or.inl hc
      · exact Or.inr (Or.inr (Or.inl hc))
    · have htr_neg : ((-g : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by
        simpa using congrArg Neg.neg hneg
      have hne_neg : (-g : SL(2, ℝ)) ≠ 1 := fun h ↦ hm1 (neg_eq_iff_eq_neg.mp h)
      rcases exists_isConj_parabolicLowerModel_of_trace_eq_two htr_neg hne_neg with hc | hc
      · obtain ⟨S, hS⟩ := isConj_iff.mp hc
        exact Or.inr (Or.inl (isConj_iff.mpr ⟨S, by simp [← hS]⟩))
      · obtain ⟨S, hS⟩ := isConj_iff.mp hc
        exact Or.inr (Or.inr (Or.inr (isConj_iff.mpr ⟨S, by simp [← hS]⟩)))
  · have hp1 := isParabolicSL2_parabolicLowerModel_of_ne_zero one_ne_zero
    have hpm1 := isParabolicSL2_parabolicLowerModel_of_ne_zero (by norm_num : (-1 : ℝ) ≠ 0)
    rintro (hc | hc | hc | hc)
    · exact (isParabolicSL2_iff_of_isConj hc).mpr hp1
    · exact (isParabolicSL2_iff_of_isConj hc).mpr ((isParabolicSL2_neg_iff _).mpr hp1)
    · exact (isParabolicSL2_iff_of_isConj hc).mpr hpm1
    · exact (isParabolicSL2_iff_of_isConj hc).mpr ((isParabolicSL2_neg_iff _).mpr hpm1)

private lemma conj_parabolicLowerModel_sub_offDiag (S : SL(2, ℝ)) (t : ℝ) :
    (S * parabolicLowerModel t * S⁻¹) 1 0 - (S * parabolicLowerModel t * S⁻¹) 0 1 =
      t * (S 0 1 ^ 2 + S 1 1 ^ 2) := by
  simp only [mul_apply_00, mul_apply_01, mul_apply_10, mul_apply_11,
    parabolicLowerModel_apply_zero_zero, parabolicLowerModel_apply_zero_one,
    parabolicLowerModel_apply_one_zero, parabolicLowerModel_apply_one_one,
    inv_apply_zero_zero, inv_apply_zero_one, inv_apply_one_zero, inv_apply_one_one]
  ring

/-- `parabolicLowerModel 1` and `parabolicLowerModel (-1)` are not conjugate in `SL(2, ℝ)`. -/
theorem not_isConj_parabolicLowerModel_one_neg_one :
    ¬ IsConj (parabolicLowerModel 1) (parabolicLowerModel (-1)) := by
  intro hc
  obtain ⟨S, hS⟩ := isConj_iff.mp hc
  have hsub :
      (S * parabolicLowerModel 1 * S⁻¹) 1 0 - (S * parabolicLowerModel 1 * S⁻¹) 0 1 =
        parabolicLowerModel (-1) 1 0 - parabolicLowerModel (-1) 0 1 := by rw [hS]
  rw [conj_parabolicLowerModel_sub_offDiag, one_mul] at hsub
  have hrhs : parabolicLowerModel (-1) 1 0 - parabolicLowerModel (-1) 0 1 = -1 := by simp
  linarith [col_one_sq_pos S]

/-- Positive-trace and negative-trace parabolic models are never conjugate in `SL(2, ℝ)`. -/
theorem not_isConj_parabolicLowerModel_neg_parabolicLowerModel (s t : ℝ) :
    ¬ IsConj (parabolicLowerModel s) (-parabolicLowerModel t) := by
  intro hc
  have htr := trace_eq_of_isConj hc
  rw [trace_parabolicLowerModel, coe_neg, trace_neg, trace_parabolicLowerModel] at htr
  norm_num at htr

end Matrix.SpecialLinearGroup

/-! ### 4. Projective conjugacy classification and uniqueness in `PSL(2, ℝ)` -/

namespace Matrix.ProjectiveSpecialLinearGroup

private lemma isConj_mk_iff {a b : SL(2, ℝ)} :
    IsConj (a : PSL(2, ℝ)) (b : PSL(2, ℝ)) ↔ IsConj a b ∨ IsConj a (-b) := by
  refine ⟨fun hc ↦ ?_, ?_⟩
  · obtain ⟨g, hg⟩ := isConj_iff.mp hc
    induction g using QuotientGroup.induction_on with | H S => ?_
    rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      mk_eq_mk_iff] at hg
    rcases hg with hb | hb
    · exact Or.inl (isConj_iff.mpr ⟨S, hb.symm⟩)
    · exact Or.inr (isConj_iff.mpr ⟨S, neg_eq_iff_eq_neg.mp hb.symm⟩)
  · rintro (hc | hc)
    · exact (QuotientGroup.mk' _).map_isConj hc
    · rw [← mk_neg b]; exact (QuotientGroup.mk' _).map_isConj hc

/-- Elliptic angle uniqueness in `PSL(2, ℝ)`: for `α, β ∈ (0, 1)`, the classes of
`ellipticModel α` and `ellipticModel β` are conjugate in `PSL(2, ℝ)` if and only if `α = β`. -/
theorem isConj_ellipticModel_iff {α β : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    IsConj (SpecialLinearGroup.ellipticModel α : PSL(2, ℝ))
      (SpecialLinearGroup.ellipticModel β : PSL(2, ℝ)) ↔ α = β := by
  rw [isConj_mk_iff]
  refine ⟨?_, fun h ↦ Or.inl (h ▸ IsConj.refl _)⟩
  rintro (hc | hc)
  · exact (SpecialLinearGroup.isConj_ellipticModel_iff hα hβ).mp hc
  · exact False.elim (SpecialLinearGroup.not_isConj_ellipticModel_neg_ellipticModel hα hβ hc)

/-- Hyperbolic translation-length uniqueness in `PSL(2, ℝ)`: for `ℓ₁, ℓ₂ > 0`, the classes of
`hyperbolicModel ℓ₁` and `hyperbolicModel ℓ₂` are conjugate in `PSL(2, ℝ)` if and only if
`ℓ₁ = ℓ₂`. -/
theorem isConj_hyperbolicModel_iff {ℓ₁ ℓ₂ : ℝ} (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) :
    IsConj (SpecialLinearGroup.hyperbolicModel ℓ₁ : PSL(2, ℝ))
      (SpecialLinearGroup.hyperbolicModel ℓ₂ : PSL(2, ℝ)) ↔ ℓ₁ = ℓ₂ := by
  rw [isConj_mk_iff]
  refine ⟨?_, fun h ↦ Or.inl (h ▸ IsConj.refl _)⟩
  rintro (hc | hc)
  · exact (SpecialLinearGroup.isConj_hyperbolicModel_iff h₁ h₂).mp hc
  · exact False.elim (SpecialLinearGroup.not_isConj_hyperbolicModel_neg_hyperbolicModel ℓ₁ ℓ₂ hc)

/-- The two parabolic model classes `parabolicLowerModel 1` and `parabolicLowerModel (-1)`
remain non-conjugate in `PSL(2, ℝ)`. -/
theorem not_isConj_parabolicLowerModel_one_neg_one :
    ¬ IsConj (SpecialLinearGroup.parabolicLowerModel 1 : PSL(2, ℝ))
        (SpecialLinearGroup.parabolicLowerModel (-1) : PSL(2, ℝ)) := by
  rw [isConj_mk_iff]
  rintro (hc | hc)
  · exact SpecialLinearGroup.not_isConj_parabolicLowerModel_one_neg_one hc
  · exact SpecialLinearGroup.not_isConj_parabolicLowerModel_neg_parabolicLowerModel 1 (-1) hc

/-- Parabolic conjugacy classification in `PSL(2, ℝ)`: an element of `PSL(2, ℝ)` is parabolic if
and only if it is conjugate to `(parabolicLowerModel 1 : PSL(2, ℝ))` or
`(parabolicLowerModel (-1) : PSL(2, ℝ))`. -/
theorem isParabolic_iff_isConj_parabolicLowerModel (g : PSL(2, ℝ)) :
    IsParabolic g ↔
      IsConj g (SpecialLinearGroup.parabolicLowerModel 1 : PSL(2, ℝ)) ∨
        IsConj g (SpecialLinearGroup.parabolicLowerModel (-1) : PSL(2, ℝ)) := by
  induction g using QuotientGroup.induction_on with | H a => ?_
  rw [← SpecialLinearGroup.isParabolicSL2_iff_psl_isParabolic,
    SpecialLinearGroup.isParabolicSL2_iff_isConj_parabolicLowerModel,
    isConj_mk_iff, isConj_mk_iff]
  tauto

/-- Involutive group automorphism of `PSL(2, ℝ)` induced by antidiagonal conjugation
`SpecialLinearGroup.swapConj`. -/
def swapConj : PSL(2, ℝ) ≃* PSL(2, ℝ) :=
  QuotientGroup.congr (Subgroup.center SL(2, ℝ)) (Subgroup.center SL(2, ℝ))
    SpecialLinearGroup.swapConj (by
      ext x
      simp only [Subgroup.mem_map, MonoidHom.coe_ofClass,
        SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
      constructor
      · rintro ⟨g, rfl | rfl, rfl⟩
        · exact Or.inl (map_one _)
        · exact Or.inr (by simp)
      · rintro (rfl | rfl)
        · exact ⟨1, Or.inl rfl, map_one _⟩
        · exact ⟨-1, Or.inr rfl, by simp⟩)

/-- Quotient projection to `PSL(2, ℝ)` intertwines `SpecialLinearGroup.swapConj` and
`ProjectiveSpecialLinearGroup.swapConj`. -/
@[simp] theorem swapConj_mk (g : SL(2, ℝ)) :
    swapConj (g : PSL(2, ℝ)) = (SpecialLinearGroup.swapConj g : PSL(2, ℝ)) :=
  QuotientGroup.congr_mk _ _ _ _ g

/-- `ProjectiveSpecialLinearGroup.swapConj` is equal to its own inverse automorphism. -/
theorem swapConj_symm_eq : swapConj.symm = swapConj := by
  ext x
  induction x using QuotientGroup.induction_on with | H g => ?_
  rw [MulEquiv.symm_apply_eq]
  simp

/-- Applying `ProjectiveSpecialLinearGroup.swapConj` twice is the identity on `PSL(2, ℝ)`. -/
@[simp] theorem swapConj_swapConj (g : PSL(2, ℝ)) : swapConj (swapConj g) = g := by
  induction g using QuotientGroup.induction_on with | H a => ?_
  simp

end Matrix.ProjectiveSpecialLinearGroup
